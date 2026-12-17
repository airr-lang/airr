//! Nonblocking host waits. Only the original CUDA thread queries an event.
//! A shared timer coalesces pending wakers. It never owns a CUDA resource.
use super::{Element, Error, Storage, Tensor};
use std::future::{Future, poll_fn};
use std::sync::{Arc, Mutex, OnceLock, Weak, mpsc};
use std::task::{Poll, Waker};
use std::time::Duration;

type WakeSlot = Mutex<Option<Waker>>;

fn timer() -> Result<&'static mpsc::Sender<Weak<WakeSlot>>, Error> {
    static TIMER: OnceLock<Result<mpsc::Sender<Weak<WakeSlot>>, Error>> = OnceLock::new();
    TIMER
        .get_or_init(|| {
            let (send, receive) = mpsc::channel::<Weak<WakeSlot>>();
            std::thread::Builder::new()
                .name("airr-cuda-wait".into())
                .spawn(move || {
                    while let Ok(first) = receive.recv() {
                        std::thread::sleep(Duration::from_micros(250));
                        let batch: Vec<_> =
                            std::iter::once(first).chain(receive.try_iter()).collect();
                        for slot in batch {
                            let wake = slot.upgrade().and_then(|s| s.lock().unwrap().take());
                            if let Some(waker) = wake {
                                waker.wake();
                            }
                        }
                    }
                })
                .map_err(|e| Error::Backend(format!("CUDA wait notifier: {e}")))?;
            Ok(send)
        })
        .as_ref()
        .map_err(Clone::clone)
}

// One weak registration per future. Dropping the future cancels its own
// notification without changing the submission or any other observer.
fn observe(
    mut query: impl FnMut() -> Result<bool, Error>,
) -> impl Future<Output = Result<(), Error>> {
    let slot = Arc::new(Mutex::new(None));
    poll_fn(move |cx| {
        if query()? {
            return Poll::Ready(Ok(()));
        }
        let mut wake = slot.lock().unwrap();
        if wake.replace(cx.waker().clone()).is_none() {
            timer()?
                .send(Arc::downgrade(&slot))
                .map_err(|_| Error::Backend("CUDA wait notifier stopped".into()))?;
        }
        Poll::Pending
    })
}

impl<T: Element> Tensor<T> {
    /// Observe the existing producer. CUDA_ERROR_NOT_READY is not a failure.
    pub fn is_ready(&self) -> Result<bool, Error> {
        let Storage::Cuda(buffer) = &self.data else {
            return Ok(true);
        };
        let allocation = &buffer.0;
        let stream = &allocation.stream;
        if let Some(event) = &allocation.ready {
            event.check(&stream.device)?;
            if event.done.get().is_some() {
                return Ok(true);
            }
        }
        let _current = stream.device.enter()?;
        let d = &stream.device.driver;
        if let Some(event) = &allocation.ready {
            // SAFETY: The tensor retains the recorded event and its owning context.
            let code = unsafe { (d.query_event)(event.handle) };
            if code == 600 {
                return Ok(false);
            }
            return event
                .finish(stream, d.check("cuEventQuery", code))
                .map(|()| true);
        }
        if allocation.state.get() != super::AllocationState::Uploading {
            return Ok(true);
        }
        // SAFETY: Pageable uploads are ordered on the context's default stream.
        let code = unsafe { (d.query_stream)(std::ptr::null_mut()) };
        if code == 600 {
            return Ok(false);
        }
        d.check("cuStreamQuery(upload)", code)?;
        allocation.finish_upload();
        Ok(true)
    }

    /// Wait without downloading. Each future borrows the same tensor version.
    pub fn wait_async(&self) -> impl Future<Output = Result<(), Error>> + '_ {
        observe(|| self.is_ready())
    }
}

// Generated AirR futures own an immutable tensor version, so reassigning the
// source variable before awaiting cannot change which event is observed.
fn diagnostic(site: &str, error: Error) -> String {
    format!("{}  {site}  {error}", error.kind())
}

pub async fn to_cpu_async<T: Element>(
    x: Tensor<T>,
    site: &'static str,
) -> Result<Tensor<T>, String> {
    if matches!(x.data, Storage::Host(_)) {
        return Ok(x);
    }
    observe(|| super::diagnostic::at_site(site, None, || x.is_ready()))
        .await
        .map_err(|e| diagnostic(site, e))?;
    super::diagnostic::at_site(site, None, || x.to_cpu()).map_err(|e| diagnostic(site, e))
}

pub async fn item_async<T: Element>(x: Tensor<T>, site: &'static str) -> Result<T, String> {
    if x.numel() != 1 {
        return Err(diagnostic(
            site,
            Error::Shape(format!(
                "item_async requires exactly one element, received {}",
                x.numel()
            )),
        ));
    }
    Ok(to_cpu_async(x, site).await?.as_slice()[0])
}
