mod airr {
    pub mod tree;
}
pub use airr::tree;

pub fn run_workers(min_depth: i32, max_depth: i32) {
    let messages: Vec<_> = (min_depth..max_depth + 1)
        .filter_map(|depth| {
            let iterations = tree::iterations_for(min_depth, max_depth, depth)?;
            Some(std::thread::spawn(move || tree::inner(depth, iterations)))
        })
        .collect();
    for message in messages {
        println!("{}", message.join().unwrap());
    }
}
