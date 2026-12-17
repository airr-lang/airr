use super::*;

impl<'p, 'a> Emitter<'p, 'a> {
    pub(super) fn cursor(&self, source: Operand<'p, 'a>, repeated: bool) -> Option<Cursor> {
        let mut whole_slice = None;
        let (code, item, create_fallible) = match source {
            Operand::BorrowedSlice(v) if self.parameters.borrow().contains(&v.code)
                && !self.writes.contains_key(&v.code) && rust_copy(&v.ty.vector_element()?) =>
                {
                    whole_slice = Some(v.code.clone());
                    (format!("{}.iter().copied()", v.code), v.ty.vector_element()?, v.fallible)
                },
            Operand::Cursor(cursor) => return Some(cursor),
            Operand::Range(start, end) => (
                format!("({}..{})", start.code, end.code),
                start.ty,
                start.fallible || end.fallible,
            ),
            other => {
                let v = other.value()?;
                if !native_vector(&v.ty) {
                    return None;
                }
                let item = v.ty.vector_element()?;
                let owned = !v.local || (!repeated && self.reads.get(&v.code) == Some(&1));
                // A stored AirR cursor sees its original vector after reassignment.
                // An unchanged vector can be borrowed for the same lifetime in Rust.
                if !owned && self.writes.get(&v.code).is_some_and(|&n| n > 1) {
                    return None;
                }
                if !owned && !rust_copy(&item) { return None; }
                let iter = if owned {
                    "into_iter()"
                } else {
                    "iter().copied()"
                };
                (format!("{}.{iter}", v.code), item, v.fallible)
            }
        };
        Some(Cursor {
            borrowed_text: false,
            lending: false, loans: Vec::new(),
            whole_slice,
            code,
            item,
            create_fallible,
            item_fallible: false,
        })
    }

    /// Rayon and sequential iterators share the same checked callback. An error
    /// already produced by an upstream adapter skips subsequent callbacks.
    pub(super) fn map_adapter(
        &self,
        f: Operand<'p, 'a>,
        item: &Ty,
        may_error: bool,
        scope: &Scope,
        capture: &str,
        borrowed_text: bool,
    ) -> Option<(String, Ty, bool)> {
        if may_error && scope.contains_key("item") {
            return None;
        }
        if let Operand::Function(m, i) = f {
            let (name, output, fallible) = self.helper(m, i, std::slice::from_ref(item), None)?;
            let name = qualified(&name, scope);
            let code = match (may_error, fallible) {
                (true, true) => format!(".map(|item| item.and_then({name}))"),
                (true, false) => format!(".map(|item| item.map({name}))"),
                (false, _) => format!(".map({name})"),
            };
            return Some((code, output, may_error || fallible));
        }
        let (params, body) =
            self.callback_with_item(f, std::slice::from_ref(item), scope, borrowed_text)?;
        let code = match (may_error, body.fallible) {
            (true, true) => format!(
                ".map({capture}|item| item.and_then(|{params}| Ok({})))",
                body.code
            ),
            (true, false) => format!(".map({capture}|item| item.map(|{params}| {}))", body.code),
            (false, true) => format!(
                ".map({capture}{})",
                checked_callback(&params, &body.code, "")
            ),
            (false, false) => format!(".map({capture}|{params}| {})", body.code),
        };
        Some((code, body.ty, may_error || body.fallible))
    }

    pub(super) fn cursor_method(
        &self,
        method: Item,
        step: &Step,
        mut it: Cursor,
        args: Vec<Operand<'p, 'a>>,
        scope: &Scope,
        reused: bool,
    ) -> Option<Operand<'p, 'a>> {
        let is = |name| {
            self.project
                .std_item(&["iter", "Iterator", name], step.pos)
                .ok()
                == Some(method)
        };
        // A named function takes its declared String argument by value. For
        // inline closures materialize only where the body needs ownership.
        if it.borrowed_text
            && (is("collect")
                || is("enumerate")
                || args
                    .iter()
                    .any(|arg| matches!(arg, Operand::Function(..) | Operand::Callback { .. })))
        {
            it.code.push_str(".map(str::to_owned)");
            it.whole_slice = None;
            it.borrowed_text = false;
        }
        let borrowed_text = it.borrowed_text;
        let mut args = args.into_iter();
        if self
            .project
            .std_item(&["slice", "LendingIterator", "next"], step.pos)
            .ok()
            == Some(method)
        {
            let owner = ident(&it.code)?.to_owned();
            return Some(Operand::SliceLoan {
                value: Value::new(format!("{owner}.next()"), step.ty.clone()),
                owner,
                writable: true,
            });
        }
        if is("next") && !it.item_fallible && option_item(&step.ty) == Some(&it.item) {
            return Some(Operand::Value(Value {
                code: format!("{}.next(){}", it.code, if borrowed_text { ".map(str::to_owned)" } else { "" }),
                ty: step.ty.clone(),
                local: false,
                fallible: it.create_fallible,
            }));
        }
        if (is("all") || is("any")) && !it.item_fallible {
            let (param, predicate) =
                self.callback_with_item(args.next()?, std::slice::from_ref(&it.item), scope, borrowed_text)?;
            if predicate.fallible || predicate.ty != Ty::Bool {
                return None;
            }
            let method = if is("all") { "all" } else { "any" };
            return Some(Operand::Value(Value {
                code: format!("{}.{method}(|{param}| {})", it.code, predicate.code),
                ty: Ty::Bool,
                local: false,
                fallible: it.create_fallible,
            }));
        }
        // Other adapters take the iterator by value. Moving a reused binding here
        // would lose the independent cursor required by AirR value semantics.
        if matches!(
            scope.get(&it.code),
            Some(Binding::Cursor {
                stored_type: Some(_),
                ..
            })
        ) {
            // Taking a stored cursor by value must preserve its current position
            // for subsequent inputs. Only next() above advances the binding.
            it.code.push_str(".clone()");
        } else if reused {
            return None;
        }
        let whole_slice = it.whole_slice.take();
        if is("enumerate")
            && let Some(xs) = whole_slice
        {
            // The input length fits in isize. Give the signed AirR counter its
            // exact bound so consumers can eliminate redundant range checks.
            it.code = format!("(0..{xs}.len() as i64).zip({})", it.code);
            it.item = Ty::Struct(crate::value::RecordType::tuple(vec![Ty::I64, it.item]));
            return Some(Operand::Cursor(it));
        }
        if is("collect") {
            if step.ty.vector_element()? != it.item {
                return None;
            }
            let collect = if it.item_fallible {
                format!(".collect::<Result<Vec<_>, {RUNTIME_ERROR}>>()?")
            } else {
                ".collect::<Vec<_>>()".into()
            };
            return Some(Operand::Value(Value {
                code: format!("{}{collect}", it.code),
                ty: step.ty.clone(),
                local: false,
                fallible: it.create_fallible || it.item_fallible,
            }));
        }
        if is("fold") {
            let init = args.next()?.value()?;
            let (params, body) = self.callback_with_item(args.next()?, &[init.ty, it.item], scope, borrowed_text)?;
            let code = if it.item_fallible || body.fallible {
                let unwrap = if it.item_fallible {
                    let (_, item) = params.split_once(", ")?;
                    format!("let {item} = {item}?;\n")
                } else {
                    String::new()
                };
                let fold = format!(
                    ".try_fold({}, {})?",
                    init.code,
                    checked_callback(&params, &body.code, &unwrap)
                );
                format!("{}\n{}", it.code, indent(&fold).trim_end())
            } else {
                format!("{}.fold({}, |{params}| {})", it.code, init.code, body.code)
            };
            return Some(Operand::Value(Value {
                code,
                ty: step.ty.clone(),
                local: false,
                fallible: it.create_fallible || it.item_fallible || init.fallible || body.fallible,
            }));
        }
        let f = args.next()?;
        // A lazy callback keeps the values it captured when the adapter was built.
        // Rust move closures have the same behavior for these scalar captures.
        if let Operand::Closure(closure) = &f {
            let mut reads = HashMap::new();
            inventory(&closure.body, &mut reads, &mut HashMap::new());
            if reads.keys().any(|name| {
                !closure.parameters.iter().any(|p| p.name == name)
                    && scope.get(name).is_some_and(|binding| {
                        !matches!(
                            binding,
                            Binding::Value(Ty::I64 | Ty::U8 | Ty::F64 | Ty::Bool | Ty::Char)
                        )
                    })
            }) {
                return None;
            }
        }
        if is("map")
            && !it.item_fallible
            && let Operand::Callback { name, captures } = &f
        {
            let Binding::BorrowingClosure { owners, output, .. } = scope.get(name)? else {
                return None;
            };
            it.loans.push(name.clone());
            it.loans.extend(owners.iter().cloned());
            let callback = callback_argument(name, captures, 1, scope);
            write!(it.code, ".map({callback})").ok()?;
            it.item = output.clone();
            return Some(Operand::Cursor(it));
        }
        if is("map") {
            let (adapter, item, fallible) =
                self.map_adapter(f, &it.item, it.item_fallible, scope, "move ", borrowed_text)?;
            it.code.push('\n');
            it.code.push_str(indent(&adapter).trim_end());
            it.item = item;
            it.borrowed_text = false;
            it.item_fallible = fallible;
        } else if is("filter") && !it.item_fallible {
            let (param, predicate) = self.callback_with_item(f, std::slice::from_ref(&it.item), scope, borrowed_text)?;
            if predicate.fallible {
                return None;
            }
            write!(it.code, ".filter(move |&{param}| {})", predicate.code).ok()?;
        } else {
            return None;
        }
        Some(Operand::Cursor(it))
    }
}
