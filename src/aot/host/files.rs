//! Emit file lifetime operations for the checked ownership instructions.
use super::*;
use crate::value::OwnerAction;

pub(super) fn contains_file(ty: &Ty) -> bool {
    match ty {
        Ty::Stream(Stream::File) => true,
        Ty::RustObject(obj) => !obj.copyable(),
        Ty::Struct(s) if (s.is_native_join_handle() || s.is_native_handle()) => true,
        Ty::Struct(s) if s.is_box() => contains_file(&s.0.arguments[0]),
        Ty::Vector(e) => contains_file(&e.ty()),
        Ty::Enum(e) => {
            e.0.variants
                .iter()
                .flat_map(|v| &v.fields)
                .any(contains_file)
        }
        _ => ty
            .fields()
            .is_some_and(|fields| fields.iter().any(|f| contains_file(&f.ty))),
    }
}

fn visit(
    ty: &Ty,
    item: &str,
    action: &impl Fn(&str, bool) -> String,
    code: &mut String,
) -> Option<()> {
    if !contains_file(ty) {
        return Some(());
    }
    let native =
        matches!(ty, Ty::RustObject(_)) || matches!(ty, Ty::Struct(s) if (s.is_native_join_handle() || s.is_native_handle()));
    if *ty == Ty::Stream(Stream::File) || native {
        code.push_str(&action(item, native));
    } else if let Ty::Struct(s) = ty
        && s.is_box()
    {
        visit(&s.0.arguments[0], &format!("*({item})"), action, code)?;
    } else if let Some(fields) = ty.fields() {
        for (i, field) in fields.iter().enumerate() {
            visit(&field.ty, &format!("({item}).{i}"), action, code)?;
        }
    } else if let Some(inner) = option_item(ty) {
        write!(code, "if let Some(inner) = &({item}) {{").unwrap();
        visit(inner, "(*inner)", action, code)?;
        code.push('}');
    } else if let Some((ok, err)) = result_items(ty) {
        write!(code, "match &({item}) {{ Ok(inner) => {{").unwrap();
        visit(ok, "(*inner)", action, code)?;
        code.push_str("}, Err(inner) => {");
        visit(err, "(*inner)", action, code)?;
        code.push_str("} }");
    } else {
        return None;
    }
    Some(())
}

pub(super) fn borrow_input(ty: &Ty, id: usize, code: &mut String) -> Option<()> {
    visit(
        ty,
        &format!("_value{id}"),
        &|value, native| {
            if native {
                format!("native_scopes.borrow_input(({value}).slot());\n")
            } else {
                String::new()
            }
        },
        code,
    )
}

pub(super) fn owners(steps: &[Step], action: &OwnerAction, args: &[usize]) -> Option<String> {
    let mut code = String::from("{");
    match action {
        OwnerAction::Bind(scope) | OwnerAction::Transfer(scope) => {
            let transfer = matches!(action, OwnerAction::Transfer(_));
            for &arg in args {
                visit(
                    &steps[arg].ty,
                    &format!("_value{arg}"),
                    &|file, native| {
                        if native {
                            format!("native_scopes.bind(({file}).slot(), {scope}, {transfer});")
                        } else {
                            format!("files.bind(&{file}, {scope}, {transfer});")
                        }
                    },
                    &mut code,
                )?;
            }
        }
        OwnerAction::Leave(..) | OwnerAction::Release => {
            if matches!(action, OwnerAction::Leave(..)) {
                code.push_str("let mut keep = Vec::new(); let mut keep_native = Vec::new();");
            }
            // Leave tests set membership. Stabilize the order of keep flags
            // from lexical maps without reordering explicit releases.
            let mut pairs: Vec<_> = args.chunks_exact(2).collect();
            if matches!(action, OwnerAction::Leave(..)) {
                pairs.sort_unstable();
            }
            for pair in pairs {
                let [flag, arg] = *pair else { return None };
                write!(code, "if _value{flag} {{").unwrap();
                visit(
                    &steps[arg].ty,
                    &format!("_value{arg}"),
                    &|file, native| match action {
                        OwnerAction::Release if native => {
                            format!("native_scopes.release(({file}).slot());")
                        }
                        _ if native => format!("keep_native.push(({file}).slot());"),
                        OwnerAction::Release => format!("files.release(&{file});"),
                        _ => format!("keep.push(({file}).clone());"),
                    },
                    &mut code,
                )?;
                code.push('}');
            }
            if let OwnerAction::Leave(scope, parent) = action {
                write!(code, "files.leave({scope}, {parent}, &keep); native_scopes.leave({scope}, {parent}, &keep_native);").unwrap();
            }
        }
    }
    code.push('}');
    Some(code)
}
