use crate::{Declaration, PreparedCell, Session};
use anyhow::{Result, bail, ensure};
use quote::ToTokens;
use std::collections::BTreeSet;
use syn::{Expr, Item, Pat, Stmt, Visibility, visit::Visit};

fn rust(node: &impl ToTokens) -> String {
    node.to_token_stream().to_string()
}

fn direct_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Path(p) => p.path.get_ident().map(ToString::to_string),
        Expr::Paren(p) => direct_path(&p.expr),
        _ => None,
    }
}

fn export(item: &Item) -> Result<Option<String>> {
    let (visibility, name) = match item {
        Item::Impl(_) => return Ok(None),
        Item::Const(i) => (&i.vis, &i.ident),
        Item::Enum(i) => (&i.vis, &i.ident),
        Item::Fn(i) => (&i.vis, &i.sig.ident),
        Item::Mod(i) => (&i.vis, &i.ident),
        Item::Static(i) => (&i.vis, &i.ident),
        Item::Struct(i) => (&i.vis, &i.ident),
        Item::Trait(i) => (&i.vis, &i.ident),
        Item::TraitAlias(i) => (&i.vis, &i.ident),
        Item::Type(i) => (&i.vis, &i.ident),
        Item::Union(i) => (&i.vis, &i.ident),
        _ => bail!("unsupported persistent definition, put it in a block"),
    };
    ensure!(
        matches!(visibility, Visibility::Public(_)),
        "persistent definitions must be pub, or put private items in a block"
    );
    Ok(Some(name.to_string()))
}

fn local(cell: &mut PreparedCell, stmt: &syn::Local) -> Result<()> {
    let (pat, ty) = match &stmt.pat {
        Pat::Type(t) => {
            let ty = rust(&t.ty);
            // A placeholder like Vec<_> only has enough context in the
            // original let statement. Recover its concrete type at runtime.
            let inferred = ty.split_whitespace().any(|token| token == "_");
            (t.pat.as_ref(), (!inferred).then_some(ty))
        }
        p => (p, None),
    };
    if matches!(pat, Pat::Wild(_)) {
        return Ok(());
    }
    let Pat::Ident(i) = pat else {
        bail!("use a plain let binding for a persistent value or wrap this input in a block");
    };
    ensure!(
        i.by_ref.is_none() && i.subpat.is_none(),
        "cannot persist a pattern borrow"
    );
    let name = i.ident.to_string();
    ensure!(
        !name.starts_with("__repl_"),
        "the __repl_ prefix is reserved"
    );
    if let Some(init) = &stmt.init {
        ensure!(
            !matches!(&*init.expr, Expr::Closure(_) | Expr::Async(_)),
            "anonymous closures and futures cannot persist between inputs"
        );
        if let Some(source) = direct_path(&init.expr) {
            cell.move_candidates.insert(source);
        }
    }
    cell.outputs.retain(|d| d.name != name);
    cell.outputs.push(Declaration {
        name,
        mutable: i.mutability.is_some(),
        rust_type: ty,
    });
    Ok(())
}

#[derive(Default)]
struct Analysis {
    early_exit: bool,
    in_closure: bool,
    names: BTreeSet<String>,
    has_macro: bool,
}

impl<'ast> Visit<'ast> for Analysis {
    fn visit_expr_path(&mut self, expr: &'ast syn::ExprPath) {
        if let Some(name) = expr.path.get_ident() {
            self.names.insert(name.to_string());
        }
        syn::visit::visit_expr_path(self, expr);
    }
    fn visit_macro(&mut self, _: &'ast syn::Macro) {
        // A macro may refer to a binding through a format string.
        self.has_macro = true;
    }
    fn visit_expr_try(&mut self, expr: &'ast syn::ExprTry) {
        self.early_exit |= !self.in_closure;
        syn::visit::visit_expr_try(self, expr);
    }
    fn visit_expr_return(&mut self, expr: &'ast syn::ExprReturn) {
        self.early_exit |= !self.in_closure;
        syn::visit::visit_expr_return(self, expr);
    }
    fn visit_item(&mut self, _: &'ast Item) {}
    fn visit_expr_closure(&mut self, expr: &'ast syn::ExprClosure) {
        let nested = std::mem::replace(&mut self.in_closure, true);
        syn::visit::visit_expr_closure(self, expr);
        self.in_closure = nested;
    }
}

pub(crate) fn parse(session: &Session, source: &str) -> Result<PreparedCell> {
    let block: syn::Block = syn::parse_str(&format!("{{\n{source}\n}}"))?;
    let mut cell = session.cell();
    let mut analysis = Analysis::default();
    analysis.visit_block(&block);
    if !analysis.has_macro {
        cell.inputs = Some(analysis.names);
    }
    for (index, stmt) in block.stmts.iter().enumerate() {
        let last = index + 1 == block.stmts.len();
        match stmt {
            Stmt::Item(Item::Use(_) | Item::ExternCrate(_)) => {
                cell.imports.push(rust(stmt));
                continue;
            }
            Stmt::Item(item) => {
                if let Some(name) = export(item)? {
                    cell.exports.push(name);
                }
                cell.items.push_str(&rust(item));
                cell.items.push('\n');
                continue;
            }
            Stmt::Local(decl) => local(&mut cell, decl)?,
            Stmt::Expr(expr, semi) => {
                if let Expr::Call(call) = expr {
                    for arg in &call.args {
                        if let Some(name) = direct_path(arg) {
                            cell.move_candidates.insert(name);
                        }
                    }
                }
                if last && semi.is_none() {
                    cell.expression = Some(rust(expr));
                    continue;
                }
            }
            Stmt::Macro(m) if last && m.semi_token.is_none() => {
                cell.expression = Some(rust(&m.mac));
                continue;
            }
            _ => {}
        }
        cell.statements.push_str(&rust(stmt));
        cell.statements.push('\n');
    }
    // A closure could capture a moved value before taking an early return.
    // Never infer that such a value was unconditionally consumed.
    if analysis.early_exit {
        cell.move_candidates.clear();
    }
    Ok(cell)
}
