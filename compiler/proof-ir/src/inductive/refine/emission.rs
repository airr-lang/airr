//! Exercise the refiner's representation directly, before serialization.
use super::*;

fn with_local(test: impl FnOnce(&mut Attempt<'_>, Id, Id) -> Result<()>) -> Result<()> {
    let mut b = Builder::new();
    let nat = b.node(Expr::Sort(LevelId(0)));
    let mut fuel = kernel::TERM_LIMIT;
    let mut a = Attempt {
        infer_from_premises: false,
        b: &mut b,
        annotation: None,
        locals: IndexMap::from([("x".into(), 0)]),
        telescope: vec![(NameId(0), nat)],
        opening: None,
        nat,
        parts: Vec::new(),
        active_constants: Vec::new(),
        goals: Vec::new(),
        active: None,
        fuel: &mut fuel,
        step: None,
        insertion: None,
    };
    let f = a.push(Part::Leaf(nat))?;
    let x = a.push(Part::Local(0))?;
    let term = a.push(Part::App(f, x))?;
    test(&mut a, f, term)
}
