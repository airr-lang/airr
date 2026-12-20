//! Proof definitions for the standard container hashes in Init.Data.Hashable.
use super::*;
use crate::primitive::{level, term};

impl Builder {
    // Lean's externally implemented mixHash is opaque. Its checked witness
    // returns default : UInt64, definitionally UInt64.ofNat 0. No reduction
    // rule exposes this witness to client proofs.
    pub(super) fn mix_hash(&mut self, word: ExprId) -> Result<()> {
        let name = self.path("mixHash")?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let zero = self.nat_literal("0")?;
        let marker = self.name(NameId(0), ProofPath::FUNCTION);
        let ty = self.pi(marker, word, word);
        let ty = self.pi(marker, word, ty);
        let value = self.with_terms(|m| term!(m, (fun [word word] ("AirR.UInt64.ofNat" zero))));
        self.declare(
            name,
            vec![],
            ty,
            Kind::Opaque {
                value,
                is_unsafe: false,
                all: vec![name],
            },
        )
    }

    pub(super) fn container_hash(&mut self, path: &str, word: ExprId) -> Result<()> {
        let name = self.path(path)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let marker = self.name(NameId(0), ProofPath::FUNCTION);
        let pair = path == "AirR.Prod.hash";
        let element = self.var(usize::from(pair));
        let hash = self.pi(marker, element, word);
        // Keep the remaining argument a function after partial application,
        // so e.g. Option.hash can itself supply the element hash of a list.
        let (container, value) = match path {
            "AirR.Prod.hash" => self.with_terms(|m| {
                let [v0, v1, v2, v3, v4] = m.vars();
                let pair = term!(m, ("Prod" [u v] v3 v2));
                // α, β, hashLeft, hashRight, pair
                let value = term!(m, (fun [hash hash pair]
                    ("mixHash" (v2 ("Prod.fst" [u v] v4 v3 v0))
                               (v1 ("Prod.snd" [u v] v4 v3 v0)))));
                (pair, value)
            }),
            "AirR.Option.hash" => {
                let none = self.nat_literal("11")?;
                let some = self.nat_literal("13")?;
                self.with_terms(|m| {
                    let [v0, v1, v2] = m.vars();
                    let opt = term!(m, ("Option"[u]));
                    let input = term!(m, (opt v1));
                    // α, hash, option [, x]
                    let value = term!(m, (fun [hash input]
                        ("Option.rec" [1 u] v2 (fun [(opt v2)] word)
                            ("AirR.UInt64.ofNat" none)
                            (fun [v2] ("mixHash" (v2 v0) ("AirR.UInt64.ofNat" some))) v0)));
                    (input, value)
                })
            }
            "AirR.List.hash" => {
                self.list_family(false)?;
                self.list_operation("AirR.List.foldl")?;
                let seed = self.nat_literal("7")?;
                self.with_terms(|m| {
                    let [v0, v1, v2, v3] = m.vars();
                    let list = term!(m, ("List" [u] v1));
                    // α, hash, xs [, accumulator, x]
                    let step = term!(m, (fun [word v3] ("mixHash" v1 (v3 v0))));
                    let value = term!(m, (fun [hash list] ("AirR.List.foldl" [u 0]
                        v2 word step ("AirR.UInt64.ofNat" seed) v0)));
                    (list, value)
                })
            }
            _ => anyhow::bail!("unknown hash operation {path}"),
        };
        let ty = self.pi(marker, container, word);
        let ty = self.pi(marker, hash, ty);
        if pair {
            let ty = self.pi(marker, hash, ty);
            self.polymorphic_definition(name, &[("α", "u"), ("β", "v")], ty, value)
        } else {
            self.polymorphic_definition(name, &[("α", "u")], ty, value)
        }
    }
}
