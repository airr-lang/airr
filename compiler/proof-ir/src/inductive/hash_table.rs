//! Finite proof model of hash table lookups. A write prepends a key,
//! its full hash and a result. Erasure writes a miss. Newer writes hide
//! older ones only when both the key test and the stored hash agree.
//! Maps and sets share this history and differ in the result of a lookup.
use super::*;
use crate::primitive::{level, term};

const KEY: &[(&str, &str)] = &[("K", "u")];
const KEY_VALUE: &[(&str, &str)] = &[("K", "u"), ("V", "v")];

impl Builder {
    pub(super) fn hash_tables(&mut self, word: ExprId) -> Result<()> {
        self.list_family(false)?;
        self.bool_and()?;
        let boolean = self.with_terms(|m| term!(m, "Bool"));
        let marker = self.name(NameId(0), ProofPath::FUNCTION);
        let [v0, v1, v2] = [0, 1, 2].map(|i| self.var(i));
        let hash0 = self.pi(marker, v0, word);
        let hash1 = self.pi(marker, v1, word);
        let hash2 = self.pi(marker, v2, word);
        let inner = self.pi(marker, v2, boolean);
        let cmp1 = self.pi(marker, v1, inner);
        let inner = self.pi(marker, v1, boolean);
        let cmp0 = self.pi(marker, v0, inner);

        let name = self.path("AirR.HashTable.matches")?;
        let (ty, value) = self.with_terms(|m| {
            let ty = term!(m, (pi [boolean word word] boolean));
            let value = term!(m, (fun [boolean word word]
                ("Bool.and" v2 ("AirR.UInt64.beq" v1 v0))));
            (ty, value)
        });
        self.polymorphic_definition(name, &[], ty, value)?;

        let name = self.path("AirR.HashTable.pick")?;
        let (ty, value) = self.with_terms(|m| {
            let [v0, v1, v2, v3, v4] = m.vars();
            let ty = term!(m, (pi [boolean v1 v2] v3));
            let value = term!(m, (fun [boolean v1 v2]
                ("Bool.rec" [(succ u)] (fun [boolean] v4) v0 v1 v2)));
            (ty, value)
        });
        self.polymorphic_definition(name, &[("R", "u")], ty, value)?;

        let name = self.path("AirR.HashTable")?;
        let (ty, value) = self.with_terms(|m| {
            let ty = term!(m, (sort (succ (Max u v))));
            let value = term!(m, ("List" [(Max u v)]
                ("Prod" [u v] v1 ("Prod" [0 v] word v0))));
            (ty, value)
        });
        self.polymorphic_definition(name, KEY_VALUE, ty, value)?;

        let name = self.path("AirR.HashTable.empty")?;
        let (ty, value) = self.with_terms(|m| {
            let ty = term!(m, ("AirR.HashTable" [u v] v1 v0));
            let value = term!(m, ("List.nil" [(Max u v)]
                ("Prod" [u v] v1 ("Prod" [0 v] word v0))));
            (ty, value)
        });
        self.polymorphic_definition(name, KEY_VALUE, ty, value)?;

        let name = self.path("AirR.HashTable.write")?;
        let (ty, value) = self.with_terms(|m| {
            let [v0, v1, v2, v3, v4, v5] = m.vars();
            let table = term!(m, ("AirR.HashTable" [u v]));
            let ty = term!(m, (pi [hash1 (table v2 v1) v3 v3] (table v5 v4)));
            // K, R, hash, t, k, result
            let payload = term!(m, ("Prod" [0 v] word v4));
            let pair = term!(m, ("Prod.mk" [0 v] word v4 (v3 v1) v0));
            let value = term!(m, (fun [hash1 (table v2 v1) v3 v3]
                ("List.cons" [(Max u v)] ("Prod" [u v] v5 payload)
                    ("Prod.mk" [u v] v5 payload v1 pair) v2)));
            (ty, value)
        });
        self.polymorphic_definition(name, KEY_VALUE, ty, value)?;

        let name = self.path("AirR.HashTable.read")?;
        let (ty, value) = self.with_terms(|m| {
            let [v0, _, v2, v3, v4, v5, v6, v7, v8, v9] = m.vars();
            let table = term!(m, ("AirR.HashTable" [u v]));
            let ty = term!(m, (pi [cmp1 hash2 (table v3 v2) v4 v4] v5));
            // K, R, beq, hash, t, q, miss [, entry, tail, previous]
            let entry = term!(m, ("Prod" [u v] v6 ("Prod" [0 v] word v5)));
            let payload = term!(m, ("Prod" [0 v] word v8));
            let key = term!(m, ("Prod.fst" [u v] v9 payload v2));
            let pair = term!(m, ("Prod.snd" [u v] v9 payload v2));
            let stored = term!(m, ("Prod.fst" [0 v] word v8 pair));
            let result = term!(m, ("Prod.snd" [0 v] word v8 pair));
            let test = term!(m, ("AirR.HashTable.matches" (v7 key v4) stored (v6 v4)));
            let step = term!(m, (fun [entry (table v7 v6) v7]
                ("AirR.HashTable.pick" [v] v8 test result v0)));
            let value = term!(m, (fun [cmp1 hash2 (table v3 v2) v4 v4]
                ("List.rec" [(succ v) (Max u v)] entry
                    (fun [(table v6 v5)] v6) v0 step v2)));
            (ty, value)
        });
        self.polymorphic_definition(name, KEY_VALUE, ty, value)?;
        self.map_operations(hash1, cmp1, hash2)?;
        self.set_operations(hash0, cmp0, hash1)
    }

    fn map_operations(&mut self, hash: ExprId, cmp: ExprId, query_hash: ExprId) -> Result<()> {
        let definitions = self.with_terms(|m| {
            let [v0, v1, v2, v3, v4, v5] = m.vars();
            let map = term!(m, ("AirR.HashMap" [u v]));
            let opt = term!(m, ("Option" [v]));
            let table = term!(m, ("AirR.HashTable" [u v]));
            let write = term!(m, ("AirR.HashTable.write" [u v]));
            [
                ("AirR.HashMap", term!(m, (sort (succ (Max u v)))), term!(m, (table v1 (opt v0)))),
                ("AirR.HashMap.empty", term!(m, (map v1 v0)),
                    term!(m, ("AirR.HashTable.empty" [u v] v1 (opt v0)))),
                // K, V, hash, m, k [, v]
                ("AirR.HashMap.insert", term!(m, (pi [hash (map v2 v1) v3 v3] (map v5 v4))),
                    term!(m, (fun [hash (map v2 v1) v3 v3]
                        (write v5 (opt v4) v3 v2 v1 ("Option.some" [v] v4 v0))))),
                ("AirR.HashMap.erase", term!(m, (pi [hash (map v2 v1) v3] (map v4 v3))),
                    term!(m, (fun [hash (map v2 v1) v3]
                        (write v4 (opt v3) v2 v1 v0 ("Option.none" [v] v3))))),
                // K, V, beq, hash, m, q
                ("AirR.HashMap.get", term!(m, (pi [cmp query_hash (map v3 v2) v4] (opt v4))),
                    term!(m, (fun [cmp query_hash (map v3 v2) v4]
                        ("AirR.HashTable.read" [u v] v5 (opt v4) v3 v2 v1 v0 ("Option.none" [v] v4))))),
            ]
        });
        for (path, ty, value) in definitions {
            let name = self.path(path)?;
            self.polymorphic_definition(name, KEY_VALUE, ty, value)?;
        }
        Ok(())
    }

    fn set_operations(&mut self, hash: ExprId, cmp: ExprId, query_hash: ExprId) -> Result<()> {
        let definitions = self.with_terms(|m| {
            let [v0, v1, v2, v3, v4] = m.vars();
            let set = term!(m, ("AirR.HashSet"[u]));
            let write = term!(m, ("AirR.HashTable.write" [u 0]));
            let update = term!(m, (pi [hash (set v1) v2] (set v3)));
            [
                (
                    "AirR.HashSet",
                    term!(m, (sort (succ u))),
                    term!(m, ("AirR.HashTable" [u 0] v0 "Bool")),
                ),
                (
                    "AirR.HashSet.empty",
                    term!(m, (set v0)),
                    term!(m, ("AirR.HashTable.empty" [u 0] v0 "Bool")),
                ),
                // K, hash, s, k
                (
                    "AirR.HashSet.insert",
                    update,
                    term!(m, (fun [hash (set v1) v2]
                    (write v3 "Bool" v2 v1 v0 "Bool.true"))),
                ),
                (
                    "AirR.HashSet.erase",
                    update,
                    term!(m, (fun [hash (set v1) v2]
                    (write v3 "Bool" v2 v1 v0 "Bool.false"))),
                ),
                // K, beq, hash, s, q
                (
                    "AirR.HashSet.contains",
                    term!(m, (pi [cmp query_hash (set v2) v3] "Bool")),
                    term!(m, (fun [cmp query_hash (set v2) v3]
                        ("AirR.HashTable.read" [u 0] v4 "Bool" v3 v2 v1 v0 "Bool.false"))),
                ),
            ]
        });
        for (path, ty, value) in definitions {
            let name = self.path(path)?;
            self.polymorphic_definition(name, KEY, ty, value)?;
        }
        Ok(())
    }
}
