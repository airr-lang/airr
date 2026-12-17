# Can a verified filter leave someone out?

After [05 · Contracts](../by-example/05-contracts.md) · [Core setup](../README.md#setup). No external prover is required.

The rule admits everyone aged 18 or older. Test the boundary both in a mixed group and on its own.

Each direction of the rule gives AirR a [verification condition (VC)](../glossary.md#vc). Save the evidence once, then [replay](../glossary.md#replay) it to see which change makes it stale.

`work/adults.airr`

```rust
fn adults(ref age: Vec<i64>) -> Vec<bool>
    ensures result.len() == age.len()
    ensures forall(i in indices(age): result[i] -> age[i] >= 18)
    ensures forall(i in indices(age): age[i] >= 18 -> result[i])
{
    age >= 18
}

ids := c(101, 103, 102)
age := c(17, 47, 18)
print(ids[adults(age)])

one := c(102)
print(one[adults(c(18))])
```

```sh
airr run --offline work/adults.airr
airr check --offline --vc=native --vc-report --emit-vc work/adults.json work/adults.airr
airr check --offline --vc-report --replay-vc work/adults.json work/adults.airr
```

The run gives `[103, 102]` and `[102]`. The next command records evidence for the verification conditions. The last checks that evidence against the current program. Keep the original JSON for the next steps.

## Weaken the contract

1. Keep the length condition and the clause `result[i] -> age[i] >= 18`. Remove the converse.
2. Change only the function body to `age > 18`.
3. Run the two commands below.

```sh
airr check --offline --vc=native --vc-report work/adults.airr
airr run --offline work/adults.airr
```

The weaker contract passes. The outputs become `[103]` and `[]`. Every selected person meets the age requirement, yet ID 102 disappears. An all-false mask would also satisfy the two remaining clauses.

Restore `ensures forall(i in indices(age): age[i] >= 18 -> result[i])` and keep the incorrect body. The native check should now fail with `VerificationError` and `cannot prove ensures`. A single person aged 18 witnesses the failure.

## Replay against the changed program

```sh
airr check --offline --vc-report --replay-vc work/adults.json work/adults.airr
```

Expect a `VC target or proof count mismatch`. The old evidence belongs to a different target. Restore the entire original listing and replay it again. When a change is intentional, review the new contract, check it from scratch and write a fresh evidence file.

See [external proof and replay](lean.md#send-one-obligation-to-lean) for a bound proved in Lean.
