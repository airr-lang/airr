# How do I prove both directions of an equivalence?

[Core setup](../README.md#setup) · [Glossary](../glossary.md#connectives) · Start with [implication and negation](01-implications.md). The optional goal queries need the `query` feature. All five checks run without Lean.

A gate accepts a ticket or a staff badge. If neither would open it, what can you conclude about each? Now change the rule so that the gate requires both. Does a failed attempt tell you which one failed?

These are the two De Morgan laws from Chapter 1 of Daniel J. Velleman's [How To Prove It with Lean](https://djvelleman.github.io/HTPIwL/Chap1.html#prop-laws) ([book license](https://djvelleman.github.io/HTPIwL/#license)). We'll prove the first gate rule directly. For the second, watch where the proof needs a decision about the ticket.

## Build a pair and take it apart

Let `P` mean the ticket passes its check and `Q` mean the badge passes. Evidence of `P && Q` contains both proofs. Can you put them in the opposite order?

`work/pair.airr`

```rust
proof fn swap(P: Prop, Q: Prop)
    requires pair: P && Q
    ensures Q && P
by {
    apply(And::intro)
    exact(And::right(pair))
    exact(And::left(pair))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/pair.airr
```

Look for `"status":"checked"` and `"used":[]` in each report. The latter lists the axioms used. You can still have explicit premises such as `pair`.

`apply(And::intro)` leaves two goals in order, first `Q`, then `P`. Try taking `And::left(pair)` first. The error says `expected Q, got P`. Restore `And::right(pair)` on that line.

## Rule out either way in

For a gate that accepts either credential, `P || Q` is enough. Prove that ruling out this disjunction is equivalent to ruling out each credential separately. Write `!(P || Q)` with parentheses. Without them, `!P || Q` negates only `P`. In a longer expression, `&&` binds more tightly than `||`.

`work/neither.airr`

```rust
proof fn deMorganOr(P: Prop, Q: Prop)
    ensures !(P || Q) <-> !P && !Q
by {
    apply(Iff::intro)
    intro(neither)
    apply(And::intro)
    intro(p)
    exact(neither(Or::inl(p)))
    intro(q)
    exact(neither(Or::inr(q)))

    intro(pair)
    intro(either)
    exact(Or::elim(either, And::left(pair), And::right(pair)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/neither.airr
airr query trace work/neither.airr
```

`apply(Iff::intro)` asks for the two implications in order. The blank line separates the directions for the reader. AirR moves on when the current goal is complete.

| Step | What you know | What to do |
| --- | --- | --- |
| `intro(neither)` | Either credential would lead to a contradiction. | Build the pair `!P && !Q`. |
| `intro(p)` | The ticket passed. | `Or::inl(p)` proves `P || Q`. Give it to `neither` to get `False`. |
| `intro(q)` | The badge passed. | Use `Or::inr(q)` for the right side. |
| `intro(pair)` | You now have both refusals. | Assume that one credential passed. |
| `Or::elim(either, …)` | One passed, but you don't know which. | Give a function for each case. Both functions return `False`. |

After `apply(And::intro)` the trace shows both `!P` and `!Q`. Once you prove both, the next goal is the reverse direction, `!P && !Q -> !(P || Q)`. Try using `p` in place of `q` in `Or::inr(q)`. The ticket assumption has gone out of scope. Restore `Or::inr(q)`.

## When the gate requires both

Suppose you know that the credentials cannot both pass. To say which one fails, this proof uses an extra premise, `P || !P`. It gives a decision about the ticket. The converse needs no decision.

`work/missing.airr`

```rust
proof fn deMorganAnd(P: Prop, Q: Prop)
    requires decide_p: P || !P
    ensures !(P && Q) <-> !P || !Q
by {
    apply(Iff::intro)
    intro(no_pair)
    apply(Or::elim, decide_p)
    intro(p)
    apply(Or::inr)
    intro(q)
    exact(no_pair(And::intro(p, q)))
    intro(no_p)
    exact(Or::inl(no_p))

    intro(missing)
    intro(both)
    apply(Or::elim, missing)
    intro(left)
    exact(left(And::left(both)))
    intro(right)
    exact(right(And::right(both)))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/missing.airr
```

Follow `apply(Or::elim, decide_p)` through its two cases.

1. If the ticket passes, a passing badge would give the forbidden pair. So the badge must fail. Use the right side of `!P || !Q`.
2. If the ticket fails, you already have the left side.

For the converse, assume both passed. Whichever refusal `missing` gives you, the corresponding half of `both` contradicts it.

Remove the `requires` line and check again. The first case split loses its input `decide_p`. The strict check proves the equivalence **under that premise**. To supply excluded middle inside the proof, [use classical logic](05-classical.md#finish-the-other-de-morgan-law).

Try the converse alone. Leave out `requires`, change the goal to `ensures !P || !Q -> !(P && Q)` and keep only the steps from `intro(missing)` onward. This should pass. Restore the original file when you finish.

## Use an equivalence

Read `P <-> Q` as “P if and only if Q”. Given `rule: P <-> Q`, use `Iff::mp(rule, p)` to turn a proof of `P` into one of `Q`. Use `Iff::mpr(rule, q)` in the reverse direction. Supply only `rule` to keep each implication as a function.

In proofs, comparisons bind most tightly among these operators, followed by `!`, `&&`, `||`, `->` and finally `<->`. For example, `P && Q -> R` takes a single pair. Compare that with `P -> Q -> R`, which takes the two proofs in turn.

`work/reverse.airr`

```rust
proof fn swapIff(P: Prop, Q: Prop)
    requires rule: P <-> Q
    ensures Q <-> P
{
    Iff::intro(Iff::mpr(rule), Iff::mp(rule))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/reverse.airr
```

Read the first argument of `Iff::intro` against the goal. The new forward direction starts at `Q`, so it needs the old reverse direction.

## What follows from a contradiction?

In the earlier proofs, `False` was the goal. If you have already reached `False`, you can finish a proof of any proposition with `False::elim`.

`work/contradiction.airr`

```rust
proof fn impossible(P: Prop, Q: Prop)
    requires p: P
    requires no_p: !P
    ensures Q
{
    False::elim(no_p(p))
}
```

```sh
airr check --offline --proof-axioms=airr-strict --proof-report work/contradiction.airr
```

Here `no_p(p)` supplies the contradiction. Try passing just `p` to `False::elim`. The error says `expected False, got P`. Restore `no_p(p)`.

Next, [prove a rule for every ticket](03-quantifiers.md) or [import a proof from Lean](../topics/lean.md#import-a-theorem-from-lean).
