# Push: concrete Boolean circuit formalization

## Goal

Currently my framework has these axioms about `CircuitSize`:
- `concat_ge_left`: CircuitSize T_1 ≤ CircuitSize(concat T_1 T_2)
- `concat_ge_right`: CircuitSize T_2 ≤ CircuitSize(concat T_1 T_2)
- `concat_self_le`: CircuitSize(concat T T) ≤ CircuitSize T + 1
- `exists_truth_table_of_complexity`: ∀ k, ∃ T, CircuitSize T = k

These are *structural facts* about CircuitSize. They become *theorems* if
we give CircuitSize a concrete definition via Boolean circuits.

## Plan

Build a new module `B14_CircuitModel.lean` that:
1. Defines `Circuit` inductively (Boolean circuits with And/Or/Not gates)
2. Defines `Circuit.size` and `Circuit.eval`
3. Defines `Circuit.computes` (computes a given function)
4. Proves some basic facts: restriction circuits, composition

This builds toward a concrete model where my abstract axioms become
theorems. I won't try to complete the full connection in one push —
that's substantial work — but I'll establish the foundation.

## Why this matters

Going from axioms → theorems is the highest-quality kind of axiom
reduction: instead of replacing one axiom with several "more atomic"
ones, we eliminate the axiom entirely by deriving it from definitions.

Even a *partial* formalization shows the path: it makes explicit which
abstract claims correspond to which concrete circuit facts. Future
work can fill in the gaps without rebuilding the framework.

## Scope

This push: just the Circuit type, size, eval, and a few small theorems.
No "concat" yet, no connection to the abstract CircuitSize. That's
follow-up work.
