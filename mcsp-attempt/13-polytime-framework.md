# Expanding the framework: poly-time as a proper predicate

## Why I need this

My theorems so far are stated about *functions* (`Combiner`), with no
poly-time constraint. The framework doesn't capture "F is poly-time"
as a Lean-meaningful predicate.

This is fine for *impossibility* results (they hold for any function),
but it makes *conditional* impossibilities awkward. For instance:

  "Max-preserving + tight + OR-combiner → tight CircuitSize approximator"

This is true at the level of functions. But the *consequence*
"Gap-MCSP is decided" requires the approximator to be POLY-TIME for it
to violate the Gap-MCSP hardness conjecture.

So I need PolyTime to bridge "function exists" to "MCSP ∈ P."

## Plan

Add to the Lean framework:
1. A predicate `PolyTime` on functions of various types
2. An axiom: `MCSP ∉ P` — no PolyTime function decides MCSP
3. An axiom: `PolyTime` is preserved by composition (so PolyTime F →
   the threshold extraction is PolyTime, etc.)
4. Reformulate theorems with PolyTime constraints, derive unconditional
   impossibilities under MCSP ∉ P

## Status

This is a substantive framework expansion. Let me Lean it.
