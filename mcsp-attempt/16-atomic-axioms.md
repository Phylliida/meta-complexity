# Breaking polytime_bounded_derived_decider into atomic axioms

## Current state

`polytime_bounded_derived_decider` is "defensible" (true in standard
complexity) but it's a *framework-specific* axiom — it bakes together
several distinct claims about poly-time computability.

## Goal

Break it into atomic axioms that each capture a single, standard fact:
1. **K-bounded MCSP is in P**: For each K, MCSP restricted to TT with
   CircuitSize ≤ K is poly-time decidable. (True: enumerate ≤ K-sized
   circuits, constant-time for fixed K.)
2. **PolyTime closure under composition**: Composing a poly-time
   Combiner with a poly-time MCSP-algorithm gives a poly-time
   MCSP-algorithm.
3. **PolyTime respects extensional equality**: Functions that are
   pointwise equal are both poly-time or both not.

These are EACH more atomic than the original axiom, and together they
imply the original as a theorem.

## Trade-off

- More axioms (3 vs 1)
- Each axiom is more basic / standard / defensible
- The compound axiom becomes a derived theorem

This is "axiom reduction" in the sense that we replace a specific
construction-axiom with atomic structural axioms.

## Implementation

Add the three atomic axioms, derive the original as a theorem, update
`no_polytime_bounded_or_combiner` to use the theorem instead of the
original axiom.
