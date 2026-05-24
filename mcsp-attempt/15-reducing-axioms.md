# Reducing axiom dependence

## The problem

The current `polytime_derived_decider` axiom claims:
  F poly-time → `deriveMCSPDecider F T_hard s_hard` is poly-time.

This is morally FALSE: the derived decider evaluates `HasSmallCircuit
(F output)` which is an MCSP query. If MCSP ∉ P (which `mcsp_not_in_P`
says), this query isn't poly-time. So the axiom is in tension with
`mcsp_not_in_P`.

## The fix

For the RESTRICTED case where F has *bounded-output* (CircuitSize(F output)
≤ K for some constant K), deciding MCSP on F's output IS genuinely
poly-time:
- Enumerate circuits of size ≤ K (constant, so 2^O(K log K) circuits).
- For each, check if it computes T_out.
- Return yes if any matches with size ≤ s_out.

For K = constant, this is poly(N) time. Genuinely.

So the *bounded version* of the axiom is defensible.

## The plan

1. Replace `polytime_derived_decider` (universal) with
   `polytime_bounded_derived_decider` (only for bounded-output F).
2. State a clean unconditional theorem:
   "no poly-time F with bounded output is an OR-combiner."
3. The unbounded case remains as the conjecture (axiom).

## Why this is a real reduction

Before: I had a problematic axiom that was essentially the conjecture
itself.
After: I have a defensible axiom (bounded-output case is genuinely true)
plus an unconditional theorem covering a real F-class (bounded output).

The unbounded case is what's genuinely open. Cleanly separated.

## Lean implementation

Add definition `IsBoundedOutput`, replace the universal axiom with a
bounded one, prove the bounded impossibility theorem.
