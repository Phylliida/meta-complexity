# MCSP NP-hardness: landscape and target

## The problem

**MCSP**: input = truth table T ∈ {0,1}^{2^n} (length N = 2^n) and a size
bound s in binary. Output = "yes" iff T is the truth table of some Boolean
circuit of size ≤ s.

Input length: N + O(log N) (since s ≤ N, has O(log N) bits).

**Open question**: is MCSP NP-hard under polynomial-time many-one reductions?

That is, does there exist a poly-time function f such that φ ∈ SAT iff
f(φ) ∈ MCSP?

## Why this is hard

MCSP ∈ NP trivially (the witness is the small circuit; verification is
truth-table evaluation, poly in N).

For NP-hardness, we'd need every NP problem to reduce to MCSP. The
**obvious approach**: reduce SAT to MCSP.

Naive attempt: given a SAT instance φ on n variables, construct a truth
table T_φ such that "T_φ has a small circuit" iff "φ is satisfiable."

Problems with the naive approach:
1. **Length blowup**: a SAT formula on n variables has size m = poly(n).
   The truth table of any function f: {0,1}^n → {0,1} has length 2^n.
   So the reduction would map n-bit SAT to 2^n-length MCSP — *exponential*
   blowup. This is NOT polynomial.
2. So we need to be cleverer: don't map SAT-on-n-vars to MCSP-on-2^n-table.
   Instead, use a different encoding where the truth-table length is
   polynomial in the SAT instance size.

This length-blowup issue is the **fundamental barrier**.

## What's known

- **NP-hardness under non-uniform reductions**: open
- **NP-hardness under randomized poly-time reductions**: a major recent
  result. **Hirahara 2020**: proved NP-hardness of (a variant of) MCSP
  under randomized poly-time reductions.
- **NP-hardness of partial MCSP**: open in similar ways.
- **NP-hardness under quasi-polynomial-time reductions**: Allender-Hirahara 2017
  shows partial MCSP is NP-hard under quasi-polynomial reductions.
- **NP-hardness of Gap-MCSP variants**: stronger or weaker, varies.

So the *unconditional* NP-hardness of MCSP under poly-time many-one
reductions is genuinely open.

## Consequences if true

If MCSP is NP-hard:
- EXP ≠ ZPP (Hirahara-Williams type implication)
- Various derandomization consequences
- Cleaner picture of meta-complexity
- New circuit lower bound techniques become available

## My plan of attack

Like before, I'll pursue three threads:

**Thread A**: try the naive SAT-to-MCSP reduction concretely, identify
exactly where the length-blowup bites.

**Thread B**: try a non-naive reduction using meta-complexity structure.
Specifically: use SAT instances that encode "circuit minimality"
questions — try to make the reduction *content-preserving*.

**Thread C**: examine why current techniques (Hirahara's) succeed under
randomized but not deterministic reductions — what's the specific
obstruction?

Let me start.
