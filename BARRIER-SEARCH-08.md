# Round 3: Worst-case to average-case impossibility

## Direction

Many lower bound techniques argue: "if SAT is hard on average, then SAT is hard in worst case." Or conversely, hardness amplification: worst-case hard ⇒ average-case hard. For some classes (PSPACE, EXP) these reductions exist. For NP they're famously open.

## The setup

A **worst-case-to-average-case (WC-to-AC) reduction** for L: a poly-time mapping R such that solving L on the *average* x (under some distribution D) implies solving L on *every* x. Equivalently: an algorithm with constant advantage on D-random inputs can be boosted to a correct algorithm.

Such reductions exist for:
- Permanent (Lipton)
- Discrete log, lattice problems (Ajtai)
- PSPACE (sumcheck-based)

They are NOT known for NP-complete problems.

## Theorem (Feigenbaum-Fortnow 1993, later strengthened)

If an NP-complete problem L has a *non-adaptive* WC-to-AC reduction (a reduction that makes queries to the average-case oracle without depending on previous answers), then PH collapses to Σ₃.

Later: Bogdanov-Trevisan (2003) extended to non-adaptive *and* polynomial-query reductions.

## The barrier

**Worst-Case-to-Average-Case Barrier (WCAC)**: A proof of P ≠ NP that proceeds via average-case hardness (showing SAT is hard on average, then arguing this implies worst-case hardness) cannot use non-adaptive reductions without forcing PH to collapse.

This is a *real barrier*: it rules out a natural proof strategy ("average-case to worst-case via reduction") for NP.

## Why this matters

A standard approach to lower bounds: 
1. Show average-case hardness (often easier — random functions are generically hard)
2. Lift to worst-case hardness via reduction

This works for PSPACE and EXP. It cannot work for NP under standard reductions.

The WCAC barrier explains *why* random k-SAT analyses (which give average-case statements) haven't lifted to worst-case P ≠ NP arguments. The structural reason: such lifting would collapse PH.

## Is this new to my analysis?

In thread 3 (cluster geometry) I noted the worst-case-to-average-case gap informally — "Hirahara has made progress... bridging is the famous worst-case-to-average-case gap for NP." But I didn't articulate the specific Feigenbaum-Fortnow / Bogdanov-Trevisan barrier with its theorem form.

This barrier is NEW to my explicit articulation.

## Honest framing

- **New to my analysis**: ✓
- **New to field**: ✗ (Feigenbaum-Fortnow 1993, Bogdanov-Trevisan 2003)
- **Substantive**: ✓ — has a theorem, rules out a real strategy
- **Different from R/N/A**: ✓ — orthogonal axis (about reductions, not techniques)
- **Different from my prior two new barriers**: ✓
  - Sliding-Exponent: quantifier-swap
  - Random-Restriction Depth: technique-class
  - WCAC: reduction-class

## Round 3 barrier

**Worst-Case-to-Average-Case Barrier**: Average-case-to-worst-case reductions for NP-complete problems cannot be non-adaptive and polynomial-query without collapsing the polynomial hierarchy.

Committed.
