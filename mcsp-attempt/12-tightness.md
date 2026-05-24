# Pulling at the tightness thread

## The gap in my current results

My theorem `max_preserving_OR_gives_circuit_lower_bound` shows:
  `CircuitSize(T) ≤ extractThreshold(T) + c`

So `extractThreshold + c` is an UPPER bound on CircuitSize. But there's
no constraint preventing `extractThreshold` from being MUCH larger than
CircuitSize. F is free to output enormous thresholds — the OR property
only forces "MCSP-yes" (CircuitSize ≤ threshold), which is satisfied
even if threshold >> CircuitSize.

So my bound is "loose" — it's an over-estimate that could be unboundedly
larger than the true value.

## What if F is "tight"?

Natural intuition: F shouldn't waste — it should output a threshold close
to the actual minimum required for MCSP-yes.

**Tightness condition**: ∃ c, ∀ T, extractThreshold(T) ≤ CircuitSize(T) + c.

Combined with my existing theorem (lower direction):
  CircuitSize(T) - c ≤ extractThreshold(T) ≤ CircuitSize(T) + c

So tightness gives a **two-sided poly-time approximation of CircuitSize
within additive 2c**.

## Why this matters

A poly-time additive-c approximation of CircuitSize gives:
- **Gap-MCSP-additive-c ∈ P**: distinguish "CircuitSize ≤ s" from
  "CircuitSize > s + c" in poly time.

For c = O(log n), this would be MCSP-with-tiny-gap in P. Hirahara's
framework (specifically results on additive approximation of MCSP)
gives consequences:
- Eliminates Heuristica (if MCSP is hard worst-case)
- Various derandomization consequences

So: F max-preserving + tight + OR-combiner ⇒ Gap-MCSP-additive-c ∈ P ⇒
known consequences.

## Is tightness natural?

Argument FOR tightness being natural: any "well-designed" reduction
should not waste — F shouldn't output gratuitously large thresholds.
Concat satisfies tightness: extractThreshold = CircuitSize(concat T_small T)
≈ max(CircuitSize T_small, CircuitSize T) = CircuitSize T (when T_small
is much smaller than T).

Argument AGAINST: F can satisfy the OR property without being tight.
F could output threshold = poly(N) always, which is "trivially" enough
for any MCSP-yes case. Such an F is wasteful but not forbidden.

So tightness is a natural-but-non-automatic condition.

## Lean formalization

I'll add:
1. Definition of tightness
2. Theorem: max-preserving + tight + OR-combiner → tight CircuitSize approximator
3. Conjecture (axiom): the conclusion (tight CircuitSize approximator
   exists in poly-time) is unlikely.

The conjecture is "Gap-MCSP-additive-O(1) ∉ P" — basically that
CircuitSize can't be tightly approximated in poly-time.

If this conjecture holds (it's a meta-complexity conjecture), then no
tight max-preserving F can be an OR-combiner.

## Connection to existing literature

This connects to:
- **Hirahara-Santhanam (2017)**: On the average-case complexity of MCSP.
- **Allender-Ilango-Vafa**: hardness of approximating circuit size.
- The "Heuristica elimination" program — proving Gap-MCSP-hardness is
  exactly the kind of hardness that distinguishes worlds in Impagliazzo's
  five worlds.

My contribution: a structural reduction from the OR-combiner question
to the gap-approximation question, via Lean-verified theorems.
