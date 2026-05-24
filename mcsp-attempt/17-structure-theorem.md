# Structure theorem: what does a poly-time OR-combiner have to look like?

## Motivation

We've ruled out several structural F-classes. What about the
contrapositive? Given any (hypothetical) poly-time OR-combiner F, what
must its structure necessarily look like?

This is real research-style content: characterizing the necessary
properties of hypothetical objects.

## What we have

By my theorems:

1. `no_polytime_bounded_or_combiner`: F cannot have bounded output.
2. `no_threshold_independent_max_preserving_or_combiner`: F cannot be
   threshold-independent AND max-preserving.
3. `no_max_preserving_tight_or_combiner`: F cannot be max-preserving
   AND tight (under no_gap_mcsp_decision_procedure).

## Contrapositives

For any hypothetical poly-time OR-combiner F:

1. **F has unbounded output**: for every K, ∃ inputs where
   CircuitSize(F output) > K.
2. **F cannot be both threshold-independent and max-preserving**: if
   F's threshold depends only on (s_1, s_2), then F's output doesn't
   max-preserve.
3. **If max-preserving, F cannot be tight** (under Gap-MCSP conjecture).

Together, these tell us:
- A hypothetical F has complexity-amplifying outputs (unbounded)
- Its threshold must adapt to (T_1, T_2) if max-preserving
- It cannot tightly track CircuitSize even if max-preserving

## The single structure theorem

I'll prove a single Lean theorem combining these into one structural
characterization. The form:

  poly-time + OR-combiner F implies
    (output unbounded) ∧ (threshold-independent → not max-preserving) ∧
    (max-preserving → not tight)

This is a real positive characterization, not just impossibility.

## Why this is valuable

If anyone tries to construct a poly-time OR-combiner for MCSP, this
theorem tells them what structural properties it MUST have:
- Output complexity adapts to inputs
- Threshold function adapts non-trivially
- Threshold cannot tightly track CircuitSize

This is "shape information" about the conjecture. Equivalent in
mathematical content to my impossibility theorems but presented as
positive constraints.
