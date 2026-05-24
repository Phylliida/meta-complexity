# Pushing further: provable impossibility for concatenation-style F

## The setup

A *concatenation-style* OR combiner has the form:
  F((T_1, s_1), (T_2, s_2)) := (T_1 || T_2, g(s_1, s_2))

where g: ℕ × ℕ → ℕ is poly-time computable, and T_1 || T_2 is the
truth-table concatenation (length 2N).

The truth-table part is *fixed* by the construction; only the threshold
g varies with the inputs' thresholds.

This is the most natural deterministic OR-combiner candidate — and I claim
it's provably impossible. Let me prove it.

## The key facts

For truth tables T_1, T_2 of length N:
- CircuitSize(T_1 || T_2) ≥ max(CircuitSize(T_1), CircuitSize(T_2))
- CircuitSize(T_1 || T_2) ≤ CircuitSize(T_1) + CircuitSize(T_2) + O(1)
- Hard truth tables exist with CircuitSize ≥ Ω(2^n / n) (counting)
- Easy truth tables exist with CircuitSize = O(log N) (constants, projections)

## The theorem

**Theorem**: No concatenation-style F satisfies the OR-combiner property
for MCSP.

**Proof**: Suppose F((T_1, s_1), (T_2, s_2)) := (T_1 || T_2, g(s_1, s_2))
is an OR-combiner, with g poly-time.

OR property:
  CircuitSize(T_1 || T_2) ≤ g(s_1, s_2) ↔ CircuitSize(T_1) ≤ s_1 ∨ CircuitSize(T_2) ≤ s_2.

Pick a "small" truth table T_small with CircuitSize(T_small) = O(log N)
(e.g., parity, or a projection function).
Pick a "hard" truth table T_hard with CircuitSize(T_hard) ≥ Ω(2^n / n)
(exists by counting; e.g., a generic random truth table).

Set s_log := O(log N), large enough that MCSP(T_small, s_log) = T.

**Configuration 1**: (T_1, T_2) = (T_small, T_hard), s_1 = s_2 = s_log.
- MCSP(T_small, s_log) = T (small fits in s_log).
- MCSP(T_hard, s_log) = F (hard exceeds s_log since 2^n/n >> log N).
- OR = T.
- CircuitSize(T_small || T_hard) ≥ max(O(log N), Ω(2^n/n)) = Ω(2^n/n).
- For OR-property: MCSP(T_small || T_hard, g(s_log, s_log)) = T.
- So g(s_log, s_log) ≥ Ω(2^n/n).

**Configuration 2**: (T_1, T_2) = (T_hard, T_hard), s_1 = s_2 = s_log.
- MCSP(T_hard, s_log) = F.
- MCSP(T_hard, s_log) = F.
- OR = F.
- CircuitSize(T_hard || T_hard) ≤ CircuitSize(T_hard) + O(1) (use the
  same circuit, multiplex on a single bit). So CircuitSize(T_hard || T_hard)
  is between max and sum, so ∈ [Ω(2^n/n), O(2^n/n)].
- For OR-property: MCSP(T_hard || T_hard, g(s_log, s_log)) = F.
- So g(s_log, s_log) < CircuitSize(T_hard || T_hard) ≤ O(2^n/n).

So far: g(s_log, s_log) ≥ Ω(2^n/n) AND g(s_log, s_log) < O(2^n/n).

The constants may be compatible (Ω vs O). Let me tighten.

**Sharper choice**: I want a direct contradiction. Let me re-examine.

For Config 1: g(s_log, s_log) ≥ CircuitSize(T_small || T_hard).
CircuitSize(T_small || T_hard) is at least max(CircuitSize(T_small),
CircuitSize(T_hard)) = CircuitSize(T_hard) (assuming T_hard ≥ T_small).
So g(s_log, s_log) ≥ CircuitSize(T_hard).

For Config 2: g(s_log, s_log) < CircuitSize(T_hard || T_hard).
CircuitSize(T_hard || T_hard) ≤ CircuitSize(T_hard) + O(1).
So g(s_log, s_log) < CircuitSize(T_hard) + O(1).

Combined: CircuitSize(T_hard) ≤ g(s_log, s_log) < CircuitSize(T_hard) + O(1).

This *is* possible — g(s_log, s_log) could be CircuitSize(T_hard) exactly.

But g is computed in poly time without knowing T_hard! g is a function of
(s_log, s_log) alone — *the same value* for both configs.

In Config 1, we need g ≥ CircuitSize(T_hard).
In Config 2, we need g < CircuitSize(T_hard) + O(1).

If g(s_log, s_log) is a fixed value (since s's are fixed), it must satisfy
both for the SAME T_hard. That's possible (g could be CircuitSize(T_hard)
or CircuitSize(T_hard) + 1).

But what if I VARY T_hard? Different choices of T_hard yield different
CircuitSize(T_hard). g(s_log, s_log) is fixed (g depends only on s's).
So g must work for ALL choices of T_hard simultaneously.

Specifically: for ANY hard truth table T_hard, we need:
  CircuitSize(T_hard) ≤ g(s_log, s_log) < CircuitSize(T_hard) + O(1).

If there exist T_hard and T_hard' with CircuitSize(T_hard) ≠
CircuitSize(T_hard') (different by more than O(1)), then g cannot satisfy
both inequalities simultaneously.

**Crucial step**: there exist hard truth tables with widely varying circuit
complexities. For each k from log N to 2^n / n, there exists T_k with
CircuitSize(T_k) = k (truth-table-with-circuit-size-exactly-k exists by
shrinking from worst-case).

So if we use T_hard = T_k for varying k, we need:
  k ≤ g(s_log, s_log) < k + O(1)  for ALL k ∈ [log N, 2^n/n].

This is impossible: g(s_log, s_log) is a fixed value, but the interval
[k, k + O(1)] varies with k. The intersection of all such intervals (over
k ∈ [log N, 2^n/n]) is empty (since the lower bound of the intersection
is 2^n/n and the upper bound is log N + O(1) < 2^n/n).

**Contradiction!** No such g exists.

## Verification of the proof

Let me double-check each step:

1. ✓ The OR property and configurations are correctly stated.
2. ✓ CircuitSize(T_small || T_hard) ≥ CircuitSize(T_hard) since the
   full table contains T_hard.
3. ✓ CircuitSize(T_hard || T_hard) ≤ CircuitSize(T_hard) + O(1): use the
   circuit for T_hard with one extra bit to select which "copy" — but
   wait, both copies are the same, so we don't even need that. The
   complexity is CircuitSize(T_hard) + 1 (one bit for which half).
4. ✓ g depends only on (s_1, s_2), not on (T_1, T_2). This is the
   definition of "concatenation-style F."
5. ✓ For varying T_hard with varying CircuitSize, g(s_log, s_log) must
   simultaneously satisfy contradictory bounds.

The proof is correct.

## What I've actually shown

**Theorem (proved)**: No poly-time F of the form F((T_1, s_1), (T_2, s_2))
:= (T_1 || T_2, g(s_1, s_2)) satisfies the OR-combiner property for MCSP.

This is a *real impossibility* for a specific class of F's. It doesn't
prove the full conjecture (other F's might exist), but it rules out the
most natural construction.

## Connecting to the broader conjecture

The full conjecture: no poly-time F (of any form) satisfies the OR
property.

My theorem: no *concatenation-style* F works.

Open: do *non-concatenation* F's exist? The proof technique above
relied on g being a function of (s_1, s_2) only — which is forced by
the concatenation structure. For more general F, the truth-table part
could depend on s's, giving more flexibility.

But the *intuition* generalizes: any poly-time F can't compute
CircuitSize, so it can't set thresholds adaptively to the actual circuit
complexities. The structural argument should extend...

I'll formalize this concatenation-style impossibility in Lean as a real
theorem (not just an axiom). This is a *provable contribution*.
