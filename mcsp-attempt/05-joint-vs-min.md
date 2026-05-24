# Pushing on joint-vs-min: is MCSP genuinely not NP-hard?

## Crisp formalization

For truth tables T_1, ..., T_K ∈ {0,1}^N:

- **min-CC**(T_1, ..., T_K) := min_i CircuitSize(T_i)
- **joint-CC**(T_1, ..., T_K) := min { size(C) : C(i, x) = T_i(x) for all i, x }

Where CircuitSize(T) is the size of the smallest Boolean circuit computing
the function represented by T.

**Basic relations**:
- max_i CircuitSize(T_i) ≤ joint-CC(T_1, ..., T_K) — joint must compute every T_i
- joint-CC ≤ sum_i CircuitSize(T_i) + O(K log K) — concatenate circuits, multiplex on i
- min-CC ≤ max_i CircuitSize(T_i) ≤ joint-CC

So min-CC ≤ joint-CC always.

**Gap example**: T_1 = constant 0, T_2 = truth table of a hard function f
(CircuitSize(f) = Ω(2^n / n)).
- min-CC = 1 (T_1 is constant, trivial circuit)
- max-CC ≥ Ω(2^n / n) (T_2 is hard)
- joint-CC ≥ Ω(2^n / n) (must compute T_2 in some branch)

So the gap min-CC vs joint-CC can be exponential.

## Why this matters for MCSP NP-hardness

Hirahara's randomized reduction maps SAT instance φ to a *distribution*
over MCSP instances {(T_φ,r, s_φ,r) : r random}. SAT iff some (T_φ,r, s_φ,r)
is MCSP-yes (with high probability).

This is effectively an **OR-truth-table reduction** to MCSP (where the OR
is over random r).

To make this *deterministic* and *many-one*, we'd need to combine all
candidates (T_φ,r1, ..., T_φ,rK) into a single MCSP instance. Such an
instance would need to be MCSP-yes iff min-CC of the candidates ≤ s
(small).

But natural combining operations on truth tables compute *joint*-CC, not
*min*-CC. So they don't preserve the disjunctive structure of the random
reduction.

## The deeper question

Is there *any* poly-time combining operation on truth tables that
computes (or approximates) min-CC?

**Attempt 1 (concatenation)**: T_combined(i, x) := T_i(x). Computes joint-CC.

**Attempt 2 (XOR)**: T_combined(x) := ⊕_i T_i(x). Circuit complexity of
XOR is bounded by sum of complexities, doesn't capture min.

**Attempt 3 (AND/OR)**: T_combined(x) := ∧_i T_i(x). If any T_i is zero,
combined is zero (small). But this requires zero-test, which is specific.

**Attempt 4 (sampled merging)**: T_combined(x) := T_{h(x)}(x) for some
hash h. The circuit complexity depends on h and on which T_i's are
selected by h. Not clearly min-preserving.

**Attempt 5 (universal hash)**: T_combined(x) := T_{f(x)}(g(x)) where f, g
are hash functions. Same issue.

**General observation**: any deterministic combining T_combined =
F(T_1, ..., T_K) is a *poly-time function* from K · N bits to N bits.
The circuit complexity of T_combined depends on T_combined as a function
— and natural F's give joint-style complexity, not min.

I'm starting to suspect this is *fundamental*: no poly-time combining
operation can compute min-CC, because min-CC is itself a meta-complexity
quantity that requires solving MCSP-K (joint MCSP) to compute.

## A speculative formal statement

**Conjecture (mine, possibly known)**: There is no polynomial-time
computable function F: ({0,1}^N)^K → {0,1}^N such that
CircuitSize(F(T_1, ..., T_K)) = Θ(min_i CircuitSize(T_i)) (in the sense
that the small-circuit witness for F's output efficiently recovers the
small-circuit witness for the min T_i).

In words: no poly-time combining operation on truth tables preserves
"there exists a candidate with small circuit complexity" while reducing
to a single truth table.

If this conjecture holds, it explains why randomized OR-tt reductions to
MCSP can't be derandomized to many-one reductions — there's a
*combinatorial obstruction*, not just a "we don't know how" obstruction.

## Is this a barrier?

If the conjecture above can be proved, it would be a *new barrier*
against derandomizing Hirahara — and consequently against unconditional
NP-hardness of MCSP under poly-time many-one reductions (via Hirahara-
style techniques).

**This would not preclude OTHER derandomization strategies** (non-Hirahara-
style). So it's a *technique-class* barrier, not absolute. But that's
the same flavor as the famous three barriers (R/N/A).

## Connection to known results

There's a related concept: **OR-tt closure of MCSP**. A language L is
"OR-tt-self-reducible" if L's many-one closure equals L's OR-tt closure.

Hirahara has shown MCSP is *not* OR-tt-self-reducible in certain
parameter regimes (worst-case vs heuristic). This is adjacent to what I'm
articulating.

So this might be a known phenomenon dressed in different language. Let me
think about whether my framing adds anything.

## The "joint-vs-min Barrier" — what I'm claiming

**The Joint-vs-Min Barrier (candidate)**:

> Polynomial-time many-one reductions from SAT to MCSP via "natural"
> combining operations on truth tables cannot succeed, because such
> operations compute joint circuit complexity (joint-CC) of a family of
> candidates rather than the minimum (min-CC). The gap between joint-CC
> and min-CC is exponential in worst case.

If this is provably formalized, it's a real barrier against a specific
technique class. The "natural combining" condition needs to be made
precise — perhaps something like "any combining where the output truth
table has size polynomial in the input total truth table size."

## What I want to do next

1. Check the literature: is "OR-tt-closure of MCSP" exactly the joint-vs-
   min framing, or are they slightly different?
2. Try to prove the conjecture formally.
3. Add to Lean formalization as a candidate new barrier (B14 or B21 since
   I've been numbering ad-hoc).

Let me commit to attempting (2) — the proof.

## Attempt at the proof

**Claim**: No poly-time F: ({0,1}^N)^K → {0,1}^N satisfies:
  CircuitSize(F(T_1, ..., T_K)) ≤ min_i CircuitSize(T_i) + log(K · N)
for all inputs T_1, ..., T_K with K = polylog(N).

**Proof attempt**:

Suppose such F exists. Consider the case K = 2, T_1 = constant 0,
T_2 = arbitrary hard truth table T.

By hypothesis: CircuitSize(F(0, T)) ≤ min(1, CircuitSize(T)) + O(log N)
                                        = 1 + O(log N) = O(log N).

So F(0, T) has *small* circuit complexity for every T (since min(0,T) = 1
when T_1 = 0).

But F(0, T) is a deterministic poly-time function of (0, T) — i.e., a
poly-time function of T alone. The set of T's mapped to small-circuit
strings under F is... determined by F.

Hmm, here's where I need to be careful. F is poly-time, so F(0, T) is
computable from T in poly(N) time. The image F(0, ·) maps T → output, but
the output's circuit complexity is at most O(log N) by hypothesis.

So F(0, T) lives in a *small set* (the set of low-circuit-complexity
strings of length N). The size of this set: at most 2^{O(log N) · O(1)}
= poly(N) strings.

But T ranges over all 2^N strings of length N. F(0, ·) is a function
2^N → poly(N). By pigeonhole, many T's map to the same output.

That's fine — F can be many-to-one. No contradiction yet.

Let me try a different angle. What if T is *uniquely* hard — say,
T = truth table of a specific hard function f, and we want to recover f
from F(0, T)?

If CircuitSize(F(0, T)) = O(log N), then F(0, T) describes a function with
small circuit. But the small circuit doesn't necessarily reveal T or f.
F could "throw away" T entirely and output a fixed simple string.

Hmm, so the hypothesis on F is weak. F outputting a fixed constant string
satisfies the hypothesis trivially:
  F ≡ all-zeros
  CircuitSize(F(T_1, ..., T_K)) = 1 always.
  min_i CircuitSize(T_i) ≥ 1 (for non-trivial T_i).
  So CircuitSize(F(...)) ≤ 1 ≤ min ✓.

So F could just output a constant! That's not a useful reduction.

The "useful" condition should be: F somehow *witnesses* the small-circuit
candidate. Let me revise.

## Revised claim

**Claim 2**: No poly-time F : ({0,1}^N)^K × index → {0,1} satisfying:
- For each candidate index i ∈ [K], there's a poly-size circuit C_i such
  that, given a small circuit for F(T_1, ..., T_K), C_i extracts a small
  circuit for T_i.

This is *Hirahara-style*: F is a reduction whose output reveals which
candidate (and small circuit) is small.

I'm gesturing at a "Levin-reduction" style — the reduction comes with a
recovery procedure.

If F satisfies this, then F (with K candidates) effectively gives a *poly-
time enumeration of candidate-recovery circuits*. This might be in NP-
hardness range or not.

The proof of impossibility (if any) would go through information-theoretic
considerations: F's output is N bits, but K candidates encode K · N bits
of information. F can't preserve enough information to recover all
candidates' small circuits.

## Pausing

I'm reaching the limit of what I can do in a session. Let me commit to
what I have:
1. Crisply formalized joint-vs-min
2. Articulated the candidate "Joint-vs-Min Barrier"
3. Attempted a proof; found that the naive formulation has a loophole
   (constant F)
4. Reformulated with a "witness recovery" condition — proof becomes
   information-theoretic but I didn't complete it

This is research-grade progress: identifying the right formulation is
half the battle.
