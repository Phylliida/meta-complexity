# A structured proof attempt: P ≠ NP

I'm writing this as if I were submitting it as a real proof. Each step is a commitment. I will mark gaps explicitly with **[GAP]** where I cannot fill them.

## Theorem (to be proved): P ≠ NP.

## Strategy

By contradiction. Assume P = NP. Derive a contradiction with a known unconditional theorem.

The candidate target for contradiction: **Time Hierarchy Theorem** (Hartmanis–Stearns): for time-constructible functions f, g with f(n) log f(n) = o(g(n)), DTIME(f) ⊊ DTIME(g).

In particular, DTIME(n^k) ⊊ DTIME(n^{k+1}) for every k.

## Sketch

If P = NP, then SAT ∈ DTIME(n^c) for some fixed c. We will construct an NP problem L that cannot live in DTIME(n^c), by encoding a problem from DTIME(n^{c+2}) into NP via padding. The contradiction comes from: L ∈ NP = P implies L ∈ DTIME(n^c), but L was constructed in DTIME(n^{c+2}) \ DTIME(n^c).

## Detailed attempt

**Lemma 1**: For every k ≥ 1, ∃ a language A_k ∈ DTIME(n^{k+1}) \ DTIME(n^k).

*Proof*: Standard time hierarchy theorem. ✓ (No gap.)

**Lemma 2**: For every L ∈ DTIME(n^m), L ∈ NP via the trivial verifier (witness is the empty string; verifier ignores witness and runs the deterministic algorithm).

*Proof*: Trivial. ✓ (No gap.)

So in particular, **A_{c+2} ∈ NP**, where c is the constant from "SAT ∈ DTIME(n^c)" (under the P = NP assumption).

**Lemma 3 (the crucial step, claimed but to be proven)**: If P = NP via SAT ∈ DTIME(n^c), then *every* problem in NP is in DTIME(n^{c'}) for some c' that *depends only on c, not on the problem*.

**[GAP HERE]** This is where the standard argument fails. The Cook-Levin reduction from L ∈ NP to SAT has size that depends on the *verifier* for L, not on a universal constant. If L's verifier runs in time n^d, the reduction produces a SAT instance of size O(n^d log n^d), and then SAT takes O((n^d log n^d)^c) = O(n^{cd} polylog). So we get L ∈ DTIME(n^{cd} polylog), where d is the verifier-time exponent — *not* a universal constant.

So P = NP does NOT imply NP ⊆ DTIME(n^{c'}) for a universal c'. It implies NP ⊆ ∪_d DTIME(n^{cd polylog}) = P.

This is precisely why the proof breaks: P = NP only collapses NP into P, but P itself has the unbounded hierarchy DTIME(n^k) for all k. We can't get a contradiction from "fixed exponent c" because the exponent isn't fixed.

**Lemma 3' (weakened)**: If P = NP, then NP ⊆ P. (Trivially.)

**Lemma 4**: NP ⊆ P does *not* contradict the time hierarchy theorem.

*Proof*: P = ∪_k DTIME(n^k) is closed under the time hierarchy. Each NP-problem can sit at *some* level n^k, and different NP-problems can sit at different levels. No contradiction. ✓

## Where this attempt dies

The whole strategy assumed I could pin NP to a *fixed* polynomial exponent. But the Cook-Levin reduction has problem-dependent blow-up: if L ∈ NP has a verifier running in time n^d, the SAT-reduction produces size n^d polylog, and solving via SAT-in-DTIME(n^c) gives time n^{cd} polylog.

This is the **fundamental reason time-hierarchy-based diagonalization can't separate NP from P**: NP can occupy ever-higher polynomial levels of P, and no single exponent bounds the whole class.

## Trying to rescue with a fixed-exponent variant

**Alternative claim**: P = NP implies a universal exponent c such that all of NP ⊆ DTIME(n^c).

Is this even true under P = NP? No — Karp-Lipton-type arguments don't go this strong. P = NP gives NP ⊆ P but doesn't give a fixed-exponent collapse. In fact, the *non-fixed-exponent* nature is essential: if NP ⊆ DTIME(n^c) for fixed c, that contradicts the *nondeterministic* time hierarchy (NTIME(n^c) ⊊ NTIME(n^{c+1})) since NTIME(n^{c+1}) ⊆ NP ⊆ DTIME(n^c) ⊆ NTIME(n^c).

**Wait — that's actually a contradiction!**

Let me re-examine carefully.

Suppose for contradiction: P = NP, *AND* further NP ⊆ DTIME(n^c) for some fixed c.

Then NTIME(n^{c+1}) ⊆ NP ⊆ DTIME(n^c) ⊆ NTIME(n^c).

But nondeterministic time hierarchy (Cook 1972, Seiferas–Fischer–Meyer): NTIME(n^c) ⊊ NTIME(n^{c+1}). Contradiction.

So: P = NP would imply NP ⊆ P but NOT NP ⊆ DTIME(n^c) for any fixed c.

This gives us: **P = NP does NOT collapse NP into any fixed polynomial level**.

Equivalently: under P = NP, NP fills *all* of P, not just a level of P.

**Now the question**: is "NP fills all of P" inherently contradictory?

NP is defined by *verifiers* — there's a uniform structure (poly-time verifier with witness). P is defined by *deciders*. P = NP says the two coincide.

Suppose P = NP. Then for every k, there's an NP problem in DTIME(n^k) \ DTIME(n^{k-1}). Each such problem has an NP verifier and a DTIME(n^k) decider.

What is the NP verifier doing on a problem that genuinely requires n^k deterministic time? The verifier reads a witness of size ≤ n^c (for some constant c — wait, here's another angle).

**Sub-claim**: every L ∈ NP has a verifier with witness length ≤ p(n) for some polynomial p. This is the *definition* of NP. The witness length is bounded by the verifier's runtime.

But the verifier itself runs in some polynomial time, say n^v.

For L to live in DTIME(n^k) but not DTIME(n^{k-1}), we need k ≥ v (otherwise the deterministic algorithm could just brute-force the witnesses). Actually, brute-force over witnesses of length p(n) takes time 2^p(n) × n^v, which is exponential, not n^k. So the deterministic algorithm n^k must do something cleverer than brute force.

**Hmm**: under P = NP, every NP problem has a clever deterministic algorithm. The structure of this algorithm depends on L. Different NP problems have different "tricks."

I don't see how to contradict this combinatorially.

## Final death

The "NP ⊆ DTIME(n^c) for fixed c" path *did* give a contradiction via nondeterministic time hierarchy. But P = NP doesn't imply this strong collapse — it only implies NP ⊆ P, which is consistent.

So my proof attempt has a fundamental hole at Lemma 3 / its alternative. The hole is the same hole that defeats every elementary attempt: the polynomial hierarchy in P is *unbounded*, and NP can spread itself across all levels without contradiction.

## What I learned (real, not just rephrased)

The deepest reason I can't make this work is that **NP, under P = NP, doesn't have a "natural exponent."** The exponent depends on the problem. So you can't pin a contradiction at a fixed level.

If you tried to argue "but the *verifier* of L has a fixed exponent v, so by some structural argument L itself has time exponent related to v" — this is FALSE under P = NP. The clever algorithm for L could have exponent much larger than v (the brute-force baseline is exponential; the clever algorithm is some unknown polynomial).

This rules out an entire family of attempts. It's the verifier-exponent-vs-decider-exponent gap, and it's genuinely instructive.

## Verdict

**Theorem unproven. Gap is fundamental, not just technical.**

I cannot prove P ≠ NP. The structured-proof exercise was useful: it crystallized exactly *which* lemma I'd need (a fixed-exponent collapse of NP under P = NP), why it's false (only an unbounded-exponent collapse follows), and why that means time-hierarchy attacks are dead.

Combined with all 8 prior files, the picture is:
- Diagonalization fails (BGS)
- Structural properties fail (parity, naturalness)
- PCP-locality fails (WTAC gap)
- Logical independence likely (Razborov)
- Proof complexity (EF) open
- Kolmogorov-style implications don't yield contradictions
- Cluster-geometry intuition unformalizable barrier-respectingly
- Time-hierarchy-style strategy needs a fixed-exponent collapse that P=NP doesn't yield

Every door I tried is closed. I think this is honestly all I can do.
