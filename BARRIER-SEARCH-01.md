# Barrier search, push 1: Universal-Polynomial Mismatch

## The observation

From PROOF-ATTEMPT.md: P = NP collapses NP into P, but does NOT collapse NP into any *fixed* DTIME(n^c). The exponent depends on the NP problem.

I want to push this and see if it formalizes as a barrier — a meta-theorem ruling out a class of proof techniques.

## First-pass formalization

**Definition (UP-bounded technique)**: A proof technique T is *universal-polynomial-bounded* (UP-bounded) if T, applied to NP, yields a result of the form

  ∃ c. NP ⊄ DTIME(n^c)

where c is a constant determined by T (i.e., independent of which NP problem we're considering).

**Theorem 1 (UP-Mismatch, attempted)**: No UP-bounded technique can prove NP ⊄ P.

*Proof*: Let T be UP-bounded with constant c. T proves NP ⊄ DTIME(n^c). But P = ∪_k DTIME(n^k), and NP ⊄ DTIME(n^c) is consistent with NP ⊆ DTIME(n^{c+1}) ⊆ P. So T's conclusion doesn't imply NP ⊄ P. ∎

OK this is trivially true but also trivially weak — it just says "fixed-exponent lower bounds aren't enough." This isn't on par with relativization or naturalness, which are *deep* statements ruling out broad technique classes.

## Pushing harder

The interesting question: are there *non-trivial* proof techniques that are UP-bounded?

Examples of UP-bounded results:
- Kannan: Σ_2 ⊄ SIZE(n^k) for every fixed k. **But notice**: "for every fixed k" — this is a meta-theorem proved by taking k arbitrary. The resulting bound is uniform over k. So this is *not* UP-bounded in my sense — it ranges over k.

- Time hierarchy: DTIME(n^k) ⊊ DTIME(n^{k+1}) for every k. Same — ranges over k.

So most "fixed-exponent" results in complexity actually quantify over the exponent, making them not UP-bounded.

**Refinement**: maybe my barrier candidate is empty — there aren't UP-bounded techniques worth considering, because everyone quantifies over k.

## Real obstruction: the *quantification* issue

Here's a sharper observation. Compare:

(α) ∀k: NP ⊄ DTIME(n^k). (= NP ⊄ P)
(β) ∃c: NP ⊄ DTIME(n^c).

(α) implies P ≠ NP. (β) is weaker and consistent with P = NP.

To prove (α), a technique must handle *all* k uniformly. Standard hierarchy proofs handle each k separately (giving "for every fixed k").

**Question**: is there a difference between "∀k: provable in time-hierarchy-style" and "uniformly ∀k provable"?

Yes! Consider Kannan: for each fixed k, Σ_2 ⊄ SIZE(n^k). The proof uses Kannan's enumeration argument, which works for any k. The constant in the lower bound (i.e., the *size* of the Σ_2 problem that's hard) grows with k.

So Kannan's proof gives a *uniform* "∀k" statement: there's a Σ_2 problem L_k (depending on k) that's not in SIZE(n^k).

If we wanted to prove "∃ L ∈ Σ_2: L ∉ SIZE(n^k) for any k" (= L ∉ P/poly), we'd need a *single* L that fails at every level. Kannan's proof gives a *different* L for each k. The diagonal across k might land outside Σ_2.

**This is a real phenomenon**: it's why we have Kannan but not Σ_2 ⊄ P/poly.

## Formalizing this as a barrier candidate

**Definition (k-parameterized technique)**: A proof technique T is *k-parameterized* if T's output is of the form "for every k, problem L_k satisfies property P_k," where L_k may depend on k.

**Observation**: A k-parameterized technique might prove ∀k (∃L_k: L_k hard at level k), but this is weaker than ∃L (∀k: L hard at level k). The diagonal "L = combine all L_k" might not be in the intended class.

**Theorem 2 (k-Parameterization Barrier, candidate)**: A k-parameterized technique cannot directly prove "NP has a problem hard at every polynomial level" unless the family {L_k} can be uniformly compiled into a single NP problem.

This *might* be a barrier — it explains why Kannan-style results don't scale to NP ⊄ P/poly.

But again, this feels more like an obstruction than a barrier. Let me see if I can find evidence it's load-bearing in some interesting attempt.

## Stress test: does Williams' NEXP ⊄ ACC⁰ escape this barrier?

Williams 2011: NEXP ⊄ ACC⁰. This is a single class separation — *not* parameterized by k.

How? Williams uses *non-uniform* circuit complexity (ACC⁰ has unbounded-size constants in the depth + modular gates) and combines with *uniform* NEXP. The "k" is hidden in ACC⁰'s circuit size; NEXP is bigger than any polynomial.

So Williams' result is NOT k-parameterized — it's a clean "NEXP not in ACC⁰." This evades my proposed barrier.

But: NEXP is exponential, not polynomial. The exponential gap between NEXP and ACC⁰ is what lets the result be non-parameterized. For NP vs P (both polynomial-bounded in different senses), no such gap exists.

**Refinement to the barrier**: maybe the issue is polynomial-vs-polynomial separations.

**Definition (polynomial-polynomial separation)**: A separation of the form "complexity class C ⊄ class D" where both C and D are defined by polynomial bounds (P, NP, NC^i, AC^i, etc.).

**Observation (the barrier in clearest form)**: Polynomial-polynomial separations have an inherent "level mismatch" because both classes are unions over polynomial levels and lack natural pivot levels.

## What I'm landing on

The **Universal-Polynomial Barrier** isn't quite a new barrier on par with the famous three. It's more like a *diagnostic* — an explanation of why polynomial-polynomial separations are intrinsically harder than polynomial-vs-exponential separations.

This is **not a new theorem**, but it might be a **new framing** that I hadn't seen articulated before. Let me check what I know:

- Aaronson-Wigderson's algebrization paper discusses similar issues
- Aaronson's "Is P versus NP formally independent?" survey touches on this
- The "ironic complexity theory" tradition (Williams' framing of "hard to find lower bounds because of algorithmic implications")

So this isn't truly novel — it's adjacent to known framings. Not a "new barrier discovered" in any strong sense.

## Verdict for this push

I formalized the UP-mismatch as a quasi-trivial meta-theorem, then refined to k-parameterization, then to polynomial-polynomial. The k-parameterization formulation is the most interesting — it explains why Kannan doesn't lift to NP ⊄ P/poly, which is a *real* phenomenon.

But this isn't quite a "new barrier" — it's a *framing of a known obstruction*.

I need to push in a different direction.

## Picking the next direction

Promising candidates:
1. Information-vs-computation locality (info-theoretic barrier)
2. Closure under reductions (reduction-invariance barrier)
3. Statistical mechanics / 1RSB-style barrier for local algorithms
4. Self-reduction structural barrier (Feigenbaum-Fortnow descendants)

Let me try (1) next — it's the most genuinely unexplored in my prior threads.
