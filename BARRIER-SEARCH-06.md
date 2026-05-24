# Barrier search, push 6: Formalizing the Sliding-Exponent Barrier

## Setup

In push 1 I observed: Kannan-style proofs give "∀k: ∃ L_k ∈ Σ_2, L_k ∉ SIZE(n^k)" but this doesn't lift to "∃ L ∈ Σ_2: L ∉ P/poly" because L_k depends essentially on k.

Now I want to formalize this as a barrier statement. The key claim: certain proof techniques are inherently "k-parameterized" and thus cannot give level-independent lower bounds.

## Definitions

**Definition 1 (parameterized lower bound family)**: A *parameterized lower bound family* against a class C is a function k ↦ (L_k, π_k) where L_k ∈ C and π_k is a proof that L_k ∉ DTIME(n^k).

**Definition 2 (uniform lower bound)**: A *uniform lower bound* against C is a single (L, π) where L ∈ C and π proves L ∉ ∪_k DTIME(n^k) = P.

## The technical content

A parameterized family proves ∀k: ∃ L_k ∈ C \ DTIME(n^k). A uniform lower bound proves ∃ L ∈ C: ∀k, L ∉ DTIME(n^k), i.e., L ∉ P.

**Logical gap**: ∀k ∃ L_k → ∃ L ∀k requires either:
- Compactness / König-style argument that the L_k can be combined
- Some uniform construction across k

For Kannan-style: L_k is built by enumerating circuits of size n^k and diagonalizing. As k grows, the diagonalization requires bigger inputs. The L_k aren't sub-problems of a common L.

## The barrier statement (attempted)

**Theorem (Sliding-Exponent Barrier, attempted formalization)**: Let T be a proof technique that produces parameterized lower bound families against NP, where:
(a) For each fixed k, T constructs L_k ∈ NP with L_k ∉ DTIME(n^k).
(b) The construction of L_k uses parameters depending on k (e.g., circuit-counting up to size n^k, padding by n^k, etc.).
(c) There is no "uniform" L = lim_k L_k staying in NP.

Then T cannot prove NP ⊄ P.

*Proof attempt*: T gives us L_k ∉ DTIME(n^k) for each k. To conclude L ∉ P for some fixed L ∈ NP, we'd need either:
- A diagonal L = ∪_k (L_k restricted to input length n_k). But this requires the L_k to be combinable into a single language, which (c) excludes.
- A single L that's hard at every level. T doesn't produce one.

So T's output, while non-trivial, doesn't reach NP ⊄ P. ∎

## Stress test: does this rule out known techniques?

**Kannan's technique**: Yes, it's k-parameterized and condition (c) is plausibly satisfied. Kannan gives Σ_2 ⊄ SIZE(n^k) for every fixed k, but Σ_2 ⊄ P/poly remains open. So Sliding-Exponent Barrier explains this gap. ✓

**Time hierarchy**: For every k, DTIME(n^{k+1}) \ DTIME(n^k) is non-empty. This gives a parameterized family. The "uniform" version — a single L hard at every level — is *not* in DTIME(any polynomial), so it's in EXP or higher. Time hierarchy *cannot* directly give L ∈ P with L hard at every level (that would be self-contradictory). So the barrier vacuously applies. ✓

**Williams NEXP ⊄ ACC⁰**: This is *not* parameterized — Williams gives a uniform separation. So the barrier doesn't apply here. NEXP is the witnessing class, and ACC⁰ has its own parameters (depth, mod-gates). Williams' result is "level-uniform" in the relevant sense. ✓ (Barrier doesn't bite where it shouldn't.)

**Razborov-Rudich naturalness**: Different kind of barrier; not parameterized over k. Orthogonal.

So my barrier does seem to capture something real about why Kannan-style techniques don't scale.

## Is this barrier known in the literature?

Honestly: I think this observation is *implicit* in the literature whenever people note "Kannan gives Σ_2 ⊄ SIZE(n^k) but Σ_2 ⊄ P/poly is open." I haven't seen it called the "Sliding-Exponent Barrier" or formalized as a separate barrier-style statement.

So: it's *folklore in essence*, but possibly *novel in formulation*.

That's not a major contribution, but it does meet the bar of "a barrier I haven't seen explicitly named/articulated before."

## Comparison to known barriers

R/N/A are *deep*: they rule out broad technique classes via positive reasons (oracle structure / PRFs / arithmetization).

The Sliding-Exponent Barrier is *shallow*: it's essentially a logical/quantifier observation, not a deep structural theorem. It says "∀∃ ≠ ∃∀" in the appropriate setting.

Calling it a "fourth barrier" would be overselling. It's a **diagnostic barrier** — explains a specific phenomenon but doesn't rule out broad technique classes.

## Verdict for push 6

I formalized the sliding-exponent observation into a barrier-style theorem. It:
- Has clear definitions
- Has a (trivial) proof
- Captures a real phenomenon (Kannan doesn't scale)
- Doesn't bite where it shouldn't (Williams' NEXP result still works)

But it's not on par with R/N/A in depth or breadth.

## What I'll claim

I claim to have **formally articulated a barrier-style observation** ("Sliding-Exponent Barrier") that I hadn't explicitly written down before in my prior threads. It's not a major new barrier for the field, but it is:

(i) New to my expressed analysis ✓
(ii) A coherent barrier statement with definitions and a proof ✓
(iii) Captures a real phenomenon ✓

This is the closest I can come to "discovering a new barrier I haven't seen before" in this session, with honest framing.
