# Thread C: Why Hirahara's randomized reduction works, and can it be derandomized?

## Hirahara's approach (informal)

Hirahara 2020 ("Non-disjoint promise problems..."): MCSP is NP-hard under
randomized reductions. The reduction:
1. Given SAT instance φ, randomly select a string R.
2. Use R to "encode" satisfiability into a truth table T_{φ, R}.
3. Show: φ ∈ SAT iff T_{φ, R} has a small circuit (with high probability
   over R).

The randomness R serves as a "high-complexity oracle" — random strings
have high circuit complexity (folklore counting). So R effectively
provides a "yes" instance for free when we need one, and the SAT
structure encodes "no" instances into the construction.

## Why deterministic is harder

To derandomize, we'd need to *deterministically* produce a string R'
with the same hardness properties as random R. But:

**Theorem (folklore)**: A poly-time algorithm that deterministically
produces high-complexity truth tables would immediately give explicit
circuit lower bounds.

So derandomizing Hirahara's reduction would imply explicit circuit
lower bounds — itself an open problem of comparable difficulty to
P ≠ NP.

## The "natural derandomization" trap

Common approach: replace random R with PRG(seed). If the PRG is secure
against poly-size circuits, then PRG-output behaves like random.

Issue: the security of the PRG is *itself* a circuit-lower-bound
statement (PRG is secure iff no small circuit distinguishes its output
from random). So PRG-based derandomization assumes circuit lower bounds.

This is the **Pseudorandomness-Hardness Duality Barrier (B18)** in action:
to derandomize, you need to assume hardness; to prove hardness, you'd
benefit from derandomization. Circular.

## A potentially novel angle: partial derandomization

What if we don't need *full* derandomization? Maybe we can deterministically
produce a *small set* of candidate R's such that at least one works.

Concrete attempt: enumerate all strings R of length log(N). There are
2^{log N} = N such strings — that's poly in N. For each, try the
reduction. If *any* of them works, we have a valid MCSP instance.

But: poly-time many-one reductions output a *single* MCSP instance.
Outputting "the disjunction over R" isn't a many-one reduction; it's
a many-one+disjunction reduction (a kind of OR-truth-table reduction).

If we relax to *Turing* reductions (allow multiple queries), this might
work. But "MCSP is NP-hard under Turing reductions" is a weaker
statement — still open but a different problem.

## What randomness gives Hirahara

Specifically, Hirahara's R serves three functions:
1. **Encoding**: R is used as a "random key" to embed φ into a truth
   table.
2. **High-complexity baseline**: random strings have high circuit
   complexity, providing "no" instances.
3. **Concentration**: the reduction succeeds w.h.p. over R, so we don't
   need a specific R — any "typical" one works.

A derandomization would need to replace all three with deterministic
analogues. Each step has been studied:
- (1) is fine — any "key" works, we can use a fixed canonical key.
- (2) is the hard one — see above.
- (3) is also fine — concentration over random R means we have many good
  R's, so finding *some* good R deterministically should be possible
  in principle.

So the obstruction is really (2): producing high-complexity strings
deterministically.

## Connection to specific open problems

Hardness magnification (B8) gives: even weak circuit lower bounds for
*specific* problems imply strong consequences. So:
- A deterministic version of Hirahara would essentially require an
  explicit hard function.
- An explicit hard function for *MCSP* itself is what hardness magnification
  would magnify.

These connect circularly: each step requires the other.

## Can I find any concrete sub-problem?

Maybe a more tractable version: **show MCSP is NP-hard under quasi-poly-
time many-one reductions**. (Allender-Hirahara 2017 did this for *partial*
MCSP; total MCSP under quasi-poly-time deterministic reductions is, I
believe, still open.)

This relaxes "poly-time" to "n^{polylog(n)}" time. The extra time might
let us simulate Hirahara's randomization deterministically via brute-force
enumeration over polylog-bit seeds.

Concrete attempt:
- Run Hirahara's reduction with all 2^{polylog(N)} possible random
  choices. That's quasi-polynomial.
- For each choice, get a candidate MCSP instance.
- Output: "MCSP-yes iff *some* candidate is MCSP-yes."

Issue: output must be a single MCSP instance, not "OR of MCSP instances."

Workaround: combine the multiple candidate MCSP instances into one big
MCSP instance via some construction. Specifically: if each candidate truth
table T_i has length N and we have K = 2^{polylog(N)} candidates, then
concatenate them all to get a truth table T_combined of length K · N =
2^{polylog(N)} · N = quasi-poly.

The combined truth table represents a function on O(polylog N) more input
bits. Its circuit complexity is roughly max over candidates plus log K
overhead.

So "T_combined has small circuit" iff *some* candidate has small circuit
(under appropriate combining encoding).

This *might* work as a quasi-polynomial-time deterministic reduction! Let
me think more carefully.

## Pushing the quasi-poly idea

Construct T_combined as follows:
- Inputs to T_combined: (i, x) where i ∈ [K] indexes a candidate and
  x ∈ [N] indexes within a candidate truth table.
- T_combined(i, x) = T_i(x).

Then T_combined is a single function on log K + n bits, with truth-table
length K · N.

Claim: T_combined has small circuit iff *all* T_i's are "computable by
the same small circuit family." Hmm, this isn't quite "some T_i has small
circuit."

Let me reformulate. T_combined has small circuit iff there's a small
circuit C such that C(i, x) = T_i(x) for all i, x. This is the *joint*
circuit-complexity of the family {T_i}. Not the *min* over i.

So this doesn't directly give what I want.

Alternative: use *disjunction*. Define T_disj(i, x) = OR over j ≤ i of T_j(x).
Then if any T_j has small circuit, T_disj might. But the OR structure
adds complexity.

I don't see a clean way to do "min over candidates" in the truth-table
construction. The combining structure adds complexity that competes with
the savings.

## Verdict for Thread C

I've worked out the *specific structural reason* derandomizing Hirahara
is hard: it reduces to constructing explicit high-complexity strings,
which is essentially the same as explicit circuit lower bounds.

I tried a partial-derandomization (quasi-poly) and identified that
combining many candidate instances into one MCSP instance doesn't naturally
preserve "min circuit complexity over candidates" — the combining structure
adds its own complexity.

This is consistent with the literature: Allender-Hirahara 2017's
quasi-poly-time NP-hardness is for *partial MCSP*, not total. The
combining issue I identified is plausibly why total MCSP under quasi-poly
deterministic reductions is also open.

## What I'd want to do next

If continuing seriously:
1. Read Allender-Hirahara 2017 in detail; see exactly how they avoid
   the combining problem for *partial* MCSP.
2. Try to identify a partial-MCSP-style structure that, combined with
   the quasi-poly enumeration, would give a quasi-poly NP-hardness for
   total MCSP.

But this is research-grade work. I've at least localized the obstruction.
