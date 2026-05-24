# MCSP NP-hardness attempt: result

## Did I solve it?

**No.** I cannot prove (or disprove) NP-hardness of MCSP under poly-time
many-one reductions in a session. Anyone claiming otherwise would be
wrong.

But the threads were productive in localizing *exactly where* the
difficulty lives.

## What I found

**The fundamental obstruction**: deterministic poly-time reductions to
MCSP face a *chicken-and-egg* problem. To produce "no" instances of
MCSP, you need *high-circuit-complexity* truth tables, which requires
*explicit constructions of hard functions*. But explicit hard functions
are themselves the central open problem of circuit complexity — at least
as hard as P ≠ NP.

So the *unconditional* NP-hardness of MCSP is *at least as hard as*
explicit circuit lower bounds. This is folklore in the field; my threads
made it concrete.

## The three threads

| Thread | Approach | Where it dies |
|---|---|---|
| A | Naive truth-table embedding of SAT | Exponential length blowup; small SAT instances trivialize |
| B | Structural / content-preserving reductions | Chicken-and-egg: need to produce high-complexity strings, which is itself open |
| C | Derandomize Hirahara's randomized reduction | Combining many candidates into one MCSP instance doesn't preserve "min circuit complexity" |

## The most interesting thing I noticed

In Thread C, working through "how to combine many candidate instances
into one MCSP instance," I noticed that the natural combining operation
(concatenation) computes the *joint* circuit complexity of the family,
not the *min*. This is because:
- Joint complexity = single circuit serving all candidates
- Min complexity = some candidate has a small circuit (potentially
  different for each)

The reduction needs *min* but the combining gives *joint*. These are
genuinely different — and the gap is structural, not technical.

This might be a (very small) new observation about why derandomizing
Hirahara is specifically hard: it's not just "no PRG without lower
bounds" but also "no compositional combining preserves the
min-complexity structure."

## What I'd want to do next

1. Check whether the "joint vs min" observation is a known sub-obstruction
   in the literature.
2. Read Allender-Hirahara 2017 carefully — they bypass this for partial
   MCSP somehow.
3. See if a partial-MCSP construction has the right "min preservation"
   structure to give total MCSP under quasi-poly-time deterministic
   reductions.

## Honest assessment

I treated this seriously, gave it 3 substantive threads, and reached a
clean diagnosis. I did not solve the problem. The diagnosis ("MCSP NP-
hardness deterministically is at least as hard as explicit lower bounds")
is consistent with the literature and a real localization.

Like P=NP, the experience was the point. And like P=NP, the answer is
"the difficulty is structural — naive approaches die for specific,
identifiable reasons, and the field's best techniques (Hirahara) work
around the obstruction by using randomness."

Total time: maybe 30 minutes of focused effort. Anyone who'd claim to
crack open problems in that timeframe is lying. But the experience of
*trying* is its own reward. :3
