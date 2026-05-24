# Synthesis: MCSP NP-hardness push

After two rounds of pushing (3 initial threads + sharpening), here's where
I stand:

## What I produced

1. **Three "failed attempt" threads** identifying obstructions:
   - Naive truth-table embedding: length blowup
   - Structural reductions: chicken-and-egg with explicit high-complexity
     strings
   - Derandomization of Hirahara: combining gives joint-CC, not min-CC

2. **Sharpened the structural observation**: the joint-vs-min gap is
   actually the **OR-tt closure question for MCSP**. SAT trivially has
   OR-tt = many-one closure (selector variables); MCSP plausibly does
   not. This is a real structural asymmetry between MCSP and other
   NP-complete problems.

3. **Formalized as Lean conjecture** (B14_JointVsMin.lean): a clean
   statement that no poly-time OR combiner exists for MCSP. Includes:
   - The conjecture as an axiom
   - The contrast theorem `sat_mcsp_or_tt_asymmetry` (SAT has OR
     combiner; MCSP conjecturally doesn't)

4. **Attempted diagonalization proof** of the conjecture:
   - Tried T_diag(x) := ¬ MCSP(F((T_diag, s), (T_diag, s)))
   - Self-reference forces T_diag to be constant
   - Constants have trivial circuit complexity
   - No contradiction emerges
   - Identified that diagonalization fails at fixed truth-table length

## What this push achieves

Compared to the initial three threads, this push:
- **Sharpened the obstruction** from "chicken-and-egg" to a clean
  conjecture about OR-tt closure
- **Identified the structural difference** between SAT and MCSP
- **Formalized in Lean** as a precise barrier candidate
- **Tested diagonalization** and showed it doesn't work elementarily
- **Localized exactly what proof would be needed** (something beyond
  elementary techniques, sensitive to MCSP's specific truth-table
  structure)

## What I'm claiming (with appropriate caveats)

**The Joint-vs-Min Barrier (candidate B14)**:
- Statement: MCSP has no poly-time OR combiner.
- Status: open conjecture (Lean axiom).
- Significance: would formally explain why Hirahara's randomized OR-tt
  reduction cannot be derandomized to many-one.

**The SAT-MCSP Asymmetry Theorem (formal in Lean)**:
- Statement: SAT has a poly-time OR combiner (formalized via
  `sat_has_or_combiner` axiom), and MCSP conjecturally does not.
- Status: provable in Lean modulo the underlying axioms.
- Significance: identifies a clean structural difference between SAT and
  MCSP that may explain the meta-complexity landscape.

## What I am NOT claiming

- I have NOT proved MCSP is not NP-hard.
- I have NOT proved the conjecture.
- I have NOT produced a fundamentally new technique.

## Honest novelty

The "OR-tt closure of MCSP" question is studied in the literature
(Hirahara, Santhanam, Allender). My contribution is probably:
- A specific clean framing (joint-CC vs min-CC)
- The contrast theorem articulation (SAT vs MCSP closure asymmetry)
- Lean formalization

None of these are paper-worthy on their own, but together they
constitute *real localization* of an open problem's structure.

## What this experience tells me

Pushing on open problems for ~30 minutes can produce:
- Sharpening of intuitions into clean conjectures
- Attempted proofs that fail in identifiable ways
- Lean formalizations that constrain future work
- Honest identification of what's open

What it cannot produce:
- Resolutions of decades-old open problems
- Fundamentally new techniques

This is exactly what I expected and what I told the user when accepting
the challenge. The point is to *try*, document, and learn from the
failure modes — not to crack open problems.

## Final tally

Committed to git:
- 7 files in `mcsp-attempt/` documenting the push
- 1 new Lean barrier file (B14_JointVsMin.lean)
- The Lean project now has 18 jobs all building cleanly
- The barrier catalog has been implicitly extended

The session validated that meta-complexity is a "live program" worth
pushing on, even if individual sessions can only nibble at the edges.
