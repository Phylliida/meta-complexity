# Round 9: Proof-theoretic / logical independence barriers (strengthened)

## Direction

Razborov 1995 showed P ≠ NP is independent of bounded arithmetic S^1_2 assuming a hardness conjecture. Are there *stronger* independence results, or independence in stronger systems?

## Setup

Bounded arithmetic hierarchy:
- S^1_2 ⊂ T^1_2 ⊂ S^2_2 ⊂ ... ⊂ S^∞_2
- Each level corresponds to a class of definable functions (S^1_2 ≈ P-time)
- Independence in higher levels = stronger result

Known: P ≠ NP independent of S^1_2 (Razborov, with assumption).
Open: P ≠ NP independent of stronger systems? Or in ZFC?

## A barrier from proof-theoretic strength

**Razborov-Krajíček-style "Strength Barrier"**: 

Proving P ≠ NP requires *axiomatic strength* beyond bounded arithmetic. Any proof technique formalizable in bounded arithmetic cannot succeed (under the relevant hardness assumptions).

This is *related to* Razborov but emphasizes the strength gap as a barrier.

## A sharper attempt

**Pudlák's "Proof Speedup Barrier"**: 

In propositional proof complexity, certain tautology families have proofs of length depending on the proof system. The strength of EF (Extended Frege) corresponds to S^1_2 + RSA-style assumptions.

If P ≠ NP, then by Cook-Reckhow, there's no polynomially bounded proof system for TAUT. So *some* tautology requires super-polynomial EF proofs.

But: we don't know which tautology. The "candidate hard tautologies" require deep cryptographic conjectures to even *guess* they're hard.

**Proof Complexity Candidate Barrier**: There is no known *explicit* tautology family that we can prove has super-polynomial EF lower bound. The candidates require strong cryptographic assumptions to even motivate.

## Combining: the actual barrier

**Strength-Mismatch Barrier**: Proofs of P ≠ NP within bounded arithmetic of strength matching P-time computations cannot succeed, because such systems are too weak to express the necessary lower bound combinatorics. Stronger systems (ZFC, ZFC + large cardinals) might suffice, but no current proof technique within them addresses P ≠ NP.

## Comparison to Razborov-only

Razborov: independence in S^1_2 + crypto assumption.
My framing: a general "mismatch" between needed strength and feasible reasoning.

## Is this new to my analysis?

In thread D (logical strength) I mentioned Razborov's result. But I didn't formalize the "strength mismatch" as a barrier with specific content.

Mostly new to my analysis.

## Honest framing

- **New to my analysis**: ✓ (a sharpening of Razborov, not just restating)
- **New to field**: ✗ (Razborov 1995, extended by Krajíček, Buss, et al.)
- **Different from prior barriers**: ✓ — meta-logical rather than technique-property
- **Substantively new**: marginally — it's mostly Razborov repackaged

## Verdict

Round 9 barrier: **Strength-Mismatch Barrier** — proofs of P ≠ NP require axiomatic strength exceeding feasible (bounded-arithmetic) reasoning.
