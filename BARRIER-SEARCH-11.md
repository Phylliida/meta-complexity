# Round 6: GCT occurrence obstructions barrier

## Direction

Geometric Complexity Theory (Mulmuley-Sohoni 2001 onward) aims to prove permanent vs determinant (algebraic analogue of P vs NP) via representation theory. Has it produced its own barriers?

## Setup

GCT's plan: 
- Define orbit closures Δ[det_n] and Δ[perm_m] for the action of GL_{n²}.
- Show perm doesn't lie in Δ[det_n] for n = poly(m).
- This would give VP ≠ VNP.

Approach: find an "occurrence obstruction" — a representation π that appears in coordinate ring of Δ[perm_m] but not in coordinate ring of Δ[det_n].

## The 2016 collapse: occurrence obstructions are insufficient

Bürgisser-Ikenmeyer-Panova 2016 (and later) showed: **occurrence obstructions cannot prove VP ≠ VNP**.

Specifically: they proved that almost every irrep π that appears in coord ring of perm_m's orbit closure ALSO appears in det_n's orbit closure (for relevant parameters). So one cannot distinguish them via "this representation is in one but not the other."

This is a *barrier internal to GCT* — it shows the original strategy doesn't work.

## The barrier statement

**Occurrence Obstruction Barrier (Bürgisser-Ikenmeyer-Panova)**: Within Geometric Complexity Theory, the "occurrence obstruction" technique — proving lower bounds by exhibiting a representation that occurs in one orbit closure but not another — cannot prove the algebraic separation perm ≠ det (hence cannot scale to algebraic P vs NP).

Stronger versions need "multiplicity obstructions" or other refined representation-theoretic invariants.

## Why this is a "real barrier"

This isn't just "we haven't figured it out" — it's a *positive theorem* showing the original strategy is dead. The GCT program had to be substantially reformulated.

## Connection to classical P vs NP

GCT is the *algebraic* analogue. Even if GCT succeeded for VP vs VNP, lifting to Boolean P vs NP is non-trivial (it requires the "GCT bridge" via #P-hardness). So GCT alone doesn't directly give classical P ≠ NP, even if it succeeds in its own setting.

But: GCT's failure modes are *instructive* for what algebraic techniques can/can't do. The Occurrence Obstruction Barrier suggests that *whatever* algebraic technique eventually works (if any) must use finer invariants than naive representation-counting.

## Is this new to my analysis?

In thread 00 (landscape) I mentioned GCT briefly. In thread C I mentioned it as a possible direction. But I never articulated the Occurrence Obstruction Barrier or any internal GCT no-go theorem.

So yes, NEW to my analysis.

## Honest framing

- **New to my analysis**: ✓
- **New to field**: ✗ (Bürgisser-Ikenmeyer-Panova 2016, Ikenmeyer-Panova 2017)
- **Substantively different from prior barriers**: ✓ — internal to GCT framework
- **Important even if not directly about P vs NP**: yes — algebraic complexity is the natural staging ground

## Verdict

Round 6 barrier: **Occurrence Obstruction Barrier** — naive representation-occurrence-based separations in GCT cannot prove VP ≠ VNP; refined invariants required.
