# Round 11: Monotone Barrier (Razborov's matching paradox)

## Direction

Razborov 1985 proved CLIQUE requires exponential monotone circuits — a breakthrough lower bound. But Razborov 1989 then showed *matching* (perfect matching in bipartite graphs), which is in P, also requires exponential monotone circuits. So *monotone* lower bounds don't lift to *general* circuit lower bounds — being hard for monotone doesn't mean being hard for arbitrary circuits.

## The barrier

**Monotone-Non-Monotone Gap Barrier**: Exponential lower bounds in the monotone circuit model do not imply lower bounds in the general (non-monotone) circuit model. Specifically: PERFECT-MATCHING ∈ P but requires exponential monotone circuits (Razborov 1989), and HAM-CYCLE has similar status.

## Why this is a real barrier

It's a *theorem* showing a proof technique that gave the best lower bounds in its model (Razborov-Smolensky-style approximation method for monotone circuits) fundamentally cannot scale. The "easy" feature monotone circuits lose (negation gates) is essential — negation allows efficient algorithms for matching, but monotone circuits can't express them.

## Connection to P vs NP

If we could *somehow* lift monotone lower bounds to general lower bounds, the Razborov 1985 result on CLIQUE would already give NP ⊄ P/poly. Since this lift is provably impossible (matching is the counterexample), monotone techniques are explicitly insufficient.

## Comparison to known barriers

- **Naturalness (R-R)**: covers most natural properties; monotone bounds are also natural in the R-R sense. So monotone barrier is technically a sub-case.
- **Random-Restriction Depth (mine)**: about depth scaling; monotone is about negation absence.
- **Monotone Barrier (this round)**: specifically about the absence of negation in the model.

These are orthogonal — monotone barrier is a specific axis (presence/absence of negation) not covered by depth or naturalness explicitly.

## Verdict

Round 11 barrier: **Monotone-Non-Monotone Gap Barrier** — exponential monotone lower bounds (Razborov 1985 for CLIQUE) do not lift to general lower bounds, as witnessed by Razborov 1989 showing matching also requires exponential monotone circuits despite being in P.
