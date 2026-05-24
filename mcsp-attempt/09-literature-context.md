# Where my joint-vs-min observation sits in the literature

## Key relevant results

From the literature search:

### Hitchcock-Pavan (FSTTCS 2015): "On the NP-Completeness of MCSP"
- **Result**: If MCSP is NP-complete under polynomial-time truth-table
  reductions, then EXP ≠ NP ∩ SIZE(2^{nε}).
- **Significance**: NP-completeness of MCSP under tt-reductions would imply
  a circuit lower bound that is itself an open problem.
- **Connection to my work**: This is a *consequence-style barrier* —
  "if NP-complete under tt, then unusual thing." My joint-vs-min is a
  *structural* barrier for a specific reduction-template (concatenation
  in the truth-table component).

### Murray-Williams: MCSP is not NP-hard under uniform AC⁰ reductions
- **Result**: MCSP NP-hardness under logtime-uniform AC⁰ many-one
  reductions is *unconditionally false*.
- **Significance**: rules out the weakest natural reduction class.
- **Connection to my work**: complementary — different reduction-class
  ruled out.

### Hirahara 2018 onwards: Approximation NP-hardness
- **Result**: A 2^{(1-ε)n}-approximation of MCSP being NP-hard would
  rule out Heuristica (the "P ≠ NP but easy on average" world).
- **Connection to my work**: my potential generalization (max-preserving F
  ⇒ poly-time CircuitSize lower bound) connects to Gap-MCSP being in P.
  If my generalization works, it would imply Gap-MCSP ∈ P, which by
  Hirahara would have known consequences.

### Allender-Ilango "Non-Hardness of Approximating Circuit Size"
- **Result**: Various non-hardness results for approximation versions of
  MCSP.
- **Connection to my work**: They study where approximation NP-hardness
  fails. My joint-vs-min is a more elementary failure of a specific
  reduction structure.

## What my proven theorem (no_concat_or_combiner) contributes

My Lean theorem rules out:
- F's whose truth-table component is exactly `concat T_1 T_2`
- For arbitrary poly-time threshold function `g`

This is *strictly more specific* than Hitchcock-Pavan (which is about all
tt-reductions) but uses a *different proof technique* (structural
diagonalization via varying T_hard).

The contribution: a clean, mechanically-checked impossibility for the
*most natural* OR-combiner construction (concatenation). Folklore in
spirit but not, as far as I can tell, formally stated in this form.

## What a full generalization would look like

**Conjecture (Generalized Concat Impossibility)**: For any poly-time F
where T_out = h(T_1, T_2) for some poly-time h satisfying
CircuitSize(h(T_1, T_2)) ≥ max(CircuitSize T_1, CircuitSize T_2) - c
(for some constant c), F cannot be an OR combiner.

**Sketch of consequences** if F exists:
- Pick T_small with CircuitSize ≤ s_small (MCSP-yes).
- For arbitrary T_2: OR is True, so T_out must be MCSP-yes.
- T_out's CircuitSize is bounded by F's threshold s_out.
- By max-preserving: CircuitSize(T_out) ≥ CircuitSize(T_2) - c.
- So s_out ≥ CircuitSize(T_2) - c.

Now s_out is poly-time computable from (T_1, s_1, T_2, s_2). With
T_1, s_1 fixed at (T_small, s_small), s_out is a poly-time function of
(T_2, s_2). So we have a poly-time computable function h(T_2, s_2)
with h(T_2, s_2) ≥ CircuitSize(T_2) - c.

This is a *one-sided poly-time approximation* of CircuitSize. Combined
with the other slice (T_2 fixed, vary T_1), we might get a two-sided
approximation.

A two-sided poly-time approximation of CircuitSize would put Gap-MCSP
∈ P. By Hirahara's framework, this has known consequences.

## Honest scope of what I can do here

Proving the full generalization rigorously is research-grade. The
informal argument above is suggestive but not airtight:
- "One-sided approximation" doesn't automatically extend to two-sided.
- The max-preserving condition is a constraint; many F's don't satisfy
  it (e.g., F could output a "hash" that erases T_2's structure).
- For F with non-max-preserving output structure, the argument doesn't
  apply.

So the generalization is a conjecture, with the concat case as a proven
sub-result.

## What this push accomplished

1. **Proven Lean theorem**: no concat-style OR combiner exists.
2. **Literature context**: my work sits between Hitchcock-Pavan style
   "consequence" barriers and elementary impossibility proofs.
3. **Articulated path to generalization**: max-preserving F → CircuitSize
   approximation → Gap-MCSP in P → known consequences.
4. **Honest assessment**: full generalization is research-level, not
   provable in a session.

The joint-vs-min framing is genuinely useful: it identifies *which
structural feature* of F is the obstruction (max-preservation), and
connects to known meta-complexity results.

## Sources I used

- John M. Hitchcock & Aduri Pavan, "On the NP-Completeness of the
  Minimum Circuit Size Problem," FSTTCS 2015.
- Murray-Williams, "On the (Non) NP-Hardness of Computing Circuit
  Complexity," Theory of Computing 2017.
- Hirahara (various), particularly on average-case complexity of MCSP
  and gap variants.
- Allender-Ilango, "The Non-Hardness of Approximating Circuit Size."
