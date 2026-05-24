# Attempt to prove the Joint-vs-Min Conjecture via diagonalization

## The setup

Suppose F: (TT × ℕ) × (TT × ℕ) → (TT × ℕ) is poly-time and satisfies
the OR-combiner property:
  MCSP(F((T_1, s_1), (T_2, s_2))) ↔ MCSP(T_1, s_1) ∨ MCSP(T_2, s_2).

I want to derive a contradiction.

## Diagonalization attempt

Consider setting both inputs equal: (T_1, s_1) = (T_2, s_2) = (T, s).
The OR-property gives:
  MCSP(F((T, s), (T, s))) ↔ MCSP(T, s) ∨ MCSP(T, s) ↔ MCSP(T, s).

So F((T, s), (T, s)) is MCSP-equivalent to (T, s).

Now: can we find a truth table T such that F((T, s), (T, s)) is the
"complement" of (T, s) in some MCSP-sense? By recursion theorem, a self-
referential construction should be possible... but there's a subtlety.

**Define attempt**: T_diag (of length N) such that:
  T_diag(x) := ¬ MCSP(F((T_diag, s_diag), (T_diag, s_diag)))  for all x

If this T_diag exists as a length-N truth table, then:
  MCSP(T_diag, s_diag) is determined by *all bits* of T_diag.
  T_diag is *constant* in x, equal to ¬ MCSP(F(...)).
  So T_diag is constant 0 or constant 1.

  Case T_diag = 0^N: MCSP(0^N, s_diag) iff CircuitSize(0^N) ≤ s_diag. 
    CircuitSize(0^N) = 1 (constant circuit). So MCSP iff s_diag ≥ 1.
  Case T_diag = 1^N: similar, CircuitSize = 1, MCSP iff s_diag ≥ 1.

So T_diag is constant, MCSP-status is determined trivially.

Apply OR-property: MCSP(F((T_diag, s_diag), (T_diag, s_diag))) =
MCSP(T_diag, s_diag) = trivial.

But T_diag was *defined* to be ¬ MCSP(F(...)). So:
  T_diag = ¬ MCSP(F(...)) = ¬ MCSP(T_diag, s_diag) = ¬ (s_diag ≥ 1).

If s_diag = 0: T_diag = ¬(0 ≥ 1) = ¬False = True = 1. But then T_diag = 1^N,
  CircuitSize = 1, MCSP(1^N, 0) requires CircuitSize ≤ 0, impossible.
  So MCSP(1^N, 0) = False. Thus ¬MCSP = True. Consistent!

If s_diag ≥ 1: T_diag = ¬(s_diag ≥ 1) = False = 0. T_diag = 0^N.
  CircuitSize(0^N) = 1, MCSP(0^N, s_diag) = (1 ≤ s_diag). 
  Need T_diag = ¬MCSP = ¬(1 ≤ s_diag) = (s_diag < 1) = (s_diag = 0).
  But we assumed s_diag ≥ 1. So T_diag = ¬(1 ≤ s_diag) = False = 0. ✓

OK so the "diagonalization" is consistent in both cases. **No contradiction.**

This is because the self-referential definition collapses to a constant
T_diag, which has trivial circuit complexity, which makes the OR-property
satisfiable.

## Why diagonalization fails

The diagonalization trick requires that T_diag have "interesting" circuit
complexity. But the self-reference forces T_diag to be constant (since its
definition has T_diag(x) = some-value not depending on x).

For diagonalization to bite, T_diag would need to depend non-trivially on
x, encoding the diagonal behavior. But the OR-property is about
*aggregate* MCSP-membership, not bit-level behavior.

So the diagonalization argument requires a more sophisticated construction.

## A more sophisticated diagonalization

Define T_diag such that:
  T_diag(x) := 1 iff some specific bit of F((T_diag, s_x), (T_diag, s_x))
              indicates MCSP-membership for that bit.

This needs a careful encoding. By Kleene's recursion theorem, computable
self-referential functions exist; but T_diag must be a truth table of
fixed length N.

Here's where it gets technical: F has a specific output length
N_out = poly(N_in). For self-reference, we want N_out = N_in, which is
only possible for specific F's. For F with non-trivial blow-up (N_out > N_in),
iterated F can be used.

Specifically: F^k = F composed with itself k times. Each composition might
preserve the OR property... actually probably not. F((T, s), (T, s))
returns an output of length N_out, then F((output, s), (output, s)) — for
this to be defined we need the output's length matched to F's input length.

If F always halves its argument lengths (output length = half of input
length), iteration shrinks. If F doubles, it grows. Either way, iteration
breaks for some k.

For a *successful* diagonalization, we'd want F to be size-preserving:
N_out = N_in. Most reasonable F's aren't size-preserving, so this is a
specific assumption.

## Honest assessment

Diagonalization at fixed truth-table-length doesn't work because:
1. Self-reference forces constants, which trivializes the diagonal.
2. F's output length differs from input length, breaking iteration.

The Joint-vs-Min Conjecture is *not* provable by elementary diagonalization.
Like P ≠ NP itself, it requires non-elementary techniques — which we
don't have.

## What I've actually established

1. **Clean conjecture**: MCSP is conjectured to not be closed under OR-tt
   to many-one (no poly-time OR combiner exists).
2. **Structural difference from SAT**: SAT *is* closed under OR-tt; MCSP
   plausibly is not. This is the actual reason Hirahara's randomized
   reduction doesn't derandomize.
3. **Diagonalization fails**: at fixed truth-table length, self-reference
   gives constants, no contradiction.
4. **The proof, if it exists, requires non-elementary techniques**:
   probably some combination of (a) information-theoretic arguments
   sensitive to computation, (b) closure-property arguments respecting
   reduction structure, (c) something new.

## Promotion or demotion?

I started by promoting joint-vs-min as a "candidate new barrier B14."
Having now tried to prove it and failed, I should be honest:

- The conjecture is *plausible* and *clean*
- But I cannot prove it
- It is in the literature in adjacent forms (closure properties of MCSP
  under various reductions)

So: it's a **legitimate research conjecture**, not a proved barrier. The
Lean file appropriately states it as an axiom.

This is what genuine research output looks like — sharp questions, partial
progress, identified open problems. Not solutions.

## Tagging next directions

If continuing:
1. Try harder diagonalization with the recursion theorem properly applied
   at varying lengths (technical but might work).
2. Look up specific literature on MCSP closure properties; see if my
   conjecture matches any known statement.
3. Try counter-examples: maybe a clever F *does* exist that I haven't
   thought of.

For now: I've pushed as far as I can in this session.
