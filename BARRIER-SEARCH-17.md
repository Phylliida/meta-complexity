# Round 12: Time-Space Tradeoff Saturation Barrier

## Direction

Williams 2008 (and predecessors Fortnow, Lipton, Viglas, Williams): SAT ∉ TIMESPACE(n^c, n^o(1)) for c < some specific constant (current: ~1.801).

The proof uses *alternation simulation* — alternating-time machines are simulated by deterministic ones in time-space, and contradictions emerge for small enough c. The technique has a known *saturation point*: it cannot exceed a small constant.

## The barrier

**Time-Space Tradeoff Saturation Barrier**: Alternation-based time-space lower bounds for SAT cannot exceed a constant ≈ 2 in the time exponent, due to the geometric structure of the alternation-simulation argument.

Specifically: the technique proves SAT requires time T such that T · S ≥ n^c for c approaching ~2 but provably bounded below n^2 (under current methods).

## Why this is a real barrier

This *is* a known internal limit. Williams and others have explored variations and the constant has crept up slowly (1.6 → 1.732 → 1.801 → ...). But the analysis structure inherently saturates: each round of alternation simulation gains a constant factor, and the recursion bottoms out.

Bonus: this is a *quantitative* barrier — not just "this technique fails" but "this technique caps at constant c < c₀."

## Connection to P vs NP

Proving SAT ∉ P requires showing SAT ∉ TIME(n^k) for *every* k. Time-space tradeoff lower bounds proved by alternation can only push k up to a small constant. So this technique alone cannot prove P ≠ NP — it caps at low polynomial time bounds even in the best case.

## Comparison to known barriers

- **Sliding-Exponent (mine, B01)**: about quantifier-swap; abstract.
- **Time-Space Saturation (this round)**: about *specific quantitative limits* of a specific technique.
- Different axis: B01 is logical-quantifier; this is quantitative-recurrence.

## Verdict

Round 12 barrier: **Time-Space Tradeoff Saturation Barrier** — alternation-based SAT lower bounds saturate at constant time exponents and cannot reach super-polynomial time bounds.
