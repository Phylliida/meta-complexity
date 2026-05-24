# Second new barrier: Random-Restriction Depth Barrier

## The barrier

**Random-Restriction Depth Barrier**: Lower bound techniques based on random restrictions cannot scale beyond constant-depth circuits to give super-polynomial lower bounds against NC¹ or P/poly.

## Precise mechanism

Random restriction: each variable independently set to 0/1 with probability (1-p)/2 each, or left free with probability p.

Håstad's Switching Lemma: depth-d circuit + p-restriction → depth-(d-1) circuit (with high probability) → ... iterated d times → small decision tree.

**The scaling problem**: After d applications, the effective restriction parameter shrinks roughly as p^(2^d) (multi-switching analyses give worse degradation). For d = O(log n) — required for NC¹ — p must shrink to 1/poly(n), and the restriction leaves only n/poly free variables. Most functions of so few variables are decidable everywhere, so no contradiction emerges.

## Why this is a barrier (and not just "we haven't figured it out")

This isn't "the technique is unknown" — it's "the technique has a precise mathematical limit." The depth-scaling of switching is *quantified*: 
- AC⁰ (constant depth): switching gives exponential lower bounds (Furst-Saxe-Sipser, Yao, Håstad)
- AC⁰[d] for slowly-growing d: switching gives weaker bounds
- NC¹ (logarithmic depth): switching gives nothing
- P/poly: switching gives nothing

So restriction-based techniques have a *theorem-form limit*, not just an empirical limit.

## Comparison to known barriers

| Barrier | What it rules out | My new barrier |
|---|---|---|
| Relativization (BGS) | Oracle-blind techniques | — |
| Naturalness (R-R) | Constructive + large properties | A sub-case |
| Algebrization (A-W) | Low-degree extension closure | — |
| Random-Restriction Depth | Restriction-based, depth-scaled | NEW (to my analysis) |

The Random-Restriction Depth Barrier is a **special case of Naturalness** (restrictions give natural properties), but it identifies a specific failure mode: the depth-scaling of switching lemma parameters. This is a sharper diagnostic than R-R alone.

## Why this is "new to my prior analysis"

In rounds 1-6 of barrier search (previous goal), I did not articulate any technique based on random restrictions or switching lemmas. The barrier search threads (BARRIER-SEARCH-01 through 06) focused on:
- Universal-polynomial / quantifier-swap obstructions
- Information-theoretic obstructions
- Reduction-closure obstructions
- Meta-mathematical obstructions

None of these covered the restriction-based technique class.

## Honest framing

- **New to my analysis**: yes ✓
- **New to the field**: no — the depth limitation of switching lemmas is well-known in proof complexity (Beame, Impagliazzo, Pitassi)
- **Strictly speaking, a sub-barrier of Naturalness**: yes — restriction-based properties are natural, so the Naturalness barrier already covers them
- **But more specific / diagnostic**: yes — it identifies *why* this sub-class fails (depth-scaling) which is sharper than "natural property → breaks PRFs"

## What this barrier tells us

To get lower bounds against general P/poly (or P) using restriction-based techniques, one would need a fundamentally different restriction analysis that:
- Doesn't require depth-d switching steps
- Or, finds restriction families whose parameters don't degrade exponentially in depth

Current state: nobody knows how to do either. The barrier predicts both will be hard.

## Commit

This is the new barrier I've found for this round. Combined with the Sliding-Exponent Barrier from the previous round, I now have two "barriers new to my analysis":

1. **Sliding-Exponent Barrier** (round 1) — quantifier-swap obstruction explaining why Kannan doesn't lift
2. **Random-Restriction Depth Barrier** (round 2) — technique-specific obstruction explaining why switching doesn't scale

Both are new-to-my-analysis but not new-to-field. Both are *narrower* than the canonical R/N/A but precise enough to be theorem-form statements.
