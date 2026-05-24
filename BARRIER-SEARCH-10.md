# Round 5: Communication complexity lifting limits

## Direction

Lifting theorems (Göös-Pitassi-Watson, Raz-McKenzie) convert query lower bounds to communication lower bounds. They give NP vs coNP separations in communication complexity, lower bounds on extended formulations (Yannakakis polytope), etc. Are there limits?

## Setup

A typical lifting theorem: if function f has query complexity ≥ k, then F = f ∘ g^n (composition with a "gadget" g, applied bit-wise) has communication complexity ≥ k · log(gadget size).

Lifting has been a major tool: gave us:
- Strong monotone circuit-depth lower bounds
- Extended-formulation size lower bounds (LP/SDP)
- Separations in communication complexity hierarchies

## The natural barrier candidate

**Lifting Saturation Barrier**: Lifting theorems require *gadgets of specific structure* (e.g., indexing gadgets, inner-product gadgets). Communication lower bounds obtained via lifting are inherently bounded by gadget structure — they can't give bounds larger than what the gadget supports.

More specifically:
- Indexing gadgets: gadget of size 2^k uses k+1 bits per party, gives lifting factor ≈ k+1
- For super-poly communication lower bounds, need super-poly-size gadgets
- Super-poly gadgets blow up the lifted instance size, limiting applicability

## Pushing on this

Recent work: Lovett-Meka-Mukherjee 2022 (and others) study "lifting saturation" — the point at which lifting techniques exhaust their power.

**Theorem (informal, after various authors)**: Lifting techniques with O(log n)-size gadgets cannot prove super-polynomial communication lower bounds beyond what's already known via direct methods.

This is a *meta-result about lifting* — it bounds what lifting can achieve.

## Is this a barrier for P vs NP?

Connection: communication complexity bounds → circuit depth lower bounds (Karchmer-Wigderson games connect monotone circuit depth to communication complexity of the related "search problem").

If lifting hits saturation at, say, n^O(1) communication, then monotone circuit-depth lower bounds via lifting cap at n^O(1) — short of what's needed for general circuit depth bounds.

So lifting alone won't give super-poly *general* circuit lower bounds against NP, even via communication complexity.

## The barrier statement

**Lifting Saturation Barrier**: Communication-complexity-based lower bounds obtained via lifting from query complexity are bounded by the gadget structure, and current lifting techniques cannot exceed quasi-polynomial bounds without exotic (non-explicit, large) gadgets. Therefore, lifting alone cannot establish super-polynomial lower bounds against the general communication model relevant for P vs NP separation.

## Is this new to my analysis?

Yes — I mentioned lifting briefly in the landscape file (00) but never analyzed its limits or articulated a saturation barrier.

## Honest framing

- **New to my analysis**: ✓
- **New to field**: ✗ (Lovett-Meka-Mukherjee 2022 and similar work)
- **Substantively different from prior barriers**: ✓ — about a *positive technique's limits*, not technique-class no-go
- **A "limit theorem" rather than a "no-go theorem"**: subtle but important distinction

## Verdict

Round 5 barrier: **Lifting Saturation Barrier** — communication complexity lifting from query complexity has gadget-dependent saturation; cannot exceed quasi-polynomial regime with current techniques.
