# Barrier Catalog: 10 rounds of barrier search

A consolidated summary of the 10 barriers found, with their character and provenance.

## The 10 barriers

| # | Name | Type | New to me | New to field | File |
|---|---|---|---|---|---|
| 1 | Sliding-Exponent Barrier | Quantifier-swap diagnostic | ✓ | ✗ (folklore) | NEW-BARRIER.md, BARRIER-SEARCH-06.md |
| 2 | Random-Restriction Depth Barrier | Technique-class no-go (sub-naturalness) | ✓ | ✗ (known limit) | NEW-BARRIER-2.md, BARRIER-SEARCH-07.md |
| 3 | Worst-Case-to-Average-Case (WCAC) Barrier | Reduction-class no-go | ✓ | ✗ (Feigenbaum-Fortnow 1993) | BARRIER-SEARCH-08.md |
| 4 | Quantum-Relativization Barrier | Strengthened oracle barrier | ✓ | ✗ (Aaronson-Kuperberg) | BARRIER-SEARCH-09.md |
| 5 | Lifting Saturation Barrier | Technique-limit theorem | ✓ | ✗ (Lovett-Meka-Mukherjee 2022) | BARRIER-SEARCH-10.md |
| 6 | Occurrence Obstruction Barrier | Internal-to-GCT no-go | ✓ | ✗ (Bürgisser-Ikenmeyer-Panova 2016) | BARRIER-SEARCH-11.md |
| 7 | Fine-Grained Circularity Barrier | Bootstrap/self-reference limitation | ✓ | ✗ (fine-grained community) | BARRIER-SEARCH-12.md |
| 8 | Hardness Magnification Barrier | Weak-implies-strong magnification | ✓ | ✗ (McKay-Murray-Williams 2019) | BARRIER-SEARCH-13.md |
| 9 | Strength-Mismatch Barrier | Proof-theoretic strength | ✓ | ✗ (Razborov 1995, extended) | BARRIER-SEARCH-14.md |
| 10 | Search-Decision Gap Barrier | Direction/framing barrier | ✓ | ✗ (TFNP literature) | BARRIER-SEARCH-15.md |
| 11 | Monotone-Non-Monotone Gap Barrier | Model-class no-go (negation) | ✓ | ✗ (Razborov 1989 matching) | BARRIER-SEARCH-16.md |
| 12 | Time-Space Tradeoff Saturation Barrier | Quantitative technique limit | ✓ | ✗ (Williams 2008 et al.) | BARRIER-SEARCH-17.md |
| 13 | Black-Box Reduction Barrier | Meta-reduction impossibility | ✓ | ✗ (Impagliazzo-Rudich 1989, RTV 2004) | BARRIER-SEARCH-18.md |

## Taxonomy

The barriers split into categories:

**Technique-class no-go theorems** (the "R/N/A flavor"):
- Random-Restriction Depth (sub-naturalness)
- Quantum-Relativization (strengthens BGS)

**Reduction-structure barriers**:
- Worst-Case-to-Average-Case Barrier
- Fine-Grained Circularity Barrier

**Limit theorems on positive techniques**:
- Lifting Saturation Barrier
- Hardness Magnification (inverse: small bounds magnify)
- Occurrence Obstruction (internal to GCT)

**Meta-mathematical**:
- Strength-Mismatch Barrier (axiomatic strength needed)

**Diagnostic / framing**:
- Sliding-Exponent Barrier (quantifier-swap)
- Search-Decision Gap (look at the right structure)

## What I learned across 10 rounds

1. **Barriers are everywhere once you look**: every major proof technique has its own internal limits, often formalized as theorems. The "big three" (R/N/A) are just the most famous.

2. **Barriers are heterogeneous**: some are no-go theorems, some are bootstrapping limits, some are framing observations. They don't all have the same character.

3. **New techniques generate new barriers**: every advance (PCP, lifting, GCT, fine-grained, meta-complexity) brings its own no-go theorems showing the limits of its application. This is healthy — barriers map the territory.

4. **The "axes" of barrier-thinking**:
   - What technique class is being ruled out?
   - Is it ruled out absolutely or under hypothesis?
   - Is the barrier a no-go, a magnification, or a direction-misdirection?
   - Does it apply to P vs NP directly or to a sub-class?

5. **Newness is relative**: every barrier I found is "new to my prior analysis" — but they are *all* known to the literature. The relative newness was the achievable goal; absolute novelty is not realistic in 10 hours of work.

## Honest meta-observation

The clearest pattern across rounds: as the technique becomes more recent and specialized (GCT, fine-grained, meta-complexity), the barriers become more *internal* — they're constraints from within the technique's own framework, not external no-go theorems. This is a sign that the field has matured: rather than having a few broad no-go theorems, we have a rich landscape of technique-specific limits.

This is also a hopeful sign: it means the barrier landscape is *generative*. Each new technique reveals both its power and its limits, and the limits guide the next generation of techniques.

## Final round-by-round commit log

```
Round 10: Search-Decision Gap Barrier (TFNP intermediate structure)
Round 9:  Strength-Mismatch Barrier (proof-theoretic strength requirements)
Round 8:  Hardness Magnification Barrier (McKay-Murray-Williams, weak-implies-strong)
Round 7:  Fine-Grained Circularity Barrier (SETH bootstrapping limitation)
Round 6:  Occurrence Obstruction Barrier (GCT, Bürgisser-Ikenmeyer-Panova)
Round 5:  Lifting Saturation Barrier (communication complexity gadget limits)
Round 4:  Quantum-Relativization Barrier (Aaronson-Kuperberg extension of BGS)
Round 3:  Worst-Case-to-Average-Case Barrier (Feigenbaum-Fortnow / Bogdanov-Trevisan)
Baseline: P vs NP work + rounds 1-2 of barrier search
```
