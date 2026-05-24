# Thread E: Attack NP ≠ coNP via proof complexity

**Strategy**: P = NP implies NP = coNP (under the standard Cook–Reckhow framework, even P = NP ∩ coNP would do partial work). If I can prove NP ≠ coNP, I get P ≠ NP for free.

NP ≠ coNP says: there's no polynomial-time-checkable certificate for **unsatisfiability**. I.e., TAUT (the set of propositional tautologies) is not in NP.

By Cook–Reckhow: NP = coNP iff there's a polynomially bounded proof system for TAUT — a system where every tautology has a poly-size proof.

So **prove no propositional proof system is polynomially bounded**, and we're done.

## Concrete sub-attack: extended Frege lower bounds

Hierarchy of proof systems by power:
- Resolution (weakest among "natural" ones)
- Cutting planes
- Polynomial calculus
- Frege
- Extended Frege (≈ as strong as "feasible reasoning" / S^1_2)

Lower bounds known:
- **Resolution**: exponential lower bounds for pigeonhole, random k-CNFs near threshold, Tseitin formulas (Haken, Urquhart, Ben-Sasson–Wigderson)
- **Cutting planes**: exponential lower bounds (Pudlák, recently improved)
- **Polynomial calculus**: degree lower bounds → size lower bounds (Razborov, Buss et al.)
- **Frege**: open in general; lower bounds for *constant-depth* Frege (Ajtai, Beame–Pitassi–Krajíček)
- **Extended Frege**: NO non-trivial lower bound known. None.

If we could show EF requires super-polynomial proofs for *some* tautology family, that would be a separation. The next step (a non-EF, more powerful system) would require new ideas, but EF is *huge* — many "natural" math arguments fit in it.

## Why extended Frege is so hard

EF allows you to define new variables abbreviating arbitrary formulas. So a proof can build up complex circuits step by step. EF is essentially Frege with auxiliary definitions, and it equals "what you can prove using feasible (polynomial-time) reasoning."

A super-polynomial EF lower bound would mean: some specific tautology cannot be efficiently verified by *any* "natural mathematical proof" — because EF captures roughly that.

This is *huge*. People have been trying since the 80s. No path is visible.

## Pseudorandomness obstruction to EF lower bounds

Razborov-style independence: if cryptographic PRGs exist, then bounded arithmetic (≈ EF) cannot prove circuit lower bounds. So EF lower bounds would have to be *non-constructive* in a specific sense.

This is another instance of "naturalness" barriers — they keep coming back.

## Let me try a specific tautology

The **Razborov–Rudich** style approach to picking hard tautologies: use a tautology that "encodes" a cryptographic statement. E.g., "for all x, y: if E_x(y) = c then x is the key." If E is a strong PRF, this tautology is hard to certify with explicit proofs because it would yield a PRF distinguisher.

**Concrete tautology family**: τ_n = "for all 2-coloring of edges of K_n, there's a monochromatic clique of size O(log n)" (Ramsey-style). This is true (Erdős), but proofs are non-constructive. No good explicit proof system known.

But "no good explicit proof" doesn't mean "no good proof at all" — and certainly doesn't mean lower bound against EF.

## Honest blocker

I can write candidate hard tautologies all day. The problem is *proving* they require large EF proofs. EF can simulate so much — including, e.g., the inductive argument behind Ramsey's theorem (in suitable form). Without a deep new technique, no progress.

**Verdict**: Thread E confirms what's known — NP ≠ coNP via EF lower bounds is currently inaccessible. The barrier here is essentially the same naturalness barrier as in Thread B, transposed to proof complexity.
