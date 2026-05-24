# Thread G: A Kolmogorov-complexity / Levin-style attempt

**Idea**: Use time-bounded Kolmogorov complexity to construct an explicit hard function in NP.

## Setup

Let Kt(x) denote Levin's complexity: Kt(x) = min { |p| + log t : U(p) outputs x in t steps }.

Define the language: L_Kt = { (x, s) : Kt(x) ≤ s }.

Properties:
- L_Kt ∈ EXP (we can decide it by enumerating short programs and simulating).
- L_Kt is "hard" in a precise sense: it's complete for some level of the polynomial hierarchy (under certain reductions).
- L_Kt is *not* obviously in NP (deciding "no program ≤ s outputs x in t steps" is a coNP-type statement).

Variant: L_MKtP, the **Minimum Kt Problem**: given x and s, is Kt(x) ≤ s?

Hirahara-Santhanam style: MKtP ∈ P would imply explicit hard functions in EXP, which would imply circuit lower bounds and partial breakthroughs.

## Attempted argument

**Claim** (aspirational): If P = NP, then MKtP ∈ P.

Sketch: If P = NP, the existential statement "∃ program p of length ≤ s such that U(p) = x in time t" is in NP (the program is the witness, and we can verify U(p) runs in time t and outputs x by simulation). So MKtP ∈ NP. By assumption, NP = P, so MKtP ∈ P. ✓

OK so P = NP ⇒ MKtP ∈ P.

**Now**: if MKtP ∈ P, we can find Kt-minimal programs in poly time. So for any function f computable in time 2^O(n), we can decide whether f's truth table T_f has small Kt (i.e., is "compressible"). 

By a counting argument, most functions have Kt close to 2^n (incompressible). A poly-time MKtP algorithm finds the compressible ones — i.e., lets us *certify* incompressibility (= hardness) for explicit functions.

By Kabanets-Cai: this lets us derandomize BPP and obtain other circuit lower bounds. In particular: EXP ⊄ P/poly.

So **P = NP ⇒ EXP ⊄ P/poly**.

Now I want to derive a contradiction. EXP ⊄ P/poly is not currently a theorem (it's open!), but if it followed from P = NP, that wouldn't be a contradiction — it would just be a *conditional implication*.

**Reality check**: P = NP would imply EXP ⊄ P/poly. That's actually a known implication (or close to one — let me think). Karp-Lipton says: if NP ⊆ P/poly then PH ⊆ Σ_2^p. So NP ⊄ P/poly is needed if PH doesn't collapse.

We have NEXP ⊄ P/poly is open too. But IKW (Impagliazzo-Kabanets-Wigderson): NEXP ⊆ P/poly iff NEXP = MA. So either NEXP ⊄ P/poly or NEXP = MA.

The chain: P = NP ⇒ MKtP ∈ P ⇒ explicit hard functions in EXP ⇒ EXP ⊄ P/poly. This is consistent with the world; it doesn't yield a contradiction.

To contradict, I'd need: P = NP ⇒ [something that's *known to be false*]. The current world doesn't have such a known-false consequence of P = NP.

(If we had a proof that EXP ⊆ P/poly, then P = NP ⇒ EXP ⊄ P/poly would be a contradiction. But we don't — and most believe EXP ⊄ P/poly anyway.)

**Verdict**: Kolmogorov-style approach gives clean *implications* but no contradiction. Dead end at the same wall: no consequence of P = NP is yet known to be false.

## Reframe: "what would a contradiction look like?"

For P ≠ NP, we need to derive contradiction from P = NP. The only known unconditional theorems that *could* serve as the contradicted statement are:
- Time hierarchy: TIME(f) ⊊ TIME(g) for g super-poly-bigger than f. But P = NP doesn't violate this.
- Space hierarchy: similar.
- PSPACE = IP, MIP = NEXP: P = NP would imply collapses, but those collapses aren't ruled out.
- NL ⊊ PSPACE: known. Doesn't contradict P = NP.
- TQBF requires Ω(n) space (savitch's reverse): doesn't help.

The depressing fact: we have very few unconditional separations to leverage. The major ones (time hierarchy, PSPACE = IP, NEXP ⊄ ACC⁰) don't form a chain that contradicts P = NP.

This is the deepest reason P vs NP is hard: there's no known theorem that P = NP would *visibly contradict*.
