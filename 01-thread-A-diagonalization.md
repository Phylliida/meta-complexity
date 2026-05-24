# Thread A: Diagonalization against NP — watching it die

**Goal**: try to diagonalize a poly-time machine against all NP machines, see exactly where Baker–Gill–Solovay bites.

## Attempt A1: direct diagonalization

The time hierarchy theorem gives us TIME(f) ⊊ TIME(g) when g super-polynomially dominates f log f. Standard proof: construct a machine M that, on input ⟨i, x⟩, simulates the i-th machine M_i on x for f(|x|) steps and flips the answer. Then L(M) ∈ TIME(g) but L(M) ∉ TIME(f).

**Trying to adapt to NP**: enumerate poly-time DTMs M_1, M_2, …. Build L such that L ∈ NP but L ∉ ∪_k TIME(n^k).

Issue: to define L "by flipping M_i", I need to run M_i in *some* time bound. If I run M_i for n^{f(i)} steps and flip, the resulting language is in DTIME(n^{f(i)})-ish but is it in NP? Verifier needs to verify membership — but the diagonal definition has no obvious short certificate.

**This is where it dies**: an NP language is defined by a *verifier*, not by a *flipper*. Diagonalization gives me a language outside P, but I have no reason to believe my flipped language is in NP. If I tried to use a nondeterministic flipper, the resulting language would land in NTIME(big), not in P-via-some-fixed-poly.

**Where BGS bites**: relativization. The diagonalization proof of the time hierarchy *relativizes*. So whatever I prove this way holds with any oracle, contradicting BGS's P^A = NP^A oracle.

Concrete localization: my proof would never use the "structure" of SAT — it would treat NP machines as black boxes you can simulate. BGS's PSPACE-complete oracle A makes P^A = NP^A precisely because both classes can solve any TQBF query in one oracle step; my black-box simulator can't distinguish them.

**Verdict**: dead. As expected. Filing this.

## Attempt A2: "delayed diagonalization" with NP-specific structure

Maybe I can encode the verifier structure into the diagonal. Define L = { ⟨i, x, 1^t⟩ : M_i (interpreted as NP verifier) accepts x using some witness of length ≤ t, AND the i-th DTM doesn't accept ⟨i, x, 1^t⟩ within t steps }.

The "AND the i-th DTM doesn't accept" clause is the diagonalization. The first clause is the NP-membership predicate.

Is L ∈ NP? The verifier needs to (a) check the NP-verifier-side acceptance with a witness, (b) check the negation of DTM-side acceptance within t steps. Part (b) is coNP-like — needs to verify *no* accepting path of M_i exists, but M_i is deterministic so this is just simulating it for t steps. OK so the verifier can do this in poly(|x|, t). ✓

Is L not in P? Suppose L = L(M_j) for poly-time M_j. Take x and t large. Either M_j accepts ⟨j, x, 1^t⟩ or not.
- If M_j accepts: then by construction of L, we need the j-th DTM (= M_j) to not accept ⟨j, x, 1^t⟩. Contradiction.
- If M_j rejects: then L doesn't contain ⟨j, x, 1^t⟩. But ⟨j, x, 1^t⟩ ∈ L iff (NP-side accepts) AND (DTM-side doesn't accept). The DTM-side doesn't accept (M_j rejects). So we need the NP-side to also not accept. That is, we need to *choose* the NP-verifier interpretation so that ⟨j, x, 1^t⟩ has no witness. 

The problem: I tied "is L in NP" to "the i-th verifier accepts." If I'm using *the same enumeration* for both sides, then the language is self-referential in a way that lets it escape. But have I really shown L ∉ P? No — I've shown L isn't the language of any *specific verifier-as-DTM*, but P-machines aren't the same as the enumeration of verifiers. I need to enumerate *all* P-machines, not all verifiers, on the diagonalization side.

Let me redo: enumerate DTMs D_1, D_2, … and NP-verifiers V_1, V_2, …. Define
  L = { ⟨i, x, 1^t⟩ : V_i accepts x with some witness ≤ t  AND  D_i rejects ⟨i, x, 1^t⟩ within t steps }.

L ∈ NP via verifier: input ⟨i, x, 1^t⟩, witness w. Check V_i(x, w) accepts in time t, then simulate D_i for t steps and reject if D_i accepts. ✓

L = L(D_j)? Pick large x, large t. Suppose D_j decides L. Then D_j(⟨j, x, 1^t⟩) = [⟨j, x, 1^t⟩ ∈ L]. RHS requires "D_j rejects" so RHS = 1 requires D_j(…)=0. So D_j(…)=1 ⇒ contradiction. So D_j(…)=0. Then ⟨j, x, 1^t⟩ ∉ L, which means (V_j has no witness for x) OR (D_j accepts) — and D_j rejects, so V_j has no witness for x.

This last line is bad: I've only shown that for D_j to decide L correctly, *whenever D_j rejects ⟨j, x, 1^t⟩*, V_j must also reject x. I.e., the languages L(V_j) and L(D_j ∘ pad) must agree on rejections. This is NOT a contradiction — it just constrains D_j to mimic V_j on a slice. It's quite possible for D_j to mimic V_j (V_j could be in P).

**Where this dies**: the diagonal only "bites" when D_j is supposed to decide an NP-hard language but is forced to be wrong. Here the constraint is satisfiable (D_j ≡ V_j on the right slice). Diagonalization needs the diagonal language to *fight* the machine — but NP machines have a "yes-bias" (existence of witness) that lets the diagonal collapse harmlessly.

This is a clearer view of the BGS phenomenon: diagonalization needs *exchangeability* between simulation and decision, and verifier-style classes break it.

**Verdict**: dead again. Two confirmed obstructions to elementary diagonalization. Moving on.
