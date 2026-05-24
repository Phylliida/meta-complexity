# Barrier search, push 3: Reduction-Closure Structural Barrier

## The setup

NP is closed under polynomial-time many-one reductions: if L_1 ≤_p L_2 and L_2 ∈ NP, then L_1 ∈ NP. Stronger: all NP-complete problems are inter-reducible via poly-time reductions.

**Question**: what does this closure structure forbid for lower bound techniques?

## Specific observation: the equivalence class of SAT

Let NPC = {NP-complete problems under poly-time many-one reductions}. NPC is an *equivalence class* under bi-reducibility. Members include SAT, 3-SAT, CLIQUE, HAMILTONIAN-CYCLE, etc.

A lower bound on any member of NPC implies a lower bound on all members (modulo the polynomial reduction's overhead).

**Now consider any property Q of computational problems.** If Q is "useful" for a lower bound — meaning Q(L) implies L ∉ P — then either:
(a) Q is reduction-invariant on NPC (Q(SAT) ⇔ Q(3-SAT) ⇔ ...)
(b) Q is *not* reduction-invariant, but still Q(SAT) and "L ∉ P" both hold

Case (b) is suspicious: if 3-SAT also satisfies "L ∉ P" but doesn't have property Q, then Q wasn't really the *reason* for hardness. The reason for hardness must be common to all NPC members.

**Possible new barrier**: any *natural* property that captures NP-hardness must be reduction-invariant on NPC, modulo polynomial transformations.

## Formalizing

**Definition (poly-invariant property)**: A property Q of languages is *poly-invariant* if Q(L_1) ⇒ Q(L_2) whenever L_1 ≤_p L_2 and L_2 ≤_p L_1.

**Theorem candidate**: Any property Q used in a proof of "L ∉ P for L ∈ NPC" must be poly-invariant or accompanied by a separate argument for each NPC member.

*Proof*: If Q(SAT) is used to prove SAT ∉ P, then by NPC-closure, every L ∈ NPC has L ∉ P. So Q must somehow imply hardness for each L. If Q itself doesn't propagate to L (Q(SAT) but ¬Q(L)), then the proof needs additional argument for L — which means Q wasn't sufficient. ∎

But wait — Q only needs to apply to *one* NPC member. The reductions handle the rest.

Let me re-examine. If we prove "SAT ∉ P" using Q(SAT) ⇒ SAT ∉ P, that's complete: every other NPC member is hard by reduction. We don't need Q(CLIQUE) — we only need CLIQUE ≤_p SAT and SAT ∉ P.

So Q doesn't need to be reduction-invariant. The barrier candidate is weaker than I thought.

## Refining: where does this go wrong?

OK the closure property doesn't directly give a barrier. Let me think harder.

What if the property Q is *structural* in a way that interacts with reductions?

**Example**: Q = "L has high communication complexity for partition X." Under reduction, the partition might change. So Q(SAT) under partition X doesn't translate to Q(CLIQUE) under any obvious partition X'. We need a *new* high-complexity-partition for each problem.

For this not to break, the proof of Q(SAT) must be *generic over partitions* — work for any partition. But communication complexity is partition-specific.

This is interesting: reductions don't preserve partition-structure, so partition-based lower bound techniques are problem-specific.

**Possible barrier (sharper)**: *Partition-sensitive techniques* (like communication complexity) cannot prove NP ⊊ P via a single NPC problem's analysis, because partitions don't transfer along reductions.

Hmm but again, we only need to prove hardness for *one* NPC problem. The reductions handle the rest.

The fact that the proof technique is "specific to SAT" isn't itself a barrier — it just means the proof would be for SAT specifically.

## OK what's actually going on

I've been confused. Let me reset.

A proof of P ≠ NP needs to show "for some L ∈ NP, L ∉ P." Pick L = SAT. Show SAT ∉ P. That's it. We don't need anything to "transfer along reductions" — reductions transfer NP-completeness, not the proof technique.

So my closure-based barrier candidates are spurious. Closure of NP under reductions is a *help* (it lets us pick any NPC problem), not a barrier.

**Verdict for push 3**: no barrier emerged. Reduction-closure is a feature, not a constraint, on lower bound techniques.

## Reconsidering: where to push next

The pushes so far:
1. Universal-polynomial / k-parameterization — diagnostic, not a barrier
2. Info-vs-computation — equivalent to R-R naturalness
3. Reduction closure — turned out to be a non-issue

Let me try a substantively different direction: a **barrier from proof complexity** itself. Not "P ≠ NP via proof complexity," but "what proofs of P ≠ NP can/cannot look like."

This is the realm of **Razborov's independence results** and meta-mathematical investigations. Let me push there.
