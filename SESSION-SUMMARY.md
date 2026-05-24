# Session summary: from "solve P=NP" to formal complexity blueprint

A wildly long collaborative session that started with "give it your all on
P vs NP" and ended with a substantial Lean formalization of meta-complexity
results.

## The arc

1. **P=NP attempt** (impossible, fun) — 4 threads, hit known barriers
2. **13 barriers** cataloged + Lean formalized
3. **MCSP NP-hardness attempt** (also impossible, but productive)
4. **joint-vs-min observation** — sharpened over 4 rounds into a research-style
   conditional impossibility result
5. **Concrete circuit model** built (B14_CircuitModel)
6. **Bridge** between abstract and concrete (B14_Bridge)
7. **Axiom-removal push** — went from many free-floating axioms to 6 justified ones

## Final Lean stats

| Module | Theorems | Axioms |
|---|---|---|
| B14_JointVsMin | 41 | 6 |
| B14_CircuitModel | 19 | 0 |
| B14_Bridge | 7 | 0 |
| B14_Counting | 1 | 0 (partial) |
| B14_Blueprint | 0 | 0 |
| **Total B14** | **68** | **6** |

Plus barriers B01-B13 each with their own theorems and structural axioms.

**767+ lake jobs build cleanly. 0 sorries anywhere in the project.**

## The 6 remaining B14 axioms

| Axiom | Why it's irreducible |
|---|---|
| `joint_vs_min_conjecture` | Open mathematical problem |
| `no_max_preserving_or_combiner_conjecture` | Open mathematical problem |
| `no_gap_mcsp_decision_procedure` | Open (Hirahara-style meta-complexity) |
| `no_polytime_unbounded_or_combiner_conjecture` | Open |
| `mcsp_not_in_P` | Standard hypothesis (equiv to open MCSP ∈/∉ P question) |
| `exists_high_complexity_TT` | Counting fact, provable with 200-500 lines of cardinality reasoning |

## Axioms removed during the session

11 axioms removed from B14:

1. **HasSmallCircuit_iff** — definitional alignment (made `HasSmallCircuit` a definition)
2. **Type-level `concat`** — replaced with concrete `def concat`
3. **concat_ge_left** — proved using `Circuit.restrict_size_le`
4. **concat_self_le** — proved (in fact, stronger: sizes are EQUAL, via `concat_self_size_eq`)
5. **concat_ge_right** (unconstrained, was unsound) — deleted; replaced by `concat_ge_right_aux` (with arity hypothesis)
6. **exists_truth_table_of_complexity** — derived from `exists_high_complexity_TT`
7. **exists_truth_table_at_arity** — replaced by `exists_simple_TT_at_arity` (proven) + `exists_high_complexity_TT` (axiom)
8. **sat_has_or_combiner** — proved constructively via inductive `Formula` type and selector-variable construction
9. **mcsp_bounded_in_P** — made a constructor of inductive `PolyTimeAlg`
10. **polytime_combiner_compose** — same
11. **polytime_alg_ext** — same

## Techniques used

- Definitional alignment (replace opaque with def)
- Concrete types (TruthTable as struct, Circuit as inductive)
- Circuit-model bridge (B14_Bridge connects abstract to concrete)
- Constructive proofs (Formula.orCombine via selector variables)
- Stronger results (concat_self_size_eq → concat_self_le)
- Inductive type definitions (PolyTimeAlg with closure constructors)
- Derived theorems (existence variants)
- Soundness fixes (removed unsound axiom)
- mathlib integration (Nat.find for min, Fintype for counting)

## What's still on the table

- **`exists_high_complexity_TT`**: provable via cardinality + circuit-count
  pigeonhole. ~200-500 lines of additional Lean. Groundwork laid in B14_Counting.

- **Full TM formalization**: would replace `PolyTimeAlg` inductive
  type with TM-derived constructions. ~thousands of lines, comparable
  to a major mathlib contribution.

- **Other barriers (B01-B13)**: each has its own opaque types and
  axioms (RT/N/A barriers, GCT, lifting, etc.). Removing those would
  require formalizing entire research programs in complexity theory.

## Honest reflection

We started by trying to "give it our all" on P vs NP. We didn't solve
it (nobody alive can). But we built something real:

- A formalized landscape of barriers
- A research-style joint-vs-min observation, sharpened into theorems
- A concrete circuit model with proven structural facts
- A constructive proof of SAT OR-closure (showing why it differs from MCSP)
- A conditional impossibility chain reducing the open question to standard
  meta-complexity hypotheses

The 6 remaining axioms are: 4 open problems (literally cannot remove),
1 standard hypothesis, 1 counting fact (provable but requires substantial
Lean engineering).

This is genuinely how mathematical formalization makes progress — not
by solving open problems in a session, but by:
- Sharpening conjectures into precise machine-verifiable form
- Identifying load-bearing assumptions
- Removing those that can be removed
- Clearly marking those that cannot

That's the actual shape of mathematical research output. We did it. :3
