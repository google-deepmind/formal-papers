module

public import PaperLib.Computability.Complexity.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical Vertex Cover, $\mathrm{NP}$-Completeness, and Restricted Graph Parameters

Formalizes the canonical Vertex Cover decision problem (`Computability.vertexCoverLanguage`) over
`SimpleGraph.FinGraph × ℕ` with the row-major adjacency-plus-unary encoding
`Computability.encodeIndependentSet`, proves the Gallai complement equivalence with
`Computability.independentSetLanguage`, establishes bidirectional polynomial-time Karp reductions
between Vertex Cover and Independent Set (`Computability.vertexCoverToIndependentSet`,
`Computability.independentSetToVertexCover`) yielding $\mathrm{NP}$ membership and unconditional
$\mathrm{NP}$-completeness (`Computability.vertexCoverLanguage_inNP`,
`Computability.vertexCoverLanguage_isNPComplete`), and develops reusable subtype-encoding and
Karp-transfer infrastructure (`Computability.RestrictedGraphParam`,
`Computability.encodeRestrictedGraphParam`, `Computability.restrictGraphLanguage`) for
graph-class-restricted parameterized decision problems under standard Lean axioms.

## Main declarations

- **Vertex Cover language & Gallai complement duality**:
  `Computability.vertexCoverLanguage`,
  `Computability.mem_vertexCoverLanguage_iff_vertexCoverNum_le`,
  `Computability.mem_vertexCoverLanguage_iff_independentSet`,
  `Computability.mem_independentSetLanguage_iff_vertexCover`, `Computability.yesWitnessVertexCover`,
  `Computability.noWitnessVertexCover`, `Computability.exists_mem_and_not_mem_vertexCoverLanguage`.
- **Complement Karp reductions, $\mathrm{NP}$ membership, & $\mathrm{NP}$-completeness**:
  `Computability.vertexCoverToIndependentSet`, `Computability.independentSetToVertexCover`,
  `Computability.polyTimeManyOneReducible_vertexCover_independentSet`,
  `Computability.polyTimeManyOneReducible_independentSet_vertexCover`,
  `Computability.vertexCoverLanguage_inNP`,
  `Computability.polyTimeManyOneReducible_threeSAT_vertexCover`,
  `Computability.vertexCoverLanguage_isNPHard`, `Computability.vertexCoverLanguage_isNPComplete`,
  `Computability.inP_vertexCoverLanguage_iff_eq`.
- **Restricted graph-parameter subtype infrastructure**: `Computability.RestrictedGraphParam`,
  `Computability.encodeRestrictedGraphParam`, `Computability.encodeRestrictedGraphParam_injective`,
  `Computability.computableInPolyTime_subtypeVal_restrictedGraphParam`,
  `Computability.restrictGraphLanguage`, `Computability.InP.restrictGraphLanguage`,
  `Computability.InNP.restrictGraphLanguage`, `Computability.RestrictedGraphParam.mapPred`.

## References

* Atílio Gomes Luiz, Francisco Anderson Silva Vieira, *Independent [k]-Roman Domination on
  Graphs*, arXiv:2406.11688 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Canonical Vertex Cover Language, Gallai Duality, and Witnesses -/

/-- The canonical Vertex Cover decision language: pairs `I = (⟨n, G⟩, ℓ)` such that `G` admits a
vertex cover `s : Finset (Fin n)` of cardinality at most `ℓ`. -/
def vertexCoverLanguage : Set (SimpleGraph.FinGraph × ℕ) :=
  {I | ∃ s : Finset (Fin I.1.1), I.1.2.IsVertexCover (s : Set (Fin I.1.1)) ∧ s.card ≤ I.2}

/-- Definitional unfolding of `Computability.vertexCoverLanguage`. -/
lemma vertexCoverLanguage_def :
    vertexCoverLanguage =
      {I : SimpleGraph.FinGraph × ℕ |
        ∃ s : Finset (Fin I.1.1), I.1.2.IsVertexCover (s : Set (Fin I.1.1)) ∧ s.card ≤ I.2} := rfl

/-- Membership characterization for `Computability.vertexCoverLanguage`. -/
@[simp, grind =]
lemma mem_vertexCoverLanguage_iff {I : SimpleGraph.FinGraph × ℕ} :
    I ∈ vertexCoverLanguage ↔
      ∃ s : Finset (Fin I.1.1), I.1.2.IsVertexCover (s : Set (Fin I.1.1)) ∧ s.card ≤ I.2 :=
  Iff.rfl

/-- Characterization of `vertexCoverLanguage` via `SimpleGraph.vertexCoverNum`: `I` belongs to
`vertexCoverLanguage` if and only if `I.1.2.vertexCoverNum ≤ (I.2 : ℕ∞)`. -/
theorem mem_vertexCoverLanguage_iff_vertexCoverNum_le (I : SimpleGraph.FinGraph × ℕ) :
    I ∈ vertexCoverLanguage ↔ I.1.2.vertexCoverNum ≤ I.2 := by
  constructor
  · rintro ⟨s, hs_cov, hs_card⟩
    refine hs_cov.vertexCoverNum_le.trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hs_card
  · intro hle
    classical
    obtain ⟨s, hs_enc, hs_cov⟩ := I.1.2.vertexCoverNum_exists
    refine ⟨s.toFinset, ?_, ?_⟩
    · simpa only [Set.coe_toFinset] using hs_cov
    · have hcard : ((s.toFinset.card : ℕ) : ℕ∞) ≤ (I.2 : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hs_enc]
        exact hle
      exact Nat.cast_le.mp hcard

/-- Every edgeless graph `⟨n, ⊥⟩` admits the empty vertex cover for every threshold `ℓ`. -/
theorem bot_mem_vertexCoverLanguage (n ℓ : ℕ) :
    ((⟨n, ⊥⟩ : SimpleGraph.FinGraph), ℓ) ∈ vertexCoverLanguage :=
  ⟨∅, by simp, Nat.zero_le ℓ⟩

/-- Whenever the vertex count `I.1.1` is at most the budget `I.2`, the full vertex set witnesses
`I ∈ vertexCoverLanguage`. -/
theorem univ_mem_vertexCoverLanguage_of_le {I : SimpleGraph.FinGraph × ℕ} (hle : I.1.1 ≤ I.2) :
    I ∈ vertexCoverLanguage :=
  ⟨Finset.univ, by simp, by simpa using hle⟩

/-- **Gallai Complement Equivalence**: `I = (⟨n, G⟩, ℓ)` belongs to `vertexCoverLanguage` if and
only if either `n ≤ ℓ` or `(⟨n, G⟩, n - ℓ)` belongs to `independentSetLanguage`. -/
theorem mem_vertexCoverLanguage_iff_independentSet (I : SimpleGraph.FinGraph × ℕ) :
    I ∈ vertexCoverLanguage ↔ I.1.1 ≤ I.2 ∨ (I.1, I.1.1 - I.2) ∈ independentSetLanguage := by
  constructor
  · rintro ⟨s, hs_cov, hs_card⟩
    by_cases hle : I.1.1 ≤ I.2
    · exact Or.inl hle
    · right
      rw [mem_independentSetLanguage_iff_exists_isIndepSet_le]
      dsimp only
      refine ⟨sᶜ, ?_, ?_⟩
      · rw [Finset.coe_compl]
        exact I.1.2.isIndepSet_compl_iff_isVertexCover.mpr hs_cov
      · rw [Finset.card_compl, Fintype.card_fin]
        omega
  · rintro (hle | hind)
    · exact univ_mem_vertexCoverLanguage_of_le hle
    · rw [mem_independentSetLanguage_iff] at hind
      dsimp only at hind
      obtain ⟨t, ht⟩ := hind
      refine ⟨tᶜ, ?_, ?_⟩
      · rw [Finset.coe_compl]
        exact I.1.2.isVertexCover_compl.mpr ht.isIndepSet
      · rw [Finset.card_compl, Fintype.card_fin, ht.card_eq]
        omega

/-- Dual Gallai equivalence for `independentSetLanguage`: `I = (⟨n, G⟩, k)` belongs to
`independentSetLanguage` if and only if `k ≤ n` and `(⟨n, G⟩, n - k)` belongs to
`vertexCoverLanguage`. -/
theorem mem_independentSetLanguage_iff_vertexCover (I : SimpleGraph.FinGraph × ℕ) :
    I ∈ independentSetLanguage ↔ I.2 ≤ I.1.1 ∧ (I.1, I.1.1 - I.2) ∈ vertexCoverLanguage := by
  constructor
  · rintro ⟨t, ht⟩
    have hle : I.2 ≤ I.1.1 := by
      rw [← ht.card_eq]
      simpa using Finset.card_le_univ t
    refine ⟨hle, tᶜ, ?_, ?_⟩
    · rw [Finset.coe_compl]
      exact I.1.2.isVertexCover_compl.mpr ht.isIndepSet
    · dsimp only
      rw [Finset.card_compl, Fintype.card_fin, ht.card_eq]
  · rintro ⟨hle, s, hs_cov, hs_card⟩
    dsimp only at hs_cov hs_card
    rw [mem_independentSetLanguage_iff_exists_isIndepSet_le]
    refine ⟨sᶜ, ?_, ?_⟩
    · rw [Finset.coe_compl]
      exact I.1.2.isIndepSet_compl_iff_isVertexCover.mpr hs_cov
    · rw [Finset.card_compl, Fintype.card_fin]
      omega

/-- Concrete positive Vertex Cover witness: the complete graph $K_2 = \langle 2, \top \rangle$ with
budget `ℓ = 1` (covered by `{0}`). -/
def yesWitnessVertexCover : SimpleGraph.FinGraph × ℕ := (⟨2, ⊤⟩, 1)

/-- Definitional unfolding of `Computability.yesWitnessVertexCover`. -/
lemma yesWitnessVertexCover_def : yesWitnessVertexCover = ((⟨2, ⊤⟩ : SimpleGraph.FinGraph), 1) :=
  rfl

/-- Concrete negative Vertex Cover witness: the complete graph $K_2 = \langle 2, \top \rangle$ with
budget `ℓ = 0`. -/
def noWitnessVertexCover : SimpleGraph.FinGraph × ℕ := (⟨2, ⊤⟩, 0)

/-- Definitional unfolding of `Computability.noWitnessVertexCover`. -/
lemma noWitnessVertexCover_def : noWitnessVertexCover = ((⟨2, ⊤⟩ : SimpleGraph.FinGraph), 0) :=
  rfl

/-- `(⟨2, ⊤⟩, 1)` belongs to `vertexCoverLanguage`. -/
theorem yesWitnessVertexCover_mem : ((⟨2, ⊤⟩ : SimpleGraph.FinGraph), 1) ∈ vertexCoverLanguage := by
  rw [mem_vertexCoverLanguage_iff_vertexCoverNum_le]
  change (SimpleGraph.completeGraph (Fin 2)).vertexCoverNum ≤ 1
  rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  decide

/-- `(⟨2, ⊤⟩, 0)` does not belong to `vertexCoverLanguage`. -/
theorem noWitnessVertexCover_not_mem :
    ((⟨2, ⊤⟩ : SimpleGraph.FinGraph), 0) ∉ vertexCoverLanguage := by
  rw [mem_vertexCoverLanguage_iff_vertexCoverNum_le]
  change ¬ (SimpleGraph.completeGraph (Fin 2)).vertexCoverNum ≤ 0
  rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  decide

/-- Non-vacuity: `vertexCoverLanguage` contains concrete yes- and no-instances. -/
theorem exists_mem_and_not_mem_vertexCoverLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph × ℕ,
      I₁ ∈ vertexCoverLanguage ∧ I₂ ∉ vertexCoverLanguage :=
  ⟨yesWitnessVertexCover, noWitnessVertexCover,
    yesWitnessVertexCover_mem, noWitnessVertexCover_not_mem⟩

/-! ### Section 2: Bidirectional Karp Reductions, $\mathrm{NP}$ Membership, and Completeness -/

/-- Polynomial-time complement reduction from `vertexCoverLanguage` to `independentSetLanguage`:
maps `(G, ℓ)` to `(⟨0, ⊥⟩, 0)` when `G.1 ≤ ℓ` and to `(G, G.1 - ℓ)` otherwise. -/
def vertexCoverToIndependentSet (I : SimpleGraph.FinGraph × ℕ) : SimpleGraph.FinGraph × ℕ :=
  if I.1.1 ≤ I.2 then (⟨0, ⊥⟩, 0) else (I.1, I.1.1 - I.2)

/-- Definitional unfolding of `Computability.vertexCoverToIndependentSet`. -/
lemma vertexCoverToIndependentSet_def (I : SimpleGraph.FinGraph × ℕ) :
    vertexCoverToIndependentSet I =
      if I.1.1 ≤ I.2 then (⟨0, ⊥⟩, 0) else (I.1, I.1.1 - I.2) := rfl

/-- Exact soundness and completeness of `vertexCoverToIndependentSet`:
`vertexCoverToIndependentSet I ∈ independentSetLanguage` iff `I ∈ vertexCoverLanguage`. -/
theorem vertexCoverToIndependentSet_mem_iff (I : SimpleGraph.FinGraph × ℕ) :
    vertexCoverToIndependentSet I ∈ independentSetLanguage ↔ I ∈ vertexCoverLanguage := by
  rw [mem_vertexCoverLanguage_iff_independentSet, vertexCoverToIndependentSet_def]
  split_ifs with hle
  · exact iff_of_true (zero_mem_independentSetLanguage ⟨0, ⊥⟩) (Or.inl hle)
  · exact ⟨Or.inr, fun h ↦ h.resolve_left hle⟩

/-- `vertexCoverToIndependentSet` is computable in polynomial time under `encodeIndependentSet`. -/
theorem computableInPolyTime_vertexCoverToIndependentSet :
    ComputableInPolyTime encodeIndependentSet encodeIndependentSet vertexCoverToIndependentSet := by
  have hcond : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : SimpleGraph.FinGraph × ℕ ↦ decide (I.1.1 ≤ I.2)) :=
    (computableInPolyTime_numVertices_independentSet.prodMk
      computableInPolyTime_target_independentSet).comp computableInPolyTime_le_unary
  have hthen : ComputableInPolyTime encodeIndependentSet encodeIndependentSet
      (fun _ : SimpleGraph.FinGraph × ℕ ↦ ((⟨0, ⊥⟩ : SimpleGraph.FinGraph), 0)) :=
    computableInPolyTime_const encodeIndependentSet encodeIndependentSet (⟨0, ⊥⟩, 0)
  have helse : ComputableInPolyTime encodeIndependentSet encodeIndependentSet
      (fun I : SimpleGraph.FinGraph × ℕ ↦ (I.1, I.1.1 - I.2)) :=
    computableInPolyTime_graph_independentSet.prodMk
      ((computableInPolyTime_numVertices_independentSet.prodMk
        computableInPolyTime_target_independentSet).comp computableInPolyTime_sub_unary)
  exact (ComputableInPolyTime.ite hcond hthen helse).of_eq fun I ↦ by
    simp [vertexCoverToIndependentSet_def]

/-- Polynomial-time many-one (Karp) reduction from `vertexCoverLanguage` to
`independentSetLanguage`. -/
theorem polyTimeManyOneReducible_vertexCover_independentSet :
    PolyTimeManyOneReducible encodeIndependentSet encodeIndependentSet
      vertexCoverLanguage independentSetLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨vertexCoverToIndependentSet, computableInPolyTime_vertexCoverToIndependentSet,
      fun I ↦ (vertexCoverToIndependentSet_mem_iff I).symm⟩

/-- `vertexCoverLanguage` belongs to `InNP encodeIndependentSet`. -/
theorem vertexCoverLanguage_inNP : InNP encodeIndependentSet vertexCoverLanguage :=
  InNP.of_manyOneReducible polyTimeManyOneReducible_vertexCover_independentSet
    independentSetLanguage_inNP

/-- Polynomial-time complement reduction from `independentSetLanguage` to `vertexCoverLanguage`:
maps `(G, k)` to the fixed no-instance `(⟨2, ⊤⟩, 0)` when `G.1 < k` and to `(G, G.1 - k)`
otherwise. -/
def independentSetToVertexCover (I : SimpleGraph.FinGraph × ℕ) : SimpleGraph.FinGraph × ℕ :=
  if I.1.1 < I.2 then (⟨2, ⊤⟩, 0) else (I.1, I.1.1 - I.2)

/-- Definitional unfolding of `Computability.independentSetToVertexCover`. -/
lemma independentSetToVertexCover_def (I : SimpleGraph.FinGraph × ℕ) :
    independentSetToVertexCover I =
      if I.1.1 < I.2 then (⟨2, ⊤⟩, 0) else (I.1, I.1.1 - I.2) := rfl

/-- Exact soundness and completeness of `independentSetToVertexCover`:
`independentSetToVertexCover I ∈ vertexCoverLanguage` iff `I ∈ independentSetLanguage`. -/
theorem independentSetToVertexCover_mem_iff (I : SimpleGraph.FinGraph × ℕ) :
    independentSetToVertexCover I ∈ vertexCoverLanguage ↔ I ∈ independentSetLanguage := by
  rw [mem_independentSetLanguage_iff_vertexCover, independentSetToVertexCover_def]
  split_ifs with hlt
  · exact iff_of_false noWitnessVertexCover_not_mem fun ⟨hle, _⟩ ↦ (Nat.not_le.mpr hlt) hle
  · exact ⟨fun h ↦ ⟨Nat.not_lt.mp hlt, h⟩, And.right⟩

/-- `independentSetToVertexCover` is computable in polynomial time under `encodeIndependentSet`. -/
theorem computableInPolyTime_independentSetToVertexCover :
    ComputableInPolyTime encodeIndependentSet encodeIndependentSet independentSetToVertexCover := by
  have hcond : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I : SimpleGraph.FinGraph × ℕ ↦ decide (I.1.1 < I.2)) :=
    (computableInPolyTime_numVertices_independentSet.prodMk
      computableInPolyTime_target_independentSet).comp computableInPolyTime_lt_unary
  have hthen : ComputableInPolyTime encodeIndependentSet encodeIndependentSet
      (fun _ : SimpleGraph.FinGraph × ℕ ↦ ((⟨2, ⊤⟩ : SimpleGraph.FinGraph), 0)) :=
    computableInPolyTime_const encodeIndependentSet encodeIndependentSet (⟨2, ⊤⟩, 0)
  have helse : ComputableInPolyTime encodeIndependentSet encodeIndependentSet
      (fun I : SimpleGraph.FinGraph × ℕ ↦ (I.1, I.1.1 - I.2)) :=
    computableInPolyTime_graph_independentSet.prodMk
      ((computableInPolyTime_numVertices_independentSet.prodMk
        computableInPolyTime_target_independentSet).comp computableInPolyTime_sub_unary)
  exact (ComputableInPolyTime.ite hcond hthen helse).of_eq fun I ↦ by
    simp [independentSetToVertexCover_def]

/-- Polynomial-time many-one (Karp) reduction from `independentSetLanguage` to
`vertexCoverLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_vertexCover :
    PolyTimeManyOneReducible encodeIndependentSet encodeIndependentSet
      independentSetLanguage vertexCoverLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToVertexCover, computableInPolyTime_independentSetToVertexCover,
      fun I ↦ (independentSetToVertexCover_mem_iff I).symm⟩

/-- Polynomial-time many-one (Karp) reduction from `threeSATLanguage` to `vertexCoverLanguage`,
obtained by composing Karp's 3-SAT-to-Independent-Set reduction with Gallai complementation. -/
theorem polyTimeManyOneReducible_threeSAT_vertexCover :
    PolyTimeManyOneReducible encodeThreeSAT encodeIndependentSet
      threeSATLanguage vertexCoverLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_vertexCover

/-- **Karp's Theorem**: `vertexCoverLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeIndependentSet`. -/
theorem vertexCoverLanguage_isNPHard :
    IsNPHard encodeIndependentSet vertexCoverLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_vertexCover

/-- **Karp's Theorem**: `vertexCoverLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeIndependentSet`. -/
theorem vertexCoverLanguage_isNPComplete :
    IsNPComplete encodeIndependentSet vertexCoverLanguage :=
  IsNPComplete.of_threeSAT_reducible vertexCoverLanguage_inNP
    polyTimeManyOneReducible_threeSAT_vertexCover

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Vertex Cover**: `vertexCoverLanguage`
belongs to `InP encodeIndependentSet` if and only if `InP encodeIndependentSet` and
`InNP encodeIndependentSet` coincide on all decision languages over `SimpleGraph.FinGraph × ℕ`. -/
theorem inP_vertexCoverLanguage_iff_eq :
    InP encodeIndependentSet vertexCoverLanguage ↔
      {S : Set (SimpleGraph.FinGraph × ℕ) | InP encodeIndependentSet S} =
        {S : Set (SimpleGraph.FinGraph × ℕ) | InNP encodeIndependentSet S} :=
  vertexCoverLanguage_isNPComplete.inP_iff_eq

/-! ### Section 3: Restricted Graph-Parameter Subtypes, Encodings, and Complexity Transfer -/

/-- Carrier of graph-parameter instances `(G, k) : SimpleGraph.FinGraph × ℕ` whose underlying
finite simple graph `G` satisfies a structural predicate `P : SimpleGraph.FinGraph → Prop`. -/
abbrev RestrictedGraphParam (P : SimpleGraph.FinGraph → Prop) : Type :=
  {I : SimpleGraph.FinGraph × ℕ // P I.1}

/-- Induced bit-and-unary encoding on `RestrictedGraphParam P`, delegating directly to
`encodeIndependentSet` on the underlying `(G, k)` pair. -/
noncomputable def encodeRestrictedGraphParam (P : SimpleGraph.FinGraph → Prop) :
    RestrictedGraphParam P → List (Bool ⊕ Unit) :=
  fun x ↦ encodeIndependentSet x.val

/-- Definitional unfolding of `Computability.encodeRestrictedGraphParam`. -/
lemma encodeRestrictedGraphParam_def (P : SimpleGraph.FinGraph → Prop) :
    encodeRestrictedGraphParam P = fun x ↦ encodeIndependentSet x.val := rfl

/-- Evaluation of `Computability.encodeRestrictedGraphParam`. -/
@[simp, grind =]
lemma encodeRestrictedGraphParam_apply (P : SimpleGraph.FinGraph → Prop)
    (x : RestrictedGraphParam P) :
    encodeRestrictedGraphParam P x = encodeIndependentSet x.val := rfl

/-- Encoding length of `encodeRestrictedGraphParam P x` equals `n^2 + k` for
`x = ⟨(⟨n, G⟩, k), _⟩`. -/
lemma length_encodeRestrictedGraphParam (P : SimpleGraph.FinGraph → Prop)
    (x : RestrictedGraphParam P) :
    (encodeRestrictedGraphParam P x).length = x.val.1.1 * x.val.1.1 + x.val.2 := by
  simp

/-- `encodeRestrictedGraphParam P` is injective for every graph predicate `P`. -/
theorem encodeRestrictedGraphParam_injective (P : SimpleGraph.FinGraph → Prop) :
    Function.Injective (encodeRestrictedGraphParam P) :=
  fun _ _ h ↦ Subtype.ext (encodeIndependentSet_injective h)

/-- Forgetting the structural proof via
`Subtype.val : RestrictedGraphParam P → SimpleGraph.FinGraph × ℕ` is computable in polynomial
time. -/
theorem computableInPolyTime_subtypeVal_restrictedGraphParam (P : SimpleGraph.FinGraph → Prop) :
    ComputableInPolyTime (encodeRestrictedGraphParam P) encodeIndependentSet Subtype.val :=
  (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode fun _ ↦ rfl

/-- Extracting the underlying finite graph `x.1.1 : SimpleGraph.FinGraph` from
`x : RestrictedGraphParam P` is computable in polynomial time. -/
theorem computableInPolyTime_graph_restrictedGraphParam (P : SimpleGraph.FinGraph → Prop) :
    ComputableInPolyTime (encodeRestrictedGraphParam P) SimpleGraph.encodeFinGraph
      (fun x ↦ x.val.1) :=
  (computableInPolyTime_subtypeVal_restrictedGraphParam P).comp
    computableInPolyTime_graph_independentSet

/-- Extracting the vertex count `x.1.1.1 : ℕ` in unary from `x : RestrictedGraphParam P` is
computable in polynomial time. -/
theorem computableInPolyTime_numVertices_restrictedGraphParam (P : SimpleGraph.FinGraph → Prop) :
    ComputableInPolyTime (encodeRestrictedGraphParam P) unaryUnit (fun x ↦ x.val.1.1) :=
  (computableInPolyTime_subtypeVal_restrictedGraphParam P).comp
    computableInPolyTime_numVertices_independentSet

/-- Extracting the integer parameter `x.1.2 : ℕ` in unary from `x : RestrictedGraphParam P` is
computable in polynomial time. -/
theorem computableInPolyTime_target_restrictedGraphParam (P : SimpleGraph.FinGraph → Prop) :
    ComputableInPolyTime (encodeRestrictedGraphParam P) unaryUnit (fun x ↦ x.val.2) :=
  (computableInPolyTime_subtypeVal_restrictedGraphParam P).comp
    computableInPolyTime_target_independentSet

/-- Restriction of a graph-parameter decision language `L : Set (SimpleGraph.FinGraph × ℕ)` to
instances whose graph satisfies `P`. -/
def restrictGraphLanguage (P : SimpleGraph.FinGraph → Prop)
    (L : Set (SimpleGraph.FinGraph × ℕ)) : Set (RestrictedGraphParam P) :=
  {x | x.val ∈ L}

/-- Definitional unfolding of `Computability.restrictGraphLanguage`. -/
lemma restrictGraphLanguage_def (P : SimpleGraph.FinGraph → Prop)
    (L : Set (SimpleGraph.FinGraph × ℕ)) :
    restrictGraphLanguage P L = {x : RestrictedGraphParam P | x.val ∈ L} := rfl

/-- Membership characterization for `Computability.restrictGraphLanguage`. -/
@[simp, grind =]
lemma mem_restrictGraphLanguage_iff {P : SimpleGraph.FinGraph → Prop}
    {L : Set (SimpleGraph.FinGraph × ℕ)} {x : RestrictedGraphParam P} :
    x ∈ restrictGraphLanguage P L ↔ x.val ∈ L := Iff.rfl

/-- Every restricted graph-parameter language `restrictGraphLanguage P L` polynomial-time many-one
reduces to the unrestricted language `L` via `Subtype.val`. -/
theorem polyTimeManyOneReducible_restrictGraphLanguage {P : SimpleGraph.FinGraph → Prop}
    (L : Set (SimpleGraph.FinGraph × ℕ)) :
    PolyTimeManyOneReducible (encodeRestrictedGraphParam P) encodeIndependentSet
      (restrictGraphLanguage P L) L :=
  polyTimeManyOneReducible_iff.mpr
    ⟨Subtype.val, computableInPolyTime_subtypeVal_restrictedGraphParam P, fun _ ↦ Iff.rfl⟩

/-- Restricting a polynomial-time decidable graph-parameter language to any graph subclass `P`
remains in `InP`. -/
theorem InP.restrictGraphLanguage {P : SimpleGraph.FinGraph → Prop}
    {L : Set (SimpleGraph.FinGraph × ℕ)} (hL : InP encodeIndependentSet L) :
    InP (encodeRestrictedGraphParam P) (Computability.restrictGraphLanguage P L) :=
  InP.of_manyOneReducible (polyTimeManyOneReducible_restrictGraphLanguage L) hL

/-- Restricting an $\mathrm{NP}$ graph-parameter language to any graph subclass `P` remains in
`InNP`. -/
theorem InNP.restrictGraphLanguage {P : SimpleGraph.FinGraph → Prop}
    {L : Set (SimpleGraph.FinGraph × ℕ)} (hL : InNP encodeIndependentSet L) :
    InNP (encodeRestrictedGraphParam P) (Computability.restrictGraphLanguage P L) :=
  InNP.of_manyOneReducible (polyTimeManyOneReducible_restrictGraphLanguage L) hL

/-- Covariant inclusion between restricted graph-parameter subtypes induced by a graph-class
implication `∀ G, P G → Q G`. -/
def RestrictedGraphParam.mapPred {P Q : SimpleGraph.FinGraph → Prop}
    (hPQ : ∀ G, P G → Q G) (x : RestrictedGraphParam P) : RestrictedGraphParam Q :=
  ⟨x.val, hPQ x.val.1 x.property⟩

/-- Definitional unfolding of `Computability.RestrictedGraphParam.mapPred`. -/
lemma RestrictedGraphParam.mapPred_def {P Q : SimpleGraph.FinGraph → Prop}
    (hPQ : ∀ G, P G → Q G) (x : RestrictedGraphParam P) :
    RestrictedGraphParam.mapPred hPQ x = ⟨x.val, hPQ x.val.1 x.property⟩ := rfl

/-- Underlying instance projection of `Computability.RestrictedGraphParam.mapPred`. -/
@[simp, grind =]
lemma RestrictedGraphParam.coe_mapPred {P Q : SimpleGraph.FinGraph → Prop}
    (hPQ : ∀ G, P G → Q G) (x : RestrictedGraphParam P) :
    (RestrictedGraphParam.mapPred hPQ x).val = x.val := rfl

/-- Covariant inclusion `RestrictedGraphParam.mapPred hPQ` is computable in polynomial time. -/
theorem computableInPolyTime_mapPred_restrictedGraphParam {P Q : SimpleGraph.FinGraph → Prop}
    (hPQ : ∀ G, P G → Q G) :
    ComputableInPolyTime (encodeRestrictedGraphParam P) (encodeRestrictedGraphParam Q)
      (RestrictedGraphParam.mapPred hPQ) :=
  (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode fun _ ↦ rfl

/-- Monotonicity of Karp reducibility across graph-subclass inclusions `P → Q`. -/
theorem polyTimeManyOneReducible_restrictGraphLanguage_of_imp {P Q : SimpleGraph.FinGraph → Prop}
    (hPQ : ∀ G, P G → Q G) (L : Set (SimpleGraph.FinGraph × ℕ)) :
    PolyTimeManyOneReducible (encodeRestrictedGraphParam P) (encodeRestrictedGraphParam Q)
      (restrictGraphLanguage P L) (restrictGraphLanguage Q L) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨RestrictedGraphParam.mapPred hPQ, computableInPolyTime_mapPred_restrictedGraphParam hPQ,
      fun _ ↦ Iff.rfl⟩

end Computability
