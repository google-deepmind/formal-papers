module

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Hypergraph.PippengerSpencer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Edge-Coloring, Matchings, and Kahn's Chromatic Index Theorem for Multi-Hypergraphs

This module develops pair codegrees, matchings, matching partitions, exact rank-one edge coloring,
hypothesis-sharpness counterexamples, and **Kahn's asymptotic chromatic index theorem**
(`MultiHypergraph.kahn_chromaticIndex`) on `MultiHypergraph V E`:

1. **Codegrees, matchings, and matching partitions**: `MultiHypergraph.codegree`,
   `MultiHypergraph.IsMatching`, and `MultiHypergraph.IsMatchingPartition`, with symmetry, degree
   dominance, off-vertex vanishing, disjoint-union edge summation, and pigeonhole extraction of a
   large matching from any matching partition.
2. **Base cases under standard Lean axioms**:
   - Degree `≤ 1` (`MultiHypergraph.isMatching_edges_of_degree_le_one`,
     `MultiHypergraph.exists_isMatchingPartition_card_le_one_of_degree_le_one`).
   - Hyperedges of cardinality `1`
     (`MultiHypergraph.exists_isMatchingPartition_card_le_of_card_inc_le_one`),
     yielding an exact `D`-matching partition at small `D` when distinct-vertex codegrees vanish.
3. **Hypothesis-sharpness counterexamples**:
   - `MultiHypergraph.not_kahn_conclusion_without_nonempty_edges`: shows nonemptiness of every
     hyperedge cannot be omitted when `D = 0`.
   - `MultiHypergraph.regularCycleWitness` (`regularCycleWitness_no_small_matchingPartition`): shows
     the small-codegree `δ` hypothesis cannot be dropped, since $K_3$ has maximum degree `2`,
     pairwise codegree `1`, matching number `1`, and requires `3` matchings.
4. **Kahn's chromatic index theorem and matching corollaries**:
   - `MultiHypergraph.kahn_chromaticIndex`: universe-polymorphic theorem for multi-hypergraphs
     with nonempty edges of size `≤ s`, vertex degrees `≤ D`, and distinct-vertex codegrees
     `≤ δ D`, proved via uniformization/de-parallelization and Pippenger–Spencer edge coloring.
   - Consequences `MultiHypergraph.kahn_matching_mul_le` (valid for all `0 ≤ D`) and
     `MultiHypergraph.kahn_matching_card_ge` (for `0 < D`).

## Main declarations

* `MultiHypergraph.codegree`, `MultiHypergraph.IsMatching`, `MultiHypergraph.IsMatchingPartition`
* `MultiHypergraph.isMatching_edges_of_degree_le_one`,
  `MultiHypergraph.exists_isMatchingPartition_card_le_one_of_degree_le_one`,
  `MultiHypergraph.exists_isMatchingPartition_card_le_of_card_inc_le_one`
* `MultiHypergraph.not_kahn_conclusion_without_nonempty_edges`,
  `MultiHypergraph.regularCycleWitness_isMatching_card_le_one`,
  `MultiHypergraph.regularCycleWitness_card_ge_three_of_isMatchingPartition`,
  `MultiHypergraph.regularCycleWitness_no_small_matchingPartition`
* `MultiHypergraph.kahn_chromaticIndex`, `MultiHypergraph.kahn_matching_mul_le`,
  `MultiHypergraph.kahn_matching_card_ge`

## References

* Yeow Meng Chee, *A $G$-Invariant Erdős--Hanani Theorem with Applications to Optical Orthogonal
  and Constant-Weight Codes*, arXiv:2610.10973 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace MultiHypergraph

/-! ### Pair codegrees, matchings, and matching partitions -/

section CodegreeAndMatchings

variable {V E : Type*}

/-- The pair codegree of `u` and `v` in `H`: the number of hyperedge indices `e ∈ H.edges`
incident to both `u` and `v`, counted with multiplicity across parallel hyperedges. -/
@[expose] noncomputable def codegree (H : MultiHypergraph V E) (u v : V) : ℕ :=
  @Finset.card E
    (@Finset.filter E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e) (Classical.decPred _) H.edges)

/-- Definitional unfolding of `MultiHypergraph.codegree`. -/
lemma codegree_def (H : MultiHypergraph V E) (u v : V) :
    H.codegree u v =
      @Finset.card E
        (@Finset.filter E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e)
          (Classical.decPred _) H.edges) :=
  rfl

/-- Characterization of `H.codegree u v` as the cardinality of `H.incEdges u ∩ H.incEdges v`. -/
lemma codegree_eq_card_inter_incEdges [DecidableEq E] (H : MultiHypergraph V E) (u v : V) :
    H.codegree u v = #(H.incEdges u ∩ H.incEdges v) := by
  classical
  rw [codegree_def]
  congr 1
  ext e
  rw [@Finset.mem_filter E _ (Classical.decPred _), Finset.mem_inter,
    mem_incEdges_iff, mem_incEdges_iff]
  tauto

/-- Pair codegree is symmetric in its two vertex arguments. -/
lemma codegree_comm (H : MultiHypergraph V E) (u v : V) : H.codegree u v = H.codegree v u := by
  rw [codegree_def, codegree_def]
  congr 1
  ext e
  rw [@Finset.mem_filter E _ (Classical.decPred _),
    @Finset.mem_filter E _ (Classical.decPred _)]
  tauto

/-- Diagonal pair codegree `H.codegree v v` equals the vertex degree `H.degree v`. -/
@[simp, grind =] lemma codegree_self (H : MultiHypergraph V E) (v : V) :
    H.codegree v v = H.degree v := by
  rw [codegree_def, degree_def, incEdges_def]
  congr 1
  ext e
  rw [@Finset.mem_filter E _ (Classical.decPred _),
    @Finset.mem_filter E _ (Classical.decPred _)]
  tauto

/-- Pair codegree `H.codegree u v` is bounded above by `H.degree u`. -/
lemma codegree_le_degree_left (H : MultiHypergraph V E) (u v : V) :
    H.codegree u v ≤ H.degree u := by
  rw [codegree_def, degree_def, incEdges_def]
  apply Finset.card_le_card
  intro e he
  rw [@Finset.mem_filter E _ (Classical.decPred _)] at he ⊢
  exact ⟨he.1, he.2.1⟩

/-- Pair codegree `H.codegree u v` is bounded above by `H.degree v`. -/
lemma codegree_le_degree_right (H : MultiHypergraph V E) (u v : V) :
    H.codegree u v ≤ H.degree v := by
  rw [codegree_comm]
  exact H.codegree_le_degree_left v u

/-- Any pair with `u ∉ H.verts` has codegree `0`. -/
lemma codegree_eq_zero_of_notMem_left {H : MultiHypergraph V E} {u : V} (hu : u ∉ H.verts)
    (v : V) : H.codegree u v = 0 :=
  Nat.eq_zero_of_le_zero ((H.codegree_le_degree_left u v).trans_eq (H.degree_eq_zero_of_notMem hu))

/-- Any pair with `v ∉ H.verts` has codegree `0`. -/
lemma codegree_eq_zero_of_notMem_right {H : MultiHypergraph V E} (u : V) {v : V}
    (hv : v ∉ H.verts) : H.codegree u v = 0 := by
  rw [codegree_comm]
  exact codegree_eq_zero_of_notMem_left hv u

/-- Pair codegree is bounded above by `#H.edges`. -/
lemma codegree_le_card_edges (H : MultiHypergraph V E) (u v : V) :
    H.codegree u v ≤ #H.edges := by
  rw [codegree_def]
  exact Finset.card_le_card (@Finset.filter_subset E _ (Classical.decPred _) H.edges)

/-- Every vertex pair in `MultiHypergraph.empty` has codegree `0`. -/
@[simp, grind =] lemma empty_codegree (u v : V) :
    (empty : MultiHypergraph V E).codegree u v = 0 := by
  rw [codegree_def, empty_edges, Finset.filter_empty, Finset.card_empty]

/-- A finite set `M : Finset E` of hyperedge indices is a *matching* in `H` if `M ⊆ H.edges`
and the vertex incidence sets `H.inc e` (`e ∈ M`) are pairwise disjoint. -/
@[expose] def IsMatching (H : MultiHypergraph V E) (M : Finset E) : Prop :=
  M ⊆ H.edges ∧ (M : Set E).PairwiseDisjoint H.inc

/-- Definitional unfolding of `MultiHypergraph.IsMatching`. -/
lemma isMatching_def (H : MultiHypergraph V E) (M : Finset E) :
    H.IsMatching M = (M ⊆ H.edges ∧ (M : Set E).PairwiseDisjoint H.inc) := rfl

/-- Elementwise characterization of `MultiHypergraph.IsMatching`. -/
lemma isMatching_iff {H : MultiHypergraph V E} {M : Finset E} :
    H.IsMatching M ↔
      M ⊆ H.edges ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
          Disjoint (H.inc e₁) (H.inc e₂) :=
  Iff.rfl

/-- The empty edge set is always a matching. -/
@[simp] lemma isMatching_empty (H : MultiHypergraph V E) : H.IsMatching ∅ :=
  ⟨Finset.empty_subset _, by simp⟩

/-- Every singleton hyperedge index `e ∈ H.edges` forms a matching `{e}`. -/
lemma isMatching_singleton {H : MultiHypergraph V E} {e : E} (he : e ∈ H.edges) :
    H.IsMatching {e} :=
  ⟨Finset.singleton_subset_iff.mpr he, by simp⟩

/-- Every matching in `H` is a subset of `H.edges`. -/
lemma IsMatching.subset_edges {H : MultiHypergraph V E} {M : Finset E} (hM : H.IsMatching M) :
    M ⊆ H.edges := hM.1

/-- Distinct hyperedge indices in a matching have disjoint incidence vertex sets. -/
lemma IsMatching.pairwiseDisjoint {H : MultiHypergraph V E} {M : Finset E} (hM : H.IsMatching M) :
    (M : Set E).PairwiseDisjoint H.inc := hM.2

/-- Every subset of a matching is a matching. -/
lemma IsMatching.subset {H : MultiHypergraph V E} {M N : Finset E} (hM : H.IsMatching M)
    (hNM : N ⊆ M) : H.IsMatching N :=
  ⟨hNM.trans hM.1, hM.2.subset hNM⟩

/-- Every matching consisting of nonempty hyperedges has cardinality at most `#H.verts`. -/
lemma IsMatching.card_le_card_verts {H : MultiHypergraph V E} {M : Finset E} (hM : H.IsMatching M)
    (hne : ∀ e ∈ M, (H.inc e).Nonempty) : #M ≤ #H.verts := by
  classical
  let f : {e : E // e ∈ M} → V := fun e ↦ (hne e.val e.property).choose
  refine M.card_attach.symm.trans_le
    (Finset.card_le_card_of_injOn f (fun e _ ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_))
  · exact H.inc_subset_verts (hM.1 e.property) (hne e.val e.property).choose_spec
  · by_contra hne_e
    have hne12 : e₁.val ≠ e₂.val := fun h ↦ hne_e (Subtype.ext h)
    dsimp only [f] at heq
    have hv1 : (hne e₁.val e₁.property).choose ∈ H.inc e₁.val :=
      (hne e₁.val e₁.property).choose_spec
    have hv2 : (hne e₂.val e₂.property).choose ∈ H.inc e₂.val :=
      (hne e₂.val e₂.property).choose_spec
    rw [← heq] at hv2
    exact Finset.disjoint_left.mp (hM.2 e₁.property e₂.property hne12) hv1 hv2

/-- A finite family `P : Finset (Finset E)` is a *matching partition* of `H` if every part
`M ∈ P` is a matching in `H`, parts of `P` are pairwise disjoint, and every hyperedge index
`e ∈ H.edges` belongs to some `M ∈ P`. -/
@[expose] def IsMatchingPartition (H : MultiHypergraph V E) (P : Finset (Finset E)) : Prop :=
  (∀ M ∈ P, H.IsMatching M) ∧ (P : Set (Finset E)).PairwiseDisjoint id ∧
    ∀ e ∈ H.edges, ∃ M ∈ P, e ∈ M

/-- Definitional unfolding of `MultiHypergraph.IsMatchingPartition`. -/
lemma isMatchingPartition_def (H : MultiHypergraph V E) (P : Finset (Finset E)) :
    H.IsMatchingPartition P =
      ((∀ M ∈ P, H.IsMatching M) ∧ (P : Set (Finset E)).PairwiseDisjoint id ∧
        ∀ e ∈ H.edges, ∃ M ∈ P, e ∈ M) := rfl

/-- Characterization of `MultiHypergraph.IsMatchingPartition`. -/
lemma isMatchingPartition_iff {H : MultiHypergraph V E} {P : Finset (Finset E)} :
    H.IsMatchingPartition P ↔
      (∀ M ∈ P, H.IsMatching M) ∧ (P : Set (Finset E)).PairwiseDisjoint id ∧
        ∀ e ∈ H.edges, ∃ M ∈ P, e ∈ M := Iff.rfl

/-- The empty family is a matching partition of `H` if and only if `H.edges = ∅`. -/
@[simp, grind =] lemma isMatchingPartition_empty_iff {H : MultiHypergraph V E} :
    H.IsMatchingPartition ∅ ↔ H.edges = ∅ := by
  rw [isMatchingPartition_iff, Finset.eq_empty_iff_forall_notMem]
  simp

/-- The empty family is a matching partition of `MultiHypergraph.empty`. -/
lemma isMatchingPartition_empty :
    (empty : MultiHypergraph V E).IsMatchingPartition ∅ := by
  simp

/-- A single matching equal to `H.edges` yields a singleton matching partition `{H.edges}`. -/
lemma isMatchingPartition_singleton {H : MultiHypergraph V E} (hM : H.IsMatching H.edges) :
    H.IsMatchingPartition {H.edges} :=
  ⟨fun M hMem ↦ (Finset.mem_singleton.mp hMem) ▸ hM, by simp,
    fun e he ↦ ⟨H.edges, by simp, he⟩⟩

/-- Every matching partition covers `H.edges` exactly as its disjoint biUnion. -/
lemma IsMatchingPartition.biUnion_eq_edges [DecidableEq E] {H : MultiHypergraph V E}
    {P : Finset (Finset E)} (hP : H.IsMatchingPartition P) : P.biUnion id = H.edges := by
  ext e
  simp only [Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨M, hMP, heM⟩ ↦ (hP.1 M hMP).1 heM, fun he ↦ hP.2.2 e he⟩

/-- In any matching partition `P` of `H`, `#H.edges` equals the sum of part sizes
`∑ M ∈ P, #M`. -/
lemma IsMatchingPartition.card_edges_eq_sum_card {H : MultiHypergraph V E}
    {P : Finset (Finset E)} (hP : H.IsMatchingPartition P) : #H.edges = ∑ M ∈ P, #M := by
  classical
  rw [← hP.biUnion_eq_edges]
  exact Finset.card_biUnion fun M₁ hM₁ M₂ hM₂ hne ↦ hP.2.1 hM₁ hM₂ hne

/-- Pigeonhole principle for matching partitions: when `H.edges.Nonempty`, any matching partition
`P` contains a matching `M ∈ P` with `#H.edges ≤ #P * #M`. -/
lemma IsMatchingPartition.exists_matching_mul_le {H : MultiHypergraph V E}
    {P : Finset (Finset E)} (hP : H.IsMatchingPartition P) (hne : H.edges.Nonempty) :
    ∃ M ∈ P, H.IsMatching M ∧ #H.edges ≤ #P * #M := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨M₀, hM₀P, _⟩ := hP.2.2 e₀ he₀
  obtain ⟨M, hMP, hmax⟩ := Finset.exists_max_image P Finset.card ⟨M₀, hM₀P⟩
  refine ⟨M, hMP, hP.1 M hMP, ?_⟩
  calc
    #H.edges = ∑ N ∈ P, #N := hP.card_edges_eq_sum_card
    _ ≤ ∑ _N ∈ P, #M := Finset.sum_le_sum fun N hNP ↦ hmax N hNP
    _ = #P * #M := by simp

end CodegreeAndMatchings

/-! ### Exact base cases under standard Lean axioms -/

section BaseCases

variable {V E : Type*}

/-- If every vertex `v ∈ H.verts` has degree at most `1`, then `H.edges` is itself a matching. -/
theorem isMatching_edges_of_degree_le_one (H : MultiHypergraph V E)
    (hdeg : ∀ v ∈ H.verts, H.degree v ≤ 1) : H.IsMatching H.edges := by
  classical
  refine isMatching_iff.mpr
    ⟨Finset.Subset.rfl,
      fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_⟩
  have hvverts : v ∈ H.verts := H.inc_subset_verts he₁ hv1
  have hvdeg := hdeg v hvverts
  have hsub : {e₁, e₂} ⊆ H.incEdges v := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact mem_incEdges_iff.mpr ⟨he₁, hv1⟩
    · rw [Finset.mem_singleton.mp he']
      exact mem_incEdges_iff.mpr ⟨he₂, hv2⟩
  have h2 : #{e₁, e₂} ≤ H.degree v :=
    (Finset.card_le_card hsub).trans_eq (H.degree_def v).symm
  rw [Finset.card_pair hne] at h2
  omega

/-- Any multi-hypergraph of maximum vertex degree at most `1` admits a matching partition of size
at most `1`. -/
theorem exists_isMatchingPartition_card_le_one_of_degree_le_one (H : MultiHypergraph V E)
    (hdeg : ∀ v ∈ H.verts, H.degree v ≤ 1) :
    ∃ P : Finset (Finset E), H.IsMatchingPartition P ∧ #P ≤ 1 := by
  by_cases hem : H.edges = ∅
  · exact ⟨∅, isMatchingPartition_empty_iff.mpr hem, by simp⟩
  · exact ⟨{H.edges}, isMatchingPartition_singleton (isMatching_edges_of_degree_le_one H hdeg),
      by simp⟩

/-- Exact edge coloring of rank-`1` multi-hypergraphs: if every hyperedge `e ∈ H.edges` is a
singleton (`1 ≤ #(H.inc e) ≤ 1`) and every vertex `v ∈ H.verts` has `H.degree v ≤ D`, then
`H` admits a matching partition of cardinality at most `D` (including `D = 0`). -/
theorem exists_isMatchingPartition_card_le_of_card_inc_le_one (H : MultiHypergraph V E) (D : ℕ)
    (hunit : ∀ e ∈ H.edges, (H.inc e).Nonempty ∧ #(H.inc e) ≤ 1)
    (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D) :
    ∃ P : Finset (Finset E), H.IsMatchingPartition P ∧ #P ≤ D := by
  classical
  have hcard1 : ∀ e ∈ H.edges, #(H.inc e) = 1 := fun e he ↦
    le_antisymm (hunit e he).2 (Finset.Nonempty.card_pos (hunit e he).1)
  let vertOf : ∀ e, e ∈ H.edges → V := fun e he ↦
    (Finset.card_eq_one.mp (hcard1 e he)).choose
  have hvertOf : ∀ (e : E) (he : e ∈ H.edges), H.inc e = {vertOf e he} := fun e he ↦
    (Finset.card_eq_one.mp (hcard1 e he)).choose_spec
  have hmem_incEdges : ∀ (e : E) (he : e ∈ H.edges), e ∈ H.incEdges (vertOf e he) :=
    fun e he ↦
      mem_incEdges_iff.mpr ⟨he, by rw [hvertOf e he]; exact Finset.mem_singleton_self _⟩
  let colorOf : E → ℕ := fun e ↦
    if he : e ∈ H.edges then
      ((H.incEdges (vertOf e he)).equivFin ⟨e, hmem_incEdges e he⟩).val
    else 0
  have hcolorOf : ∀ (e : E) (he : e ∈ H.edges),
      colorOf e = ((H.incEdges (vertOf e he)).equivFin ⟨e, hmem_incEdges e he⟩).val :=
    fun e he ↦ by
      dsimp only [colorOf]
      simp only [he, ↓reduceDIte]
  have hcolor_lt : ∀ (e : E), e ∈ H.edges → colorOf e < D := fun e he ↦ by
    rw [hcolorOf e he]
    have hlt : ((H.incEdges (vertOf e he)).equivFin ⟨e, hmem_incEdges e he⟩).val <
        #(H.incEdges (vertOf e he)) :=
      ((H.incEdges (vertOf e he)).equivFin ⟨e, hmem_incEdges e he⟩).isLt
    have hvv : vertOf e he ∈ H.verts :=
      H.inc_subset_verts he (by rw [hvertOf e he]; exact Finset.mem_singleton_self _)
    exact hlt.trans_le (H.degree_def (vertOf e he) ▸ hdeg (vertOf e he) hvv)
  have hfin_eq : ∀ {v₁ v₂ : V}, v₁ = v₂ → ∀ {e₁ e₂ : E}
      (hm1 : e₁ ∈ H.incEdges v₁) (hm2 : e₂ ∈ H.incEdges v₂),
      ((H.incEdges v₁).equivFin ⟨e₁, hm1⟩).val =
        ((H.incEdges v₂).equivFin ⟨e₂, hm2⟩).val →
      e₁ = e₂ := by
    rintro v _ rfl e₁ e₂ hm1 hm2 hfin
    exact congrArg Subtype.val ((H.incEdges v).equivFin.injective (Fin.ext hfin))
  let bucket : Fin D → Finset E := fun c ↦ H.edges.filter (fun e ↦ colorOf e = c.val)
  let P : Finset (Finset E) := (Finset.univ : Finset (Fin D)).image bucket
  refine ⟨P, ⟨?_, ?_, ?_⟩, Finset.card_image_le.trans (by simp)⟩
  · intro M hMP
    rcases Finset.mem_image.mp hMP with ⟨c, -, rfl⟩
    refine isMatching_iff.mpr ⟨Finset.filter_subset _ _, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    have h1 := Finset.mem_filter.mp he₁
    have h2 := Finset.mem_filter.mp he₂
    have hcol : colorOf e₁ = colorOf e₂ := h1.2.trans h2.2.symm
    have hne_v : vertOf e₁ h1.1 ≠ vertOf e₂ h2.1 := by
      intro hv_eq
      rw [hcolorOf e₁ h1.1, hcolorOf e₂ h2.1] at hcol
      exact hne (hfin_eq hv_eq (hmem_incEdges e₁ h1.1) (hmem_incEdges e₂ h2.1) hcol)
    rw [hvertOf e₁ h1.1, hvertOf e₂ h2.1]
    exact Finset.disjoint_singleton.mpr hne_v
  · intro M₁ hM₁ M₂ hM₂ hne
    rcases Finset.mem_image.mp hM₁ with ⟨c₁, -, rfl⟩
    rcases Finset.mem_image.mp hM₂ with ⟨c₂, -, rfl⟩
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg bucket h)
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    exact hc_ne (Fin.ext (h1.symm.trans h2))
  · intro e he
    refine ⟨bucket ⟨colorOf e, hcolor_lt e he⟩,
      Finset.mem_image.mpr ⟨⟨colorOf e, hcolor_lt e he⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨he, rfl⟩

end BaseCases

/-! ### Hypothesis-sharpness witnesses under standard Lean axioms -/

section SharpnessWitnesses

/-- Concrete multi-hypergraph on `Fin 1` with one empty hyperedge (`inc 0 = ∅`). -/
private def emptyEdgeWitness : MultiHypergraph (Fin 1) (Fin 1) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := ∅
  inc_subset_verts _ _ := Finset.empty_subset _
  inc_eq_empty_of_notMem _ _ := rfl

private lemma emptyEdgeWitness_inc (e : Fin 1) : emptyEdgeWitness.inc e = ∅ := rfl

private lemma emptyEdgeWitness_degree_zero (v : Fin 1) : emptyEdgeWitness.degree v = 0 := by
  rw [degree_def, incEdges_def]
  simp [emptyEdgeWitness_inc]

private lemma emptyEdgeWitness_codegree_zero (u v : Fin 1) :
    emptyEdgeWitness.codegree u v = 0 := by
  rw [codegree_def]
  simp [emptyEdgeWitness_inc]

/-- Sharpness witness for nonempty edges: there exists a finite multi-hypergraph `H` on `Fin 1`
satisfying the degree and codegree bounds of Kahn's theorem at `D = 0`, yet admitting no matching
partition of cardinality `≤ (1 + ε) * 0` for any `ε`. -/
theorem not_kahn_conclusion_without_nonempty_edges (s : ℕ) (ε : ℝ) :
    ∃ H : MultiHypergraph (Fin 1) (Fin 1),
      (∀ e ∈ H.edges, #(H.inc e) ≤ s) ∧
      (∀ v ∈ H.verts, (H.degree v : ℝ) ≤ 0) ∧
      (∀ u ∈ H.verts, ∀ v ∈ H.verts, u ≠ v → (H.codegree u v : ℝ) ≤ 0) ∧
      ¬ ∃ P : Finset (Finset (Fin 1)),
        H.IsMatchingPartition P ∧ (#P : ℝ) ≤ (1 + ε) * 0 := by
  refine ⟨emptyEdgeWitness, fun e _ ↦ by simp [emptyEdgeWitness_inc],
    fun v _ ↦ by simp [emptyEdgeWitness_degree_zero],
    fun u _ v _ _ ↦ by simp [emptyEdgeWitness_codegree_zero], ?_⟩
  rintro ⟨P, hP, hcard⟩
  have h1 : 1 ≤ #P := by
    obtain ⟨M, hMP, -⟩ := hP.2.2 0 (Finset.mem_univ _)
    exact Finset.card_pos.mpr ⟨M, hMP⟩
  have h1r : (1 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast h1
  linarith

/-- Every matching in `regularCycleWitness` ($K_3$ on `Fin 3`) has cardinality at most `1`, because
any two distinct hyperedges intersect at a vertex. -/
theorem regularCycleWitness_isMatching_card_le_one {M : Finset (Fin 3)}
    (hM : regularCycleWitness.IsMatching M) : #M ≤ 1 := by
  by_contra hgt
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
  have h01 : regularCycleWitness.inc 0 = {0, 1} := regularCycleWitness_def.2.2.1
  have h12 : regularCycleWitness.inc 1 = {1, 2} := regularCycleWitness_def.2.2.2.1
  have h02 : regularCycleWitness.inc 2 = {0, 2} := regularCycleWitness_def.2.2.2.2
  have hc : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hdisj : Disjoint (regularCycleWitness.inc e₁) (regularCycleWitness.inc e₂) :=
    hM.pairwiseDisjoint he₁ he₂ hne
  rcases hc e₁ with rfl | rfl | rfl <;> rcases hc e₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [h01, h12] at hdisj; revert hdisj; decide
  · rw [h01, h02] at hdisj; revert hdisj; decide
  · rw [h12, h01] at hdisj; revert hdisj; decide
  · exact absurd rfl hne
  · rw [h12, h02] at hdisj; revert hdisj; decide
  · rw [h02, h01] at hdisj; revert hdisj; decide
  · rw [h02, h12] at hdisj; revert hdisj; decide
  · exact absurd rfl hne

/-- Every matching partition of `regularCycleWitness` requires at least `3` matchings. -/
theorem regularCycleWitness_card_ge_three_of_isMatchingPartition {P : Finset (Finset (Fin 3))}
    (hP : regularCycleWitness.IsMatchingPartition P) : 3 ≤ #P := by
  have hne : regularCycleWitness.edges.Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨M, -, hM, hmul⟩ := hP.exists_matching_mul_le hne
  have hm1 : #M ≤ 1 := regularCycleWitness_isMatching_card_le_one hM
  have he3 : #regularCycleWitness.edges = 3 := by
    rw [regularCycleWitness_def.2.1]; decide
  nlinarith

/-- Distinct vertices in `regularCycleWitness` have pair codegree equal to `1`. -/
private lemma regularCycleWitness_codegree_le_one (u v : Fin 3) (huv : u ≠ v) :
    regularCycleWitness.codegree u v ≤ 1 := by
  classical
  rw [codegree_def]
  have hsub :
      @Finset.filter (Fin 3)
        (fun e ↦ u ∈ regularCycleWitness.inc e ∧ v ∈ regularCycleWitness.inc e)
        (Classical.decPred _) regularCycleWitness.edges ⊆
        Finset.univ.filter
          (fun e ↦ u ∈ regularCycleWitness.inc e ∧ v ∈ regularCycleWitness.inc e) :=
    fun e he ↦ by
      rw [@Finset.mem_filter (Fin 3) _ (Classical.decPred _)] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · decide
  · decide
  · decide
  · exact absurd rfl huv
  · decide
  · decide
  · decide
  · exact absurd rfl huv

/-- Sharpness witness for small codegrees: `regularCycleWitness` ($K_3$ on `Fin 3`) satisfies
edge size `2 ≤ 2`, degree `2 ≤ 2`, and distinct-vertex codegree `≤ 1`, yet admits no matching
partition of size `≤ (1 + ε) * 2` when `ε < 1 / 2`. -/
theorem regularCycleWitness_no_small_matchingPartition {ε : ℝ} (hε : ε < 1 / 2) :
    (∀ e ∈ regularCycleWitness.edges,
        (regularCycleWitness.inc e).Nonempty ∧ #(regularCycleWitness.inc e) ≤ 2) ∧
      (∀ v ∈ regularCycleWitness.verts, (regularCycleWitness.degree v : ℝ) ≤ 2) ∧
      (∀ u ∈ regularCycleWitness.verts, ∀ v ∈ regularCycleWitness.verts, u ≠ v →
        (regularCycleWitness.codegree u v : ℝ) ≤ (1 / 2 : ℝ) * 2) ∧
      ¬ ∃ P : Finset (Finset (Fin 3)),
        regularCycleWitness.IsMatchingPartition P ∧ (#P : ℝ) ≤ (1 + ε) * 2 := by
  refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_, fun u _ v _ huv ↦ ?_, ?_⟩
  · refine ⟨?_, (regularCycleWitness_spec.1 e he).le⟩
    exact Finset.card_pos.mp (by rw [regularCycleWitness_spec.1 e he]; omega)
  · rw [regularCycleWitness_spec.2.1 v hv]
    norm_num
  · have h1 : regularCycleWitness.codegree u v ≤ 1 := regularCycleWitness_codegree_le_one u v huv
    have h1r : (regularCycleWitness.codegree u v : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  · rintro ⟨P, hP, hcard⟩
    have h3 : (3 : ℝ) ≤ (#P : ℝ) := by
      exact_mod_cast regularCycleWitness_card_ge_three_of_isMatchingPartition hP
    linarith

end SharpnessWitnesses

/-! ### Kahn's chromatic index theorem and matching corollaries -/

section KahnTheorem

private abbrev KahnPadV (nV nE k : ℕ) : Type :=
  Fin nV ⊕ (Fin nE × Fin k)

private noncomputable def kahnOrigSet {V E : Type*} (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (i : Fin #H.edges) : Finset (Fin #H.verts) :=
  @Finset.filter (Fin #H.verts)
    (fun a ↦ (φV.symm a).val ∈ H.inc (φE.symm i).val) (Classical.decPred _) Finset.univ

private lemma mem_kahnOrigSet {V E : Type*} (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (i : Fin #H.edges) (a : Fin #H.verts) :
    a ∈ kahnOrigSet H φV φE i ↔ (φV.symm a).val ∈ H.inc (φE.symm i).val := by
  rw [kahnOrigSet, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

private lemma card_kahnOrigSet {V E : Type*} (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (i : Fin #H.edges) :
    #(kahnOrigSet H φV φE i) = #(H.inc (φE.symm i).val) := by
  refine Finset.card_bij (fun a _ ↦ (φV.symm a).val)
    (fun a ha ↦ (mem_kahnOrigSet H φV φE i a).mp ha)
    (fun _ _ _ _ hEq ↦ φV.symm.injective (Subtype.ext hEq))
    (fun x hx ↦ ?_)
  have hxV : x ∈ H.verts := H.inc_subset_verts (φE.symm i).property hx
  refine ⟨φV ⟨x, hxV⟩, (mem_kahnOrigSet H φV φE i _).mpr ?_, ?_⟩
  · simp [hx]
  · simp

private noncomputable def kahnPadEdge {V E : Type*} (s : ℕ) (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (i : Fin #H.edges) : Finset (KahnPadV #H.verts #H.edges (s + 1)) :=
  (kahnOrigSet H φV φE i).map ⟨Sum.inl, fun _ _ h ↦ Sum.inl.inj h⟩ ∪
    ((Finset.univ : Finset (Fin (s + 1))).filter
      (fun j ↦ j.val < (s + 1) - #(kahnOrigSet H φV φE i))).map
      ⟨fun j ↦ Sum.inr (i, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩

private lemma mem_kahnPadEdge_inl {V E : Type*} (s : ℕ) (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (i : Fin #H.edges) (a : Fin #H.verts) :
    Sum.inl a ∈ kahnPadEdge s H φV φE i ↔ (φV.symm a).val ∈ H.inc (φE.symm i).val := by
  simp only [kahnPadEdge, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_kahnOrigSet]
  constructor
  · rintro (⟨a', ha', hEq⟩ | ⟨_, _, hEq⟩)
    · exact Sum.inl.inj hEq ▸ ha'
    · cases hEq
  · exact fun ha ↦ Or.inl ⟨a, ha, rfl⟩

private lemma mem_kahnPadEdge_inr {V E : Type*} (s : ℕ) (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (i i' : Fin #H.edges) (j : Fin (s + 1)) :
    Sum.inr (i', j) ∈ kahnPadEdge s H φV φE i ↔
      i = i' ∧ j.val < (s + 1) - #(kahnOrigSet H φV φE i) := by
  simp only [kahnPadEdge, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨a, _, hEq⟩ | ⟨j', hj', hEq⟩)
    · cases hEq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hEq)
      exact ⟨rfl, hj'⟩
  · rintro ⟨rfl, hj⟩
    exact Or.inr ⟨j, hj, rfl⟩

private lemma card_kahnPadEdge {V E : Type*} (s : ℕ) (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (i : Fin #H.edges) (hs_le : #(H.inc (φE.symm i).val) ≤ s) :
    #(kahnPadEdge s H φV φE i) = s + 1 := by
  have horig_le : #(kahnOrigSet H φV φE i) ≤ s :=
    (card_kahnOrigSet H φV φE i).trans_le hs_le
  have hdisj : Disjoint
      ((kahnOrigSet H φV φE i).map ⟨Sum.inl, fun _ _ h ↦ Sum.inl.inj h⟩)
      (((Finset.univ : Finset (Fin (s + 1))).filter
        (fun j ↦ j.val < (s + 1) - #(kahnOrigSet H φV φE i))).map
        ⟨fun j ↦ Sum.inr (i, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩) := by
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rcases Finset.mem_map.mp hw₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hw₂ with ⟨_, _, hEq⟩
    cases hEq
  rw [kahnPadEdge, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hcard_filt : #((Finset.univ : Finset (Fin (s + 1))).filter
      (fun j ↦ j.val < (s + 1) - #(kahnOrigSet H φV φE i))) =
      (s + 1) - #(kahnOrigSet H φV φE i) := by
    refine (Finset.card_bij (fun (j : Fin (s + 1)) _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun b hb ↦ ?_)).trans (Finset.card_range _)
    have hlt : b < (s + 1) - #(kahnOrigSet H φV φE i) := Finset.mem_range.mp hb
    exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hcard_filt]
  omega

private lemma kahnPadEdge_injective {V E : Type*} (s : ℕ) (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (hedge : ∀ e ∈ H.edges, #(H.inc e) ≤ s) :
    Function.Injective (kahnPadEdge s H φV φE) := by
  intro i₁ i₂ hEq
  have hle : #(kahnOrigSet H φV φE i₁) ≤ s :=
    (card_kahnOrigSet H φV φE i₁).trans_le (hedge (φE.symm i₁).val (φE.symm i₁).property)
  let j₀ : Fin (s + 1) := ⟨0, by omega⟩
  have hm : Sum.inr (i₁, j₀) ∈ kahnPadEdge s H φV φE i₂ := by
    rw [← hEq, mem_kahnPadEdge_inr]
    exact ⟨rfl, by dsimp only [j₀]; omega⟩
  exact ((mem_kahnPadEdge_inr s H φV φE i₂ i₁ j₀).mp hm).1.symm

private noncomputable def kahnPadHypergraph {V E : Type*} (s : ℕ) (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (hedge : ∀ e ∈ H.edges, #(H.inc e) ≤ s) :
    TauCeti.UniformHypergraph (s + 1) (KahnPadV #H.verts #H.edges (s + 1)) where
  edges := Finset.univ.map ⟨kahnPadEdge s H φV φE, kahnPadEdge_injective s H φV φE hedge⟩
  edge_card _ hf := by
    rcases Finset.mem_map.mp hf with ⟨i, _, rfl⟩
    exact card_kahnPadEdge s H φV φE i (hedge (φE.symm i).val (φE.symm i).property)

private lemma degree_kahnPadHypergraph_le {V E : Type*} (s : ℕ) (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (hedge : ∀ e ∈ H.edges, #(H.inc e) ≤ s)
    {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ Δ)
    (w : KahnPadV #H.verts #H.edges (s + 1)) :
    (kahnPadHypergraph s H φV φE hedge).degree w ≤ Δ := by
  let G := kahnPadHypergraph s H φV φE hedge
  rcases w with a | ⟨i₀, j₀⟩
  · have hsub : G.incEdges (Sum.inl a) ⊆
        (H.incEdges (φV.symm a).val).attach.image
          (fun e ↦ kahnPadEdge s H φV φE (φE ⟨e.val, (mem_incEdges_iff.mp e.property).1⟩)) := by
      intro f hf
      rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp hf with ⟨hfE, hmem⟩
      rcases Finset.mem_map.mp hfE with ⟨i, _, rfl⟩
      have hv : (φV.symm a).val ∈ H.inc (φE.symm i).val :=
        (mem_kahnPadEdge_inl s H φV φE i a).mp hmem
      have he_inc : (φE.symm i).val ∈ H.incEdges (φV.symm a).val :=
        mem_incEdges_iff.mpr ⟨(φE.symm i).property, hv⟩
      have hφ : φE ⟨(φE.symm i).val, (mem_incEdges_iff.mp he_inc).1⟩ = i := by simp
      exact Finset.mem_image.mpr ⟨⟨(φE.symm i).val, he_inc⟩, Finset.mem_attach _ _,
        congrArg (kahnPadEdge s H φV φE) hφ⟩
    have hle : G.degree (Sum.inl a) ≤ H.degree (φV.symm a).val := by
      rw [TauCeti.UniformHypergraph.degree_def, degree_def]
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq Finset.card_attach
    exact hle.trans (hdeg (φV.symm a).val (φV.symm a).property)
  · have hsub : G.incEdges (Sum.inr (i₀, j₀)) ⊆ {kahnPadEdge s H φV φE i₀} :=
      fun f hf ↦ by
        rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp hf with ⟨hfE, hmem⟩
        rcases Finset.mem_map.mp hfE with ⟨i, _, rfl⟩
        obtain ⟨rfl, _⟩ := (mem_kahnPadEdge_inr s H φV φE i i₀ j₀).mp hmem
        exact Finset.mem_singleton_self _
    exact (TauCeti.UniformHypergraph.degree_def G _ ▸
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)).trans hΔ1

private lemma codegree_kahnPadHypergraph_le {V E : Type*} (s : ℕ) (H : MultiHypergraph V E)
    (φV : ↥H.verts ≃ Fin #H.verts) (φE : ↥H.edges ≃ Fin #H.edges)
    (hedge : ∀ e ∈ H.edges, #(H.inc e) ≤ s) {B : ℝ} (hB1 : 1 ≤ B)
    (hcod : ∀ u ∈ H.verts, ∀ v ∈ H.verts, u ≠ v → (H.codegree u v : ℝ) ≤ B)
    (w₁ w₂ : KahnPadV #H.verts #H.edges (s + 1)) (hne : w₁ ≠ w₂) :
    ((kahnPadHypergraph s H φV φE hedge).codegree {w₁, w₂} : ℝ) ≤ B := by
  let G := kahnPadHypergraph s H φV φE hedge
  rcases w₁ with a₁ | ⟨i₀, j₀⟩
  · rcases w₂ with a₂ | ⟨i₀, j₀⟩
    · have ha : a₁ ≠ a₂ := fun h ↦ hne (congrArg Sum.inl h)
      let u : V := (φV.symm a₁).val
      let v : V := (φV.symm a₂).val
      have huv : u ≠ v := fun h ↦ ha (φV.symm.injective (Subtype.ext h))
      let S : Finset E :=
        @Finset.filter E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e) (Classical.decPred _) H.edges
      have hsub : G.edges.filter ({Sum.inl a₁, Sum.inl a₂} ⊆ ·) ⊆
          S.attach.image (fun e ↦ kahnPadEdge s H φV φE (φE ⟨e.val,
            ((@Finset.mem_filter E _ (Classical.decPred _) H.edges e.val).mp
              e.property).1⟩)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfG, hpair⟩
        rcases Finset.mem_map.mp hfG with ⟨i, _, rfl⟩
        have hu_inc : u ∈ H.inc (φE.symm i).val :=
          (mem_kahnPadEdge_inl s H φV φE i a₁).mp (hpair (Finset.mem_insert_self _ _))
        have hv_inc : v ∈ H.inc (φE.symm i).val :=
          (mem_kahnPadEdge_inl s H φV φE i a₂).mp
            (hpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have heS : (φE.symm i).val ∈ S :=
          (@Finset.mem_filter E _ (Classical.decPred _) H.edges _).mpr
            ⟨(φE.symm i).property, hu_inc, hv_inc⟩
        have hφ : φE ⟨(φE.symm i).val,
            ((@Finset.mem_filter E _ (Classical.decPred _) H.edges _).mp heS).1⟩ = i := by simp
        exact Finset.mem_image.mpr ⟨⟨(φE.symm i).val, heS⟩, Finset.mem_attach _ _,
          congrArg (kahnPadEdge s H φV φE) hφ⟩
      have hcard : G.codegree {Sum.inl a₁, Sum.inl a₂} ≤ H.codegree u v := by
        rw [TauCeti.UniformHypergraph.codegree_def, codegree_def]
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq S.card_attach
      exact (show (G.codegree {Sum.inl a₁, Sum.inl a₂} : ℝ) ≤ (H.codegree u v : ℝ) by
        exact_mod_cast hcard).trans (hcod u (φV.symm a₁).property v (φV.symm a₂).property huv)
    · have hsub : G.edges.filter ({Sum.inl a₁, Sum.inr (i₀, j₀)} ⊆ ·) ⊆
          {kahnPadEdge s H φV φE i₀} := fun f hf ↦ by
        rcases Finset.mem_filter.mp hf with ⟨hfG, hpair⟩
        rcases Finset.mem_map.mp hfG with ⟨i, _, rfl⟩
        have hmem := hpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨rfl, _⟩ := (mem_kahnPadEdge_inr s H φV φE i i₀ j₀).mp hmem
        exact Finset.mem_singleton_self _
      have hle1 : G.codegree {Sum.inl a₁, Sum.inr (i₀, j₀)} ≤ 1 := by
        rw [TauCeti.UniformHypergraph.codegree_def]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      exact (show (G.codegree {Sum.inl a₁, Sum.inr (i₀, j₀)} : ℝ) ≤ 1 by
        exact_mod_cast hle1).trans hB1
  · have hsub : G.edges.filter ({Sum.inr (i₀, j₀), w₂} ⊆ ·) ⊆
        {kahnPadEdge s H φV φE i₀} := fun f hf ↦ by
      rcases Finset.mem_filter.mp hf with ⟨hfG, hpair⟩
      rcases Finset.mem_map.mp hfG with ⟨i, _, rfl⟩
      have hmem := hpair (Finset.mem_insert_self _ _)
      obtain ⟨rfl, _⟩ := (mem_kahnPadEdge_inr s H φV φE i i₀ j₀).mp hmem
      exact Finset.mem_singleton_self _
    have hle1 : G.codegree {Sum.inr (i₀, j₀), w₂} ≤ 1 := by
      rw [TauCeti.UniformHypergraph.codegree_def]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    exact (show (G.codegree {Sum.inr (i₀, j₀), w₂} : ℝ) ≤ 1 by
      exact_mod_cast hle1).trans hB1

private lemma exists_isMatchingPartition_le_kahnPadHypergraph {V E : Type*}
    (s : ℕ) (H : MultiHypergraph V E) (φV : ↥H.verts ≃ Fin #H.verts)
    (φE : ↥H.edges ≃ Fin #H.edges) (hedge : ∀ e ∈ H.edges, #(H.inc e) ≤ s) :
    ∃ P : Finset (Finset E), H.IsMatchingPartition P ∧
      #P ≤ (kahnPadHypergraph s H φV φE hedge).chromaticIndex := by
  let G := kahnPadHypergraph s H φV φE hedge
  let ℓ : ℕ := G.chromaticIndex
  obtain ⟨c_G, hc_lt, hc_prop⟩ := G.isEdgeColorable_chromaticIndex
  classical
  let padOf : ∀ e, e ∈ H.edges → Finset (KahnPadV #H.verts #H.edges (s + 1)) :=
    fun e he ↦ kahnPadEdge s H φV φE (φE ⟨e, he⟩)
  have hpad_mem : ∀ e (he : e ∈ H.edges), padOf e he ∈ G.edges := fun e he ↦
    Finset.mem_map.mpr ⟨φE ⟨e, he⟩, Finset.mem_univ _, rfl⟩
  let colorOf : E → ℕ := fun e ↦ if he : e ∈ H.edges then c_G (padOf e he) else 0
  have hcolorOf : ∀ e (he : e ∈ H.edges), colorOf e = c_G (padOf e he) := fun e he ↦ by
    dsimp only [colorOf]
    simp only [he, ↓reduceDIte]
  have hcolor_lt : ∀ e, e ∈ H.edges → colorOf e < ℓ := fun e he ↦ by
    rw [hcolorOf e he]
    exact hc_lt _ (hpad_mem e he)
  let bucket : Fin ℓ → Finset E := fun c ↦ H.edges.filter (fun e ↦ colorOf e = c.val)
  let P : Finset (Finset E) := (Finset.univ : Finset (Fin ℓ)).image bucket
  refine ⟨P, ⟨?_, ?_, ?_⟩, Finset.card_image_le.trans (by simp [ℓ, G])⟩
  · intro M hMP
    rcases Finset.mem_image.mp hMP with ⟨c, -, rfl⟩
    refine isMatching_iff.mpr
      ⟨Finset.filter_subset _ _, fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr ?_⟩
    intro v hv₁ hv₂
    have h1 := Finset.mem_filter.mp he₁
    have h2 := Finset.mem_filter.mp he₂
    have hcol : c_G (padOf e₁ h1.1) = c_G (padOf e₂ h2.1) := by
      rw [← hcolorOf e₁ h1.1, ← hcolorOf e₂ h2.1, h1.2, h2.2]
    have hpad_ne : padOf e₁ h1.1 ≠ padOf e₂ h2.1 := fun hEq ↦
      hne (congrArg Subtype.val
        (φE.injective (kahnPadEdge_injective s H φV φE hedge hEq)))
    have hvV : v ∈ H.verts := H.inc_subset_verts h1.1 hv₁
    let a : Fin #H.verts := φV ⟨v, hvV⟩
    have ha_symm : (φV.symm a).val = v := by simp [a]
    have ha₁ : Sum.inl a ∈ padOf e₁ h1.1 := by
      dsimp only [padOf]
      rw [mem_kahnPadEdge_inl, ha_symm]
      simp [hv₁]
    have ha₂ : Sum.inl a ∈ padOf e₂ h2.1 := by
      dsimp only [padOf]
      rw [mem_kahnPadEdge_inl, ha_symm]
      simp [hv₂]
    have hnd : ¬ Disjoint (padOf e₁ h1.1) (padOf e₂ h2.1) :=
      Finset.not_disjoint_iff.mpr ⟨Sum.inl a, ha₁, ha₂⟩
    exact hc_prop (hpad_mem e₁ h1.1) (hpad_mem e₂ h2.1) hpad_ne hnd hcol
  · intro M₁ hM₁ M₂ hM₂ hne
    rcases Finset.mem_image.mp hM₁ with ⟨c₁, -, rfl⟩
    rcases Finset.mem_image.mp hM₂ with ⟨c₂, -, rfl⟩
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg bucket h)
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    exact hc_ne (Fin.ext ((Finset.mem_filter.mp he₁).2.symm.trans
      (Finset.mem_filter.mp he₂).2))
  · intro e he
    exact ⟨bucket ⟨colorOf e, hcolor_lt e he⟩,
      Finset.mem_image.mpr ⟨⟨colorOf e, hcolor_lt e he⟩, Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨he, rfl⟩⟩

/-- **Kahn's chromatic index theorem** (Kahn 1996; Kang–Kelly–Kühn–Methuku–Osthus 2023):
for every integer `s ≥ 2` and every `ε > 0`, there exists `δ > 0` such that every
finite multi-hypergraph `H` whose hyperedges are nonempty of cardinality at most `s`, whose vertex
degrees are at most `D ≥ 0`, and whose distinct-vertex pair codegrees are at most `δ D` admits a
matching partition into at most `(1 + ε) D` matchings. -/
theorem kahn_chromaticIndex.{u, v} (s : ℕ) (hs : 2 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E) {D : ℝ},
        0 ≤ D →
        (∀ e ∈ H.edges, (H.inc e).Nonempty ∧ #(H.inc e) ≤ s) →
        (∀ v ∈ H.verts, (H.degree v : ℝ) ≤ D) →
        (∀ u ∈ H.verts, ∀ v ∈ H.verts, u ≠ v → (H.codegree u v : ℝ) ≤ δ * D) →
        ∃ P : Finset (Finset E), H.IsMatchingPartition P ∧ (#P : ℝ) ≤ (1 + ε) * D := by
  obtain ⟨Δ₀, δ_ps, _, hδ_ps0, _, hPS⟩ :=
    PaperLib.Combinatorics.Hypergraph.pippengerSpencer_chromaticIndex_le (s + 1) (by omega) ε hε
  let δ : ℝ := min (δ_ps / 2) (1 / ((Δ₀ : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ δ_ps / 2 := min_le_left _ _
  have hδ_le_inv : δ ≤ 1 / ((Δ₀ : ℝ) + 1) := min_le_right _ _
  refine ⟨δ, hδ_pos, fun {V} {E} H {D} hD hedge hdeg hcodeg ↦ ?_⟩
  have hdeg_nat : ∀ v ∈ H.verts, H.degree v ≤ ⌊D⌋₊ :=
    fun v hv ↦ Nat.le_floor (hdeg v hv)
  by_cases hsmall : δ * D < 1
  · have hunit : ∀ e ∈ H.edges, (H.inc e).Nonempty ∧ #(H.inc e) ≤ 1 := by
      intro e he
      refine ⟨(hedge e he).1, ?_⟩
      by_contra hgt
      obtain ⟨u, hu_inc, v, hv_inc, huv⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hgt)
      have huV : u ∈ H.verts := H.inc_subset_verts he hu_inc
      have hvV : v ∈ H.verts := H.inc_subset_verts he hv_inc
      have h1 : 1 ≤ H.codegree u v := by
        rw [codegree_def]
        exact Finset.card_pos.mpr ⟨e,
          (@Finset.mem_filter E _ (Classical.decPred _) H.edges e).mpr ⟨he, hu_inc, hv_inc⟩⟩
      have h1r : (1 : ℝ) ≤ (H.codegree u v : ℝ) := by exact_mod_cast h1
      have hcod_uv : (H.codegree u v : ℝ) ≤ δ * D := hcodeg u huV v hvV huv
      linarith
    obtain ⟨P, hP, hP_le⟩ :=
      exists_isMatchingPartition_card_le_of_card_inc_le_one H ⌊D⌋₊ hunit hdeg_nat
    have hPr : (#P : ℝ) ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast hP_le
    have hfl : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le hD
    refine ⟨P, hP, ?_⟩
    nlinarith only [hPr, hfl, hD, hε]
  · have h1_le_δD : 1 ≤ δ * D := not_lt.mp hsmall
    let Δ : ℕ := ⌊D⌋₊
    have hD_ge : ((Δ₀ + 1 : ℕ) : ℝ) ≤ D := by
      have hpos : (0 : ℝ) < (Δ₀ : ℝ) + 1 := by positivity
      have hmul : δ * D ≤ D / ((Δ₀ : ℝ) + 1) :=
        (mul_le_mul_of_nonneg_right hδ_le_inv hD).trans_eq (one_div_mul_eq_div _ _)
      have hle : (Δ₀ : ℝ) + 1 ≤ D := by
        have := (le_div_iff₀ hpos).mp (h1_le_δD.trans hmul)
        linarith
      push_cast
      exact hle
    have hΔ_ge1 : Δ₀ + 1 ≤ Δ := Nat.le_floor hD_ge
    have hΔ_ge : Δ₀ ≤ Δ := by omega
    have hΔ1 : 1 ≤ Δ := by omega
    have hfl_le : (Δ : ℝ) ≤ D := Nat.floor_le hD
    have hD_lt : D < (Δ : ℝ) + 1 := Nat.lt_floor_add_one D
    have hΔ_real_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    have hD_le_2Δ : D ≤ 2 * (Δ : ℝ) := by linarith
    have hδD_le : δ * D ≤ δ_ps * (Δ : ℝ) := by
      calc δ * D ≤ (δ_ps / 2) * D := mul_le_mul_of_nonneg_right hδ_le_half hD
        _ ≤ (δ_ps / 2) * (2 * (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hD_le_2Δ (by positivity)
        _ = δ_ps * (Δ : ℝ) := by ring
    have hB1 : 1 ≤ δ_ps * (Δ : ℝ) := h1_le_δD.trans hδD_le
    let φV : ↥H.verts ≃ Fin #H.verts := H.verts.equivFin
    let φE : ↥H.edges ≃ Fin #H.edges := H.edges.equivFin
    have hedge_le : ∀ e ∈ H.edges, #(H.inc e) ≤ s := fun e he ↦ (hedge e he).2
    let G := kahnPadHypergraph s H φV φE hedge_le
    have hG_chi : (G.chromaticIndex : ℝ) ≤ (1 + ε) * (Δ : ℝ) :=
      hPS G hΔ_ge (degree_kahnPadHypergraph_le s H φV φE hedge_le hΔ1 hdeg_nat)
        (codegree_kahnPadHypergraph_le s H φV φE hedge_le hB1
          (fun u hu v hv huv ↦ (hcodeg u hu v hv huv).trans hδD_le))
    have hG_chi_D : (G.chromaticIndex : ℝ) ≤ (1 + ε) * D :=
      hG_chi.trans (mul_le_mul_of_nonneg_left hfl_le (by positivity))
    obtain ⟨P, hP, hP_le⟩ :=
      exists_isMatchingPartition_le_kahnPadHypergraph s H φV φE hedge_le
    exact ⟨P, hP,
      (show (#P : ℝ) ≤ (G.chromaticIndex : ℝ) by exact_mod_cast hP_le).trans hG_chi_D⟩

/-- Existence of a large matching via Kahn's chromatic index theorem (`0 ≤ D` form): under the
hypotheses of `MultiHypergraph.kahn_chromaticIndex`, `H` contains a matching `M` satisfying
`#H.edges ≤ (1 + ε) * D * #M`. -/
theorem kahn_matching_mul_le.{u, v} (s : ℕ) (hs : 2 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E) {D : ℝ},
        0 ≤ D →
        (∀ e ∈ H.edges, (H.inc e).Nonempty ∧ #(H.inc e) ≤ s) →
        (∀ v ∈ H.verts, (H.degree v : ℝ) ≤ D) →
        (∀ u ∈ H.verts, ∀ v ∈ H.verts, u ≠ v → (H.codegree u v : ℝ) ≤ δ * D) →
        ∃ M : Finset E, H.IsMatching M ∧ (#H.edges : ℝ) ≤ (1 + ε) * D * (#M : ℝ) := by
  obtain ⟨δ, hδ, hkahn⟩ := kahn_chromaticIndex.{u, v} s hs ε hε
  refine ⟨δ, hδ, fun {V} {E} H {D} hD hedge hdeg hcodeg ↦ ?_⟩
  by_cases hem : H.edges.Nonempty
  · obtain ⟨P, hP, hPcard⟩ := hkahn H hD hedge hdeg hcodeg
    obtain ⟨M, -, hM, hmul⟩ := hP.exists_matching_mul_le hem
    have hmul_r : (#H.edges : ℝ) ≤ (#P : ℝ) * (#M : ℝ) := by exact_mod_cast hmul
    refine ⟨M, hM, hmul_r.trans ?_⟩
    exact mul_le_mul_of_nonneg_right hPcard (Nat.cast_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hem
    refine ⟨∅, isMatching_empty H, ?_⟩
    simp [hem]

/-- Existence of a large matching via Kahn's chromatic index theorem (`0 < D` division form): under
the hypotheses of `MultiHypergraph.kahn_chromaticIndex` with `0 < D`, `H` contains a matching `M`
of cardinality at least `#H.edges / ((1 + ε) * D)`. -/
theorem kahn_matching_card_ge.{u, v} (s : ℕ) (hs : 2 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type u} {E : Type v} (H : MultiHypergraph V E) {D : ℝ},
        0 < D →
        (∀ e ∈ H.edges, (H.inc e).Nonempty ∧ #(H.inc e) ≤ s) →
        (∀ v ∈ H.verts, (H.degree v : ℝ) ≤ D) →
        (∀ u ∈ H.verts, ∀ v ∈ H.verts, u ≠ v → (H.codegree u v : ℝ) ≤ δ * D) →
        ∃ M : Finset E, H.IsMatching M ∧ (#H.edges : ℝ) / ((1 + ε) * D) ≤ (#M : ℝ) := by
  obtain ⟨δ, hδ, hmul_le⟩ := kahn_matching_mul_le.{u, v} s hs ε hε
  refine ⟨δ, hδ, fun {V} {E} H {D} hD hedge hdeg hcodeg ↦ ?_⟩
  obtain ⟨M, hM, hbound⟩ := hmul_le H hD.le hedge hdeg hcodeg
  have hpos : 0 < (1 + ε) * D := by positivity
  exact ⟨M, hM, (div_le_iff₀ hpos).mpr (by linarith)⟩

end KahnTheorem

end MultiHypergraph
