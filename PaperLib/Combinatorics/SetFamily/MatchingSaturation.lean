module

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.Shifting

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Transversal Numbers, Hypergraph Cliques, and Matching Saturation

This module develops transversal (vertex-cover) numbers, isolated-vertex-free set families,
hypergraph cliques, and matching saturation on finite set families under standard Lean axioms:

1. **Vertex covers and transversal number**: `Finset.IsSetVertexCover` and
   `Finset.setVertexCoverNum`, with equivalence to star containment, lower-bound and existence
   characterizations, weak duality `setMatchingNum ℱ ≤ setVertexCoverNum ℱ`, and bijection
   invariance.
2. **Non-isolated families, hypergraph cliques, and matching saturation**:
   `Finset.HasNoIsolatedVertex`, `Finset.HasNoIsolatedVertexOn`, `Finset.IsSetClique`,
   `Finset.setCliqueNum`, and `Finset.IsSetMatchingSaturated`, together with single-edge matching
   increment `setMatchingNum_insert_le`, existence of matching-saturated supersets
   `exists_isSetMatchingSaturated_superset`, and nontrivial ground-set witnesses.

## Main declarations

- `Finset.IsSetVertexCover`, `Finset.isSetVertexCover_def`, `Finset.isSetVertexCover_iff`,
  `Finset.isSetVertexCover_empty_left`, `Finset.IsSetVertexCover.mono_right`,
  `Finset.IsSetVertexCover.anti_left`, `Finset.isSetVertexCover_univ_iff`,
  `Finset.isStarFamily_coe_iff_exists_singleton_isSetVertexCover`,
  `Finset.setVertexCoverNum`, `Finset.setVertexCoverNum_def`, `Finset.setVertexCoverNum_empty`,
  `Finset.le_setVertexCoverNum_iff`, `Finset.lt_setVertexCoverNum_iff`,
  `Finset.setVertexCoverNum_le_card_of_isSetVertexCover`,
  `Finset.exists_isSetVertexCover_card_eq`, `Finset.setMatchingNum_le_setVertexCoverNum`,
  `Finset.setVertexCoverNum_image_equiv`.
- `Finset.HasNoIsolatedVertex`, `Finset.hasNoIsolatedVertex_def`,
  `Finset.hasNoIsolatedVertex_iff`, `Finset.HasNoIsolatedVertex.mono`,
  `Finset.hasNoIsolatedVertex_image_equiv`, `Finset.HasNoIsolatedVertexOn`,
  `Finset.hasNoIsolatedVertexOn_def`, `Finset.hasNoIsolatedVertexOn_iff`,
  `Finset.hasNoIsolatedVertexOn_univ_iff`, `Finset.IsSetClique`, `Finset.isSetClique_def`,
  `Finset.isSetClique_iff`, `Finset.isSetClique_iff_powersetCard_subset`,
  `Finset.IsSetClique.subset`, `Finset.IsSetClique.mono`, `Finset.isSetClique_empty`,
  `Finset.setCliqueNum`, `Finset.setCliqueNum_def`, `Finset.card_le_setCliqueNum_of_isSetClique`,
  `Finset.setCliqueNum_le_iff`, `Finset.exists_isSetClique_card_eq_setCliqueNum`,
  `Finset.setCliqueNum_mono`, `Finset.setCliqueNum_le_card_univ`,
  `Finset.le_setCliqueNum_of_nonempty_sized`, `Finset.setCliqueNum_image_equiv`,
  `Finset.IsSetMatchingSaturated`, `Finset.isSetMatchingSaturated_def`,
  `Finset.isSetMatchingSaturated_iff`, `Finset.setMatchingNum_insert_le`,
  `Finset.exists_isSetMatchingSaturated_superset`,
  `Finset.exists_nontrivial_matchingSaturation_witnesses`.

## References

* Mingyang Guo, Hongliang Lu, *A stability result for almost perfect matchings*,
  arXiv:2404.09720 (2024) (source licensed under CC0 1.0).
-/

public section

open scoped Nat

namespace Finset

/-! ### 1. Vertex covers and transversal number on finite set families -/

section VertexCover

/-- A finite set `T : Finset α` is a *vertex cover* (or *transversal* / *hitting set*) of a
finite set family `ℱ : Finset (Finset α)` if `T` intersects every member `F ∈ ℱ`. -/
def IsSetVertexCover {α : Type*} (ℱ : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ ⦃F⦄, F ∈ ℱ → ¬ Disjoint F T

/-- Definitional unfolding of `Finset.IsSetVertexCover`. -/
theorem isSetVertexCover_def {α : Type*} (ℱ : Finset (Finset α)) (T : Finset α) :
    IsSetVertexCover ℱ T = (∀ ⦃F⦄, F ∈ ℱ → ¬ Disjoint F T) := by
  unfold IsSetVertexCover; rfl

/-- Characterization of `Finset.IsSetVertexCover` by non-disjointness with every member. -/
@[simp, grind =]
theorem isSetVertexCover_iff {α : Type*} {ℱ : Finset (Finset α)} {T : Finset α} :
    IsSetVertexCover ℱ T ↔ ∀ ⦃F⦄, F ∈ ℱ → ¬ Disjoint F T := by
  rw [isSetVertexCover_def]

/-- Every finite set `T` is a vertex cover of the empty family. -/
theorem isSetVertexCover_empty_left {α : Type*} (T : Finset α) :
    IsSetVertexCover (∅ : Finset (Finset α)) T :=
  isSetVertexCover_iff.mpr fun _ hF ↦ (notMem_empty _ hF).elim

/-- Any superset of a vertex cover is a vertex cover. -/
theorem IsSetVertexCover.mono_right {α : Type*} {ℱ : Finset (Finset α)} {T T' : Finset α}
    (hT : IsSetVertexCover ℱ T) (hTT' : T ⊆ T') : IsSetVertexCover ℱ T' :=
  isSetVertexCover_iff.mpr fun _ hF hdisj ↦ isSetVertexCover_iff.mp hT hF (hdisj.mono_right hTT')

/-- Any vertex cover of `ℱ` is also a vertex cover of every subfamily `ℱ' ⊆ ℱ`. -/
theorem IsSetVertexCover.anti_left {α : Type*} {ℱ' ℱ : Finset (Finset α)} {T : Finset α}
    (hT : IsSetVertexCover ℱ T) (hℱ' : ℱ' ⊆ ℱ) : IsSetVertexCover ℱ' T :=
  isSetVertexCover_iff.mpr fun _ hF ↦ isSetVertexCover_iff.mp hT (hℱ' hF)

/-- The full ground set `univ` is a vertex cover of `ℱ` if and only if `∅ ∉ ℱ`. -/
theorem isSetVertexCover_univ_iff {α : Type*} [Fintype α] {ℱ : Finset (Finset α)} :
    IsSetVertexCover ℱ (univ : Finset α) ↔ ∅ ∉ ℱ := by
  rw [isSetVertexCover_iff]
  refine ⟨fun h h0 ↦ h h0 (disjoint_empty_left univ), fun h0 F hF hdisj ↦ ?_⟩
  have hFe : F = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
    Finset.disjoint_left.mp hdisj hx (mem_univ x)
  exact h0 (hFe ▸ hF)

/-- A finite set family is a star family if and only if it admits a singleton vertex cover. -/
theorem isStarFamily_coe_iff_exists_singleton_isSetVertexCover {α : Type*}
    {ℱ : Finset (Finset α)} :
    (ℱ : Set (Finset α)).IsStarFamily ↔ ∃ x : α, IsSetVertexCover ℱ {x} := by
  classical
  rw [Set.isStarFamily_iff]
  refine exists_congr fun x ↦ ?_
  rw [isSetVertexCover_iff]
  refine forall_congr' fun F ↦ ?_
  simp only [mem_coe, disjoint_singleton_right, not_not]

/-- The transversal (vertex-cover) number `τ(ℱ)` of a finite set family `ℱ` on a finite type `α`:
the minimum cardinality of a vertex cover of `ℱ` (and `0` when `∅ ∈ ℱ`, where no vertex cover
exists). -/
noncomputable def setVertexCoverNum {α : Type*} [Fintype α] (ℱ : Finset (Finset α)) : ℕ := by
  classical
  exact (((univ : Finset α).powerset.filter (IsSetVertexCover ℱ)).image Finset.card).min.getD 0

/-- Definitional unfolding of `Finset.setVertexCoverNum`. -/
theorem setVertexCoverNum_def {α : Type*} [Fintype α] (ℱ : Finset (Finset α))
    [DecidablePred (IsSetVertexCover ℱ)] :
    setVertexCoverNum ℱ =
      (((univ : Finset α).powerset.filter (IsSetVertexCover ℱ)).image Finset.card).min.getD 0 := by
  classical
  unfold setVertexCoverNum
  congr

private lemma mem_image_card_vertexCover_univ {α : Type*} [Fintype α] {ℱ : Finset (Finset α)}
    [DecidablePred (IsSetVertexCover ℱ)] (h0 : ∅ ∉ ℱ) :
    #(univ : Finset α) ∈
      ((univ : Finset α).powerset.filter (IsSetVertexCover ℱ)).image Finset.card :=
  mem_image.mpr ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    isSetVertexCover_univ_iff.mpr h0⟩, rfl⟩

/-- Every vertex cover `T` of `ℱ` satisfies `setVertexCoverNum ℱ ≤ #T`. -/
theorem setVertexCoverNum_le_card_of_isSetVertexCover {α : Type*} [Fintype α]
    {ℱ : Finset (Finset α)} {T : Finset α} (hT : IsSetVertexCover ℱ T) :
    setVertexCoverNum ℱ ≤ #T := by
  classical
  rw [setVertexCoverNum_def]
  have hmem : #T ∈ ((univ : Finset α).powerset.filter (IsSetVertexCover ℱ)).image Finset.card :=
    mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ T), hT⟩, rfl⟩
  obtain ⟨m, hm⟩ := Finset.min_of_mem hmem
  have hle := Finset.min_le hmem
  rw [hm] at hle ⊢
  exact WithTop.coe_le_coe.mp hle

/-- The transversal number of the empty family is `0`. -/
@[simp]
theorem setVertexCoverNum_empty {α : Type*} [Fintype α] :
    setVertexCoverNum (∅ : Finset (Finset α)) = 0 :=
  Nat.le_zero.mp (card_empty ▸ setVertexCoverNum_le_card_of_isSetVertexCover
    (isSetVertexCover_empty_left ∅))

/-- Assuming `∅ ∉ ℱ`, there exists a vertex cover `T` of `ℱ` attaining
`#T = setVertexCoverNum ℱ`. -/
theorem exists_isSetVertexCover_card_eq {α : Type*} [Fintype α] {ℱ : Finset (Finset α)}
    (h0 : ∅ ∉ ℱ) : ∃ T : Finset α, IsSetVertexCover ℱ T ∧ #T = setVertexCoverNum ℱ := by
  classical
  obtain ⟨m, hm⟩ := Finset.min_of_mem (mem_image_card_vertexCover_univ h0)
  obtain ⟨T, hT, hcard⟩ := mem_image.mp (Finset.mem_of_min hm)
  rw [setVertexCoverNum_def, hm]
  exact ⟨T, (mem_filter.mp hT).2, hcard⟩

/-- Lower-bound characterization of `setVertexCoverNum`: assuming `∅ ∉ ℱ`, `m ≤ setVertexCoverNum ℱ`
if and only if every vertex cover `T` of `ℱ` satisfies `m ≤ #T`. -/
theorem le_setVertexCoverNum_iff {α : Type*} [Fintype α] {ℱ : Finset (Finset α)} (h0 : ∅ ∉ ℱ)
    {m : ℕ} : m ≤ setVertexCoverNum ℱ ↔ ∀ T : Finset α, IsSetVertexCover ℱ T → m ≤ #T := by
  refine ⟨fun hm T hT ↦ hm.trans (setVertexCoverNum_le_card_of_isSetVertexCover hT), fun h ↦ ?_⟩
  obtain ⟨T, hT, hcard⟩ := exists_isSetVertexCover_card_eq h0
  exact hcard ▸ h T hT

/-- Strict lower-bound characterization of `setVertexCoverNum`: assuming `∅ ∉ ℱ`,
`s < setVertexCoverNum ℱ` if and only if no set `T` of size `≤ s` is a vertex cover of `ℱ`. -/
theorem lt_setVertexCoverNum_iff {α : Type*} [Fintype α] {ℱ : Finset (Finset α)} (h0 : ∅ ∉ ℱ)
    {s : ℕ} : s < setVertexCoverNum ℱ ↔ ∀ T : Finset α, #T ≤ s → ¬ IsSetVertexCover ℱ T := by
  rw [Nat.lt_iff_add_one_le, le_setVertexCoverNum_iff h0]
  exact ⟨fun h T hTs hT ↦ by have := h T hT; omega,
    fun h T hT ↦ by by_contra hlt; exact h T (by omega) hT⟩

/-- Weak duality between matching number and transversal number: assuming `∅ ∉ ℱ`,
`setMatchingNum ℱ ≤ setVertexCoverNum ℱ`. -/
theorem setMatchingNum_le_setVertexCoverNum {α : Type*} [Fintype α] {ℱ : Finset (Finset α)}
    (h0 : ∅ ∉ ℱ) : setMatchingNum ℱ ≤ setVertexCoverNum ℱ := by
  classical
  obtain ⟨T, hT, hTcard⟩ := exists_isSetVertexCover_card_eq h0
  rw [← hTcard, setMatchingNum_le_iff]
  intro M hM
  have hdisj : (M : Set (Finset α)).PairwiseDisjoint (fun F ↦ F ∩ T) :=
    fun F hF G hG hFG ↦ (hM.2 hF hG hFG).mono inter_subset_left inter_subset_left
  calc #M = ∑ _F ∈ M, 1 := by simp
    _ ≤ ∑ F ∈ M, #(F ∩ T) := Finset.sum_le_sum fun F hFM ↦
        card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (isSetVertexCover_iff.mp hT (hM.1 hFM)))
    _ = #(M.biUnion (fun F ↦ F ∩ T)) := (card_biUnion hdisj).symm
    _ ≤ #T := card_le_card fun x hx ↦ by
        obtain ⟨F, _, hxFT⟩ := mem_biUnion.mp hx; exact (mem_inter.mp hxFT).2

/-- Bijection invariance of `setVertexCoverNum` under an equivalence `e : α ≃ β`. -/
theorem setVertexCoverNum_image_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (ℱ : Finset (Finset α)) :
    setVertexCoverNum (ℱ.image (Finset.map e.toEmbedding)) = setVertexCoverNum ℱ := by
  classical
  by_cases h0 : ∅ ∈ ℱ
  · have h0' : (∅ : Finset β) ∈ ℱ.image (Finset.map e.toEmbedding) :=
      mem_image.mpr ⟨∅, h0, map_empty _⟩
    have hem1 : ((univ : Finset β).powerset.filter
        (IsSetVertexCover (ℱ.image (Finset.map e.toEmbedding)))) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun T hT ↦
        isSetVertexCover_iff.mp (mem_filter.mp hT).2 h0' (disjoint_empty_left T)
    have hem2 : ((univ : Finset α).powerset.filter (IsSetVertexCover ℱ)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun T hT ↦
        isSetVertexCover_iff.mp (mem_filter.mp hT).2 h0 (disjoint_empty_left T)
    rw [setVertexCoverNum_def, setVertexCoverNum_def, hem1, hem2]; simp
  · have h0' : (∅ : Finset β) ∉ ℱ.image (Finset.map e.toEmbedding) := fun h ↦ by
      obtain ⟨F, hF, hFeq⟩ := mem_image.mp h
      exact h0 ((map_eq_empty.mp hFeq) ▸ hF)
    refine le_antisymm ?_ ?_
    · obtain ⟨T, hT, hcard⟩ := exists_isSetVertexCover_card_eq h0
      have hT' : IsSetVertexCover (ℱ.image (Finset.map e.toEmbedding)) (T.map e.toEmbedding) :=
        isSetVertexCover_iff.mpr fun G hG hdisj ↦ by
          obtain ⟨F, hF, rfl⟩ := mem_image.mp hG
          exact isSetVertexCover_iff.mp hT hF ((disjoint_map e.toEmbedding).mp hdisj)
      exact (setVertexCoverNum_le_card_of_isSetVertexCover hT').trans
        (by rw [card_map, hcard])
    · obtain ⟨T, hT, hcard⟩ := exists_isSetVertexCover_card_eq h0'
      have hT' : IsSetVertexCover ℱ (T.map e.symm.toEmbedding) :=
        isSetVertexCover_iff.mpr fun F hF hdisj ↦ by
          refine isSetVertexCover_iff.mp hT (mem_image_of_mem _ hF) ?_
          have h1 := (disjoint_map e.toEmbedding).mpr hdisj
          rwa [show (T.map e.symm.toEmbedding).map e.toEmbedding = T by rw [map_map]; simp] at h1
      exact (setVertexCoverNum_le_card_of_isSetVertexCover hT').trans
        (by rw [card_map, hcard])

end VertexCover

/-! ### 2. Non-isolated families, hypergraph cliques, and matching saturation -/

section NonIsolatedAndCliques

/-- A finite set family `ℱ` on `α` has *no isolated vertex* if every `x : α` belongs to at least
one member `F ∈ ℱ`. -/
def HasNoIsolatedVertex {α : Type*} (ℱ : Finset (Finset α)) : Prop :=
  ∀ x : α, ∃ F ∈ ℱ, x ∈ F

/-- Definitional unfolding of `Finset.HasNoIsolatedVertex`. -/
theorem hasNoIsolatedVertex_def {α : Type*} (ℱ : Finset (Finset α)) :
    HasNoIsolatedVertex ℱ = (∀ x : α, ∃ F ∈ ℱ, x ∈ F) := by
  unfold HasNoIsolatedVertex; rfl

/-- Characterization of `Finset.HasNoIsolatedVertex`. -/
@[simp, grind =]
theorem hasNoIsolatedVertex_iff {α : Type*} {ℱ : Finset (Finset α)} :
    HasNoIsolatedVertex ℱ ↔ ∀ x : α, ∃ F ∈ ℱ, x ∈ F := by
  rw [hasNoIsolatedVertex_def]

/-- Monotonicity of `HasNoIsolatedVertex` under enlarging the family. -/
theorem HasNoIsolatedVertex.mono {α : Type*} {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : HasNoIsolatedVertex ℱ) (hsub : ℱ ⊆ 𝒢) : HasNoIsolatedVertex 𝒢 :=
  hasNoIsolatedVertex_iff.mpr fun x ↦
    let ⟨F, hF, hx⟩ := hasNoIsolatedVertex_iff.mp hℱ x; ⟨F, hsub hF, hx⟩

/-- Bijection invariance of `HasNoIsolatedVertex` under an equivalence `e : α ≃ β`. -/
theorem hasNoIsolatedVertex_image_equiv {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) :
    HasNoIsolatedVertex (ℱ.image (Finset.map e.toEmbedding)) ↔ HasNoIsolatedVertex ℱ := by
  simp only [hasNoIsolatedVertex_iff]
  constructor
  · intro h x
    obtain ⟨G, hG, hxG⟩ := h (e x)
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hG
    exact ⟨F, hF, (mem_map_equiv (f := e)).mp hxG |> fun h' ↦ by simpa using h'⟩
  · intro h y
    obtain ⟨F, hF, hyF⟩ := h (e.symm y)
    exact ⟨F.map e.toEmbedding, mem_image_of_mem _ hF, mem_map.mpr ⟨e.symm y, hyF, by simp⟩⟩

/-- A finite set family `ℱ` has *no isolated vertex on `S`* if every `x ∈ S` belongs to at least
one member `F ∈ ℱ`. -/
def HasNoIsolatedVertexOn {α : Type*} (S : Finset α) (ℱ : Finset (Finset α)) : Prop :=
  ∀ x ∈ S, ∃ F ∈ ℱ, x ∈ F

/-- Definitional unfolding of `Finset.HasNoIsolatedVertexOn`. -/
theorem hasNoIsolatedVertexOn_def {α : Type*} (S : Finset α) (ℱ : Finset (Finset α)) :
    HasNoIsolatedVertexOn S ℱ = (∀ x ∈ S, ∃ F ∈ ℱ, x ∈ F) := by
  unfold HasNoIsolatedVertexOn; rfl

/-- Characterization of `Finset.HasNoIsolatedVertexOn`. -/
@[simp, grind =]
theorem hasNoIsolatedVertexOn_iff {α : Type*} {S : Finset α} {ℱ : Finset (Finset α)} :
    HasNoIsolatedVertexOn S ℱ ↔ ∀ x ∈ S, ∃ F ∈ ℱ, x ∈ F := by
  rw [hasNoIsolatedVertexOn_def]

/-- Having no isolated vertex on `univ` coincides with `HasNoIsolatedVertex`. -/
theorem hasNoIsolatedVertexOn_univ_iff {α : Type*} [Fintype α] {ℱ : Finset (Finset α)} :
    HasNoIsolatedVertexOn (univ : Finset α) ℱ ↔ HasNoIsolatedVertex ℱ := by
  simp [hasNoIsolatedVertexOn_iff, hasNoIsolatedVertex_iff]

/-- A finite set `U : Finset α` is a *`k`-clique* in `ℱ` if every `k`-subset of `U` belongs to
`ℱ`. -/
def IsSetClique {α : Type*} (k : ℕ) (ℱ : Finset (Finset α)) (U : Finset α) : Prop :=
  ∀ ⦃A : Finset α⦄, A ⊆ U → #A = k → A ∈ ℱ

/-- Definitional unfolding of `Finset.IsSetClique`. -/
theorem isSetClique_def {α : Type*} (k : ℕ) (ℱ : Finset (Finset α)) (U : Finset α) :
    IsSetClique k ℱ U = (∀ ⦃A : Finset α⦄, A ⊆ U → #A = k → A ∈ ℱ) := by
  unfold IsSetClique; rfl

/-- Characterization of `Finset.IsSetClique`. -/
@[simp, grind =]
theorem isSetClique_iff {α : Type*} {k : ℕ} {ℱ : Finset (Finset α)} {U : Finset α} :
    IsSetClique k ℱ U ↔ ∀ ⦃A : Finset α⦄, A ⊆ U → #A = k → A ∈ ℱ := by
  rw [isSetClique_def]

/-- `U` is a `k`-clique in `ℱ` if and only if `U.powersetCard k ⊆ ℱ`. -/
theorem isSetClique_iff_powersetCard_subset {α : Type*} {k : ℕ} {ℱ : Finset (Finset α)}
    {U : Finset α} : IsSetClique k ℱ U ↔ U.powersetCard k ⊆ ℱ := by
  simp only [isSetClique_iff, subset_iff, mem_powersetCard]
  exact ⟨fun h A hA ↦ h hA.1 hA.2, fun h A hAU hAk ↦ h ⟨hAU, hAk⟩⟩

/-- Any subset of a `k`-clique is a `k`-clique. -/
theorem IsSetClique.subset {α : Type*} {k : ℕ} {ℱ : Finset (Finset α)} {U' U : Finset α}
    (hU : IsSetClique k ℱ U) (hsub : U' ⊆ U) : IsSetClique k ℱ U' :=
  isSetClique_iff.mpr fun _ hA hAk ↦ isSetClique_iff.mp hU (hA.trans hsub) hAk

/-- Monotonicity of `IsSetClique` under enlarging the family. -/
theorem IsSetClique.mono {α : Type*} {k : ℕ} {ℱ 𝒢 : Finset (Finset α)} {U : Finset α}
    (hU : IsSetClique k ℱ U) (hsub : ℱ ⊆ 𝒢) : IsSetClique k 𝒢 U :=
  isSetClique_iff.mpr fun _ hA hAk ↦ hsub (isSetClique_iff.mp hU hA hAk)

/-- For `1 ≤ k`, the empty set is vacuously a `k`-clique in every family `ℱ`. -/
theorem isSetClique_empty {α : Type*} {k : ℕ} (hk : 1 ≤ k) (ℱ : Finset (Finset α)) :
    IsSetClique k ℱ ∅ :=
  isSetClique_iff.mpr fun A hA hAk ↦ by rw [subset_empty.mp hA, card_empty] at hAk; omega

/-- The `k`-clique number `ω_k(ℱ)` of a finite set family `ℱ` on a finite type `α`: the maximum
cardinality of a `k`-clique `U ⊆ univ` in `ℱ`. -/
noncomputable def setCliqueNum {α : Type*} [Fintype α] (k : ℕ) (ℱ : Finset (Finset α)) : ℕ := by
  classical
  exact ((univ : Finset α).powerset.filter (IsSetClique k ℱ)).sup Finset.card

/-- Definitional unfolding of `Finset.setCliqueNum`. -/
theorem setCliqueNum_def {α : Type*} [Fintype α] (k : ℕ) (ℱ : Finset (Finset α))
    [DecidablePred (IsSetClique k ℱ)] :
    setCliqueNum k ℱ = ((univ : Finset α).powerset.filter (IsSetClique k ℱ)).sup Finset.card := by
  classical
  unfold setCliqueNum; congr

/-- Every `k`-clique `U` in `ℱ` satisfies `#U ≤ setCliqueNum k ℱ`. -/
theorem card_le_setCliqueNum_of_isSetClique {α : Type*} [Fintype α] {k : ℕ}
    {ℱ : Finset (Finset α)} {U : Finset α} (hU : IsSetClique k ℱ U) :
    #U ≤ setCliqueNum k ℱ := by
  classical
  rw [setCliqueNum_def]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ U), hU⟩)

/-- Upper-bound characterization of `setCliqueNum k ℱ`: `setCliqueNum k ℱ ≤ m` if and only if
every `k`-clique `U` in `ℱ` has `#U ≤ m`. -/
theorem setCliqueNum_le_iff {α : Type*} [Fintype α] {k m : ℕ} {ℱ : Finset (Finset α)} :
    setCliqueNum k ℱ ≤ m ↔ ∀ U : Finset α, IsSetClique k ℱ U → #U ≤ m := by
  classical
  refine ⟨fun h U hU ↦ (card_le_setCliqueNum_of_isSetClique hU).trans h, fun h ↦ ?_⟩
  rw [setCliqueNum_def]
  exact Finset.sup_le fun U hU ↦ h U (mem_filter.mp hU).2

/-- For `1 ≤ k`, there exists a `k`-clique `U` in `ℱ` attaining `#U = setCliqueNum k ℱ`. -/
theorem exists_isSetClique_card_eq_setCliqueNum {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset α)) :
    ∃ U : Finset α, IsSetClique k ℱ U ∧ #U = setCliqueNum k ℱ := by
  classical
  have hne : ((univ : Finset α).powerset.filter (IsSetClique k ℱ)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), isSetClique_empty hk ℱ⟩⟩
  obtain ⟨U, hU, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [setCliqueNum_def]
  exact ⟨U, (mem_filter.mp hU).2, hmax.symm⟩

/-- Monotonicity of `setCliqueNum` with respect to family inclusion. -/
theorem setCliqueNum_mono {α : Type*} [Fintype α] {k : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (hsub : ℱ ⊆ 𝒢) : setCliqueNum k ℱ ≤ setCliqueNum k 𝒢 :=
  setCliqueNum_le_iff.mpr fun _ hU ↦ card_le_setCliqueNum_of_isSetClique (hU.mono hsub)

/-- The `k`-clique number never exceeds `Fintype.card α`. -/
theorem setCliqueNum_le_card_univ {α : Type*} [Fintype α] (k : ℕ) (ℱ : Finset (Finset α)) :
    setCliqueNum k ℱ ≤ Fintype.card α :=
  setCliqueNum_le_iff.mpr fun U _ ↦ card_le_univ U

/-- Any nonempty `k`-uniform family has `k`-clique number at least `k`. -/
theorem le_setCliqueNum_of_nonempty_sized {α : Type*} [Fintype α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) (hsz : (ℱ : Set (Finset α)).Sized k) :
    k ≤ setCliqueNum k ℱ := by
  obtain ⟨F, hF⟩ := hne
  have hFk : #F = k := hsz hF
  have hcl : IsSetClique k ℱ F := isSetClique_iff.mpr fun A hAF hAk ↦
    (eq_of_subset_of_card_le hAF (by omega)) ▸ hF
  calc k = #F := hFk.symm
    _ ≤ setCliqueNum k ℱ := card_le_setCliqueNum_of_isSetClique hcl

/-- Bijection invariance of `setCliqueNum` under an equivalence `e : α ≃ β`. -/
theorem setCliqueNum_image_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (k : ℕ) (ℱ : Finset (Finset α)) :
    setCliqueNum k (ℱ.image (Finset.map e.toEmbedding)) = setCliqueNum k ℱ := by
  refine le_antisymm ?_ ?_
  · rw [setCliqueNum_le_iff]
    intro U hU
    let V : Finset α := U.map e.symm.toEmbedding
    have hV : IsSetClique k ℱ V := isSetClique_iff.mpr fun A hAV hAk ↦ by
      have hAmap : A.map e.toEmbedding ⊆ U := fun y hy ↦ by
        obtain ⟨x, hxA, rfl⟩ := mem_map.mp hy
        obtain ⟨y', hy'U, hEq⟩ := mem_map.mp (hAV hxA)
        have : e x = y' := by simpa using congrArg e hEq.symm
        exact this ▸ hy'U
      obtain ⟨B, hB, hBeq⟩ := mem_image.mp (isSetClique_iff.mp hU hAmap (by rw [card_map, hAk]))
      exact (Finset.map_injective e.toEmbedding hBeq) ▸ hB
    calc #U = #V := (card_map _).symm
      _ ≤ setCliqueNum k ℱ := card_le_setCliqueNum_of_isSetClique hV
  · rw [setCliqueNum_le_iff]
    intro U hU
    let V : Finset β := U.map e.toEmbedding
    have hV : IsSetClique k (ℱ.image (Finset.map e.toEmbedding)) V :=
      isSetClique_iff.mpr fun B hBV hBk ↦ by
        let A : Finset α := B.map e.symm.toEmbedding
        have hAU : A ⊆ U := fun x hx ↦ by
          obtain ⟨y, hyB, rfl⟩ := mem_map.mp hx
          obtain ⟨x', hx'U, hEq⟩ := mem_map.mp (hBV hyB)
          have : e.symm y = x' := by simpa using congrArg e.symm hEq.symm
          exact this ▸ hx'U
        have hAℱ : A ∈ ℱ := isSetClique_iff.mp hU hAU (by rw [card_map, hBk])
        have hAB : A.map e.toEmbedding = B := by rw [map_map]; simp
        exact hAB ▸ mem_image_of_mem _ hAℱ
    calc #U = #V := (card_map _).symm
      _ ≤ setCliqueNum k (ℱ.image (Finset.map e.toEmbedding)) :=
        card_le_setCliqueNum_of_isSetClique hV

/-- A `k`-uniform family `ℱ` is *`s`-matching-saturated* if `setMatchingNum ℱ ≤ s` and adjoining
any missing `k`-subset `F ∉ ℱ` raises the matching number to `s + 1`. -/
def IsSetMatchingSaturated {α : Type*} [DecidableEq α] (k s : ℕ)
    (ℱ : Finset (Finset α)) : Prop :=
  (ℱ : Set (Finset α)).Sized k ∧ setMatchingNum ℱ ≤ s ∧
    ∀ ⦃F : Finset α⦄, #F = k → F ∉ ℱ → setMatchingNum (insert F ℱ) = s + 1

/-- Definitional unfolding of `Finset.IsSetMatchingSaturated`. -/
theorem isSetMatchingSaturated_def {α : Type*} [DecidableEq α] (k s : ℕ)
    (ℱ : Finset (Finset α)) :
    IsSetMatchingSaturated k s ℱ =
      ((ℱ : Set (Finset α)).Sized k ∧ setMatchingNum ℱ ≤ s ∧
        ∀ ⦃F : Finset α⦄, #F = k → F ∉ ℱ → setMatchingNum (insert F ℱ) = s + 1) := by
  unfold IsSetMatchingSaturated; rfl

/-- Characterization of `Finset.IsSetMatchingSaturated`. -/
@[simp, grind =]
theorem isSetMatchingSaturated_iff {α : Type*} [DecidableEq α] {k s : ℕ}
    {ℱ : Finset (Finset α)} :
    IsSetMatchingSaturated k s ℱ ↔
      (ℱ : Set (Finset α)).Sized k ∧ setMatchingNum ℱ ≤ s ∧
        ∀ ⦃F : Finset α⦄, #F = k → F ∉ ℱ → setMatchingNum (insert F ℱ) = s + 1 := by
  rw [isSetMatchingSaturated_def]

/-- Inserting a single set into a family increases its matching number by at most `1`. -/
theorem setMatchingNum_insert_le {α : Type*} [DecidableEq α] (F : Finset α)
    (ℱ : Finset (Finset α)) : setMatchingNum (insert F ℱ) ≤ setMatchingNum ℱ + 1 := by
  rw [setMatchingNum_le_iff]
  intro M hM
  have hsub : M.erase F ⊆ ℱ := fun A hA ↦ by
    obtain ⟨hAF, hAM⟩ := mem_erase.mp hA
    exact (mem_insert.mp (hM.1 hAM)).resolve_left hAF
  have hle := le_setMatchingNum_of_isSetMatching ⟨hsub, hM.2.subset (erase_subset F M)⟩
  by_cases hFM : F ∈ M
  · have := card_erase_add_one hFM; omega
  · rw [erase_eq_of_notMem hFM] at hle; omega

/-- Every `k`-uniform family `ℱ` with `setMatchingNum ℱ ≤ s` on a finite ground type extends to
an `s`-matching-saturated `k`-uniform family `ℱ' ⊇ ℱ`. -/
theorem exists_isSetMatchingSaturated_superset {α : Type*} [Finite α] [DecidableEq α] {k s : ℕ}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hm : setMatchingNum ℱ ≤ s) :
    ∃ ℱ' : Finset (Finset α), ℱ ⊆ ℱ' ∧ IsSetMatchingSaturated k s ℱ' := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let 𝒞 : Finset (Finset (Finset α)) :=
    (((univ : Finset α).powersetCard k).powerset).filter
      (fun 𝒢 ↦ ℱ ⊆ 𝒢 ∧ setMatchingNum 𝒢 ≤ s)
  have hℱmem : ℱ ∈ 𝒞 := mem_filter.mpr
    ⟨mem_powerset.mpr fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ A, hsz hA⟩, Subset.rfl, hm⟩
  obtain ⟨ℱ', hℱ'𝒞, hmax⟩ := Finset.exists_max_image 𝒞 Finset.card ⟨ℱ, hℱmem⟩
  obtain ⟨hℱ'pow, hℱsub, hℱ'm⟩ := mem_filter.mp hℱ'𝒞
  have hℱ'sz : (ℱ' : Set (Finset α)).Sized k :=
    fun A hA ↦ (mem_powersetCard.mp (mem_powerset.mp hℱ'pow hA)).2
  refine ⟨ℱ', hℱsub, isSetMatchingSaturated_iff.mpr ⟨hℱ'sz, hℱ'm, fun F hFk hFnot ↦ ?_⟩⟩
  have hle : setMatchingNum (insert F ℱ') ≤ s + 1 :=
    (setMatchingNum_insert_le F ℱ').trans (Nat.add_le_add_right hℱ'm 1)
  have hgt : s < setMatchingNum (insert F ℱ') := by
    by_contra hle'
    have hins𝒞 : insert F ℱ' ∈ 𝒞 := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_powersetCard.mpr ⟨subset_univ F, hFk⟩)
        (mem_powerset.mp hℱ'pow)), hℱsub.trans (subset_insert F ℱ'), by omega⟩
    have hcard := hmax (insert F ℱ') hins𝒞
    rw [card_insert_of_notMem hFnot] at hcard; omega
  omega

end NonIsolatedAndCliques

/-! ### 3. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witnesses on `Fin 4`: the complete `2`-graph `univ.powersetCard 2` has
no isolated vertex, `2`-clique number `4`, matching number `2`, and is `2`-matching-saturated;
meanwhile `{{0, 2}}` is not `1`-matching-saturated because inserting `{0, 1}` keeps the matching
number at most `1 ≠ 2`. -/
theorem exists_nontrivial_matchingSaturation_witnesses :
    Nontrivial (Fin 4) ∧
      (HasNoIsolatedVertex ((univ : Finset (Fin 4)).powersetCard 2) ∧
        setCliqueNum 2 ((univ : Finset (Fin 4)).powersetCard 2) = 4 ∧
        setMatchingNum ((univ : Finset (Fin 4)).powersetCard 2) = 2 ∧
        IsSetMatchingSaturated 2 2 ((univ : Finset (Fin 4)).powersetCard 2)) ∧
      ¬ IsSetMatchingSaturated 2 1 ({{0, 2}} : Finset (Finset (Fin 4))) := by
  have hm_univ : setMatchingNum ((univ : Finset (Fin 4)).powersetCard 2) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [setMatchingNum_le_iff]; intro M hM
      have hle : #M * 2 ≤ 4 := calc
        #M * 2 = ∑ A ∈ M, #A := by
          rw [Finset.sum_congr rfl fun A hA ↦ (mem_powersetCard.mp (hM.1 hA)).2]; simp
        _ = #(M.biUnion id) := (card_biUnion fun A hA B hB hne ↦ hM.2 hA hB hne).symm
        _ ≤ 4 := card_le_univ _
      omega
    · let M : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
      have hM : IsSetMatching M ((univ : Finset (Fin 4)).powersetCard 2) := by
        rw [isSetMatching_iff]; refine ⟨by decide, fun A hA B hB hAB ↦ ?_⟩
        rcases mem_insert.mp hA with rfl | hA'
        · rcases mem_insert.mp hB with rfl | hB'
          · exact (hAB rfl).elim
          · rw [mem_singleton.mp hB']; decide
        · have hAeq := mem_singleton.mp hA'
          subst hAeq
          rcases mem_insert.mp hB with rfl | hB'
          · decide
          · exact (hAB (mem_singleton.mp hB').symm).elim
      calc 2 = #M := by decide
        _ ≤ setMatchingNum ((univ : Finset (Fin 4)).powersetCard 2) :=
          le_setMatchingNum_of_isSetMatching hM
  refine ⟨inferInstance, ⟨?_, ?_, hm_univ, ?_⟩, ?_⟩
  · exact hasNoIsolatedVertex_iff.mpr fun x ↦ by
      obtain ⟨y, hy⟩ : ∃ y : Fin 4, y ≠ x :=
        if hx : x = 0 then ⟨1, by rw [hx]; decide⟩ else ⟨0, Ne.symm hx⟩
      exact ⟨{x, y}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hy.symm⟩, mem_insert_self _ _⟩
  · refine le_antisymm (setCliqueNum_le_card_univ 2 _) ?_
    exact card_le_setCliqueNum_of_isSetClique (U := (univ : Finset (Fin 4)))
      (isSetClique_iff.mpr fun A _ hA ↦ mem_powersetCard.mpr ⟨subset_univ A, hA⟩)
  · exact isSetMatchingSaturated_iff.mpr
      ⟨fun A hA ↦ (mem_powersetCard.mp hA).2, hm_univ.le, fun F hFk hFnot ↦
        (hFnot (mem_powersetCard.mpr ⟨subset_univ F, hFk⟩)).elim⟩
  · intro hsat
    have hins := (isSetMatchingSaturated_iff.mp hsat).2.2 (F := ({0, 1} : Finset (Fin 4)))
      (by decide) (by decide)
    have hle1 : setMatchingNum
        (insert ({0, 1} : Finset (Fin 4)) ({{0, 2}} : Finset (Finset (Fin 4)))) ≤ 1 := by
      rw [setMatchingNum_le_iff]; intro M hM
      by_contra hgt
      obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < #M)
      have h0A : (0 : Fin 4) ∈ A := by
        rcases mem_insert.mp (hM.1 hA) with rfl | hA'
        · decide
        · rw [mem_singleton.mp hA']; decide
      have h0B : (0 : Fin 4) ∈ B := by
        rcases mem_insert.mp (hM.1 hB) with rfl | hB'
        · decide
        · rw [mem_singleton.mp hB']; decide
      exact Finset.disjoint_left.mp (hM.2 hA hB hAB) h0A h0B
    omega

end Witnesses

end Finset
