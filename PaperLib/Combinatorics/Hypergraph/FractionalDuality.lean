module

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Hypergraph Set Covers, Anticliques, and Matrix Fractional Linear Programs

This module develops textbook definitions, duality bridges, and weak linear-programming bounds for
incidence matrices, set-valued transpose duals (`Hypergraph.setDual`), discrete hypergraph set
covers and anticliques (`Hypergraph.IsSetCover`, `Hypergraph.IsAnticlique`), matrix fractional LP
programs (`Matrix.IsFracMatching`, `Matrix.IsFracVertexCover`, `Matrix.IsFracSetCover`,
`Matrix.IsFracAnticlique`), matrix strong LP duality under standard Lean axioms, and hypergraph
fractional matchings, vertex covers, set covers, and anticliques (`Hypergraph.IsFracVertexCoverOn`,
`Hypergraph.IsFracMatching`, `Hypergraph.IsFracSetCover`, `Hypergraph.IsFracAnticlique`).

## Main declarations

- `Hypergraph.incidenceMatrix`, `Hypergraph.setDual`, `Hypergraph.setDual_hasNonemptyEdges_iff`,
  `Hypergraph.sUnion_edgeSet_setDual_eq_iff`, `Hypergraph.transpose_incidenceMatrix_eq_setDual`,
  `Hypergraph.IsSetCover`, `Hypergraph.setCoverNum`, `Hypergraph.exists_isSetCover_iff`,
  `Hypergraph.setCoverNum_eq_setDual_vertexCoverNum`, `Hypergraph.IsAnticlique`,
  `Hypergraph.anticliqueNum`, `Hypergraph.isAnticlique_iff_isIndepSet_primalGraph`.
- `Matrix.IsFracMatching`, `Matrix.fracMatchingNum`, `Matrix.IsFracVertexCover`,
  `Matrix.fracVertexCoverNum`, `Matrix.IsFracSetCover`, `Matrix.fracSetCoverNum`,
  `Matrix.IsFracAnticlique`, `Matrix.fracAnticliqueNum`,
  `Matrix.exists_isFracMatching_and_isFracVertexCover_eq_of_feasible`,
  `Matrix.fracMatchingNum_eq_fracVertexCoverNum`,
  `Matrix.exists_isFracAnticlique_and_isFracSetCover_eq_of_feasible`,
  `Matrix.fracAnticliqueNum_eq_fracSetCoverNum`.
- `Hypergraph.IsFracVertexCoverOn`, `Hypergraph.fracVertexCoverNum`,
  `Hypergraph.fracVertexCoverNum_eq_sInf_on`, `Hypergraph.fracVertexCoverNum_eq_sInf_le_one`,
  `Hypergraph.fracVertexCoverNum_eq_sInf_on_le_one`, `Hypergraph.IsFracMatching`,
  `Hypergraph.fracMatchingCost`, `Hypergraph.fracMatchingNum`, `Hypergraph.IsFracSetCover`,
  `Hypergraph.fracSetCoverNum`, `Hypergraph.fracSetCoverNum_eq_sInf_le_one`,
  `Hypergraph.IsFracAnticlique`, `Hypergraph.fracAnticliqueNum`,
  `Hypergraph.fracMatchingNum_le_fracVertexCoverNum`,
  `Hypergraph.fracAnticliqueNum_le_fracSetCoverNum`.

## References

* Jacek Gulgowski, Paweł Sawicki, *Compactness in Combinatorial Banach Spaces and Beyond*,
  arXiv:2610.09810 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

private lemma indicator_nonneg' {α : Type*} (s : Set α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : α) : 0 ≤ s.indicator f x := by
  classical
  rw [Set.indicator_apply]
  split_ifs
  · exact hf x
  · exact le_rfl

private lemma sum_indicator_one_filter_eq_ncard {α : Type*} [Finite α]
    (s : Finset α) (A : Set α) (hA : A ⊆ s) :
    ∑ x ∈ s, A.indicator (1 : α → ℝ) x = (A.ncard : ℝ) := by
  classical
  rw [Set.ncard_eq_toFinset_card A (Set.toFinite A),
    ← Finset.sum_filter_add_sum_filter_not s (· ∈ A)]
  have hz : ∑ x ∈ s.filter (· ∉ A), A.indicator (1 : α → ℝ) x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hx).2 1
  have hf : s.filter (· ∈ A) = (Set.toFinite A).toFinset := by
    ext x; simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA h, h⟩⟩
  have hcongr : ∑ x ∈ s.filter (· ∈ A), A.indicator (1 : α → ℝ) x =
      ∑ _ ∈ (Set.toFinite A).toFinset, (1 : ℝ) :=
    Finset.sum_congr hf fun x hx ↦ Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx) 1
  rw [hz, add_zero, hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### 1. Incidence Matrices, Set-Valued Hypergraph Duals, Set Covers, and Anticliques -/

namespace Hypergraph

section IncidenceMatrix

variable {V : Type*}

/-- The `{0, 1}` incidence matrix of `v : Fin n → V` and `e : Fin m → Set V`. -/
noncomputable def incidenceMatrix {n m : ℕ} (v : Fin n → V) (e : Fin m → Set V) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (e j).indicator (1 : V → ℝ) (v i)

lemma incidenceMatrix_def {n m : ℕ} (v : Fin n → V) (e : Fin m → Set V) :
    incidenceMatrix v e = Matrix.of fun i j ↦ (e j).indicator (1 : V → ℝ) (v i) := by rfl

@[simp] theorem incidenceMatrix_apply {n m : ℕ} (v : Fin n → V) (e : Fin m → Set V)
    (i : Fin n) (j : Fin m) : incidenceMatrix v e i j = (e j).indicator (1 : V → ℝ) (v i) := by rfl

@[grind =] theorem incidenceMatrix_apply_eq_one_iff {n m : ℕ} (v : Fin n → V)
    (e : Fin m → Set V) (i : Fin n) (j : Fin m) : incidenceMatrix v e i j = 1 ↔ v i ∈ e j := by
  classical
  simp [incidenceMatrix_apply, Set.indicator_apply]

@[grind =] theorem incidenceMatrix_apply_eq_zero_iff {n m : ℕ} (v : Fin n → V)
    (e : Fin m → Set V) (i : Fin n) (j : Fin m) : incidenceMatrix v e i j = 0 ↔ v i ∉ e j := by
  classical
  simp [incidenceMatrix_apply, Set.indicator_apply]

theorem incidenceMatrix_nonneg {n m : ℕ} (v : Fin n → V) (e : Fin m → Set V)
    (i : Fin n) (j : Fin m) : 0 ≤ incidenceMatrix v e i j :=
  indicator_nonneg' (e j) (fun _ ↦ zero_le_one) (v i)

theorem incidenceMatrix_le_one {n m : ℕ} (v : Fin n → V) (e : Fin m → Set V)
    (i : Fin n) (j : Fin m) : incidenceMatrix v e i j ≤ 1 := by
  classical
  rw [incidenceMatrix_apply, Set.indicator_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem incidenceMatrix_eq_zero_or_one {n m : ℕ} (v : Fin n → V) (e : Fin m → Set V)
    (i : Fin n) (j : Fin m) : incidenceMatrix v e i j = 0 ∨ incidenceMatrix v e i j = 1 := by
  classical
  rw [incidenceMatrix_apply, Set.indicator_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

end IncidenceMatrix

section SetDual

variable {V : Type*}

/-- The *set-valued transpose dual* `H.setDual : Hypergraph (Set V)` of `H`. -/
def setDual (H : Hypergraph V) : Hypergraph (Set V) where
  vertexSet := E(H)
  edgeSet := (fun v : V ↦ {e ∈ E(H) | v ∈ e}) '' V(H)
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, _, h⟩ _ he ↦ (h ▸ he).1

@[simp] theorem setDual_vertexSet (H : Hypergraph V) : V(H.setDual) = E(H) := by rfl

theorem setDual_edgeSet (H : Hypergraph V) :
    E(H.setDual) = (fun v : V ↦ {e ∈ E(H) | v ∈ e}) '' V(H) := by rfl

@[simp, grind =] theorem mem_setDual_edgeSet_iff {H : Hypergraph V} {f : Set (Set V)} :
    f ∈ E(H.setDual) ↔ ∃ v ∈ V(H), {e ∈ E(H) | v ∈ e} = f := by rfl

theorem setDual_edgeSet_eq_image_incEdges (H : Hypergraph V) :
    E(H.setDual) = H.incEdges '' V(H) := by rfl

/-- `H.setDual` has nonempty hyperedges iff `H` has no isolated vertices (`⋃₀ E(H) = V(H)`). -/
theorem setDual_hasNonemptyEdges_iff (H : Hypergraph V) :
    H.setDual.HasNonemptyEdges ↔ ⋃₀ E(H) = V(H) := by
  rw [hasNonemptyEdges_def, Set.Subset.antisymm_iff]
  refine ⟨fun hne ↦ ⟨H.sUnion_edgeSet_subset_vertexSet, fun v hv ↦ ?_⟩, ?_⟩
  · obtain ⟨e, he, hve⟩ := hne _ ⟨v, hv, rfl⟩; exact Set.mem_sUnion_of_mem hve he
  · rintro ⟨_, hcov⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨e, he, hve⟩ := Set.mem_sUnion.mp (hcov hv); exact ⟨e, he, hve⟩

/-- `H.setDual` covers all its vertices by hyperedges iff `H` has nonempty hyperedges. -/
theorem sUnion_edgeSet_setDual_eq_iff (H : Hypergraph V) :
    ⋃₀ E(H.setDual) = V(H.setDual) ↔ H.HasNonemptyEdges := by
  rw [setDual_vertexSet, Set.Subset.antisymm_iff, hasNonemptyEdges_def]
  refine ⟨fun ⟨_, hcov⟩ e he ↦ ?_,
    fun hne ↦ ⟨H.setDual.sUnion_edgeSet_subset_vertexSet, fun e he ↦ ?_⟩⟩
  · obtain ⟨_, ⟨_, _, rfl⟩, he_mem⟩ := Set.mem_sUnion.mp (hcov he); exact ⟨_, he_mem.2⟩
  · obtain ⟨v, hve⟩ := hne e he
    refine Set.mem_sUnion.mpr ⟨{f ∈ E(H) | v ∈ f}, ?_, he, hve⟩
    exact ⟨v, H.mem_vertexSet_of_mem_edgeSet he hve, rfl⟩

/-- **Transpose compatibility for `Hypergraph.incidenceMatrix`**. -/
theorem transpose_incidenceMatrix_eq_setDual {n m : ℕ} (H : Hypergraph V)
    (v : Fin n → V) (e : Fin m → Set V) (he : ∀ j, e j ∈ E(H)) :
    (incidenceMatrix v e)ᵀ = incidenceMatrix e (fun i ↦ {f ∈ E(H) | v i ∈ f}) := by
  classical
  ext j i
  simp [incidenceMatrix_apply, Set.indicator_apply, he j]

end SetDual

section SetCoverAndAnticlique

variable {V : Type*}

/-- A collection `𝒞 : Set (Set V)` is a *set cover* of `H` if `𝒞 ⊆ E(H)` and `V(H) ⊆ ⋃₀ 𝒞`. -/
def IsSetCover (H : Hypergraph V) (𝒞 : Set (Set V)) : Prop := 𝒞 ⊆ E(H) ∧ V(H) ⊆ ⋃₀ 𝒞

lemma isSetCover_def (H : Hypergraph V) (𝒞 : Set (Set V)) :
    H.IsSetCover 𝒞 ↔ 𝒞 ⊆ E(H) ∧ V(H) ⊆ ⋃₀ 𝒞 := by rfl

@[grind =] theorem isSetCover_iff {H : Hypergraph V} {𝒞 : Set (Set V)} :
    H.IsSetCover 𝒞 ↔ 𝒞 ⊆ E(H) ∧ V(H) ⊆ ⋃₀ 𝒞 := by rfl

theorem IsSetCover.mono {H : Hypergraph V} {𝒞 𝒞' : Set (Set V)} (h𝒞 : H.IsSetCover 𝒞)
    (hsub : 𝒞 ⊆ 𝒞') (hE : 𝒞' ⊆ E(H)) : H.IsSetCover 𝒞' :=
  ⟨hE, h𝒞.2.trans (Set.sUnion_mono hsub)⟩

theorem isSetCover_edgeSet_iff (H : Hypergraph V) : H.IsSetCover E(H) ↔ ⋃₀ E(H) = V(H) := by
  rw [isSetCover_iff, Set.Subset.antisymm_iff]
  exact ⟨fun ⟨_, hV⟩ ↦ ⟨H.sUnion_edgeSet_subset_vertexSet, hV⟩, fun ⟨_, hV⟩ ↦ ⟨Set.Subset.rfl, hV⟩⟩

theorem exists_isSetCover_iff (H : Hypergraph V) : (∃ 𝒞, H.IsSetCover 𝒞) ↔ ⋃₀ E(H) = V(H) :=
  ⟨fun ⟨_, h𝒞E, hV𝒞⟩ ↦ Set.Subset.antisymm H.sUnion_edgeSet_subset_vertexSet
    (hV𝒞.trans (Set.sUnion_mono h𝒞E)), fun hcov ↦ ⟨E(H), (H.isSetCover_edgeSet_iff).mpr hcov⟩⟩

@[simp] theorem bot_isSetCover_iff {𝒞 : Set (Set V)} : (⊥ : Hypergraph V).IsSetCover 𝒞 ↔ 𝒞 = ∅ := by
  simp [isSetCover_iff]

/-- The *extended set-cover number* of `H`. -/
noncomputable def setCoverNum (H : Hypergraph V) : ℕ∞ :=
  sInf (Set.encard '' {𝒞 : Set (Set V) | H.IsSetCover 𝒞})

lemma setCoverNum_def (H : Hypergraph V) :
    H.setCoverNum = sInf (Set.encard '' {𝒞 : Set (Set V) | H.IsSetCover 𝒞}) := by rfl

theorem IsSetCover.setCoverNum_le_encard {H : Hypergraph V} {𝒞 : Set (Set V)}
    (h𝒞 : H.IsSetCover 𝒞) : H.setCoverNum ≤ 𝒞.encard :=
  sInf_le (Set.mem_image_of_mem Set.encard h𝒞)

@[simp] theorem bot_setCoverNum : (⊥ : Hypergraph V).setCoverNum = 0 :=
  nonpos_iff_eq_zero.mp <| Set.encard_empty ▸ (bot_isSetCover_iff.mpr rfl).setCoverNum_le_encard

/-- **Set-cover / vertex-cover duality with `H.setDual`.** -/
theorem isSetCover_iff_isVertexCover_setDual {H : Hypergraph V} {𝒞 : Set (Set V)} :
    H.IsSetCover 𝒞 ↔ 𝒞 ⊆ V(H.setDual) ∧ H.setDual.IsVertexCover 𝒞 := by
  rw [isSetCover_iff, setDual_vertexSet, isVertexCover_iff]
  refine and_congr_right fun h𝒞E ↦ ?_
  simp only [setDual_edgeSet, Set.mem_image, forall_exists_index, and_imp]
  refine ⟨fun hcov _ v hv heq ↦ ?_, fun hvc v hv ↦ ?_⟩
  · obtain ⟨e, he𝒞, hve⟩ := Set.mem_sUnion.mp (hcov hv)
    exact ⟨e, heq ▸ show e ∈ {e ∈ E(H) | v ∈ e} from ⟨h𝒞E he𝒞, hve⟩, he𝒞⟩
  · obtain ⟨e, he_mem, he𝒞⟩ := hvc {e ∈ E(H) | v ∈ e} v hv rfl
    exact Set.mem_sUnion_of_mem he_mem.2 he𝒞

theorem IsSetCover.isVertexCover_setDual {H : Hypergraph V} {𝒞 : Set (Set V)}
    (h𝒞 : H.IsSetCover 𝒞) : H.setDual.IsVertexCover 𝒞 :=
  (isSetCover_iff_isVertexCover_setDual.mp h𝒞).2

theorem setCoverNum_eq_setDual_vertexCoverNum (H : Hypergraph V) :
    H.setCoverNum = H.setDual.vertexCoverNum := by
  refine le_antisymm ?_ ?_
  · rw [H.setDual.vertexCoverNum_def]; refine le_sInf ?_; rintro _ ⟨𝒯, h𝒯, rfl⟩
    have h𝒯' : H.IsSetCover (𝒯 ∩ V(H.setDual)) :=
      isSetCover_iff_isVertexCover_setDual.mpr ⟨Set.inter_subset_right, h𝒯.inter_vertexSet⟩
    exact h𝒯'.setCoverNum_le_encard.trans (Set.encard_mono Set.inter_subset_left)
  · rw [H.setCoverNum_def]; refine le_sInf ?_; rintro _ ⟨𝒞, h𝒞, rfl⟩
    exact h𝒞.isVertexCover_setDual.vertexCoverNum_le_encard

/-- A vertex subset `S : Set V` is an *anticlique* of `H` if `S ⊆ V(H)` and every hyperedge
`e ∈ E(H)` meets `S` in at most one vertex. -/
def IsAnticlique (H : Hypergraph V) (S : Set V) : Prop :=
  S ⊆ V(H) ∧ ∀ e ∈ E(H), (e ∩ S).Subsingleton

lemma isAnticlique_def (H : Hypergraph V) (S : Set V) :
    H.IsAnticlique S ↔ S ⊆ V(H) ∧ ∀ e ∈ E(H), (e ∩ S).Subsingleton := by rfl

@[grind =] theorem isAnticlique_iff {H : Hypergraph V} {S : Set V} :
    H.IsAnticlique S ↔ S ⊆ V(H) ∧ ∀ e ∈ E(H), (e ∩ S).Subsingleton := by rfl

@[simp] theorem isAnticlique_empty (H : Hypergraph V) : H.IsAnticlique ∅ :=
  ⟨Set.empty_subset _, fun _ _ ↦ by simp⟩

theorem IsAnticlique.anti {H : Hypergraph V} {S' S : Set V} (hsub : S' ⊆ S)
    (hS : H.IsAnticlique S) : H.IsAnticlique S' :=
  ⟨hsub.trans hS.1, fun e he ↦ (hS.2 e he).anti (Set.inter_subset_inter_right e hsub)⟩

/-- `S` is an anticlique of `H` iff `S ⊆ V(H)` and `S` is an independent set of `H.primalGraph`. -/
theorem isAnticlique_iff_isIndepSet_primalGraph {H : Hypergraph V} {S : Set V} :
    H.IsAnticlique S ↔ S ⊆ V(H) ∧ H.primalGraph.IsIndepSet S := by
  rw [isAnticlique_iff, ← isStrongIndep_iff, isStrongIndep_iff_primalGraph_isIndepSet]

/-- The *extended anticlique number* of `H`. -/
noncomputable def anticliqueNum (H : Hypergraph V) : ℕ∞ :=
  sSup (Set.encard '' {S : Set V | H.IsAnticlique S})

lemma anticliqueNum_def (H : Hypergraph V) :
    H.anticliqueNum = sSup (Set.encard '' {S : Set V | H.IsAnticlique S}) := by rfl

theorem IsAnticlique.encard_le_anticliqueNum {H : Hypergraph V} {S : Set V}
    (hS : H.IsAnticlique S) : S.encard ≤ H.anticliqueNum :=
  le_sSup (Set.mem_image_of_mem Set.encard hS)

@[simp] theorem bot_anticliqueNum : (⊥ : Hypergraph V).anticliqueNum = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨S, hS, rfl⟩; simp [Set.subset_empty_iff.mp hS.1]

end SetCoverAndAnticlique

end Hypergraph

/-! ### 3. Matrix Fractional Matchings, Vertex Covers, Set Covers, and Anticliques -/

namespace Matrix

section MatrixFractionalDefs

variable {m n : Type*}

/-- Fractional matching for `M : Matrix m n ℝ`: `w ≥ 0` and `M *ᵥ w ≤ 1`. -/
def IsFracMatching [Fintype n] (M : Matrix m n ℝ) (w : n → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∀ i, (M *ᵥ w) i ≤ 1

lemma isFracMatching_def [Fintype n] (M : Matrix m n ℝ) (w : n → ℝ) :
    M.IsFracMatching w ↔ (∀ j, 0 ≤ w j) ∧ ∀ i, (M *ᵥ w) i ≤ 1 := by rfl

@[grind =] theorem isFracMatching_iff [Fintype n] {M : Matrix m n ℝ} {w : n → ℝ} :
    M.IsFracMatching w ↔ (∀ j, 0 ≤ w j) ∧ ∀ i, (M *ᵥ w) i ≤ 1 := by rfl

/-- Fractional matching number of `M : Matrix m n ℝ`: supremum of `∑ j, w j` over fractional
matchings `w`. -/
noncomputable def fracMatchingNum [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  sSup {c : ℝ | ∃ w : n → ℝ, M.IsFracMatching w ∧ ∑ j : n, w j = c}

lemma fracMatchingNum_def [Fintype n] (M : Matrix m n ℝ) : M.fracMatchingNum =
    sSup {c : ℝ | ∃ w : n → ℝ, M.IsFracMatching w ∧ ∑ j : n, w j = c} := by rfl

/-- Fractional vertex cover for `M : Matrix m n ℝ`: `w ≥ 0` and `1 ≤ Mᵀ *ᵥ w`. -/
def IsFracVertexCover [Fintype m] (M : Matrix m n ℝ) (w : m → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ j, 1 ≤ (Mᵀ *ᵥ w) j

lemma isFracVertexCover_def [Fintype m] (M : Matrix m n ℝ) (w : m → ℝ) :
    M.IsFracVertexCover w ↔ (∀ i, 0 ≤ w i) ∧ ∀ j, 1 ≤ (Mᵀ *ᵥ w) j := by rfl

@[grind =] theorem isFracVertexCover_iff [Fintype m] {M : Matrix m n ℝ} {w : m → ℝ} :
    M.IsFracVertexCover w ↔ (∀ i, 0 ≤ w i) ∧ ∀ j, 1 ≤ (Mᵀ *ᵥ w) j := by rfl

/-- Fractional vertex-cover number of `M : Matrix m n ℝ`: infimum of `∑ i, w i` over fractional
vertex covers `w`. -/
noncomputable def fracVertexCoverNum [Fintype m] (M : Matrix m n ℝ) : ℝ :=
  sInf {c : ℝ | ∃ w : m → ℝ, M.IsFracVertexCover w ∧ ∑ i : m, w i = c}

lemma fracVertexCoverNum_def [Fintype m] (M : Matrix m n ℝ) : M.fracVertexCoverNum =
    sInf {c : ℝ | ∃ w : m → ℝ, M.IsFracVertexCover w ∧ ∑ i : m, w i = c} := by rfl

/-- Fractional set cover for `M : Matrix m n ℝ`: `w ≥ 0` and `1 ≤ M *ᵥ w`. -/
def IsFracSetCover [Fintype n] (M : Matrix m n ℝ) (w : n → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∀ i, 1 ≤ (M *ᵥ w) i

lemma isFracSetCover_def [Fintype n] (M : Matrix m n ℝ) (w : n → ℝ) :
    M.IsFracSetCover w ↔ (∀ j, 0 ≤ w j) ∧ ∀ i, 1 ≤ (M *ᵥ w) i := by rfl

@[grind =] theorem isFracSetCover_iff [Fintype n] {M : Matrix m n ℝ} {w : n → ℝ} :
    M.IsFracSetCover w ↔ (∀ j, 0 ≤ w j) ∧ ∀ i, 1 ≤ (M *ᵥ w) i := by rfl

/-- Fractional set-cover number of `M : Matrix m n ℝ`: infimum of `∑ j, w j` over fractional set
covers `w`. -/
noncomputable def fracSetCoverNum [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  sInf {c : ℝ | ∃ w : n → ℝ, M.IsFracSetCover w ∧ ∑ j : n, w j = c}

lemma fracSetCoverNum_def [Fintype n] (M : Matrix m n ℝ) : M.fracSetCoverNum =
    sInf {c : ℝ | ∃ w : n → ℝ, M.IsFracSetCover w ∧ ∑ j : n, w j = c} := by rfl

/-- Fractional anticlique for `M : Matrix m n ℝ`: `w ≥ 0` and `Mᵀ *ᵥ w ≤ 1`. -/
def IsFracAnticlique [Fintype m] (M : Matrix m n ℝ) (w : m → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ j, (Mᵀ *ᵥ w) j ≤ 1

lemma isFracAnticlique_def [Fintype m] (M : Matrix m n ℝ) (w : m → ℝ) :
    M.IsFracAnticlique w ↔ (∀ i, 0 ≤ w i) ∧ ∀ j, (Mᵀ *ᵥ w) j ≤ 1 := by rfl

@[grind =] theorem isFracAnticlique_iff [Fintype m] {M : Matrix m n ℝ} {w : m → ℝ} :
    M.IsFracAnticlique w ↔ (∀ i, 0 ≤ w i) ∧ ∀ j, (Mᵀ *ᵥ w) j ≤ 1 := by rfl

/-- Fractional anticlique number of `M : Matrix m n ℝ`: supremum of `∑ i, w i` over fractional
anticliques `w`. -/
noncomputable def fracAnticliqueNum [Fintype m] (M : Matrix m n ℝ) : ℝ :=
  sSup {c : ℝ | ∃ w : m → ℝ, M.IsFracAnticlique w ∧ ∑ i : m, w i = c}

lemma fracAnticliqueNum_def [Fintype m] (M : Matrix m n ℝ) : M.fracAnticliqueNum =
    sSup {c : ℝ | ∃ w : m → ℝ, M.IsFracAnticlique w ∧ ∑ i : m, w i = c} := by rfl

end MatrixFractionalDefs

section MatrixTransposeAndDuality

variable {m n : Type*}

@[simp] theorem isFracVertexCover_transpose_iff [Fintype n] (M : Matrix m n ℝ) (w : n → ℝ) :
    Mᵀ.IsFracVertexCover w ↔ M.IsFracSetCover w := by
  rw [isFracVertexCover_iff, isFracSetCover_iff, Matrix.transpose_transpose]

@[simp] theorem isFracSetCover_transpose_iff [Fintype m] (M : Matrix m n ℝ) (w : m → ℝ) :
    Mᵀ.IsFracSetCover w ↔ M.IsFracVertexCover w := by rw [isFracSetCover_iff, isFracVertexCover_iff]

@[simp] theorem isFracMatching_transpose_iff [Fintype m] (M : Matrix m n ℝ) (w : m → ℝ) :
    Mᵀ.IsFracMatching w ↔ M.IsFracAnticlique w := by rw [isFracMatching_iff, isFracAnticlique_iff]

@[simp] theorem isFracAnticlique_transpose_iff [Fintype n] (M : Matrix m n ℝ) (w : n → ℝ) :
    Mᵀ.IsFracAnticlique w ↔ M.IsFracMatching w := by
  rw [isFracAnticlique_iff, isFracMatching_iff, Matrix.transpose_transpose]

theorem fracVertexCoverNum_transpose [Fintype n] (M : Matrix m n ℝ) :
    Mᵀ.fracVertexCoverNum = M.fracSetCoverNum := by
  simp [fracVertexCoverNum_def, fracSetCoverNum_def]

theorem fracSetCoverNum_transpose [Fintype m] (M : Matrix m n ℝ) :
    Mᵀ.fracSetCoverNum = M.fracVertexCoverNum := by
  simp [fracSetCoverNum_def, fracVertexCoverNum_def]

theorem fracMatchingNum_transpose [Fintype m] (M : Matrix m n ℝ) :
    Mᵀ.fracMatchingNum = M.fracAnticliqueNum := by simp [fracMatchingNum_def, fracAnticliqueNum_def]

theorem fracAnticliqueNum_transpose [Fintype n] (M : Matrix m n ℝ) :
    Mᵀ.fracAnticliqueNum = M.fracMatchingNum := by simp [fracAnticliqueNum_def, fracMatchingNum_def]

private lemma isIneqPrimalFeasible_transpose_iff [Fintype m] (M : Matrix m n ℝ) (x : m → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible Mᵀ (fun _ ↦ 1) x ↔ M.IsFracVertexCover x := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isFracVertexCover_iff, and_comm]

private lemma isIneqDualFeasible_transpose_iff [Fintype n] (M : Matrix m n ℝ) (y : n → ℝ) :
    LinearProgramming.IsIneqDualFeasible Mᵀ (fun _ ↦ 1) y ↔ M.IsFracMatching y := by
  rw [LinearProgramming.isIneqDualFeasible_iff, isFracMatching_iff, Matrix.transpose_transpose,
    and_comm]

private lemma zero_isFracMatching [Fintype n] (M : Matrix m n ℝ) : M.IsFracMatching 0 :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩

/-- Any matrix whose columns all have positive sum admits a fractional vertex cover. -/
theorem exists_isFracVertexCover_of_colSum_pos [Fintype m] [Finite n] {M : Matrix m n ℝ}
    (hcol : ∀ j, 0 < ∑ i : m, M i j) : ∃ x : m → ℝ, M.IsFracVertexCover x := by
  let _ : Fintype n := Fintype.ofFinite n
  let K : ℝ := ∑ j : n, (∑ i : m, M i j)⁻¹
  refine ⟨fun _ ↦ K, fun _ ↦ Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hcol j).le, fun j ↦ ?_⟩
  have hj_le : (∑ i : m, M i j)⁻¹ ≤ K :=
    Finset.single_le_sum (fun j' _ ↦ inv_nonneg.mpr (hcol j').le) (Finset.mem_univ j)
  calc (1 : ℝ) = (∑ i : m, M i j) * (∑ i : m, M i j)⁻¹ := (mul_inv_cancel₀ (hcol j).ne').symm
    _ ≤ (∑ i : m, M i j) * K := mul_le_mul_of_nonneg_left hj_le (hcol j).le
    _ = (Mᵀ *ᵥ fun _ ↦ K) j := by simp [Matrix.mulVec, dotProduct, Finset.sum_mul]

variable [Fintype m] [Fintype n]

theorem IsFracMatching.sum_le_sum_of_isFracVertexCover {M : Matrix m n ℝ}
    {y : n → ℝ} {x : m → ℝ} (hy : M.IsFracMatching y) (hx : M.IsFracVertexCover x) :
    ∑ j : n, y j ≤ ∑ i : m, x i := by
  simpa [dotProduct] using LinearProgramming.ineq_weak_duality
    ((isIneqPrimalFeasible_transpose_iff M x).mpr hx)
    ((isIneqDualFeasible_transpose_iff M y).mpr hy)

theorem IsFracAnticlique.sum_le_sum_of_isFracSetCover {M : Matrix m n ℝ}
    {x : m → ℝ} {y : n → ℝ} (hx : M.IsFracAnticlique x) (hy : M.IsFracSetCover y) :
    ∑ i : m, x i ≤ ∑ j : n, y j :=
  ((isFracMatching_transpose_iff M x).mpr hx).sum_le_sum_of_isFracVertexCover
    ((isFracVertexCover_transpose_iff M y).mpr hy)

/-- **Matrix strong LP duality (matching vs. vertex cover, feasible case).** -/
theorem exists_isFracMatching_and_isFracVertexCover_eq_of_feasible {M : Matrix m n ℝ}
    (hcov : ∃ x : m → ℝ, M.IsFracVertexCover x) :
    ∃ (y : n → ℝ) (x : m → ℝ), M.IsFracMatching y ∧ M.IsFracVertexCover x ∧
      ∑ j : n, y j = M.fracMatchingNum ∧ ∑ i : m, x i = M.fracVertexCoverNum ∧
      M.fracMatchingNum = M.fracVertexCoverNum := by
  obtain ⟨x₀, hx₀⟩ := hcov
  obtain ⟨x, y, hxopt, hyopt, heq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      ⟨x₀, (isIneqPrimalFeasible_transpose_iff M x₀).mpr hx₀⟩
      ⟨0, (isIneqDualFeasible_transpose_iff M 0).mpr (zero_isFracMatching M)⟩
  have hsetP : ((fun x' : m → ℝ ↦ ∑ i : m, x' i) '' {x' | M.IsFracVertexCover x'}) =
      {c : ℝ | ∃ w : m → ℝ, M.IsFracVertexCover w ∧ ∑ i : m, w i = c} := by ext c; simp
  have hsetD : ((fun y' : n → ℝ ↦ ∑ j : n, y' j) '' {y' | M.IsFracMatching y'}) =
      {c : ℝ | ∃ w : n → ℝ, M.IsFracMatching w ∧ ∑ j : n, w j = c} := by ext c; simp
  have hx_eq : ∑ i : m, x i = M.fracVertexCoverNum := by
    have hinf := hxopt.dotProduct_eq_sInf
    simp only [dotProduct, one_mul, isIneqPrimalFeasible_transpose_iff] at hinf
    rwa [fracVertexCoverNum_def, ← hsetP]
  have hy_eq : ∑ j : n, y j = M.fracMatchingNum := by
    have hsup := hyopt.dotProduct_eq_sSup
    simp only [dotProduct, one_mul, isIneqDualFeasible_transpose_iff] at hsup
    rwa [fracMatchingNum_def, ← hsetD]
  have hnum_eq : M.fracMatchingNum = M.fracVertexCoverNum := by
    rw [← hy_eq, ← hx_eq]; simpa [dotProduct] using heq.symm
  exact ⟨y, x, (isIneqDualFeasible_transpose_iff M y).mp hyopt.isIneqDualFeasible,
    (isIneqPrimalFeasible_transpose_iff M x).mp hxopt.isIneqPrimalFeasible, hy_eq, hx_eq, hnum_eq⟩

theorem fracMatchingNum_eq_fracVertexCoverNum {M : Matrix m n ℝ}
    (hcol : ∀ j, 0 < ∑ i : m, M i j) : M.fracMatchingNum = M.fracVertexCoverNum :=
  (exists_isFracMatching_and_isFracVertexCover_eq_of_feasible
    (exists_isFracVertexCover_of_colSum_pos hcol)).choose_spec.choose_spec.2.2.2.2

theorem fracMatchingNum_eq_fracVertexCoverNum_of_zero_one {M : Matrix m n ℝ}
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) (hcol : ∀ j, ∃ i, M i j = 1) :
    M.fracMatchingNum = M.fracVertexCoverNum := by
  have hnonneg : ∀ i j, 0 ≤ M i j := fun i j ↦ by rcases h01 i j with h | h <;> simp [h]
  refine fracMatchingNum_eq_fracVertexCoverNum fun j ↦ ?_
  obtain ⟨i, hi⟩ := hcol j
  exact (zero_lt_one.trans_eq hi.symm).trans_le
    (Finset.single_le_sum (fun i' _ ↦ hnonneg i' j) (Finset.mem_univ i))

theorem exists_isFracAnticlique_and_isFracSetCover_eq_of_feasible {M : Matrix m n ℝ}
    (hcov : ∃ y : n → ℝ, M.IsFracSetCover y) :
    ∃ (x : m → ℝ) (y : n → ℝ), M.IsFracAnticlique x ∧ M.IsFracSetCover y ∧
      ∑ i : m, x i = M.fracAnticliqueNum ∧ ∑ j : n, y j = M.fracSetCoverNum ∧
      M.fracAnticliqueNum = M.fracSetCoverNum := by
  obtain ⟨y₀, hy₀⟩ := hcov
  obtain ⟨x, y, hx, hy, hx_eq, hy_eq, hnum_eq⟩ :=
    exists_isFracMatching_and_isFracVertexCover_eq_of_feasible
      ⟨y₀, (isFracVertexCover_transpose_iff M y₀).mpr hy₀⟩
  simp only [fracMatchingNum_transpose, fracVertexCoverNum_transpose] at hx_eq hy_eq hnum_eq
  exact ⟨x, y, (isFracMatching_transpose_iff M x).mp hx,
    (isFracVertexCover_transpose_iff M y).mp hy, hx_eq, hy_eq, hnum_eq⟩

theorem fracAnticliqueNum_eq_fracSetCoverNum {M : Matrix m n ℝ}
    (hrow : ∀ i, 0 < ∑ j : n, M i j) : M.fracAnticliqueNum = M.fracSetCoverNum := by
  rw [← fracMatchingNum_transpose, ← fracVertexCoverNum_transpose]
  exact fracMatchingNum_eq_fracVertexCoverNum hrow

theorem fracAnticliqueNum_eq_fracSetCoverNum_of_zero_one {M : Matrix m n ℝ}
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) (hrow : ∀ i, ∃ j, M i j = 1) :
    M.fracAnticliqueNum = M.fracSetCoverNum := by
  rw [← fracMatchingNum_transpose, ← fracVertexCoverNum_transpose]
  exact fracMatchingNum_eq_fracVertexCoverNum_of_zero_one (fun j i ↦ h01 i j) hrow

end MatrixTransposeAndDuality

end Matrix

/-! ### 4. Fractional Hypergraph Programs, Weak Bounds, and Incidence Agreement -/

namespace Hypergraph

section FractionalHypergraphDefs

variable {V : Type*} [Fintype V]

/-- Supported fractional vertex cover of `H`: nonnegative, zero off `V(H)`, edge sums `≥ 1`. -/
def IsFracVertexCoverOn (H : Hypergraph V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∀ v ∉ V(H), w v = 0) ∧
    ∀ e ∈ E(H), 1 ≤ ∑ v ∈ (Set.toFinite e).toFinset, w v

lemma isFracVertexCoverOn_def (H : Hypergraph V) (w : V → ℝ) :
    H.IsFracVertexCoverOn w ↔ (∀ v, 0 ≤ w v) ∧ (∀ v ∉ V(H), w v = 0) ∧
      ∀ e ∈ E(H), 1 ≤ ∑ v ∈ (Set.toFinite e).toFinset, w v := by rfl

@[grind =] theorem isFracVertexCoverOn_iff {H : Hypergraph V} {w : V → ℝ} :
    H.IsFracVertexCoverOn w ↔ (∀ v, 0 ≤ w v) ∧ (∀ v ∉ V(H), w v = 0) ∧
      ∀ e ∈ E(H), 1 ≤ ∑ v ∈ (Set.toFinite e).toFinset, w v := by rfl

theorem IsFracVertexCoverOn.isFracVertexCover {H : Hypergraph V} {w : V → ℝ}
    (hw : H.IsFracVertexCoverOn w) : H.IsFracVertexCover w :=
  isFracVertexCover_iff_sum_toFinset.mpr ⟨hw.1, hw.2.2⟩

theorem IsFracVertexCover.indicator_vertexSet {H : Hypergraph V} {w : V → ℝ}
    (hw : H.IsFracVertexCover w) : H.IsFracVertexCoverOn (V(H).indicator w) ∧
      fracVertexCoverCost (V(H).indicator w) ≤ fracVertexCoverCost w := by
  classical
  refine ⟨⟨indicator_nonneg' V(H) hw.nonneg, fun v hv ↦ Set.indicator_of_notMem hv w,
    fun e he ↦ ?_⟩, ?_⟩
  · have hcongr : ∑ v ∈ (Set.toFinite e).toFinset, V(H).indicator w v =
        ∑ v ∈ (Set.toFinite e).toFinset, w v := Finset.sum_congr rfl fun v hv ↦
      Set.indicator_of_mem
        (H.mem_vertexSet_of_mem_edgeSet he ((Set.Finite.mem_toFinset _).mp hv)) w
    exact hcongr ▸ hw.one_le_sum_toFinset he
  · rw [fracVertexCoverCost_def, fracVertexCoverCost_def]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [Set.indicator_apply]; split_ifs <;> [exact le_rfl; exact hw.nonneg v]

theorem IsFracVertexCoverOn.clamp_le_one {H : Hypergraph V} {w : V → ℝ}
    (hw : H.IsFracVertexCoverOn w) : H.IsFracVertexCoverOn (fun v ↦ min (w v) 1) ∧
      (∀ v, min (w v) 1 ≤ 1) ∧
      fracVertexCoverCost (fun v ↦ min (w v) 1) ≤ fracVertexCoverCost w := by
  refine ⟨⟨fun v ↦ le_min (hw.1 v) zero_le_one,
    fun v hv ↦ by dsimp only; rw [hw.2.1 v hv]; norm_num, fun e he ↦ ?_⟩,
    fun v ↦ min_le_right _ _, ?_⟩
  · by_cases hbig : ∃ v ∈ (Set.toFinite e).toFinset, 1 ≤ w v
    · obtain ⟨v₀, hv₀, hv₀_ge⟩ := hbig
      exact (le_min hv₀_ge le_rfl).trans
        (Finset.single_le_sum (fun v _ ↦ le_min (hw.1 v) zero_le_one) hv₀)
    · push Not at hbig
      have hcongr : ∑ v ∈ (Set.toFinite e).toFinset, min (w v) 1 =
          ∑ v ∈ (Set.toFinite e).toFinset, w v :=
        Finset.sum_congr rfl fun v hv ↦ min_eq_left (hbig v hv).le
      exact hcongr ▸ hw.2.2 e he
  · rw [fracVertexCoverCost_def, fracVertexCoverCost_def]
    exact Finset.sum_le_sum fun v _ ↦ min_le_left _ _

/-- The *fractional vertex-cover number* `τ*(H)` of `H`. -/
noncomputable def fracVertexCoverNum (H : Hypergraph V) : ℝ :=
  sInf {c : ℝ | ∃ w : V → ℝ, H.IsFracVertexCover w ∧ fracVertexCoverCost w = c}

lemma fracVertexCoverNum_def (H : Hypergraph V) : H.fracVertexCoverNum =
    sInf {c : ℝ | ∃ w : V → ℝ, H.IsFracVertexCover w ∧ fracVertexCoverCost w = c} := by rfl

private lemma sInf_eq_of_retract {α : Type*} {P Q : α → Prop} {cost : α → ℝ}
    (hQP : ∀ w, Q w → P w) (hnonneg : ∀ w, P w → 0 ≤ cost w)
    (hret : ∀ w, P w → ∃ w', Q w' ∧ cost w' ≤ cost w) :
    sInf {c : ℝ | ∃ w, P w ∧ cost w = c} = sInf {c : ℝ | ∃ w, Q w ∧ cost w = c} := by
  by_cases hP : ∃ w, P w
  · obtain ⟨w₀, hw₀⟩ := hP; obtain ⟨w₀', hw₀', _⟩ := hret w₀ hw₀
    have hP_bdd : BddBelow {c : ℝ | ∃ w, P w ∧ cost w = c} :=
      ⟨0, fun _ ⟨w, hw, hc⟩ ↦ hc ▸ hnonneg w hw⟩
    have hQ_bdd : BddBelow {c : ℝ | ∃ w, Q w ∧ cost w = c} :=
      ⟨0, fun _ ⟨w, hw, hc⟩ ↦ hc ▸ hnonneg w (hQP w hw)⟩
    refine le_antisymm (le_csInf ⟨_, w₀', hw₀', rfl⟩ ?_) (le_csInf ⟨_, w₀, hw₀, rfl⟩ ?_)
    · rintro _ ⟨w, hw, rfl⟩; exact csInf_le hP_bdd ⟨w, hQP w hw, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨w', hw', hle⟩ := hret w hw; exact (csInf_le hQ_bdd ⟨w', hw', rfl⟩).trans hle
  · have h1 : {c : ℝ | ∃ w, P w ∧ cost w = c} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro w hw _; exact hP ⟨w, hw⟩
    have h2 : {c : ℝ | ∃ w, Q w ∧ cost w = c} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro w hw _; exact hP ⟨w, hQP w hw⟩
    rw [h1, h2]

theorem fracVertexCoverNum_eq_sInf_on (H : Hypergraph V) : H.fracVertexCoverNum =
    sInf {c : ℝ | ∃ w : V → ℝ, H.IsFracVertexCoverOn w ∧ fracVertexCoverCost w = c} :=
  sInf_eq_of_retract (fun _ hw ↦ hw.isFracVertexCover) (fun _ hw ↦ hw.fracVertexCoverCost_nonneg)
    fun _ hw ↦ ⟨_, hw.indicator_vertexSet.1, hw.indicator_vertexSet.2⟩

theorem fracVertexCoverNum_eq_sInf_le_one (H : Hypergraph V) : H.fracVertexCoverNum =
    sInf {c : ℝ | ∃ w : V → ℝ, H.IsFracVertexCover w ∧ (∀ v, w v ≤ 1) ∧
      fracVertexCoverCost w = c} := by
  rw [fracVertexCoverNum_def, sInf_eq_of_retract (P := H.IsFracVertexCover)
      (Q := fun w ↦ H.IsFracVertexCover w ∧ ∀ v, w v ≤ 1) (cost := fracVertexCoverCost)
      (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.fracVertexCoverCost_nonneg) fun w hw ↦ by
    obtain ⟨hw_on, h1⟩ := hw.indicator_vertexSet; obtain ⟨hw_c, hle1, h2⟩ := hw_on.clamp_le_one
    exact ⟨_, ⟨hw_c.isFracVertexCover, hle1⟩, h2.trans h1⟩]
  simp only [and_assoc]

theorem fracVertexCoverNum_eq_sInf_on_le_one (H : Hypergraph V) : H.fracVertexCoverNum =
    sInf {c : ℝ | ∃ w : V → ℝ, H.IsFracVertexCoverOn w ∧ (∀ v, w v ≤ 1) ∧
      fracVertexCoverCost w = c} := by
  rw [fracVertexCoverNum_def, sInf_eq_of_retract (P := H.IsFracVertexCover)
      (Q := fun w ↦ H.IsFracVertexCoverOn w ∧ ∀ v, w v ≤ 1) (cost := fracVertexCoverCost)
      (fun _ hw ↦ hw.1.isFracVertexCover) (fun _ hw ↦ hw.fracVertexCoverCost_nonneg) fun w hw ↦ by
    obtain ⟨hw_on, h1⟩ := hw.indicator_vertexSet; obtain ⟨hw_c, hle1, h2⟩ := hw_on.clamp_le_one
    exact ⟨_, ⟨hw_c, hle1⟩, h2.trans h1⟩]
  simp only [and_assoc]

/-- Fractional matching of `H`: nonnegative, zero outside `E(H)`, vertex incident sums `≤ 1`. -/
def IsFracMatching (H : Hypergraph V) (w : Set V → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ (∀ e ∉ E(H), w e = 0) ∧ ∀ v ∈ V(H),
    ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
      e.indicator (fun _ ↦ w e) v ≤ 1

lemma isFracMatching_def (H : Hypergraph V) (w : Set V → ℝ) :
    H.IsFracMatching w ↔ (∀ e, 0 ≤ w e) ∧ (∀ e ∉ E(H), w e = 0) ∧ ∀ v ∈ V(H),
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
        e.indicator (fun _ ↦ w e) v ≤ 1 := by rfl

@[grind =] theorem isFracMatching_iff {H : Hypergraph V} {w : Set V → ℝ} :
    H.IsFracMatching w ↔ (∀ e, 0 ≤ w e) ∧ (∀ e ∉ E(H), w e = 0) ∧ ∀ v ∈ V(H),
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
        e.indicator (fun _ ↦ w e) v ≤ 1 := by rfl

/-- Total edge weight of `w : Set V → ℝ` summed over the finite hyperedge set `E(H)`. -/
noncomputable def fracMatchingCost (H : Hypergraph V) (w : Set V → ℝ) : ℝ :=
  ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, w e

lemma fracMatchingCost_def (H : Hypergraph V) (w : Set V → ℝ) : H.fracMatchingCost w =
    ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, w e := by rfl

theorem zero_isFracMatching (H : Hypergraph V) : H.IsFracMatching 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩

/-- Fractional matching number of a finite hypergraph `H`: supremum of `H.fracMatchingCost w` over
fractional matchings `w` of `H`. -/
noncomputable def fracMatchingNum (H : Hypergraph V) : ℝ :=
  sSup {c : ℝ | ∃ w : Set V → ℝ, H.IsFracMatching w ∧ H.fracMatchingCost w = c}

lemma fracMatchingNum_def (H : Hypergraph V) : H.fracMatchingNum =
    sSup {c : ℝ | ∃ w : Set V → ℝ, H.IsFracMatching w ∧ H.fracMatchingCost w = c} := by rfl

/-- Fractional set cover of `H`: nonnegative, zero outside `E(H)`, vertex incident sums `≥ 1`. -/
def IsFracSetCover (H : Hypergraph V) (w : Set V → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ (∀ e ∉ E(H), w e = 0) ∧ ∀ v ∈ V(H),
    1 ≤ ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
      e.indicator (fun _ ↦ w e) v

lemma isFracSetCover_def (H : Hypergraph V) (w : Set V → ℝ) :
    H.IsFracSetCover w ↔ (∀ e, 0 ≤ w e) ∧ (∀ e ∉ E(H), w e = 0) ∧ ∀ v ∈ V(H),
      1 ≤ ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
        e.indicator (fun _ ↦ w e) v := by rfl

@[grind =] theorem isFracSetCover_iff {H : Hypergraph V} {w : Set V → ℝ} :
    H.IsFracSetCover w ↔ (∀ e, 0 ≤ w e) ∧ (∀ e ∉ E(H), w e = 0) ∧ ∀ v ∈ V(H),
      1 ≤ ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
        e.indicator (fun _ ↦ w e) v := by rfl

/-- Fractional set-cover number of a finite hypergraph `H`: infimum of total edge weight over
fractional set covers `w` of `H`. -/
noncomputable def fracSetCoverNum (H : Hypergraph V) : ℝ :=
  sInf {c : ℝ | ∃ w : Set V → ℝ, H.IsFracSetCover w ∧
    ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, w e = c}

lemma fracSetCoverNum_def (H : Hypergraph V) : H.fracSetCoverNum =
    sInf {c : ℝ | ∃ w : Set V → ℝ, H.IsFracSetCover w ∧
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, w e = c} := by rfl

theorem IsFracSetCover.clamp_le_one {H : Hypergraph V} {w : Set V → ℝ}
    (hw : H.IsFracSetCover w) : H.IsFracSetCover (fun e ↦ min (w e) 1) ∧
      (∀ e, min (w e) 1 ≤ 1) ∧
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, min (w e) 1 ≤
        ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, w e := by
  classical
  let E₀ := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset
  refine ⟨⟨fun e ↦ le_min (hw.1 e) zero_le_one,
    fun e he ↦ by dsimp only; rw [hw.2.1 e he]; norm_num, fun v hv ↦ ?_⟩,
    fun e ↦ min_le_right _ _, Finset.sum_le_sum fun e _ ↦ min_le_left _ _⟩
  by_cases hbig : ∃ e ∈ E₀, v ∈ e ∧ 1 ≤ w e
  · obtain ⟨e₀, he₀, hve₀, hw₀⟩ := hbig
    have hterm : (1 : ℝ) ≤ e₀.indicator (fun _ ↦ min (w e₀) 1) v := by
      rw [Set.indicator_of_mem hve₀]; exact le_min hw₀ le_rfl
    exact hterm.trans (Finset.single_le_sum
      (fun e _ ↦ indicator_nonneg' e (fun _ ↦ le_min (hw.1 e) zero_le_one) v) he₀)
  · push Not at hbig
    have hcongr : ∑ e ∈ E₀, e.indicator (fun _ ↦ min (w e) 1) v =
        ∑ e ∈ E₀, e.indicator (fun _ ↦ w e) v := Finset.sum_congr rfl fun e he ↦ by
      by_cases hve : v ∈ e
      · simp [hve, min_eq_left (hbig e he hve).le]
      · simp [hve]
    exact hcongr ▸ hw.2.2 v hv

/-- Restricting to `[0, 1]`-valued fractional set covers leaves `H.fracSetCoverNum` unchanged. -/
theorem fracSetCoverNum_eq_sInf_le_one (H : Hypergraph V) : H.fracSetCoverNum =
    sInf {c : ℝ | ∃ w : Set V → ℝ, H.IsFracSetCover w ∧ (∀ e, w e ≤ 1) ∧
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, w e = c} := by
  rw [fracSetCoverNum_def, sInf_eq_of_retract (P := H.IsFracSetCover)
      (Q := fun w ↦ H.IsFracSetCover w ∧ ∀ e, w e ≤ 1)
      (cost := fun w ↦ ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
        w e)
      (fun _ hw ↦ hw.1) (fun _ hw ↦ Finset.sum_nonneg fun e _ ↦ hw.1 e) fun w hw ↦
        ⟨_, ⟨hw.clamp_le_one.1, hw.clamp_le_one.2.1⟩, hw.clamp_le_one.2.2⟩]
  simp only [and_assoc]

/-- Fractional anticlique of `H`: nonnegative, zero off `V(H)`, edge sums `≤ 1`. -/
def IsFracAnticlique (H : Hypergraph V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∀ v ∉ V(H), w v = 0) ∧
    ∀ e ∈ E(H), ∑ v ∈ (Set.toFinite e).toFinset, w v ≤ 1

lemma isFracAnticlique_def (H : Hypergraph V) (w : V → ℝ) :
    H.IsFracAnticlique w ↔ (∀ v, 0 ≤ w v) ∧ (∀ v ∉ V(H), w v = 0) ∧
      ∀ e ∈ E(H), ∑ v ∈ (Set.toFinite e).toFinset, w v ≤ 1 := by rfl

@[grind =] theorem isFracAnticlique_iff {H : Hypergraph V} {w : V → ℝ} :
    H.IsFracAnticlique w ↔ (∀ v, 0 ≤ w v) ∧ (∀ v ∉ V(H), w v = 0) ∧
      ∀ e ∈ E(H), ∑ v ∈ (Set.toFinite e).toFinset, w v ≤ 1 := by rfl

theorem zero_isFracAnticlique (H : Hypergraph V) : H.IsFracAnticlique 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩

/-- Fractional anticlique number of a finite hypergraph `H`: supremum of `∑ v, w v` over fractional
anticliques `w` of `H`. -/
noncomputable def fracAnticliqueNum (H : Hypergraph V) : ℝ :=
  sSup {c : ℝ | ∃ w : V → ℝ, H.IsFracAnticlique w ∧ ∑ v : V, w v = c}

lemma fracAnticliqueNum_def (H : Hypergraph V) : H.fracAnticliqueNum =
    sSup {c : ℝ | ∃ w : V → ℝ, H.IsFracAnticlique w ∧ ∑ v : V, w v = c} := by rfl

end FractionalHypergraphDefs

section HypergraphWeakDuality

variable {V : Type*}

private lemma sum_vertex_mul_edge_indicator_eq [Finite V] (H : Hypergraph V)
    (x : V → ℝ) (y : Set V → ℝ) :
    ∑ v ∈ (Set.toFinite V(H)).toFinset,
        x v * ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
          e.indicator (fun _ ↦ y e) v =
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
        (∑ v ∈ (Set.toFinite e).toFinset, x v) * y e := by
  classical
  let V₀ := (Set.toFinite V(H)).toFinset
  let E₀ := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset
  calc ∑ v ∈ V₀, x v * ∑ e ∈ E₀, e.indicator (fun _ ↦ y e) v
      = ∑ v ∈ V₀, ∑ e ∈ E₀, x v * e.indicator (fun _ ↦ y e) v :=
        Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum ..
    _ = ∑ e ∈ E₀, ∑ v ∈ V₀, x v * e.indicator (fun _ ↦ y e) v := Finset.sum_comm
    _ = ∑ e ∈ E₀, (∑ v ∈ (Set.toFinite e).toFinset, x v) * y e := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hesub : (Set.toFinite e).toFinset ⊆ V₀ := fun v hv ↦ by
          rw [Set.Finite.mem_toFinset] at hv ⊢
          exact H.mem_vertexSet_of_mem_edgeSet ((Set.Finite.mem_toFinset _).mp he) hv
        rw [Finset.sum_mul]
        calc ∑ v ∈ V₀, x v * e.indicator (fun _ ↦ y e) v
            = ∑ v ∈ V₀, if v ∈ (Set.toFinite e).toFinset then x v * y e else 0 :=
              Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ e <;> simp [hv]
          _ = ∑ v ∈ (Set.toFinite e).toFinset, x v * y e := by
              rw [← Finset.sum_filter]; congr 1; ext v
              simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv ↦ hesub hv

variable [Fintype V]

theorem IsFracMatching.fracMatchingCost_le_fracVertexCoverCost {H : Hypergraph V}
    {y : Set V → ℝ} {x : V → ℝ} (hy : H.IsFracMatching y) (hx : H.IsFracVertexCover x) :
    H.fracMatchingCost y ≤ fracVertexCoverCost x := by
  let V₀ := (Set.toFinite V(H)).toFinset
  let E₀ := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset
  calc H.fracMatchingCost y = ∑ e ∈ E₀, 1 * y e := by simp [fracMatchingCost_def, E₀]
    _ ≤ ∑ e ∈ E₀, (∑ v ∈ (Set.toFinite e).toFinset, x v) * y e := Finset.sum_le_sum fun e he ↦
        mul_le_mul_of_nonneg_right (hx.one_le_sum_toFinset ((Set.Finite.mem_toFinset _).mp he))
          (hy.1 e)
    _ = ∑ v ∈ V₀, x v * ∑ e ∈ E₀, e.indicator (fun _ ↦ y e) v :=
        (sum_vertex_mul_edge_indicator_eq H x y).symm
    _ ≤ ∑ v ∈ V₀, x v * 1 := Finset.sum_le_sum fun v hv ↦
        mul_le_mul_of_nonneg_left (hy.2.2 v ((Set.Finite.mem_toFinset _).mp hv)) (hx.nonneg v)
    _ ≤ fracVertexCoverCost x := by
        simpa [fracVertexCoverCost_def] using Finset.sum_le_univ_sum_of_nonneg hx.nonneg

theorem IsFracAnticlique.sum_le_fracSetCover {H : Hypergraph V} {x : V → ℝ} {y : Set V → ℝ}
    (hx : H.IsFracAnticlique x) (hy : H.IsFracSetCover y) :
    ∑ v : V, x v ≤
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, y e := by
  classical
  let V₀ := (Set.toFinite V(H)).toFinset
  let E₀ := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset
  have hsum_V : ∑ v : V, x v = ∑ v ∈ V₀, x v := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V₀)]
    have hz : ∑ v ∈ Finset.univ.filter (· ∉ V₀), x v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ hx.2.1 v (by simpa [V₀] using (Finset.mem_filter.mp hv).2)
    rw [hz, add_zero]; congr 1; ext v; simp [V₀]
  calc ∑ v : V, x v = ∑ v ∈ V₀, x v * 1 := by simp [hsum_V]
    _ ≤ ∑ v ∈ V₀, x v * ∑ e ∈ E₀, e.indicator (fun _ ↦ y e) v := Finset.sum_le_sum fun v hv ↦
        mul_le_mul_of_nonneg_left (hy.2.2 v ((Set.Finite.mem_toFinset _).mp hv)) (hx.1 v)
    _ = ∑ e ∈ E₀, (∑ v ∈ (Set.toFinite e).toFinset, x v) * y e :=
        sum_vertex_mul_edge_indicator_eq H x y
    _ ≤ ∑ e ∈ E₀, 1 * y e := Finset.sum_le_sum fun e he ↦
        mul_le_mul_of_nonneg_right (hx.2.2 e ((Set.Finite.mem_toFinset _).mp he)) (hy.1 e)
    _ = ∑ e ∈ E₀, y e := by simp

theorem fracMatchingNum_le_fracVertexCoverNum {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    H.fracMatchingNum ≤ H.fracVertexCoverNum := by
  have hne_cov : H.IsFracVertexCover (fun _ ↦ 1) :=
    isFracVertexCover_iff_sum_toFinset.mpr ⟨fun _ ↦ zero_le_one, fun e he ↦ by
      obtain ⟨v, hv⟩ := hne e he
      calc (1 : ℝ) = ∑ _ ∈ ({v} : Finset V), (1 : ℝ) := by simp
        _ ≤ ∑ _ ∈ (Set.toFinite e).toFinset, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.singleton_subset_iff.mpr ((Set.Finite.mem_toFinset _).mpr hv))
            fun _ _ _ ↦ zero_le_one⟩
  rw [fracMatchingNum_def, fracVertexCoverNum_def]
  refine csSup_le ⟨0, 0, H.zero_isFracMatching, by simp [fracMatchingCost_def]⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_csInf ⟨_, (1 : V → ℝ), hne_cov, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hy.fracMatchingCost_le_fracVertexCoverCost hx

theorem fracAnticliqueNum_le_fracSetCoverNum {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H)) :
    H.fracAnticliqueNum ≤ H.fracSetCoverNum := by
  have hne_sc : H.IsFracSetCover (E(H).indicator 1) := by
    refine ⟨indicator_nonneg' E(H) fun _ ↦ zero_le_one,
      fun e he ↦ Set.indicator_of_notMem he _, fun v hv ↦ ?_⟩
    obtain ⟨e, he, hve⟩ := Set.mem_sUnion.mp (hcov.symm.subset hv)
    have hterm : (1 : ℝ) ≤ e.indicator (fun _ ↦ E(H).indicator 1 e) v := by
      rw [Set.indicator_of_mem hve, Set.indicator_of_mem he]; rfl
    exact hterm.trans (Finset.single_le_sum (fun f _ ↦
      indicator_nonneg' f (fun _ ↦ indicator_nonneg' E(H) (fun _ ↦ zero_le_one) f) v)
      ((Set.Finite.mem_toFinset _).mpr he))
  rw [fracAnticliqueNum_def, fracSetCoverNum_def]
  refine csSup_le ⟨0, 0, H.zero_isFracAnticlique, by simp⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_csInf ⟨_, E(H).indicator 1, hne_sc, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hx.sum_le_fracSetCover hy

theorem IsVertexCover.fracVertexCoverNum_le_ncard {H : Hypergraph V} {T : Set V}
    (hT : H.IsVertexCover T) : H.fracVertexCoverNum ≤ (T.ncard : ℝ) := by
  let w : V → ℝ := (T ∩ V(H)).indicator 1
  have hw : H.IsFracVertexCover w := isFracVertexCover_iff_sum_toFinset.mpr
    ⟨indicator_nonneg' _ fun _ ↦ zero_le_one, fun e he ↦ by
      obtain ⟨v, hve, hvT⟩ := hT e he
      have hv_mem : v ∈ T ∩ V(H) := ⟨hvT, H.mem_vertexSet_of_mem_edgeSet he hve⟩
      exact (show (1 : ℝ) ≤ w v from (Set.indicator_of_mem hv_mem 1).ge).trans
        (Finset.single_le_sum (fun u _ ↦ indicator_nonneg' _ (fun _ ↦ zero_le_one) u)
          ((Set.Finite.mem_toFinset _).mpr hve))⟩
  have hcost : fracVertexCoverCost w = ((T ∩ V(H)).ncard : ℝ) := by
    rw [fracVertexCoverCost_def]
    exact sum_indicator_one_filter_eq_ncard Finset.univ (T ∩ V(H)) (by simp)
  have hbdd : BddBelow {c : ℝ | ∃ w : V → ℝ, H.IsFracVertexCover w ∧ fracVertexCoverCost w = c} :=
    ⟨0, by rintro _ ⟨w', hw', rfl⟩; exact hw'.fracVertexCoverCost_nonneg⟩
  exact (csInf_le hbdd ⟨w, hw, hcost⟩).trans
    (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite T)))

theorem IsSetCover.fracSetCoverNum_le_ncard {H : Hypergraph V} {𝒞 : Set (Set V)}
    (h𝒞 : H.IsSetCover 𝒞) : H.fracSetCoverNum ≤ (𝒞.ncard : ℝ) := by
  let E₀ := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset
  let w : Set V → ℝ := 𝒞.indicator 1
  have hw : H.IsFracSetCover w :=
    ⟨indicator_nonneg' 𝒞 fun _ ↦ zero_le_one,
      fun e he ↦ Set.indicator_of_notMem (fun h ↦ he (h𝒞.1 h)) 1, fun v hv ↦ by
      obtain ⟨e, he𝒞, hve⟩ := Set.mem_sUnion.mp (h𝒞.2 hv)
      have hterm : (1 : ℝ) ≤ e.indicator (fun _ ↦ w e) v := by
        rw [Set.indicator_of_mem hve]; exact (Set.indicator_of_mem he𝒞 1).ge
      exact hterm.trans (Finset.single_le_sum
        (fun f _ ↦ indicator_nonneg' f (fun _ ↦ indicator_nonneg' 𝒞 (fun _ ↦ zero_le_one) f) v)
        ((Set.Finite.mem_toFinset _).mpr (h𝒞.1 he𝒞)))⟩
  have hcost : ∑ e ∈ E₀, w e = (𝒞.ncard : ℝ) :=
    sum_indicator_one_filter_eq_ncard E₀ 𝒞 fun e he ↦ (Set.Finite.mem_toFinset _).mpr (h𝒞.1 he)
  have hbdd : BddBelow {c : ℝ | ∃ w : Set V → ℝ, H.IsFracSetCover w ∧ ∑ e ∈ E₀, w e = c} :=
    ⟨0, by rintro _ ⟨w', hw', rfl⟩; exact Finset.sum_nonneg fun e _ ↦ hw'.1 e⟩
  exact csInf_le hbdd ⟨w, hw, hcost⟩

end HypergraphWeakDuality

end Hypergraph
