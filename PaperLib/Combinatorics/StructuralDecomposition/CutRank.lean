module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bimatrix Submatrix Submodularity and Symmetric Submodularity of Graph Cut-Rank

This module develops Oum and Seymour's matrix cut-rank theory on canonical `Matrix` and
`SimpleGraph` carriers across arbitrary fields and `ZMod 2`:

1. **Bimatrix submatrix rank inequality**: column-space dimension `Matrix.submatrixRank` of
   subset-indexed submatrices `A[S, T]` without decidability or finiteness side conditions on the
   column index set, its `@[simp]` bridge `Matrix.submatrixRank_eq_rank` to `Matrix.rank`, and the
   Grassmannian bimatrix submodularity inequality
   `submatrixRank A (R₁ ∪ R₂) (C₁ ∩ C₂) + submatrixRank A (R₁ ∩ R₂) (C₁ ∪ C₂) ≤
    submatrixRank A R₁ C₁ + submatrixRank A R₂ C₂` over arbitrary fields.
2. **Cross-adjacency matrices and cut-rank over fields and `ZMod 2`**: `SimpleGraph.cutMatrix`,
   field-general cut-rank `SimpleGraph.cutRankOver` and binary cut-rank `SimpleGraph.cutRank`,
   boundary vanishing, complement symmetry (`cutRankOver_compl_set`), cardinality bounds
   (`cutRankOver_le_min_ncard`), zero-cut characterization (`cutRankOver_eq_zero_iff`),
   isomorphism invariance, induced-subgraph monotonicity (`cutRankOver_induce_le`), the rank-`≤ 1`
   bound on graph modules (`IsModule.cutRankOver_le_one`), `± 1` stability under graph
   complementation (`cutRankOver_compl_le_add_one`, `cutRankOver_le_compl_add_one`), and Oum–Seymour
   symmetric submodularity (`TauCeti.IsSymmSubmodular`) on `Set V`, together with `2 × 2`
   permutation-submatrix evaluations on `cycleGraph 5`.

## Main declarations

* `Matrix.submatrixRank`, `Matrix.submatrixRank_eq_rank`,
  `Matrix.submatrixRank_union_add_inter_le`, `Matrix.rank_submatrix_union_add_inter_le`:
  subset-indexed submatrix rank and bimatrix submodularity over fields.
* `SimpleGraph.cutMatrix`, `SimpleGraph.cutRankOver`, `SimpleGraph.cutRank`: cross-adjacency
  matrices and cut-rank over arbitrary fields and `ZMod 2`.
* `SimpleGraph.cutRankOver_compl_set`, `SimpleGraph.cutRankOver_le_min_ncard`,
  `SimpleGraph.cutRankOver_eq_zero_iff`, `SimpleGraph.Iso.cutRankOver_image`,
  `SimpleGraph.Embedding.cutRankOver_preimage_le`, `SimpleGraph.cutRankOver_induce_le`,
  `SimpleGraph.IsModule.cutRankOver_le_one`, `SimpleGraph.cutRankOver_compl_le_add_one`,
  `SimpleGraph.cutRankOver_le_compl_add_one`: structural properties, module bound, and
  complementation stability.
* `SimpleGraph.cutRankOver_union_add_inter_le`, `SimpleGraph.isSubmodular_cutRankOver`,
  `SimpleGraph.isSymmSubmodular_cutRankOver`, `SimpleGraph.isSubmodular_cutRank`,
  `SimpleGraph.isSymmSubmodular_cutRank`: Oum–Seymour symmetric submodularity.
* `SimpleGraph.cutRankOver_cycleGraph_five_of_ncard_eq_two`,
  `SimpleGraph.cutRank_cycleGraph_five_of_ncard_eq_two`: every `2`-vertex subset of `cycleGraph 5`
  has cut-rank `2`.

## Source correspondence

* (part 1) — `SimpleGraph.cutMatrix`,
  `SimpleGraph.cutMatrix_def`, `SimpleGraph.cutMatrix_apply`,
  `SimpleGraph.cutMatrix_eq_submatrix_adjMatrix`, `SimpleGraph.cutRankOver`,
  `SimpleGraph.cutRankOver_def`, `SimpleGraph.cutRankOver_eq_matrix_rank`,
  `SimpleGraph.cutRankOver_eq_submatrixRank_adjMatrix`, `SimpleGraph.cutRank`,
  `SimpleGraph.cutRank_def`.
* (parts 1–2 and `C₅` cut-rank) —
  `Matrix.submatrixRank`, `Matrix.submatrixRank_def`, `Matrix.submatrixRank_eq_finrank`,
  `Matrix.submatrixRank_eq_rank`, `Matrix.submatrixRank_union_add_inter_le`,
  `Matrix.rank_submatrix_union_add_inter_le`, `SimpleGraph.Iso.cutRankOver_image`,
  `SimpleGraph.cutRankOver_empty`, `SimpleGraph.cutRankOver_univ`,
  `SimpleGraph.cutRankOver_compl_set`, `SimpleGraph.cutRankOver_le_ncard`,
  `SimpleGraph.cutRankOver_le_ncard_compl`, `SimpleGraph.cutRankOver_le_min_ncard`,
  `SimpleGraph.cutRankOver_eq_zero_iff`, `SimpleGraph.Embedding.cutRankOver_preimage_le`,
  `SimpleGraph.cutRankOver_induce_le`, `SimpleGraph.cutRankOver_induce_preimage_le`,
  `SimpleGraph.IsModule.cutRankOver_le_one`, `SimpleGraph.cutRankOver_top_of_nonempty_of_ne_univ`,
  `SimpleGraph.cutRankOver_compl_le_add_one`, `SimpleGraph.cutRankOver_le_compl_add_one`,
  `SimpleGraph.cutRankOver_union_add_inter_le`, `SimpleGraph.isSubmodular_cutRankOver`,
  `SimpleGraph.isSymmSubmodular_cutRankOver`, `SimpleGraph.cutRank_empty`,
  `SimpleGraph.cutRank_univ`, `SimpleGraph.cutRank_compl_set`, `SimpleGraph.cutRank_le_ncard`,
  `SimpleGraph.cutRank_le_ncard_compl`, `SimpleGraph.cutRank_le_min_ncard`,
  `SimpleGraph.cutRank_eq_zero_iff`, `SimpleGraph.Embedding.cutRank_preimage_le`,
  `SimpleGraph.cutRank_induce_le`, `SimpleGraph.IsModule.cutRank_le_one`,
  `SimpleGraph.cutRank_compl_le_add_one`, `SimpleGraph.cutRank_le_compl_add_one`,
  `SimpleGraph.cutRank_union_add_inter_le`, `SimpleGraph.isSubmodular_cutRank`,
  `SimpleGraph.isSymmSubmodular_cutRank`, `SimpleGraph.cutRankOver_sum_inl`,
  `SimpleGraph.cutRank_sum_inl`, `SimpleGraph.cutRankOver_cycleGraph_five_of_ncard_eq_two`,
  `SimpleGraph.cutRank_cycleGraph_five_of_ncard_eq_two`.

## References

* C. Ramya, Pratik Shastri, *On the Hardness of Order Finding and Equivalence Testing for
  ROABPs*, arXiv:2509.13238 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Subset-indexed submatrix rank and bimatrix submodularity -/

section SubmatrixRank

variable {R C K : Type*}

/-- The `K`-column-rank `A.submatrixRank S T` of the subset-indexed submatrix
`A.submatrix Subtype.val Subtype.val : Matrix S T K`, defined as `(A[S, T]).cRank.toNat` without
requiring `[Fintype]` or `[DecidablePred]` instances on `S` or `T`. -/
noncomputable def submatrixRank [Semiring K] (A : Matrix R C K) (S : Set R) (T : Set C) : ℕ :=
  (A.submatrix (Subtype.val : S → R) (Subtype.val : T → C)).cRank.toNat

/-- Definitional unfolding of `Matrix.submatrixRank`. -/
lemma submatrixRank_def [Semiring K] (A : Matrix R C K) (S : Set R) (T : Set C) :
    A.submatrixRank S T =
      (A.submatrix (Subtype.val : S → R) (Subtype.val : T → C)).cRank.toNat := rfl

/-- `Matrix.submatrixRank` equals the `K`-`finrank` of the column span of `A[S, T]`. -/
theorem submatrixRank_eq_finrank [Semiring K] (A : Matrix R C K) (S : Set R) (T : Set C) :
    A.submatrixRank S T =
      Module.finrank K (Submodule.span K
        (Set.range (A.submatrix (Subtype.val : S → R) (Subtype.val : T → C)).col)) := rfl

/-- `A.submatrixRank S T` agrees with `Matrix.rank` of the `(S, T)` submatrix. -/
@[simp]
theorem submatrixRank_eq_rank [CommSemiring K] (A : Matrix R C K) (S : Set R) (T : Set C) :
    A.submatrixRank S T = (A.submatrix (Subtype.val : S → R) (Subtype.val : T → C)).rank := by
  rw [submatrixRank_def, Matrix.cRank_toNat_eq_rank]

private noncomputable def coordKerSpan [Semiring K] [DecidableEq R] (S : Set R) :
    Submodule K (R → K) :=
  Submodule.span K ((fun i : R ↦ Pi.single i (1 : K)) '' Sᶜ)

private noncomputable def colSetSpan [Semiring K] (A : Matrix R C K) (T : Set C) :
    Submodule K (R → K) :=
  Submodule.span K (A.col '' T)

private noncomputable def bimatrixSubspace [Semiring K] [DecidableEq R]
    (A : Matrix R C K) (S : Set R) (T : Set C) : Submodule K (R → K) :=
  coordKerSpan S ⊔ colSetSpan A T

private lemma ker_funLeft_subtype_eq [Field K] [Finite R] [DecidableEq R] (S : Set R) :
    LinearMap.ker (LinearMap.funLeft K K (Subtype.val : S → R)) = coordKerSpan S := by
  let _ : Fintype R := Fintype.ofFinite R
  apply le_antisymm
  · intro v hv
    classical
    have hv_eq : v = ∑ i ∈ Sᶜ.toFinset, v i • Pi.single i (1 : K) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · by_cases hi : i ∈ S
        · have h0 : v i = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨i, hi⟩
          simp [h0]
        · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji.symm]
      · intro hi
        rw [Set.mem_toFinset, Set.mem_compl_iff, not_not] at hi
        have h0 : v i = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨i, hi⟩
        simp [h0]
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, Set.mem_toFinset.mp hi, rfl⟩
  · rw [coordKerSpan, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext ⟨j, hj⟩
    have hij : j ≠ i := fun h ↦ hi (h ▸ hj)
    exact Pi.single_eq_of_ne hij _

private lemma finrank_coordKerSpan [Field K] [Finite R] [DecidableEq R] (S : Set R) :
    Module.finrank K (coordKerSpan (K := K) S) = Sᶜ.ncard := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let π : (R → K) →ₗ[K] (S → K) := LinearMap.funLeft K K (Subtype.val : S → R)
  have hsurj : Function.Surjective π := fun y ↦
    ⟨fun r ↦ if hr : r ∈ S then y ⟨r, hr⟩ else 0, by ext ⟨r, hr⟩; simp [π, hr]⟩
  have hrng : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hrng, finrank_top, Module.finrank_pi, Module.finrank_pi, Set.fintypeCard_eq_ncard,
    ← Nat.card_eq_fintype_card, ker_funLeft_subtype_eq] at hrn
  have hcard := Set.ncard_add_ncard_compl S
  omega

private lemma finrank_bimatrixSubspace [Field K] [Finite R] [DecidableEq R]
    (A : Matrix R C K) (S : Set R) (T : Set C) :
    Module.finrank K (bimatrixSubspace A S T) = Sᶜ.ncard + A.submatrixRank S T := by
  let _ : Fintype R := Fintype.ofFinite R
  let π : (R → K) →ₗ[K] (S → K) := LinearMap.funLeft K K (Subtype.val : S → R)
  let W := bimatrixSubspace A S T
  let f : W →ₗ[K] (S → K) := π.domRestrict W
  have hker_π : LinearMap.ker π = coordKerSpan S := ker_funLeft_subtype_eq S
  have hle : coordKerSpan S ≤ W := le_sup_left
  have heq_ker : LinearMap.ker f = LinearMap.range (Submodule.inclusion hle) := by
    ext ⟨x, hx⟩
    constructor
    · intro hxf
      have hxπ : x ∈ coordKerSpan S := hker_π ▸ LinearMap.mem_ker.mp hxf
      exact ⟨⟨x, hxπ⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzx⟩
      have hxz : x = z := (Subtype.mk.inj hzx).symm
      subst hxz
      have hxπ : x ∈ LinearMap.ker π := hker_π.symm ▸ hz
      exact LinearMap.mem_ker.mpr hxπ
  have hfinrank_ker : Module.finrank K (LinearMap.ker f) = Sᶜ.ncard := by
    rw [heq_ker, LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hle),
      finrank_coordKerSpan]
  have hrange_f : LinearMap.range f =
      Submodule.span K
        (Set.range (A.submatrix (Subtype.val : S → R) (Subtype.val : T → C)).col) := by
    have hmap : LinearMap.range f = Submodule.map π W := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, f, LinearMap.domRestrict_apply,
        Subtype.exists]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
    have hmap_ker : Submodule.map π (coordKerSpan S) = ⊥ :=
      (Submodule.map_le_iff_le_comap.mpr hker_π.symm.le).antisymm bot_le
    have hπ_col : ∀ j : T, π (A.col j.val) =
        (A.submatrix (Subtype.val : S → R) (Subtype.val : T → C)).col j := fun _ ↦ rfl
    have hmap_col : Submodule.map π (colSetSpan A T) =
        Submodule.span K
          (Set.range (A.submatrix (Subtype.val : S → R) (Subtype.val : T → C)).col) := by
      rw [colSetSpan, LinearMap.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨⟨j, hj⟩, (hπ_col ⟨j, hj⟩).symm⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩
        exact ⟨A.col j, ⟨j, hj, rfl⟩, hπ_col ⟨j, hj⟩⟩
    rw [hmap, show W = coordKerSpan S ⊔ colSetSpan A T from rfl, Submodule.map_sup,
      hmap_ker, bot_sup_eq, hmap_col]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_f, ← submatrixRank_eq_finrank, hfinrank_ker, add_comm] at hrn
  exact hrn.symm

/-- **Bimatrix submatrix rank inequality**: for any matrix `A : Matrix R C K` over a field `K` on a
finite row index type `R` and any subsets `R₁, R₂ : Set R` and `C₁, C₂ : Set C`,
`A.submatrixRank (R₁ ∪ R₂) (C₁ ∩ C₂) + A.submatrixRank (R₁ ∩ R₂) (C₁ ∪ C₂) ≤
  A.submatrixRank R₁ C₁ + A.submatrixRank R₂ C₂`. -/
theorem submatrixRank_union_add_inter_le [Field K] [Finite R]
    (A : Matrix R C K) (R₁ R₂ : Set R) (C₁ C₂ : Set C) :
    A.submatrixRank (R₁ ∪ R₂) (C₁ ∩ C₂) + A.submatrixRank (R₁ ∩ R₂) (C₁ ∪ C₂) ≤
      A.submatrixRank R₁ C₁ + A.submatrixRank R₂ C₂ := by
  classical
  have hsup : bimatrixSubspace A R₁ C₁ ⊔ bimatrixSubspace A R₂ C₂ =
      bimatrixSubspace A (R₁ ∩ R₂) (C₁ ∪ C₂) := by
    simp only [bimatrixSubspace, coordKerSpan, colSetSpan, sup_sup_sup_comm,
      ← Submodule.span_union, ← Set.image_union, Set.compl_inter]
  have hinf : bimatrixSubspace A (R₁ ∪ R₂) (C₁ ∩ C₂) ≤
      bimatrixSubspace A R₁ C₁ ⊓ bimatrixSubspace A R₂ C₂ :=
    le_inf
      (sup_le_sup
        (Submodule.span_mono (Set.image_mono (compl_le_compl Set.subset_union_left)))
        (Submodule.span_mono (Set.image_mono Set.inter_subset_left)))
      (sup_le_sup
        (Submodule.span_mono (Set.image_mono (compl_le_compl Set.subset_union_right)))
        (Submodule.span_mono (Set.image_mono Set.inter_subset_right)))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (bimatrixSubspace A R₁ C₁) (bimatrixSubspace A R₂ C₂)
  have hle_inf : Module.finrank K (bimatrixSubspace A (R₁ ∪ R₂) (C₁ ∩ C₂)) ≤
      Module.finrank K
        (bimatrixSubspace A R₁ C₁ ⊓ bimatrixSubspace A R₂ C₂ : Submodule K (R → K)) :=
    Submodule.finrank_mono hinf
  have hcard : (R₁ ∪ R₂)ᶜ.ncard + (R₁ ∩ R₂)ᶜ.ncard = R₁ᶜ.ncard + R₂ᶜ.ncard := by
    rw [Set.compl_union, Set.compl_inter, add_comm]
    exact Set.ncard_union_add_ncard_inter R₁ᶜ R₂ᶜ
  rw [hsup, finrank_bimatrixSubspace, finrank_bimatrixSubspace, finrank_bimatrixSubspace] at hgrass
  rw [finrank_bimatrixSubspace] at hle_inf
  omega

/-- `Matrix.rank` formulation of the bimatrix submatrix rank inequality on finite row index
types. -/
theorem rank_submatrix_union_add_inter_le [Field K] [Finite R]
    (A : Matrix R C K) (R₁ R₂ : Set R) (C₁ C₂ : Set C) :
    (A.submatrix (Subtype.val : (R₁ ∪ R₂ : Set R) → R)
        (Subtype.val : (C₁ ∩ C₂ : Set C) → C)).rank +
      (A.submatrix (Subtype.val : (R₁ ∩ R₂ : Set R) → R)
        (Subtype.val : (C₁ ∪ C₂ : Set C) → C)).rank ≤
      (A.submatrix (Subtype.val : R₁ → R) (Subtype.val : C₁ → C)).rank +
        (A.submatrix (Subtype.val : R₂ → R) (Subtype.val : C₂ → C)).rank := by
  simpa only [← submatrixRank_eq_rank] using A.submatrixRank_union_add_inter_le R₁ R₂ C₁ C₂

end SubmatrixRank

end Matrix

namespace SimpleGraph

open scoped Matrix

/-! ### Cross-adjacency matrices and cut-rank over fields and `ZMod 2` -/

section CutRankDefs

variable {V W : Type*}

/-- The *cross-adjacency matrix* `G.cutMatrix K S : Matrix S Sᶜ K` of a vertex subset `S : Set V`
in `G : SimpleGraph V`, with entry `1` if `G.Adj u.1 v.1` and `0` otherwise. -/
noncomputable def cutMatrix (K : Type*) [Zero K] [One K] (G : SimpleGraph V) (S : Set V) :
    Matrix S (Sᶜ : Set V) K :=
  let _ := Classical.decRel G.Adj
  Matrix.of fun u v ↦ if G.Adj u.val v.val then 1 else 0

/-- Definitional unfolding of `SimpleGraph.cutMatrix`. -/
lemma cutMatrix_def (K : Type*) [Zero K] [One K] (G : SimpleGraph V) (S : Set V) :
    G.cutMatrix K S =
      (let _ := Classical.decRel G.Adj
       Matrix.of fun (u : S) (v : (Sᶜ : Set V)) ↦ if G.Adj u.val v.val then 1 else 0) := rfl

/-- Entry evaluation of `SimpleGraph.cutMatrix` under any decidability instance for `G.Adj u.1 v.1`.
-/
@[simp, grind =]
theorem cutMatrix_apply (K : Type*) [Zero K] [One K] (G : SimpleGraph V) (S : Set V)
    (u : S) (v : (Sᶜ : Set V)) [Decidable (G.Adj u.val v.val)] :
    G.cutMatrix K S u v = if G.Adj u.val v.val then 1 else 0 := by
  rw [cutMatrix_def, Matrix.of_apply]
  congr

/-- When adjacency in `G` is decidable, `G.cutMatrix K S` is the `(S, Sᶜ)` submatrix of
`G.adjMatrix K`. -/
theorem cutMatrix_eq_submatrix_adjMatrix (K : Type*) [Zero K] [One K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.cutMatrix K S =
      (G.adjMatrix K).submatrix (Subtype.val : S → V) (Subtype.val : (Sᶜ : Set V) → V) := by
  ext u v
  simp

/-- The *`K`-cut-rank* `G.cutRankOver K S` of `S : Set V` in `G : SimpleGraph V`, defined as the
`K`-rank of `G.cutMatrix K S`. -/
noncomputable def cutRankOver (K : Type*) [Semiring K] (G : SimpleGraph V) (S : Set V) : ℕ :=
  (G.cutMatrix K S).cRank.toNat

/-- Definitional unfolding of `SimpleGraph.cutRankOver`. -/
lemma cutRankOver_def (K : Type*) [Semiring K] (G : SimpleGraph V) (S : Set V) :
    G.cutRankOver K S = (G.cutMatrix K S).cRank.toNat := rfl

/-- `G.cutRankOver K S` equals `(G.cutMatrix K S).rank`. -/
theorem cutRankOver_eq_matrix_rank (K : Type*) [CommSemiring K] (G : SimpleGraph V)
    (S : Set V) :
    G.cutRankOver K S = (G.cutMatrix K S).rank := by
  rw [cutRankOver_def, Matrix.cRank_toNat_eq_rank]

/-- When adjacency in `G` is decidable, `G.cutRankOver K S` equals
`(G.adjMatrix K).submatrixRank S Sᶜ`. -/
theorem cutRankOver_eq_submatrixRank_adjMatrix (K : Type*) [Semiring K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.cutRankOver K S = (G.adjMatrix K).submatrixRank S Sᶜ := by
  rw [cutRankOver_def, cutMatrix_eq_submatrix_adjMatrix, Matrix.submatrixRank_def]

/-- The *cut-rank* `G.cutRank S` of `S : Set V` in `G : SimpleGraph V`, i.e., its `ZMod 2`
cut-rank `G.cutRankOver (ZMod 2) S`. -/
noncomputable def cutRank (G : SimpleGraph V) (S : Set V) : ℕ :=
  G.cutRankOver (ZMod 2) S

/-- Definitional unfolding of `SimpleGraph.cutRank`. -/
lemma cutRank_def (G : SimpleGraph V) (S : Set V) :
    G.cutRank S = G.cutRankOver (ZMod 2) S := rfl

end CutRankDefs

/-! ### Cut-rank symmetry, module bound, complement stability, and submodularity -/

section CutRankField

variable {V W : Type*}

/-- Graph isomorphisms preserve `cutRankOver` under direct image. -/
theorem Iso.cutRankOver_image {K : Type*} [Semiring K] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.cutRankOver K (e '' S) = G.cutRankOver K S := by
  rw [cutRankOver_def, cutRankOver_def]
  let er : S ≃ (e '' S : Set W) :=
    { toFun := fun u ↦ ⟨e u.val, u.val, u.property, rfl⟩
      invFun := fun w ↦ ⟨e.symm w.val, by
        rcases w.property with ⟨u, hu, heq⟩
        exact (e.symm_apply_apply u ▸ congrArg e.symm heq) ▸ hu⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val) }
  let ec : (Sᶜ : Set V) ≃ ((e '' S)ᶜ : Set W) :=
    { toFun := fun v ↦ ⟨e v.val, fun ⟨u, hu, heq⟩ ↦ v.property (e.injective heq ▸ hu)⟩
      invFun := fun w ↦ ⟨e.symm w.val, fun hs ↦ w.property ⟨e.symm w.val, hs, e.apply_symm_apply
          w.val⟩⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val) }
  have hsub : (H.cutMatrix K (e '' S)).submatrix er ec = G.cutMatrix K S := by
    classical
    ext u v
    simp [er, ec, e.map_adj_iff]
  have her : (H.cutMatrix K (e '' S)).eRank = (G.cutMatrix K S).eRank := by
    rw [← hsub, Matrix.eRank_submatrix]
  have h1 : (H.cutMatrix K (e '' S)).cRank.toNat = (H.cutMatrix K (e '' S)).eRank.toNat :=
    (Cardinal.toNat_toENat _).symm
  have h2 : (G.cutMatrix K S).cRank.toNat = (G.cutMatrix K S).eRank.toNat :=
    (Cardinal.toNat_toENat _).symm
  rw [h1, h2, her]

section FiniteGraphField

variable (K : Type*) [Field K] [Finite V] (G : SimpleGraph V)

/-- The empty vertex set has `K`-cut-rank `0`. -/
@[simp]
theorem cutRankOver_empty : G.cutRankOver K ∅ = 0 := by
  let _ : Fintype ((∅ : Set V)ᶜ : Set V) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank, Matrix.rank_eq_zero_iff]
  ext ⟨_, hu⟩ _
  exact hu.elim

/-- The full vertex set `Set.univ` has `K`-cut-rank `0`. -/
@[simp]
theorem cutRankOver_univ : G.cutRankOver K Set.univ = 0 := by
  let _ : Fintype ((Set.univ : Set V)ᶜ : Set V) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank, Matrix.rank_eq_zero_iff]
  ext _ ⟨_, hv⟩
  exact (hv trivial).elim

/-- Complement symmetry of `K`-cut-rank: `G.cutRankOver K Sᶜ = G.cutRankOver K S`. -/
@[simp]
theorem cutRankOver_compl_set (S : Set V) : G.cutRankOver K Sᶜ = G.cutRankOver K S := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  let _ : Fintype ((Sᶜ : Set V)ᶜ : Set V) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank, cutRankOver_eq_matrix_rank]
  let e : ((Sᶜ : Set V)ᶜ : Set V) ≃ S :=
    { toFun := fun x ↦ ⟨x.val, not_not.mp x.property⟩
      invFun := fun x ↦ ⟨x.val, not_not.mpr x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (G.cutMatrix K Sᶜ).submatrix (Equiv.refl _) e.symm = (G.cutMatrix K S)ᵀ := by
    classical
    ext u v
    simp [e, adj_comm]
  rw [← Matrix.rank_submatrix (G.cutMatrix K Sᶜ) (Equiv.refl _) e.symm, hsub,
    Matrix.rank_transpose]

/-- Row-count upper bound: `G.cutRankOver K S ≤ S.ncard`. -/
theorem cutRankOver_le_ncard (S : Set V) : G.cutRankOver K S ≤ S.ncard := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank, ← S.fintypeCard_eq_ncard]
  exact Matrix.rank_le_card_height _

/-- Column-count upper bound: `G.cutRankOver K S ≤ Sᶜ.ncard`. -/
theorem cutRankOver_le_ncard_compl (S : Set V) : G.cutRankOver K S ≤ Sᶜ.ncard := by
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank, ← Sᶜ.fintypeCard_eq_ncard]
  exact Matrix.rank_le_card_width _

/-- Symmetric cardinality bound: `G.cutRankOver K S ≤ min S.ncard Sᶜ.ncard`. -/
theorem cutRankOver_le_min_ncard (S : Set V) : G.cutRankOver K S ≤ min S.ncard Sᶜ.ncard :=
  le_min (G.cutRankOver_le_ncard K S) (G.cutRankOver_le_ncard_compl K S)

variable {K G} in
/-- `G.cutRankOver K S = 0` if and only if no edge of `G` crosses between `S` and `Sᶜ`. -/
theorem cutRankOver_eq_zero_iff {S : Set V} :
    G.cutRankOver K S = 0 ↔ ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v := by
  classical
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank, Matrix.rank_eq_zero_iff]
  refine ⟨fun h u hu v hv hadj ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun (congrFun h ⟨u, hu⟩) ⟨v, hv⟩
    simp [hadj] at h1
  · ext ⟨u, hu⟩ ⟨v, hv⟩
    simp [h u hu v hv]

variable {G} in
/-- Induced graph embeddings do not increase `K`-cut-rank under preimage. -/
theorem Embedding.cutRankOver_preimage_le [Finite W] {H : SimpleGraph W}
    (f : H ↪g G) (S : Set V) :
    H.cutRankOver K (f ⁻¹' S) ≤ G.cutRankOver K S := by
  let _ : Fintype ((f ⁻¹' S)ᶜ : Set W) := Fintype.ofFinite _
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank, cutRankOver_eq_matrix_rank]
  let r : (f ⁻¹' S : Set W) → S := fun u ↦ ⟨f u.val, u.property⟩
  let c : ((f ⁻¹' S)ᶜ : Set W) → (Sᶜ : Set V) := fun v ↦ ⟨f v.val, v.property⟩
  have hsub : H.cutMatrix K (f ⁻¹' S) = (G.cutMatrix K S).submatrix r c := by
    classical
    ext u v
    simp [r, c, f.map_adj_iff]
  rw [hsub]
  exact Matrix.rank_submatrix_le _ r c

/-- Induced-subgraph monotonicity of `K`-cut-rank for `S : Set U` inside `U : Set V`. -/
theorem cutRankOver_induce_le {U : Set V} (S : Set U) :
    (G.induce U).cutRankOver K S ≤ G.cutRankOver K (Subtype.val '' S) := by
  have hpre : (Embedding.induce U : G.induce U ↪g G) ⁻¹' (Subtype.val '' S) = S :=
    Subtype.val_injective.preimage_image S
  nth_rw 1 [← hpre]
  exact (Embedding.induce U).cutRankOver_preimage_le K (Subtype.val '' S)

/-- Preimage form of induced-subgraph monotonicity of `K`-cut-rank. -/
theorem cutRankOver_induce_preimage_le (U S : Set V) :
    (G.induce U).cutRankOver K (Subtype.val ⁻¹' S) ≤ G.cutRankOver K S :=
  (Embedding.induce U).cutRankOver_preimage_le K S

variable {G} in
/-- Every module `M` of `G` has `K`-cut-rank at most `1`. -/
theorem IsModule.cutRankOver_le_one {M : Set V} (hM : G.IsModule M) :
    G.cutRankOver K M ≤ 1 := by
  classical
  let _ : Fintype (Mᶜ : Set V) := Fintype.ofFinite _
  let _ : Module.Finite K (Submodule.span K {(fun _ : M ↦ (1 : K))}) :=
    Module.Finite.span_of_finite K (Set.finite_singleton _)
  rw [cutRankOver_eq_matrix_rank, ← Matrix.finrank_span_range_col]
  have hle : Submodule.span K (Set.range (G.cutMatrix K M).col) ≤
      Submodule.span K {(fun _ : M ↦ (1 : K))} := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    rcases isModule_iff_forall_or_forall_not.mp hM hv with hall | hnone
    · have hcol : (G.cutMatrix K M).col ⟨v, hv⟩ = fun _ : M ↦ (1 : K) := by
        ext ⟨u, hu⟩; simp [adj_comm, hall u hu]
      rw [hcol]; exact Submodule.subset_span rfl
    · have hcol : (G.cutMatrix K M).col ⟨v, hv⟩ = 0 := by
        ext ⟨u, hu⟩; simp [adj_comm, hnone u hu]
      rw [hcol]; exact Submodule.zero_mem _
  have h1 : Module.finrank K (Submodule.span K {(fun _ : M ↦ (1 : K))}) ≤ 1 := by
    simpa using finrank_span_le_card ({(fun _ : M ↦ (1 : K))} : Set (M → K))
  exact (Submodule.finrank_mono hle).trans h1

variable {G} in
/-- Any proper nonempty vertex subset `S` of the complete graph `(⊤ : SimpleGraph V)` has
`K`-cut-rank `1`. -/
theorem cutRankOver_top_of_nonempty_of_ne_univ {S : Set V} (hne : S.Nonempty)
    (hproper : S ≠ Set.univ) : (⊤ : SimpleGraph V).cutRankOver K S = 1 := by
  apply le_antisymm ((isModule_top S).cutRankOver_le_one K)
  by_contra! hlt
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv⟩ : Sᶜ.Nonempty := Set.nonempty_compl.mpr hproper
  have h0 := cutRankOver_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt) u hu v hv
  exact h0 (fun huv ↦ hv (huv ▸ hu))

/-- Graph complementation changes `K`-cut-rank by at most `1`:
`Gᶜ.cutRankOver K S ≤ G.cutRankOver K S + 1`. -/
theorem cutRankOver_compl_le_add_one (S : Set V) :
    Gᶜ.cutRankOver K S ≤ G.cutRankOver K S + 1 := by
  classical
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank, cutRankOver_eq_matrix_rank]
  let J : Matrix S (Sᶜ : Set V) K := Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
  have hdecomp : Gᶜ.cutMatrix K S = J + (-1 : K) • G.cutMatrix K S := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
    by_cases hadj : G.Adj u v <;>
      simp [J, Matrix.vecMulVec_apply, SimpleGraph.compl_adj, huv, hadj]
  have hsmul : ((-1 : K) • G.cutMatrix K S).rank ≤ (G.cutMatrix K S).rank := by
    rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    change (-1 : K) • (G.cutMatrix K S).col j ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  calc
    (Gᶜ.cutMatrix K S).rank = (J + (-1 : K) • G.cutMatrix K S).rank := by rw [hdecomp]
    _ ≤ J.rank + ((-1 : K) • G.cutMatrix K S).rank := Matrix.rank_add_le _ _
    _ ≤ 1 + (G.cutMatrix K S).rank := Nat.add_le_add (Matrix.rank_vecMulVec_le _ _) hsmul
    _ = (G.cutMatrix K S).rank + 1 := add_comm _ _

/-- Dual complementation bound: `G.cutRankOver K S ≤ Gᶜ.cutRankOver K S + 1`. -/
theorem cutRankOver_le_compl_add_one (S : Set V) :
    G.cutRankOver K S ≤ Gᶜ.cutRankOver K S + 1 := by
  simpa only [compl_compl] using Gᶜ.cutRankOver_compl_le_add_one K S

/-- **Oum–Seymour submodularity of `K`-cut-rank**: for all `A, B : Set V`,
`G.cutRankOver K (A ∪ B) + G.cutRankOver K (A ∩ B) ≤ G.cutRankOver K A + G.cutRankOver K B`. -/
theorem cutRankOver_union_add_inter_le (A B : Set V) :
    G.cutRankOver K (A ∪ B) + G.cutRankOver K (A ∩ B) ≤
      G.cutRankOver K A + G.cutRankOver K B := by
  classical
  simp only [cutRankOver_eq_submatrixRank_adjMatrix]
  rw [Set.compl_union, Set.compl_inter]
  exact (G.adjMatrix K).submatrixRank_union_add_inter_le A B Aᶜ Bᶜ

/-- `G.cutRankOver K` is submodular (`TauCeti.IsSubmodular`) on `Set V`. -/
theorem isSubmodular_cutRankOver : TauCeti.IsSubmodular (G.cutRankOver K) :=
  (TauCeti.isSubmodular_def _).mpr (G.cutRankOver_union_add_inter_le K)

/-- `G.cutRankOver K` is a symmetric submodular function (`TauCeti.IsSymmSubmodular`) on
`Set V`. -/
theorem isSymmSubmodular_cutRankOver : TauCeti.IsSymmSubmodular (G.cutRankOver K) :=
  { symm := G.cutRankOver_compl_set K
    submodular := G.isSubmodular_cutRankOver K }

/-- Lifting `S : Set V` into the left summand of `G ⊕g H` preserves `K`-cut-rank. -/
theorem cutRankOver_sum_inl [Finite W] (H : SimpleGraph W) (S : Set V) :
    (G ⊕g H).cutRankOver K (Sum.inl '' S) = G.cutRankOver K S := by
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  let _ : Fintype ((Sum.inl '' S : Set (V ⊕ W))ᶜ : Set (V ⊕ W)) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank, cutRankOver_eq_matrix_rank,
    ← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
  let eS : S ≃ (Sum.inl '' S : Set (V ⊕ W)) :=
    Equiv.Set.image (Sum.inl : V → V ⊕ W) S Sum.inl_injective
  let lin : (S → K) ≃ₗ[K] ((Sum.inl '' S : Set (V ⊕ W)) → K) :=
    LinearEquiv.funCongrLeft K K eS.symm
  have hmap : Submodule.map lin.toLinearMap
      (Submodule.span K (Set.range (G.cutMatrix K S).col)) =
      Submodule.span K (Set.range ((G ⊕g H).cutMatrix K (Sum.inl '' S)).col) := by
    classical
    rw [LinearMap.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
      have hv' : (Sum.inl v : V ⊕ W) ∈ (Sum.inl '' S : Set (V ⊕ W))ᶜ :=
        fun ⟨u, hu, heq⟩ ↦ hv (Sum.inl_injective heq ▸ hu)
      refine Submodule.subset_span ⟨⟨.inl v, hv'⟩, ?_⟩
      ext x
      obtain ⟨u, rfl⟩ := eS.surjective x
      simp [lin, eS]
    · rw [Submodule.span_le]
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      rcases y with v | w
      · have hv : v ∈ Sᶜ := fun hs ↦ hy ⟨v, hs, rfl⟩
        refine Submodule.subset_span ⟨(G.cutMatrix K S).col ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, ?_⟩
        ext x
        obtain ⟨u, rfl⟩ := eS.surjective x
        simp [lin, eS]
      · have hzero : ((G ⊕g H).cutMatrix K (Sum.inl '' S)).col ⟨.inr w, hy⟩ = 0 := by
          ext ⟨x, hx⟩
          rcases x with u | _
          · simp
          · rcases hx with ⟨_, _, h⟩; cases h
        rw [hzero]
        exact Submodule.zero_mem _
  rw [← hmap]
  exact lin.finrank_map_eq _

end FiniteGraphField

section BinaryCutRank

variable [Finite V] (G : SimpleGraph V)

/-- The empty vertex set has binary cut-rank `0`. -/
@[simp] theorem cutRank_empty : G.cutRank ∅ = 0 := by
  rw [cutRank_def]; exact G.cutRankOver_empty (ZMod 2)

/-- The full vertex set `Set.univ` has binary cut-rank `0`. -/
@[simp] theorem cutRank_univ : G.cutRank Set.univ = 0 := by
  rw [cutRank_def]; exact G.cutRankOver_univ (ZMod 2)

/-- Complement symmetry of binary cut-rank: `G.cutRank Sᶜ = G.cutRank S`. -/
@[simp] theorem cutRank_compl_set (S : Set V) : G.cutRank Sᶜ = G.cutRank S := by
  rw [cutRank_def, cutRank_def]; exact G.cutRankOver_compl_set (ZMod 2) S

/-- Row-count upper bound for binary cut-rank: `G.cutRank S ≤ S.ncard`. -/
theorem cutRank_le_ncard (S : Set V) : G.cutRank S ≤ S.ncard := by
  rw [cutRank_def]; exact G.cutRankOver_le_ncard (ZMod 2) S

/-- Column-count upper bound for binary cut-rank: `G.cutRank S ≤ Sᶜ.ncard`. -/
theorem cutRank_le_ncard_compl (S : Set V) : G.cutRank S ≤ Sᶜ.ncard := by
  rw [cutRank_def]; exact G.cutRankOver_le_ncard_compl (ZMod 2) S

/-- Symmetric cardinality bound for binary cut-rank: `G.cutRank S ≤ min S.ncard Sᶜ.ncard`. -/
theorem cutRank_le_min_ncard (S : Set V) : G.cutRank S ≤ min S.ncard Sᶜ.ncard := by
  rw [cutRank_def]; exact G.cutRankOver_le_min_ncard (ZMod 2) S

variable {G} in
/-- `G.cutRank S = 0` if and only if no edge of `G` crosses between `S` and `Sᶜ`. -/
theorem cutRank_eq_zero_iff {S : Set V} :
    G.cutRank S = 0 ↔ ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v := by
  rw [cutRank_def]; exact cutRankOver_eq_zero_iff

variable {G} in
/-- Induced graph embeddings do not increase binary cut-rank under preimage. -/
theorem Embedding.cutRank_preimage_le [Finite W] {H : SimpleGraph W}
    (f : H ↪g G) (S : Set V) : H.cutRank (f ⁻¹' S) ≤ G.cutRank S := by
  rw [cutRank_def, cutRank_def]; exact f.cutRankOver_preimage_le (ZMod 2) S

/-- Induced-subgraph monotonicity of binary cut-rank for `S : Set U` inside `U : Set V`. -/
theorem cutRank_induce_le {U : Set V} (S : Set U) :
    (G.induce U).cutRank S ≤ G.cutRank (Subtype.val '' S) := by
  rw [cutRank_def, cutRank_def]; exact G.cutRankOver_induce_le (ZMod 2) S

variable {G} in
/-- Every module `M` of `G` has binary cut-rank at most `1`. -/
theorem IsModule.cutRank_le_one {M : Set V} (hM : G.IsModule M) : G.cutRank M ≤ 1 := by
  rw [cutRank_def]; exact hM.cutRankOver_le_one (ZMod 2)

/-- Graph complementation changes binary cut-rank by at most `1`:
`Gᶜ.cutRank S ≤ G.cutRank S + 1`. -/
theorem cutRank_compl_le_add_one (S : Set V) : Gᶜ.cutRank S ≤ G.cutRank S + 1 := by
  rw [cutRank_def, cutRank_def]; exact G.cutRankOver_compl_le_add_one (ZMod 2) S

/-- Dual complementation bound for binary cut-rank: `G.cutRank S ≤ Gᶜ.cutRank S + 1`. -/
theorem cutRank_le_compl_add_one (S : Set V) : G.cutRank S ≤ Gᶜ.cutRank S + 1 := by
  rw [cutRank_def, cutRank_def]; exact G.cutRankOver_le_compl_add_one (ZMod 2) S

/-- **Oum–Seymour submodularity of binary cut-rank**: for all `A, B : Set V`,
`G.cutRank (A ∪ B) + G.cutRank (A ∩ B) ≤ G.cutRank A + G.cutRank B`. -/
theorem cutRank_union_add_inter_le (A B : Set V) :
    G.cutRank (A ∪ B) + G.cutRank (A ∩ B) ≤ G.cutRank A + G.cutRank B := by
  simp only [cutRank_def]; exact G.cutRankOver_union_add_inter_le (ZMod 2) A B

/-- Binary cut-rank `G.cutRank` is submodular on `Set V`. -/
theorem isSubmodular_cutRank : TauCeti.IsSubmodular G.cutRank :=
  (TauCeti.isSubmodular_def _).mpr G.cutRank_union_add_inter_le

/-- Binary cut-rank `G.cutRank` is symmetric submodular (`TauCeti.IsSymmSubmodular`) on
`Set V`. -/
theorem isSymmSubmodular_cutRank : TauCeti.IsSymmSubmodular G.cutRank :=
  { symm := G.cutRank_compl_set
    submodular := G.isSubmodular_cutRank }

/-- Lifting `S : Set V` into the left summand of `G ⊕g H` preserves binary cut-rank. -/
@[simp]
theorem cutRank_sum_inl [Finite W] (H : SimpleGraph W) (S : Set V) :
    (G ⊕g H).cutRank (Sum.inl '' S) = G.cutRank S := by
  rw [cutRank_def, cutRank_def]; exact G.cutRankOver_sum_inl (ZMod 2) H S

end BinaryCutRank

/-! ### Cut-rank of `2`-element subsets of `cycleGraph 5` -/

section CycleFiveCutRank

private lemma exists_det_ne_zero_cycleGraph_five (K : Type*) [Field K] {i j : Fin 5}
    (hij : i ≠ j) :
    ∃ u₁ u₂ v₁ v₂ : Fin 5,
      u₁ ∈ ({i, j} : Set (Fin 5)) ∧ u₂ ∈ ({i, j} : Set (Fin 5)) ∧
      v₁ ∉ ({i, j} : Set (Fin 5)) ∧ v₂ ∉ ({i, j} : Set (Fin 5)) ∧
      (((cycleGraph 5).adjMatrix K).submatrix ![u₁, u₂] ![v₁, v₂]).det ≠ 0 := by
  have hcases : j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  have step : ∀ a b : Fin 5,
      (b = a + 1 ∧ ¬ (cycleGraph 5).Adj a (a + 2) ∧
        (a - 1) ≠ a ∧ (a - 1) ≠ b ∧ (a + 2) ≠ a ∧ (a + 2) ≠ b ∧
        (cycleGraph 5).Adj a (a - 1) ∧ ¬ (cycleGraph 5).Adj b (a - 1) ∧
        (cycleGraph 5).Adj b (a + 2)) ∨
      (b = a + 2 ∧ ¬ (cycleGraph 5).Adj a (a + 3) ∧
        (a - 1) ≠ a ∧ (a - 1) ≠ b ∧ (a + 3) ≠ a ∧ (a + 3) ≠ b ∧
        (cycleGraph 5).Adj a (a - 1) ∧ ¬ (cycleGraph 5).Adj b (a - 1) ∧
        (cycleGraph 5).Adj b (a + 3)) →
      ∃ u₁ u₂ v₁ v₂ : Fin 5,
        u₁ ∈ ({a, b} : Set (Fin 5)) ∧ u₂ ∈ ({a, b} : Set (Fin 5)) ∧
        v₁ ∉ ({a, b} : Set (Fin 5)) ∧ v₂ ∉ ({a, b} : Set (Fin 5)) ∧
        (((cycleGraph 5).adjMatrix K).submatrix ![u₁, u₂] ![v₁, v₂]).det ≠ 0 := by
    rintro a b (⟨_, hn1, h1, h2, h3, h4, ha1, hb1, hb2⟩ |
        ⟨_, hn1, h1, h2, h3, h4, ha1, hb1, hb2⟩)
    · refine ⟨a, b, a - 1, a + 2, by simp, by simp, by simp [h1, h2], by simp [h3, h4], ?_⟩
      rw [Matrix.det_fin_two]; simp [ha1, hb1, hn1, hb2]
    · refine ⟨a, b, a - 1, a + 3, by simp, by simp, by simp [h1, h2], by simp [h3, h4], ?_⟩
      rw [Matrix.det_fin_two]; simp [ha1, hb1, hn1, hb2]
  have check1 : ∀ a : Fin 5,
      a + 1 = a + 1 ∧ ¬ (cycleGraph 5).Adj a (a + 2) ∧
      (a - 1) ≠ a ∧ (a - 1) ≠ a + 1 ∧ (a + 2) ≠ a ∧ (a + 2) ≠ a + 1 ∧
      (cycleGraph 5).Adj a (a - 1) ∧ ¬ (cycleGraph 5).Adj (a + 1) (a - 1) ∧
      (cycleGraph 5).Adj (a + 1) (a + 2) := by
    intro a; fin_cases a <;> decide
  have check2 : ∀ a : Fin 5,
      a + 2 = a + 2 ∧ ¬ (cycleGraph 5).Adj a (a + 3) ∧
      (a - 1) ≠ a ∧ (a - 1) ≠ a + 2 ∧ (a + 3) ≠ a ∧ (a + 3) ≠ a + 2 ∧
      (cycleGraph 5).Adj a (a - 1) ∧ ¬ (cycleGraph 5).Adj (a + 2) (a - 1) ∧
      (cycleGraph 5).Adj (a + 2) (a + 3) := by
    intro a; fin_cases a <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · exact step i (i + 1) (.inl (check1 i))
  · rw [Set.pair_comm]; exact step j (j + 1) (.inl (check1 j))
  · exact step i (i + 2) (.inr (check2 i))
  · rw [Set.pair_comm]; exact step j (j + 2) (.inr (check2 j))

/-- Over any field `K`, every `2`-vertex subset `S` of `cycleGraph 5` has `K`-cut-rank `2`. -/
theorem cutRankOver_cycleGraph_five_of_ncard_eq_two (K : Type*) [Field K] {S : Set (Fin 5)}
    (hS : S.ncard = 2) : (cycleGraph 5).cutRankOver K S = 2 := by
  apply le_antisymm (((cycleGraph 5).cutRankOver_le_ncard K S).trans_eq hS)
  have hS2 : S.encard = 2 := by rw [← S.coe_ncard_eq_encard, hS]; rfl
  obtain ⟨i, j, hij, rfl⟩ := Set.encard_eq_two.mp hS2
  obtain ⟨u₁, u₂, v₁, v₂, hu₁, hu₂, hv₁, hv₂, hdet⟩ :=
    exists_det_ne_zero_cycleGraph_five K hij
  let _ : Fintype (({i, j} : Set (Fin 5))ᶜ : Set (Fin 5)) := Fintype.ofFinite _
  rw [cutRankOver_eq_matrix_rank]
  let r : Fin 2 → ({i, j} : Set (Fin 5)) := ![⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩]
  let c : Fin 2 → (({i, j} : Set (Fin 5))ᶜ : Set (Fin 5)) := ![⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩]
  have hsub : (((cycleGraph 5).cutMatrix K {i, j}).submatrix r c) =
      ((cycleGraph 5).adjMatrix K).submatrix ![u₁, u₂] ![v₁, v₂] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [r, c]
  have hrk2 : (((cycleGraph 5).adjMatrix K).submatrix ![u₁, u₂] ![v₁, v₂]).rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  calc
    2 = (((cycleGraph 5).cutMatrix K {i, j}).submatrix r c).rank := by rw [hsub, hrk2]
    _ ≤ ((cycleGraph 5).cutMatrix K {i, j}).rank := Matrix.rank_submatrix_le _ r c

/-- Every `2`-vertex subset `S` of `cycleGraph 5` has binary cut-rank `2`. -/
theorem cutRank_cycleGraph_five_of_ncard_eq_two {S : Set (Fin 5)} (hS : S.ncard = 2) :
    (cycleGraph 5).cutRank S = 2 := by
  rw [cutRank_def]; exact cutRankOver_cycleGraph_five_of_ncard_eq_two (ZMod 2) hS

end CycleFiveCutRank

end CutRankField

end SimpleGraph
