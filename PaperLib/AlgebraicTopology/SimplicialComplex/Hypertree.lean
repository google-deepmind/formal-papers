module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import TauCeti.AlgebraicTopology.SimplicialComplex.Acyclic

/-!
# Simplicial Hypertrees and Hyperpaths

Dimension bounds, full skeleta, codimension-one face degrees, ordered simplicial boundary matrices,
top-degree homology isomorphisms, boundary rank of the complete simplex, Kalai's `d`-dimensional
hypertrees, Dahari–Linial's `d`-dimensional hyperpaths, hyperstar hypertrees in arbitrary dimension,
and concrete separation witnesses on `Fin 4`.

## Main declarations

- `AbstractSimplicialComplex.IsAtMostDim`, `AbstractSimplicialComplex.isAtMostDim_iff_skeleton_eq`,
  `AbstractSimplicialComplex.isEmpty_realizationCell_of_isAtMostDim`,
  `AbstractSimplicialComplex.HasFullSkeleton`,
  `AbstractSimplicialComplex.hasFullSkeleton_iff_top_skeleton_le`,
  `AbstractSimplicialComplex.hasFullSkeleton_mono`,
  `AbstractSimplicialComplex.realizationCellEquivTop`,
  `AbstractSimplicialComplex.card_realizationCell_of_hasFullSkeleton`,
  `AbstractSimplicialComplex.faceDegree`, `AbstractSimplicialComplex.faceDegree_eq_card_filter`.
- `AbstractSimplicialComplex.boundaryMatrix`,
  `AbstractSimplicialComplex.boundaryMatrix_mulVec_eq_boundary`,
  `AbstractSimplicialComplex.rank_boundaryMatrix_eq_finrank_range`,
  `AbstractSimplicialComplex.ker_boundary_eq_bot_iff_rank_boundaryMatrix`,
  `AbstractSimplicialComplex.simplicialHomologyTopEquiv`,
  `AbstractSimplicialComplex.bettiNumber_top_eq_finrank_ker`,
  `AbstractSimplicialComplex.bettiNumber_top_eq_zero_iff_rank_boundaryMatrix`,
  `AbstractSimplicialComplex.rank_diagonal_mul_mul_diagonal_of_isUnit`.
- `AbstractSimplicialComplex.bettiNumber_top_zero`,
  `AbstractSimplicialComplex.bettiNumber_top_succ`,
  `AbstractSimplicialComplex.finrank_range_boundary_top`,
  `AbstractSimplicialComplex.rank_boundaryMatrix_top`,
  `AbstractSimplicialComplex.bettiNumber_eq_top_of_hasFullSkeleton`.
- `AbstractSimplicialComplex.IsHypertree`,
  `AbstractSimplicialComplex.isHypertree_iff_rank_boundaryMatrix`,
  `AbstractSimplicialComplex.isHypertree_iff_ker_eq_bot`,
  `AbstractSimplicialComplex.isHypertree_iff_full_acyclic`,
  `AbstractSimplicialComplex.IsHyperpath`.
- `AbstractSimplicialComplex.hyperstar`, `AbstractSimplicialComplex.isHypertree_hyperstar`,
  `AbstractSimplicialComplex.pathComplexFour`,
  `AbstractSimplicialComplex.isHyperpath_pathComplexFour`,
  `AbstractSimplicialComplex.not_isHyperpath_hyperstar_fin_four_one`,
  `AbstractSimplicialComplex.isHyperpath_hyperstar_fin_four_two`.

## References

* Amir Dahari, Nati Linial, *Hyperpaths*, arXiv:2011.09936 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace AbstractSimplicialComplex

/-! ### 1. Dimension bounds, full skeleta, and codimension-one face degrees -/

section DimensionAndSkeleton

variable {ι : Type u}

/-- Predicate that every face of `K` has dimension at most `d`, i.e., cardinality at most `d + 1`.
-/
def IsAtMostDim (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∀ σ ∈ K, σ.card ≤ d + 1

/-- Definitional characterization of `AbstractSimplicialComplex.IsAtMostDim`. -/
theorem isAtMostDim_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsAtMostDim d ↔ ∀ σ ∈ K, σ.card ≤ d + 1 :=
  Iff.rfl

/-- Characterization of `K.IsAtMostDim d`: every face of `K` has cardinality at most `d + 1`. -/
@[simp, grind =]
theorem isAtMostDim_iff {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.IsAtMostDim d ↔ ∀ σ ∈ K, σ.card ≤ d + 1 :=
  Iff.rfl

/-- `K` has dimension at most `d` if and only if `K` coincides with its `d`-skeleton. -/
theorem isAtMostDim_iff_skeleton_eq {K : AbstractSimplicialComplex ι} {d : ℕ} :
    K.IsAtMostDim d ↔ K.skeleton d = K :=
  K.skeleton_eq_self_iff.symm

/-- If `K` has dimension at most `d`, then `K` has no `k`-cells for any `k > d`. -/
theorem isEmpty_realizationCell_of_isAtMostDim {K : AbstractSimplicialComplex ι} {d k : ℕ}
    (hK : K.IsAtMostDim d) (hdk : d < k) : IsEmpty (K.RealizationCell k) :=
  ⟨fun c ↦ by have := hK c.val.val c.val.property; have := c.property; omega⟩

/-- Predicate that `K` has a full `k`-skeleton: every nonempty finite subset of `ι` of cardinality
at most `k + 1` is a face of `K`. -/
def HasFullSkeleton (K : AbstractSimplicialComplex ι) (k : ℕ) : Prop :=
  ∀ σ : Finset ι, σ.Nonempty → σ.card ≤ k + 1 → σ ∈ K

/-- Definitional characterization of `AbstractSimplicialComplex.HasFullSkeleton`. -/
theorem hasFullSkeleton_def (K : AbstractSimplicialComplex ι) (k : ℕ) :
    K.HasFullSkeleton k ↔ ∀ σ : Finset ι, σ.Nonempty → σ.card ≤ k + 1 → σ ∈ K :=
  Iff.rfl

/-- Characterization of `K.HasFullSkeleton k`: every nonempty subset of `ι` of cardinality at most
`k + 1` belongs to `K`. -/
@[simp, grind =]
theorem hasFullSkeleton_iff {K : AbstractSimplicialComplex ι} {k : ℕ} :
    K.HasFullSkeleton k ↔ ∀ σ : Finset ι, σ.Nonempty → σ.card ≤ k + 1 → σ ∈ K :=
  Iff.rfl

/-- `K` has a full `k`-skeleton if and only if the `k`-skeleton of the complete complex `⊤` is a
subcomplex of `K`. -/
theorem hasFullSkeleton_iff_top_skeleton_le {K : AbstractSimplicialComplex ι} {k : ℕ} :
    K.HasFullSkeleton k ↔ (⊤ : AbstractSimplicialComplex ι).skeleton k ≤ K := by
  constructor
  · intro h σ hσ
    obtain ⟨hne, hcard⟩ := mem_skeleton.mp hσ
    exact h σ (TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hne) hcard
  · intro h σ hne hcard
    exact h (mem_skeleton.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hne, hcard⟩)

/-- Having a full skeleton is downward monotone in the skeleton dimension. -/
theorem hasFullSkeleton_mono {K : AbstractSimplicialComplex ι} {m k : ℕ} (hmk : m ≤ k)
    (hK : K.HasFullSkeleton k) : K.HasFullSkeleton m :=
  fun σ hne hcard ↦ hK σ hne (hcard.trans (Nat.add_le_add_right hmk 1))

/-- When `K` has a full `k`-skeleton and `m ≤ k`, the `m`-cells of `K` are in canonical bijection
with the `m`-cells of the complete complex `⊤`. -/
def realizationCellEquivTop {K : AbstractSimplicialComplex ι} {m k : ℕ}
    (hK : K.HasFullSkeleton k) (hmk : m ≤ k) :
    K.RealizationCell m ≃ (⊤ : AbstractSimplicialComplex ι).RealizationCell m where
  toFun c := ⟨⟨c.val.val, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by omega : 0 < c.val.val.card))⟩, c.property⟩
  invFun c := ⟨⟨c.val.val, hK c.val.val
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mp c.val.property) (by omega)⟩, c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem realizationCellEquivTop_apply {K : AbstractSimplicialComplex ι}
    {m k : ℕ} (hK : K.HasFullSkeleton k) (hmk : m ≤ k) (c : K.RealizationCell m) :
    ((realizationCellEquivTop hK hmk c).val.val : Finset ι) = c.val.val :=
  rfl

@[simp, grind =]
theorem realizationCellEquivTop_symm_apply {K : AbstractSimplicialComplex ι}
    {m k : ℕ} (hK : K.HasFullSkeleton k) (hmk : m ≤ k)
    (c : (⊤ : AbstractSimplicialComplex ι).RealizationCell m) :
    (((realizationCellEquivTop hK hmk).symm c).val.val : Finset ι) = c.val.val :=
  rfl

/-- If `ι` is finite and `K` has a full `k`-skeleton, then for every `m ≤ k` the number of
`m`-cells of `K` equals `C(|ι|, m + 1)`. -/
theorem card_realizationCell_of_hasFullSkeleton [Fintype ι] {K : AbstractSimplicialComplex ι}
    {m k : ℕ} [Fintype (K.RealizationCell m)] (hK : K.HasFullSkeleton k) (hmk : m ≤ k) :
    Fintype.card (K.RealizationCell m) = (Fintype.card ι).choose (m + 1) := by
  classical
  have e : K.RealizationCell m ≃
      {σ : Finset ι // σ ∈ (Finset.univ : Finset ι).powersetCard (m + 1)} :=
    { toFun := fun c ↦ ⟨c.val.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.property⟩⟩
      invFun := fun σ ↦
        have hcard : σ.val.card = m + 1 := (Finset.mem_powersetCard.mp σ.property).2
        ⟨⟨σ.val, hK σ.val (Finset.card_pos.mp (by omega)) (by omega)⟩, hcard⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- The `d`-face degree of a vertex set `τ` in `K`: the number of `d`-cells of `K` containing `τ`
(taking value `0` when infinite). -/
noncomputable def faceDegree (K : AbstractSimplicialComplex ι) (d : ℕ) (τ : Finset ι) : ℕ :=
  Nat.card {σ : K.RealizationCell d // τ ⊆ σ.val.val}

/-- Definitional equation for `AbstractSimplicialComplex.faceDegree`. -/
theorem faceDegree_def (K : AbstractSimplicialComplex ι) (d : ℕ) (τ : Finset ι) :
    K.faceDegree d τ = Nat.card {σ : K.RealizationCell d // τ ⊆ σ.val.val} :=
  rfl

/-- `K.faceDegree d τ` equals the `Fintype.card` of `d`-cells containing `τ` when finite. -/
theorem faceDegree_eq_fintype_card (K : AbstractSimplicialComplex ι) (d : ℕ)
    (τ : Finset ι) [Fintype {σ : K.RealizationCell d // τ ⊆ σ.val.val}] :
    K.faceDegree d τ = Fintype.card {σ : K.RealizationCell d // τ ⊆ σ.val.val} := by
  rw [faceDegree_def, Nat.card_eq_fintype_card]

/-- For finite `ι`, `K.faceDegree d τ` equals the cardinality of the filtered finset of
`(d + 1)`-vertex faces of `K` containing `τ`. -/
theorem faceDegree_eq_card_filter [Fintype ι] [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    [DecidablePred (· ∈ K)] (d : ℕ) (τ : Finset ι) :
    K.faceDegree d τ =
      (Finset.univ.filter (fun σ : Finset ι ↦ σ ∈ K ∧ σ.card = d + 1 ∧ τ ⊆ σ)).card := by
  let e : {σ : K.RealizationCell d // τ ⊆ σ.val.val} ≃
      {σ : Finset ι // σ ∈ Finset.univ.filter
        (fun σ : Finset ι ↦ σ ∈ K ∧ σ.card = d + 1 ∧ τ ⊆ σ)} :=
    { toFun := fun c ↦ ⟨c.val.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        c.val.val.property, c.val.property, c.property⟩⟩
      invFun := fun σ ↦
        have h := (Finset.mem_filter.mp σ.property).2
        ⟨⟨⟨σ.val, h.1⟩, h.2.1⟩, h.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [faceDegree_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end DimensionAndSkeleton

/-! ### 2. Ordered boundary matrix, rank criteria, and top-degree homology -/

section BoundaryMatrix

variable {ι : Type u} [LinearOrder ι]

/-- The ordered simplicial boundary matrix `∂_{d + 1}` of `K` over a ring `R`, whose `(τ, σ)` entry
is the coefficient of the `d`-cell `τ` in `∂(σ)` for each `(d + 1)`-cell `σ`. -/
noncomputable def boundaryMatrix (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (d : ℕ) :
    Matrix (K.RealizationCell d) (K.RealizationCell (d + 1)) R :=
  Matrix.of fun τ σ ↦ TauCeti.OrderedSimplicialChain.boundaryCell R σ τ

/-- Definitional equation for `AbstractSimplicialComplex.boundaryMatrix`. -/
theorem boundaryMatrix_def (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (d : ℕ) :
    K.boundaryMatrix R d = Matrix.of fun τ σ ↦ TauCeti.OrderedSimplicialChain.boundaryCell R σ τ :=
  rfl

/-- Entry evaluation of `K.boundaryMatrix R d`. -/
@[simp, grind =]
theorem boundaryMatrix_apply (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (d : ℕ)
    (τ : K.RealizationCell d) (σ : K.RealizationCell (d + 1)) :
    K.boundaryMatrix R d τ σ = TauCeti.OrderedSimplicialChain.boundaryCell R σ τ :=
  rfl

/-- At a deleted-vertex face `σ.face j`, the boundary matrix entry equals `(-1)^j`. -/
@[grind =]
theorem boundaryMatrix_apply_face (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (d : ℕ)
    (σ : K.RealizationCell (d + 1)) (j : Fin (d + 2)) :
    K.boundaryMatrix R d (σ.face j) σ = (-1 : R) ^ (j : ℕ) :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_face R σ j

/-- If `τ` is not a subface of `σ`, the `(τ, σ)` entry of the boundary matrix is `0`. -/
theorem boundaryMatrix_apply_eq_zero_of_not_subset (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] (d : ℕ) (τ : K.RealizationCell d) (σ : K.RealizationCell (d + 1))
    (h : ¬ τ.val.val ⊆ σ.val.val) : K.boundaryMatrix R d τ σ = 0 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R σ τ h

/-- Over a commutative ring `R`, multiplying `K.boundaryMatrix R d` on the right by a vector
corresponds under `Finsupp.linearEquivFunOnFinite` to the ordered simplicial boundary map
`TauCeti.OrderedSimplicialChain.boundary R d`. -/
theorem boundaryMatrix_mulVec_eq_boundary (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] (d : ℕ) [Fintype (K.RealizationCell (d + 1))]
    (z : TauCeti.OrderedSimplicialChain K R (d + 1)) :
    (K.boundaryMatrix R d).mulVec (Finsupp.linearEquivFunOnFinite R R _ z) =
      fun τ ↦ TauCeti.OrderedSimplicialChain.boundary (K := K) R d z τ := by
  ext τ
  rw [Matrix.mulVec, dotProduct]
  change ∑ σ : K.RealizationCell (d + 1),
      TauCeti.OrderedSimplicialChain.boundaryCell R σ τ * z σ =
    TauCeti.OrderedSimplicialChain.boundary (K := K) R d z τ
  conv_rhs => rw [← z.sum_single]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum, sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finsupp.smul_single_one, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
    smul_apply, smul_eq_mul, mul_comm]

/-- Matrix-vector multiplication by `K.boundaryMatrix R d` equals the conjugation of
`TauCeti.OrderedSimplicialChain.boundary R d` by `Finsupp.linearEquivFunOnFinite`. -/
private theorem mulVecLin_boundaryMatrix_eq_conj (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] (d : ℕ)
    [Finite (K.RealizationCell d)] [Fintype (K.RealizationCell (d + 1))] :
    (K.boundaryMatrix R d).mulVecLin =
      (Finsupp.linearEquivFunOnFinite R R (K.RealizationCell d)).toLinearMap.comp
        ((TauCeti.OrderedSimplicialChain.boundary (K := K) R d).comp
          (Finsupp.linearEquivFunOnFinite R R (K.RealizationCell (d + 1))).symm.toLinearMap) := by
  apply LinearMap.ext
  intro v
  ext τ
  have h := congrFun (K.boundaryMatrix_mulVec_eq_boundary R d
    ((Finsupp.linearEquivFunOnFinite R R (K.RealizationCell (d + 1))).symm v)) τ
  simpa using h

/-- Over a field `𝔽` on a finite vertex set, the rank of `K.boundaryMatrix 𝔽 d` equals the
dimension of the image of `TauCeti.OrderedSimplicialChain.boundary 𝔽 d`. -/
theorem rank_boundaryMatrix_eq_finrank_range [Finite ι] (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [Field 𝔽] (d : ℕ) :
    (K.boundaryMatrix 𝔽 d).rank =
      Module.finrank 𝔽
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 d)) := by
  have : Finite (K.RealizationCell d) := Subtype.finite
  let := Fintype.ofFinite (K.RealizationCell (d + 1))
  rw [← Matrix.finrank_range_mulVecLin, K.mulVecLin_boundaryMatrix_eq_conj 𝔽 d,
    LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

/-- Over a field `𝔽` on a finite vertex set, `ker ∂_{d + 1} = ⊥` if and only if
`K.boundaryMatrix 𝔽 d` has full column rank `|K.RealizationCell (d + 1)|`. -/
theorem ker_boundary_eq_bot_iff_rank_boundaryMatrix [Finite ι] (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [Field 𝔽] (d : ℕ) [Fintype (K.RealizationCell (d + 1))] :
    LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 d) = ⊥ ↔
      (K.boundaryMatrix 𝔽 d).rank = Fintype.card (K.RealizationCell (d + 1)) := by
  rw [K.rank_boundaryMatrix_eq_finrank_range 𝔽 d]
  have hdim : Module.finrank 𝔽 (TauCeti.OrderedSimplicialChain K 𝔽 (d + 1)) =
      Fintype.card (K.RealizationCell (d + 1)) := Module.finrank_finsupp_self 𝔽
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 d)
  rw [hdim] at hrn
  rw [← Submodule.finrank_eq_zero]
  omega

/-- Reorientation invariance of matrix rank: multiplying a matrix on the left and right by
diagonal matrices of units over a commutative ring preserves rank. -/
theorem rank_diagonal_mul_mul_diagonal_of_isUnit {m n : Type*} {R : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) (r : m → R) (c : n → R)
    (hr : ∀ i, IsUnit (r i)) (hc : ∀ j, IsUnit (c j)) :
    (Matrix.diagonal r * A * Matrix.diagonal c).rank = A.rank := by
  have hdetr : IsUnit (Matrix.diagonal r).det := by
    rw [Matrix.det_diagonal, IsUnit.prod_iff]
    exact fun i _ ↦ hr i
  have hdetc : IsUnit (Matrix.diagonal c).det := by
    rw [Matrix.det_diagonal, IsUnit.prod_iff]
    exact fun j _ ↦ hc j
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetc,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetr]

end BoundaryMatrix

section TopHomology

variable {ι : Type u} [LinearOrder ι]

/-- When `K` has dimension at most `d + 1`, the incoming boundary `∂_{d + 2}` is identically zero
and the top-degree homology `H_{d + 1}(K; R)` is canonically `R`-linearly isomorphic to
`ker ∂_{d + 1}`. -/
noncomputable def simplicialHomologyTopEquiv (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] {d : ℕ} (hK : K.IsAtMostDim (d + 1)) :
    K.SimplicialHomology R (d + 1) ≃ₗ[R]
      LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) R d) := by
  have hempty : IsEmpty (K.RealizationCell (d + 2)) :=
    K.isEmpty_realizationCell_of_isAtMostDim hK (by omega)
  have hsub : Subsingleton (TauCeti.OrderedSimplicialChain K R (d + 2)) := inferInstance
  have hbot : (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R (d + 1))).comap
      (LinearMap.ker (K.orderedOutBoundary R (d + 1))).subtype = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨z, hz⟩ ⟨w, hw⟩
    have hw0 : w = 0 := Subsingleton.elim w 0
    have hz0 : z = 0 := by
      change TauCeti.OrderedSimplicialChain.boundary (K := K) R (d + 1) w = z at hw
      rw [hw0, map_zero] at hw
      exact hw.symm
    exact Subtype.ext hz0
  exact (Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)

/-- The top-degree Betti number `β_{d + 1}(K; 𝔽)` of a complex of dimension at most `d + 1` equals
the dimension of `ker ∂_{d + 1}` over any division ring `𝔽`. -/
theorem bettiNumber_top_eq_finrank_ker (K : AbstractSimplicialComplex ι) (𝔽 : Type v)
    [DivisionRing 𝔽] {d : ℕ} (hK : K.IsAtMostDim (d + 1)) :
    K.bettiNumber 𝔽 (d + 1) =
      Module.finrank 𝔽 (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 d)) := by
  rw [bettiNumber_def]
  exact (K.simplicialHomologyTopEquiv 𝔽 hK).finrank_eq

/-- For a complex `K` of dimension at most `d + 1` on a finite vertex set, `β_{d + 1}(K; 𝔽) = 0`
if and only if `K.boundaryMatrix 𝔽 d` has full column rank `|K.RealizationCell (d + 1)|`. -/
theorem bettiNumber_top_eq_zero_iff_rank_boundaryMatrix [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [Field 𝔽] {d : ℕ}
    [Fintype (K.RealizationCell (d + 1))] (hK : K.IsAtMostDim (d + 1)) :
    K.bettiNumber 𝔽 (d + 1) = 0 ↔
      (K.boundaryMatrix 𝔽 d).rank = Fintype.card (K.RealizationCell (d + 1)) := by
  rw [K.bettiNumber_top_eq_finrank_ker 𝔽 hK, Submodule.finrank_eq_zero,
    K.ker_boundary_eq_bot_iff_rank_boundaryMatrix 𝔽 d]

end TopHomology

/-! ### 3. Homology and boundary rank of the complete simplex, and skeleton invariance -/

section CompleteSimplexAndSkeletonInvariance

variable {ι : Type u} [LinearOrder ι]

/-- Every positive-degree cycle on the finite complete simplex `⊤` is a boundary, via coning at the
maximum vertex. -/
private theorem exists_boundary_eq_of_boundary_eq_zero_top [Finite ι] [Nonempty ι]
    (R : Type v) [Ring R] (n : ℕ)
    {z : TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex ι) R (n + 1)}
    (hz : TauCeti.OrderedSimplicialChain.boundary R n z = 0) :
    ∃ y, TauCeti.OrderedSimplicialChain.boundary R (n + 1) y = z := by
  classical
  let := Fintype.ofFinite ι
  let K : AbstractSimplicialComplex ι := ⊤
  let v : ι := Finset.univ.max' Finset.univ_nonempty
  have hz_cone : ∀ c ∈ z.support, (∀ w ∈ c.val.val, w ≤ v) ∧ insert v c.val.val ∈ K :=
    fun c _ ↦ ⟨fun w _ ↦ Finset.le_max' Finset.univ w (Finset.mem_univ w),
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty v c.val.val)⟩
  refine ⟨(-1 : R) ^ (n + 2) • TauCeti.OrderedSimplicialChain.cone R v (n + 1) z, ?_⟩
  rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_cone_succ hz_cone, hz, map_zero, zero_add,
    smul_smul, ← pow_add, Even.neg_one_pow ⟨n + 2, rfl⟩, one_smul]

/-- The `0`-th Betti number of the complete simplex `⊤` on a nonempty linearly ordered vertex set
equals `1` over any division ring `𝔽`. -/
@[simp, grind =]
theorem bettiNumber_top_zero [Nonempty ι] (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex ι).bettiNumber 𝔽 0 = 1 := by
  let K : AbstractSimplicialComplex ι := ⊤
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  let ε : TauCeti.OrderedSimplicialChain K 𝔽 0 →ₗ[𝔽] 𝔽 :=
    Finsupp.linearCombination 𝔽 (fun _ ↦ (1 : 𝔽))
  have hker_out : LinearMap.ker (K.orderedOutBoundary 𝔽 0) = ⊤ := by
    ext x; simp
  have hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0) =
      LinearMap.ker ε := by
    apply le_antisymm
    · rw [LinearMap.range_le_ker_iff]
      exact TauCeti.OrderedSimplicialChain.augmentation_comp_boundary 𝔽
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      have hdecomp : z = ε z • Finsupp.single (RealizationCell.vertex K v₀) 1 +
          ∑ c ∈ z.support, z c •
            (Finsupp.single c 1 - Finsupp.single (RealizationCell.vertex K v₀) 1) := by
        classical
        have hε : ε z = ∑ c ∈ z.support, z c := by
          simp [ε, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [hε, Finset.sum_smul]
        conv_lhs => rw [← z.sum_single]
        simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
          smul_eq_mul, mul_one]
        abel
      rw [hz, zero_smul, zero_add] at hdecomp
      rw [hdecomp]
      refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
      let w := c.vertexEmbedding 0
      rw [c.eq_vertex]
      change Finsupp.single (RealizationCell.vertex K w) 1 -
          Finsupp.single (RealizationCell.vertex K v₀) 1 ∈ _
      rcases lt_trichotomy w v₀ with hw | rfl | hw
      · have hmem : insert v₀ (RealizationCell.vertex K w).val.val ∈ K :=
          TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)
        have hlt : ∀ u ∈ (RealizationCell.vertex K w).val.val, u < v₀ := fun u hu ↦ by
          rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu; exact hu ▸ hw
        let e : RealizationCell K 1 := (RealizationCell.vertex K w).cone v₀ hlt hmem
        refine ⟨-Finsupp.single e 1, ?_⟩
        rw [map_neg, TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
        have hf0 : e.face 0 = RealizationCell.vertex K v₀ :=
          RealizationCell.face_cone_zero _ v₀ hlt hmem
        have hf1 : e.face 1 = RealizationCell.vertex K w :=
          RealizationCell.face_cone_last _ v₀ hlt hmem
        rw [hf0, hf1]
        simp [sub_eq_add_neg]
      · simp
      · have hmem : insert w (RealizationCell.vertex K v₀).val.val ∈ K :=
          TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)
        have hlt : ∀ u ∈ (RealizationCell.vertex K v₀).val.val, u < w := fun u hu ↦ by
          rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu; exact hu ▸ hw
        let e : RealizationCell K 1 := (RealizationCell.vertex K v₀).cone w hlt hmem
        refine ⟨Finsupp.single e 1, ?_⟩
        rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
        have hf0 : e.face 0 = RealizationCell.vertex K w :=
          RealizationCell.face_cone_zero _ w hlt hmem
        have hf1 : e.face 1 = RealizationCell.vertex K v₀ :=
          RealizationCell.face_cone_last _ w hlt hmem
        rw [hf0, hf1]
        simp [sub_eq_add_neg]
  have hsurj : Function.Surjective ε := fun a ↦
    ⟨Finsupp.single (RealizationCell.vertex K v₀) a, by simp [ε]⟩
  let eTop : (LinearMap.ker (K.orderedOutBoundary 𝔽 0) : Type (max u v)) ≃ₗ[𝔽]
      TauCeti.OrderedSimplicialChain K 𝔽 0 :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eHom : K.SimplicialHomology 𝔽 0 ≃ₗ[𝔽] 𝔽 :=
    (Submodule.Quotient.equiv _ (LinearMap.ker ε) eTop (by
      ext x
      rw [Submodule.mem_map, LinearMap.mem_ker]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
        exact hy
      · intro hx
        refine ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩
        rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker]
        exact hx)).trans
      (ε.quotKerEquivOfSurjective hsurj)
  rw [bettiNumber_def, eHom.finrank_eq, Module.finrank_self]

/-- Every positive-degree Betti number of the complete simplex `⊤` on a finite nonempty vertex set
vanishes over any division ring `𝔽`. -/
@[simp, grind =]
theorem bettiNumber_top_succ [Finite ι] [Nonempty ι] (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    (⊤ : AbstractSimplicialComplex ι).bettiNumber 𝔽 (n + 1) = 0 := by
  let K : AbstractSimplicialComplex ι := ⊤
  have htop : (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 (n + 1))).comap
      (LinearMap.ker (K.orderedOutBoundary 𝔽 (n + 1))).subtype = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    exact exists_boundary_eq_of_boundary_eq_zero_top 𝔽 n hz
  have hsub : Subsingleton (K.SimplicialHomology 𝔽 (n + 1)) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  rw [bettiNumber_def]
  exact Module.finrank_zero_of_subsingleton

/-- Dimension of the image of the ordered boundary operator `∂_{d + 1}` on the complete simplex `⊤`
on a finite nonempty vertex set over a division ring `𝔽`: `dim im(∂_{d + 1}) = C(|ι| - 1, d + 1)`.
-/
theorem finrank_range_boundary_top [Fintype ι] [Nonempty ι] (𝔽 : Type v) [DivisionRing 𝔽]
    (d : ℕ) :
    Module.finrank 𝔽
        (LinearMap.range
          (TauCeti.OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) 𝔽 d)) =
      (Fintype.card ι - 1).choose (d + 1) := by
  let K : AbstractSimplicialComplex ι := ⊤
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hcell : ∀ m : ℕ,
      Module.finrank 𝔽 (TauCeti.OrderedSimplicialChain K 𝔽 m) =
        (Fintype.card ι).choose (m + 1) := by
    intro m
    let := Fintype.ofFinite (K.RealizationCell m)
    rw [Module.finrank_finsupp_self]
    exact K.card_realizationCell_of_hasFullSkeleton
      (fun _ hne _ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hne) (le_refl m)
  induction d with
  | zero =>
    have hker_out : LinearMap.ker (K.orderedOutBoundary 𝔽 0) = ⊤ := by ext x; simp
    let Bsub : Submodule 𝔽 (LinearMap.ker (K.orderedOutBoundary 𝔽 0)) :=
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0)).comap
        (LinearMap.ker (K.orderedOutBoundary 𝔽 0)).subtype
    have hmap : Bsub.map (LinearMap.ker (K.orderedOutBoundary 𝔽 0)).subtype =
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0) := by
      rw [Submodule.map_comap_subtype,
        inf_eq_right.mpr (K.boundary_le_ker_orderedOutBoundary 𝔽 0)]
    have hB : Module.finrank 𝔽 Bsub =
        Module.finrank 𝔽
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0)) :=
      ((Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) Bsub).trans
        (LinearEquiv.ofEq _ _ hmap)).finrank_eq
    have hq := Submodule.finrank_quotient_add_finrank Bsub
    have hquot : Module.finrank 𝔽 (LinearMap.ker (K.orderedOutBoundary 𝔽 0) ⧸ Bsub) = 1 :=
      bettiNumber_top_zero 𝔽
    have hker_dim : Module.finrank 𝔽 (LinearMap.ker (K.orderedOutBoundary 𝔽 0)) =
        Fintype.card ι := by
      rw [hker_out, finrank_top, hcell 0, Nat.choose_one_right]
    rw [hquot, hB, hker_dim] at hq
    rw [Nat.choose_one_right]
    have hEq : Module.finrank 𝔽
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0)) =
        Fintype.card ι - 1 := by omega
    exact hEq
  | succ m ih =>
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 m)
    have hker_eq_range :
        LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 m) =
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 (m + 1)) := by
      apply le_antisymm
      · intro z hz
        exact exists_boundary_eq_of_boundary_eq_zero_top 𝔽 m hz
      · exact K.boundary_le_ker_orderedOutBoundary 𝔽 (m + 1)
    have hcell_m1 := hcell (m + 1)
    rw [hker_eq_range, ih, hcell_m1] at hrn
    have hpascal : (Fintype.card ι).choose (m + 1 + 1) =
        (Fintype.card ι - 1).choose (m + 1) + (Fintype.card ι - 1).choose (m + 1 + 1) := by
      have hcard : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
      conv_lhs => rw [hcard]
      exact Nat.choose_succ_succ (Fintype.card ι - 1) (m + 1)
    have hEq : Module.finrank 𝔽
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 (m + 1))) =
        (Fintype.card ι - 1).choose (m + 1 + 1) := by omega
    exact hEq

/-- Rank of the ordered boundary matrix `∂_{d + 1}` of the complete simplex `⊤` on a finite
nonempty vertex set over a field `𝔽`: `rank ∂_{d + 1} = C(|ι| - 1, d + 1)`. -/
theorem rank_boundaryMatrix_top [Fintype ι] [Nonempty ι] (𝔽 : Type v) [Field 𝔽] (d : ℕ) :
    ((⊤ : AbstractSimplicialComplex ι).boundaryMatrix 𝔽 d).rank =
      (Fintype.card ι - 1).choose (d + 1) := by
  rw [rank_boundaryMatrix_eq_finrank_range, finrank_range_boundary_top]

/-- When `K` has a full `k`-skeleton and `m ≤ k`, the canonical chain isomorphism between
`m`-chains of `K` and `m`-chains of `⊤`. -/
private noncomputable def chainEquivTopOfHasFullSkeleton {K : AbstractSimplicialComplex ι}
    (R : Type v) [Ring R] {m k : ℕ} (hK : K.HasFullSkeleton k) (hmk : m ≤ k) :
    TauCeti.OrderedSimplicialChain K R m ≃ₗ[R]
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex ι) R m :=
  Finsupp.domLCongr (realizationCellEquivTop hK hmk)

private theorem chainEquivTop_comm_boundary {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R]
    {n k : ℕ} (hK : K.HasFullSkeleton k) (hnk : n + 1 ≤ k)
    (z : TauCeti.OrderedSimplicialChain K R (n + 1)) :
    chainEquivTopOfHasFullSkeleton R hK (Nat.le_of_succ_le hnk)
        (TauCeti.OrderedSimplicialChain.boundary (K := K) R n z) =
      TauCeti.OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) R n
        (chainEquivTopOfHasFullSkeleton R hK hnk z) := by
  classical
  conv_lhs => rw [← z.sum_single]
  conv_rhs => rw [← z.sum_single]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [chainEquivTopOfHasFullSkeleton]
  rw [TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.domLCongr_single,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Finsupp.domLCongr_single]
  congr 2
  apply RealizationCell.ext
  have heq : ⇑(realizationCellEquivTop hK hnk c).vertexEmbedding =
      ⇑c.vertexEmbedding := by
    let c' := realizationCellEquivTop hK hnk c
    have h1 := Finset.orderEmbOfFin_unique c.property (fun i ↦ c.vertexEmbedding_mem i)
      c.strictMono_vertexEmbedding
    have h2 := Finset.orderEmbOfFin_unique (s := c'.val.val) c'.property
      (fun i ↦ c'.vertexEmbedding_mem i) c'.strictMono_vertexEmbedding
    have h3 : c'.val.val.orderEmbOfFin c'.property = c.val.val.orderEmbOfFin c.property := rfl
    rw [h2, h3, ← h1]
  simp [RealizationCell.face_val, heq]

/-- If `K` has a full `k`-skeleton, then for every `m < k` its `m`-th Betti number over any
division ring `𝔽` agrees with that of the complete simplex `⊤`. -/
theorem bettiNumber_eq_top_of_hasFullSkeleton {K : AbstractSimplicialComplex ι} (𝔽 : Type v)
    [DivisionRing 𝔽] {m k : ℕ} (hK : K.HasFullSkeleton k) (hmk : m < k) :
    K.bettiNumber 𝔽 m = (⊤ : AbstractSimplicialComplex ι).bettiNumber 𝔽 m := by
  let eM := chainEquivTopOfHasFullSkeleton 𝔽 hK (Nat.le_of_lt hmk)
  let eM1 := chainEquivTopOfHasFullSkeleton 𝔽 hK hmk
  have hcomm_in : ∀ w,
      eM (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 m w) =
        TauCeti.OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) 𝔽 m
          (eM1 w) :=
    fun w ↦ chainEquivTop_comm_boundary 𝔽 hK hmk w
  have hker_iff : ∀ z : TauCeti.OrderedSimplicialChain K 𝔽 m,
      z ∈ LinearMap.ker (K.orderedOutBoundary 𝔽 m) ↔
        eM z ∈ LinearMap.ker ((⊤ : AbstractSimplicialComplex ι).orderedOutBoundary 𝔽 m) := by
    intro z
    cases m with
    | zero => simp
    | succ n =>
      let eN := chainEquivTopOfHasFullSkeleton 𝔽 hK (by omega : n ≤ k)
      change TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n z = 0 ↔
        TauCeti.OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) 𝔽 n
          (eM z) = 0
      rw [← chainEquivTop_comm_boundary 𝔽 hK (Nat.le_of_lt hmk) z]
      exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ eN.injective (by rwa [map_zero])⟩
  let fK : LinearMap.ker (K.orderedOutBoundary 𝔽 m) ≃ₗ[𝔽]
      LinearMap.ker ((⊤ : AbstractSimplicialComplex ι).orderedOutBoundary 𝔽 m) :=
    { toFun := fun x ↦ ⟨eM x.val, (hker_iff x.val).mp x.property⟩
      invFun := fun y ↦ ⟨eM.symm y.val, (hker_iff (eM.symm y.val)).mpr (by simp [y.property])⟩
      left_inv := fun x ↦ Subtype.ext (eM.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eM.apply_symm_apply y.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eM _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eM _ _) }
  let eHom : K.SimplicialHomology 𝔽 m ≃ₗ[𝔽]
      (⊤ : AbstractSimplicialComplex ι).SimplicialHomology 𝔽 m :=
    Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        have hxy' : eM x = y := congrArg Subtype.val hxy
        exact ⟨eM1 w, by rw [← hcomm_in w, hw, hxy']⟩
      · rintro ⟨u, hu⟩
        refine ⟨⟨eM.symm y, (hker_iff (eM.symm y)).mpr (by simpa using hy)⟩,
          ⟨eM1.symm u, ?_⟩, Subtype.ext (eM.apply_symm_apply y)⟩
        apply eM.injective
        rw [hcomm_in, eM1.apply_symm_apply, eM.apply_symm_apply, hu])
  rw [bettiNumber_def, bettiNumber_def, eHom.finrank_eq]

end CompleteSimplexAndSkeletonInvariance

/-! ### 4. Kalai's `d`-dimensional hypertrees and Dahari–Linial's `d`-dimensional hyperpaths -/

section HypertreeAndHyperpath

variable {ι : Type u} [LinearOrder ι] [Fintype ι]

/-- Kalai's `d`-dimensional hypertree: a simplicial complex `K` of dimension at most `d` with
`d ≥ 1`, full `(d - 1)`-skeleton, `C(|ι| - 1, d)` faces of dimension `d`, and vanishing top
rational Betti number `β_d(K; ℚ) = 0`. -/
def IsHypertree (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  1 ≤ d ∧ K.IsAtMostDim d ∧ K.HasFullSkeleton (d - 1) ∧
    Nat.card (K.RealizationCell d) = (Fintype.card ι - 1).choose d ∧
    K.bettiNumber ℚ d = 0

/-- Definitional characterization of `AbstractSimplicialComplex.IsHypertree`. -/
theorem isHypertree_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsHypertree d ↔
      1 ≤ d ∧ K.IsAtMostDim d ∧ K.HasFullSkeleton (d - 1) ∧
        Nat.card (K.RealizationCell d) = (Fintype.card ι - 1).choose d ∧
        K.bettiNumber ℚ d = 0 :=
  Iff.rfl

/-- Rank characterization of hypertrees: a complex `K` of dimension at most `d` (`d ≥ 1`) with full
`(d - 1)`-skeleton and `C(|ι| - 1, d)` faces of dimension `d` is a `d`-hypertree if and only if its
boundary matrix `∂_d` over `ℚ` has rank `C(|ι| - 1, d)`. -/
theorem isHypertree_iff_rank_boundaryMatrix {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hdim : K.IsAtMostDim d) (hskel : K.HasFullSkeleton (d - 1))
    (hcard : Nat.card (K.RealizationCell d) = (Fintype.card ι - 1).choose d) :
    K.IsHypertree d ↔ (K.boundaryMatrix ℚ (d - 1)).rank = (Fintype.card ι - 1).choose d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  let := Fintype.ofFinite (K.RealizationCell (m + 1))
  have hcard' : Fintype.card (K.RealizationCell (m + 1)) = (Fintype.card ι - 1).choose (m + 1) := by
    rwa [← Nat.card_eq_fintype_card]
  rw [isHypertree_def]
  simp only [hd, hdim, hcard, true_and, Nat.add_sub_cancel]
  exact ⟨fun h ↦ ((K.bettiNumber_top_eq_zero_iff_rank_boundaryMatrix ℚ hdim).mp h.2).trans hcard',
    fun h ↦ ⟨hskel, (K.bettiNumber_top_eq_zero_iff_rank_boundaryMatrix ℚ hdim).mpr
      (h.trans hcard'.symm)⟩⟩

/-- Kernel characterization of hypertrees: a complex `K` of dimension at most `d` (`d ≥ 1`) with
full `(d - 1)`-skeleton and `C(|ι| - 1, d)` faces of dimension `d` is a `d`-hypertree if and only
if `ker ∂_d = ⊥` over `ℚ`. -/
theorem isHypertree_iff_ker_eq_bot {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hdim : K.IsAtMostDim d) (hskel : K.HasFullSkeleton (d - 1))
    (hcard : Nat.card (K.RealizationCell d) = (Fintype.card ι - 1).choose d) :
    K.IsHypertree d ↔
      LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ (d - 1)) = ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have : Finite (K.RealizationCell (m + 1)) := Subtype.finite
  rw [isHypertree_def]
  simp only [hd, hdim, hcard, true_and, Nat.add_sub_cancel]
  exact ⟨fun h ↦ Submodule.finrank_eq_zero.mp
      ((K.bettiNumber_top_eq_finrank_ker ℚ hdim).symm.trans h.2),
    fun h ↦ ⟨hskel, (K.bettiNumber_top_eq_finrank_ker ℚ hdim).trans
      (Submodule.finrank_eq_zero.mpr h)⟩⟩

/-- Full `ℚ`-acyclicity characterization of `d`-dimensional hypertrees on a finite nonempty vertex
set: the top vanishing `β_d(K; ℚ) = 0` together with the full `(d - 1)`-skeleton and face count
`C(|ι| - 1, d)` is equivalent to full rational acyclicity (`β_0 = 1` and `β_k = 0` for all
`k ≥ 1`). -/
theorem isHypertree_iff_full_acyclic [Nonempty ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) :
    K.IsHypertree d ↔
      K.IsAtMostDim d ∧ K.HasFullSkeleton (d - 1) ∧
        Nat.card (K.RealizationCell d) = (Fintype.card ι - 1).choose d ∧
        K.bettiNumber ℚ 0 = 1 ∧ ∀ k, 1 ≤ k → K.bettiNumber ℚ k = 0 := by
  constructor
  · rintro ⟨_, hdim, hskel, hcard, hbd⟩
    refine ⟨hdim, hskel, hcard, ?_, ?_⟩
    · by_cases hd1 : d = 1
      · subst hd1
        have hker_out : LinearMap.ker (K.orderedOutBoundary ℚ 0) = ⊤ := by ext x; simp
        let Bsub : Submodule ℚ (LinearMap.ker (K.orderedOutBoundary ℚ 0)) :=
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0)).comap
            (LinearMap.ker (K.orderedOutBoundary ℚ 0)).subtype
        have hmap : Bsub.map (LinearMap.ker (K.orderedOutBoundary ℚ 0)).subtype =
            LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0) := by
          rw [Submodule.map_comap_subtype,
            inf_eq_right.mpr (K.boundary_le_ker_orderedOutBoundary ℚ 0)]
        have hB : Module.finrank ℚ Bsub =
            Module.finrank ℚ
              (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0)) :=
          ((Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) Bsub).trans
            (LinearEquiv.ofEq _ _ hmap)).finrank_eq
        have hq := Submodule.finrank_quotient_add_finrank Bsub
        have hdim0 : Module.finrank ℚ (LinearMap.ker (K.orderedOutBoundary ℚ 0)) =
            Fintype.card ι := by
          let := Fintype.ofFinite (K.RealizationCell 0)
          rw [hker_out, finrank_top, Module.finrank_finsupp_self,
            K.card_realizationCell_of_hasFullSkeleton hskel (le_refl 0), Nat.choose_one_right]
        have hrn := LinearMap.finrank_range_add_finrank_ker
          (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0)
        have hdim1 : Module.finrank ℚ (TauCeti.OrderedSimplicialChain K ℚ 1) =
            Fintype.card ι - 1 := by
          let := Fintype.ofFinite (K.RealizationCell 1)
          rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, hcard, Nat.choose_one_right]
        have hker0 : Module.finrank ℚ
            (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ 0)) = 0 := by
          rw [← K.bettiNumber_top_eq_finrank_ker ℚ hdim, hbd]
        rw [hdim1, hker0, add_zero] at hrn
        have hpos : 0 < Fintype.card ι := Fintype.card_pos
        rw [hB, hrn, hdim0] at hq
        change Module.finrank ℚ (LinearMap.ker (K.orderedOutBoundary ℚ 0) ⧸ Bsub) = 1
        omega
      · rw [bettiNumber_eq_top_of_hasFullSkeleton ℚ hskel (by omega), bettiNumber_top_zero]
    · intro k hk
      rcases lt_trichotomy k (d - 1) with hlt | rfl | hgt
      · rw [bettiNumber_eq_top_of_hasFullSkeleton ℚ hskel hlt]
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        exact bettiNumber_top_succ ℚ m
      · obtain ⟨m, hm⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
        subst hm
        have hdim_bound : ∀ σ ∈ K, σ.card ≤ m + 3 := fun σ hσ ↦ hdim σ hσ
        have hfin : Finite (TauCeti.SetLike.Face K) := Subtype.finite
        have hep := K.eulerChar_eq_sum_bettiNumber ℚ hdim_bound
        have hchi_faces : K.eulerChar =
            ∑ n ∈ Finset.range (m + 3), (-1 : ℤ) ^ n * (K.faceCount n : ℤ) :=
          K.eulerChar_eq_sum_faceCount (Set.toFinite _) hdim_bound
        have hchi_K : K.eulerChar = 1 := by
          rw [hchi_faces, Finset.sum_range_succ]
          have hfc_d : K.faceCount (m + 2) = (Fintype.card ι - 1).choose (m + 2) := by
            rw [← K.natCard_realizationCell_eq_faceCount, hcard]
          have hfc_lt : ∀ n ∈ Finset.range (m + 2),
              K.faceCount n = (Fintype.card ι).choose (n + 1) := by
            intro n hn
            have hnle : n ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            let := Fintype.ofFinite (K.RealizationCell n)
            rw [← K.natCard_realizationCell_eq_faceCount, Nat.card_eq_fintype_card]
            exact K.card_realizationCell_of_hasFullSkeleton hskel hnle
          rw [hfc_d, Finset.sum_congr rfl fun n hn ↦ by rw [hfc_lt n hn]]
          have htop_sum : ∀ r : ℕ,
              (∑ n ∈ Finset.range r, (-1 : ℤ) ^ n * ((Fintype.card ι).choose (n + 1) : ℤ)) +
                (-1 : ℤ) ^ r * ((Fintype.card ι - 1).choose r : ℤ) = 1 := by
            intro r
            induction r with
            | zero => simp
            | succ r ih =>
              rw [Finset.sum_range_succ, add_assoc]
              have hpas : ((Fintype.card ι).choose (r + 1) : ℤ) =
                  ((Fintype.card ι - 1).choose r : ℤ) +
                    ((Fintype.card ι - 1).choose (r + 1) : ℤ) := by
                have hpos : 0 < Fintype.card ι := Fintype.card_pos
                have hnat : (Fintype.card ι).choose (r + 1) =
                    (Fintype.card ι - 1).choose r + (Fintype.card ι - 1).choose (r + 1) := by
                  have hc : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
                  conv_lhs => rw [hc]
                  exact Nat.choose_succ_succ (Fintype.card ι - 1) r
                exact_mod_cast hnat
              rw [hpas, mul_add, pow_succ]
              have hcancel : (-1 : ℤ) ^ r * ((Fintype.card ι - 1).choose r : ℤ) +
                  (-1 : ℤ) ^ r * ((Fintype.card ι - 1).choose (r + 1) : ℤ) +
                  (-1 : ℤ) ^ r * -1 * ((Fintype.card ι - 1).choose (r + 1) : ℤ) =
                  (-1 : ℤ) ^ r * ((Fintype.card ι - 1).choose r : ℤ) := by ring
              rw [hcancel]
              exact ih
          exact htop_sum (m + 2)
        rw [hchi_K, Finset.sum_range_succ, hbd, Nat.cast_zero, mul_zero, add_zero,
          Finset.sum_range_succ] at hep
        have hlow : ∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ n * (K.bettiNumber ℚ n : ℤ) = 1 := by
          rw [Finset.sum_range_succ']
          have hzero : K.bettiNumber ℚ 0 = 1 := by
            rw [bettiNumber_eq_top_of_hasFullSkeleton ℚ hskel (by omega), bettiNumber_top_zero]
          have hmid : ∑ n ∈ Finset.range m,
              (-1 : ℤ) ^ (n + 1) * (K.bettiNumber ℚ (n + 1) : ℤ) = 0 := by
            refine Finset.sum_eq_zero fun n hn ↦ ?_
            have hlt' : n + 1 < m + 1 := Nat.add_lt_add_right (Finset.mem_range.mp hn) 1
            rw [bettiNumber_eq_top_of_hasFullSkeleton ℚ hskel hlt', bettiNumber_top_succ,
              Nat.cast_zero, mul_zero]
          rw [hmid, hzero]; norm_num
        rw [hlow] at hep
        have hprod : (-1 : ℤ) ^ (m + 1) * (K.bettiNumber ℚ (m + 1) : ℤ) = 0 := by omega
        have hne : (-1 : ℤ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by decide)
        have hcast : (K.bettiNumber ℚ (m + 1) : ℤ) = 0 := (mul_eq_zero.mp hprod).resolve_left hne
        exact_mod_cast hcast
      · by_cases hkd : k = d
        · exact hkd ▸ hbd
        · exact K.bettiNumber_eq_zero_of_bound ℚ hdim (by omega)
  · rintro ⟨hdim, hskel, hcard, _, hvan⟩
    exact ⟨hd, hdim, hskel, hcard, hvan d hd⟩

/-- Dahari–Linial's `d`-dimensional hyperpath: a `d`-dimensional hypertree in which every
`(d - 1)`-face is contained in at most `d + 1` faces of dimension `d`. -/
def IsHyperpath (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsHypertree d ∧ ∀ τ : K.RealizationCell (d - 1), K.faceDegree d τ.val.val ≤ d + 1

/-- Definitional characterization of `AbstractSimplicialComplex.IsHyperpath`. -/
theorem isHyperpath_def (K : AbstractSimplicialComplex ι) (d : ℕ) :
    K.IsHyperpath d ↔
      K.IsHypertree d ∧ ∀ τ : K.RealizationCell (d - 1), K.faceDegree d τ.val.val ≤ d + 1 :=
  Iff.rfl

/-- Every `d`-dimensional hyperpath is a `d`-dimensional hypertree. -/
theorem IsHyperpath.isHypertree {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsHyperpath d) : K.IsHypertree d :=
  hK.1

/-- In a `d`-dimensional hyperpath, every `(d - 1)`-cell has `d`-face degree at most `d + 1`. -/
theorem IsHyperpath.faceDegree_le {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsHyperpath d) (τ : K.RealizationCell (d - 1)) : K.faceDegree d τ.val.val ≤ d + 1 :=
  hK.2 τ

end HypertreeAndHyperpath

/-! ### 5. Hyperstar hypertrees and concrete separation witnesses on `Fin 4` -/

section Hyperstar

/-- The `d`-dimensional hyperstar centered at a vertex `v`: all singletons together with all
nonempty subsets of cardinality at most `d` and all `(d + 1)`-element subsets containing `v`.
For `d ≥ 1`, its faces are precisely all nonempty subsets of cardinality `≤ d` plus all
`(d + 1)`-element subsets containing `v`. -/
def hyperstar (ι : Type u) (v : ι) (d : ℕ) : AbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ (σ.card ≤ max 1 d ∨ (σ.card = d + 1 ∧ v ∈ σ))}
  isRelLowerSet_faces := by
    rintro σ ⟨hσne, hσ⟩
    refine ⟨hσne, fun {τ} hτσ hτne ↦ ⟨hτne, ?_⟩⟩
    rcases hσ with hle | ⟨hcard, hv⟩
    · exact Or.inl ((Finset.card_le_card hτσ).trans hle)
    · by_cases hlt : τ.card ≤ max 1 d
      · exact Or.inl hlt
      · have heq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
        exact Or.inr ⟨heq ▸ hcard, heq ▸ hv⟩
  singleton_mem w := ⟨Finset.singleton_nonempty w, Or.inl (by simp)⟩

/-- Definitional membership characterization for `AbstractSimplicialComplex.hyperstar`. -/
theorem mem_hyperstar_iff {ι : Type u} {v : ι} {d : ℕ} {σ : Finset ι} :
    σ ∈ hyperstar ι v d ↔
      σ.Nonempty ∧ (σ.card ≤ max 1 d ∨ (σ.card = d + 1 ∧ v ∈ σ)) :=
  Iff.rfl

/-- For `d ≥ 1`, membership in `hyperstar ι v d` simplifies to `σ.Nonempty` and either
`σ.card ≤ d` or (`σ.card = d + 1` and `v ∈ σ`). -/
theorem mem_hyperstar_iff_of_pos {ι : Type u} {v : ι} {d : ℕ} (hd : 1 ≤ d)
    {σ : Finset ι} :
    σ ∈ hyperstar ι v d ↔ σ.Nonempty ∧ (σ.card ≤ d ∨ (σ.card = d + 1 ∧ v ∈ σ)) := by
  rw [mem_hyperstar_iff, Nat.max_eq_right hd]

/-- Every `d`-dimensional hyperstar with `d ≥ 1` has dimension at most `d`. -/
theorem isAtMostDim_hyperstar {ι : Type u} (v : ι) {d : ℕ} (hd : 1 ≤ d) :
    (hyperstar ι v d).IsAtMostDim d := by
  intro σ hσ
  rcases ((mem_hyperstar_iff_of_pos hd).mp hσ).2 with hle | ⟨hcard, _⟩ <;> omega

/-- Every `d`-dimensional hyperstar with `d ≥ 1` has a full `(d - 1)`-skeleton. -/
theorem hasFullSkeleton_hyperstar {ι : Type u} (v : ι) {d : ℕ} (hd : 1 ≤ d) :
    (hyperstar ι v d).HasFullSkeleton (d - 1) := by
  intro σ hne hcard
  exact (mem_hyperstar_iff_of_pos hd).mpr ⟨hne, Or.inl (by omega)⟩

/-- On a finite vertex set, the `d`-dimensional hyperstar centered at `v` (`d ≥ 1`) has exactly
`C(|ι| - 1, d)` faces of dimension `d`. -/
theorem card_realizationCell_hyperstar {ι : Type u} [Fintype ι] (v : ι) {d : ℕ}
    (hd : 1 ≤ d) :
    Nat.card ((hyperstar ι v d).RealizationCell d) = (Fintype.card ι - 1).choose d := by
  classical
  let S : Finset (Finset ι) := (Finset.univ.erase v).powersetCard d
  let e : (hyperstar ι v d).RealizationCell d ≃ {τ : Finset ι // τ ∈ S} :=
    { toFun := fun c ↦
        have hv : v ∈ c.val.val := by
          rcases ((mem_hyperstar_iff_of_pos hd).mp c.val.property).2 with hle | ⟨_, hv⟩
          · have := c.property; omega
          · exact hv
        ⟨c.val.val.erase v, Finset.mem_powersetCard.mpr
          ⟨fun w hw ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ w⟩,
            by rw [Finset.card_erase_of_mem hv, c.property]; omega⟩⟩
      invFun := fun τ ↦
        have hτ := Finset.mem_powersetCard.mp τ.property
        have hvnot : v ∉ τ.val := fun hv ↦ (Finset.mem_erase.mp (hτ.1 hv)).1 rfl
        have hcard : (insert v τ.val).card = d + 1 := by
          rw [Finset.card_insert_of_notMem hvnot, hτ.2]
        ⟨⟨insert v τ.val, (mem_hyperstar_iff_of_pos hd).mpr
          ⟨Finset.insert_nonempty v τ.val, Or.inr ⟨hcard, Finset.mem_insert_self v τ.val⟩⟩⟩, hcard⟩
      left_inv := fun c ↦ by
        apply RealizationCell.ext
        have hv : v ∈ c.val.val := by
          rcases ((mem_hyperstar_iff_of_pos hd).mp c.val.property).2 with hle | ⟨_, hv⟩
          · have := c.property; omega
          · exact hv
        exact Finset.insert_erase hv
      right_inv := fun τ ↦ by
        apply Subtype.ext
        have hvnot : v ∉ τ.val := fun hv ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp τ.property).1 hv)).1 rfl
        exact Finset.erase_insert hvnot }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp only [S, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

/-- For every finite linearly ordered vertex set `ι`, every `v : ι`, and every `d ≥ 1`, the
hyperstar `hyperstar ι v d` is a `d`-dimensional hypertree. -/
theorem isHypertree_hyperstar {ι : Type u} [LinearOrder ι] [Fintype ι] (v : ι) {d : ℕ}
    (hd : 1 ≤ d) : (hyperstar ι v d).IsHypertree d := by
  let K := hyperstar ι v d
  have hdim : K.IsAtMostDim d := isAtMostDim_hyperstar v hd
  have hskel : K.HasFullSkeleton (d - 1) := hasFullSkeleton_hyperstar v hd
  have hcard : Nat.card (K.RealizationCell d) = (Fintype.card ι - 1).choose d :=
    card_realizationCell_hyperstar v hd
  rw [isHypertree_iff_ker_eq_bot hd hdim hskel hcard]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  ext σ
  have hvσ : v ∈ σ.val.val := by
    rcases ((mem_hyperstar_iff_of_pos hd).mp σ.val.property).2 with hle | ⟨_, hv⟩
    · have := σ.property; omega
    · exact hv
  have hvimg : v ∈ Finset.univ.image σ.vertexEmbedding := by
    simpa [RealizationCell.image_vertexEmbedding] using hvσ
  obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp hvimg
  let τ : K.RealizationCell m := σ.face j₀
  have hvnotτ : v ∉ τ.val.val := by
    rw [RealizationCell.face_val, hj₀]
    exact Finset.notMem_erase v σ.val.val
  have huniq : ∀ c : K.RealizationCell (m + 1), τ.val.val ⊆ c.val.val → c = σ := by
    intro c hsub
    have hvc : v ∈ c.val.val := by
      rcases ((mem_hyperstar_iff_of_pos hd).mp c.val.property).2 with hle | ⟨_, hv⟩
      · have := c.property; omega
      · exact hv
    have hins : insert v τ.val.val ⊆ c.val.val := Finset.insert_subset hvc hsub
    have hσeq : insert v τ.val.val = σ.val.val := by
      rw [RealizationCell.face_val, hj₀, Finset.insert_erase hvσ]
    rw [hσeq] at hins
    exact RealizationCell.ext (Finset.eq_of_subset_of_card_le hins
        (by rw [σ.property, c.property])).symm
  have hzero : TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ m z τ = 0 := by
    rw [LinearMap.mem_ker.mp hz, FunLike.coe_zero, Pi.zero_apply]
  let := Fintype.ofFinite (K.RealizationCell (m + 1))
  have heval : TauCeti.OrderedSimplicialChain.boundary (K := K) ℚ m z τ =
      (-1 : ℚ) ^ (j₀ : ℕ) * z σ := by
    conv_lhs => rw [← z.sum_single]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum, sum_apply,
      Finset.sum_eq_single σ]
    · rw [← Finsupp.smul_single_one, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
        smul_apply, smul_eq_mul, mul_comm,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    · intro c _ hcσ
      have hnsub : ¬ τ.val.val ⊆ c.val.val := fun hsub ↦ hcσ (huniq c hsub)
      rw [← Finsupp.smul_single_one, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
        smul_apply, smul_eq_mul,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℚ c τ hnsub,
        mul_zero]
    · simp
  rw [heval] at hzero
  have hsign : (-1 : ℚ) ^ (j₀ : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  exact (mul_eq_zero.mp hzero).resolve_left hsign

/-- Concrete separation witness on `Fin 4`: the `1`-dimensional hyperstar `hyperstar (Fin 4) 0 1`
is a `1`-hypertree but NOT a `1`-hyperpath, since vertex `0` has edge degree `3 > 2`. -/
theorem not_isHyperpath_hyperstar_fin_four_one :
    ¬ (hyperstar (Fin 4) 0 1).IsHyperpath 1 := by
  intro hhp
  let τ : (hyperstar (Fin 4) 0 1).RealizationCell 0 :=
    RealizationCell.vertex (hyperstar (Fin 4) 0 1) (0 : Fin 4)
  have hle : (hyperstar (Fin 4) 0 1).faceDegree 1 τ.val.val ≤ 2 := hhp.faceDegree_le τ
  have hdeg : (hyperstar (Fin 4) 0 1).faceDegree 1 ({0} : Finset (Fin 4)) = 3 := by
    let : DecidablePred (· ∈ hyperstar (Fin 4) 0 1) := fun σ ↦
      decidable_of_iff' _ mem_hyperstar_iff
    rw [faceDegree_eq_card_filter]
    have hfilt : Finset.univ.filter (fun σ : Finset (Fin 4) ↦
          σ ∈ hyperstar (Fin 4) 0 1 ∧ σ.card = 2 ∧ ({0} : Finset (Fin 4)) ⊆ σ) =
        {{0, 1}, {0, 2}, {0, 3}} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hyperstar_iff,
        Finset.mem_insert, Finset.mem_singleton, Finset.singleton_subset_iff]
      have h : ∀ s : Finset (Fin 4),
          (s.Nonempty ∧ (s.card ≤ max 1 1 ∨ s.card = 2 ∧ 0 ∈ s)) ∧ s.card = 2 ∧ 0 ∈ s ↔
            s = {0, 1} ∨ s = {0, 2} ∨ s = {0, 3} := by decide
      exact h σ
    rw [hfilt]
    decide
  rw [RealizationCell.vertex_val] at hle
  omega

/-- Concrete `2`-dimensional hyperpath witness on `Fin 4`: `hyperstar (Fin 4) 0 2` is both a
`2`-hypertree and a `2`-hyperpath. -/
theorem isHyperpath_hyperstar_fin_four_two :
    (hyperstar (Fin 4) 0 2).IsHyperpath 2 := by
  refine ⟨isHypertree_hyperstar (0 : Fin 4) (by omega), fun τ ↦ ?_⟩
  let : DecidablePred (· ∈ hyperstar (Fin 4) 0 2) := fun σ ↦
    decidable_of_iff' _ mem_hyperstar_iff
  rw [faceDegree_eq_card_filter]
  have hsub : Finset.univ.filter (fun σ : Finset (Fin 4) ↦
        σ ∈ hyperstar (Fin 4) 0 2 ∧ σ.card = 3 ∧ τ.val.val ⊆ σ) ⊆
      Finset.univ.filter (fun σ : Finset (Fin 4) ↦ σ.card = 3 ∧ τ.val.val ⊆ σ) :=
    fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hcard : ∀ s : Finset (Fin 4), s.card = 2 →
      (Finset.univ.filter (fun σ : Finset (Fin 4) ↦ σ.card = 3 ∧ s ⊆ σ)).card ≤ 3 := by
    decide
  exact hcard τ.val.val τ.property

/-- The path simplicial complex `0 - 1 - 2 - 3` on `Fin 4`: its faces are all singletons together
with the three edges `{0, 1}`, `{1, 2}`, and `{2, 3}`. -/
def pathComplexFour : AbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧
    (σ.card = 1 ∨ σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {2, 3})}
  isRelLowerSet_faces := by
    rintro σ ⟨hσne, hσ⟩
    refine ⟨hσne, fun {τ} hτσ hτne ↦ ⟨hτne, ?_⟩⟩
    by_cases hc1 : τ.card = 1
    · exact Or.inl hc1
    · have hle : τ.card ≤ σ.card := Finset.card_le_card hτσ
      have hpos : 0 < τ.card := Finset.card_pos.mpr hτne
      rcases hσ with h1 | rfl | rfl | rfl
      · omega
      · exact Or.inr (Or.inl (Finset.eq_of_subset_of_card_le hτσ (by
          have : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
          omega)))
      · exact Or.inr (Or.inr (Or.inl (Finset.eq_of_subset_of_card_le hτσ (by
          have : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
          omega))))
      · exact Or.inr (Or.inr (Or.inr (Finset.eq_of_subset_of_card_le hτσ (by
          have : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
          omega))))
  singleton_mem w := ⟨Finset.singleton_nonempty w, Or.inl (Finset.card_singleton w)⟩

/-- Definitional membership characterization for `AbstractSimplicialComplex.pathComplexFour`. -/
theorem mem_pathComplexFour_iff {σ : Finset (Fin 4)} :
    σ ∈ pathComplexFour ↔
      σ.Nonempty ∧ (σ.card = 1 ∨ σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {2, 3}) :=
  Iff.rfl

private theorem boundaryCell_pathFour_edge_face (e : pathComplexFour.RealizationCell 1)
    (v : Fin 4) (hv : v ∈ e.val.val) :
    TauCeti.OrderedSimplicialChain.boundaryCell ℚ e (RealizationCell.vertex pathComplexFour v) ≠
      0 := by
  rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff, RealizationCell.vertex_val]
  exact Finset.singleton_subset_iff.mpr hv

/-- Concrete `1`-dimensional hyperpath witness on `Fin 4`: the path `0 - 1 - 2 - 3`
(`pathComplexFour`) is a `1`-hyperpath. -/
theorem isHyperpath_pathComplexFour : pathComplexFour.IsHyperpath 1 := by
  let : DecidablePred (· ∈ pathComplexFour) := fun σ ↦
    decidable_of_iff' _ mem_pathComplexFour_iff
  have hdim : pathComplexFour.IsAtMostDim 1 := by
    intro σ hσ
    rcases (mem_pathComplexFour_iff.mp hσ).2 with h1 | rfl | rfl | rfl
    · omega
    · decide
    · decide
    · decide
  have hskel : pathComplexFour.HasFullSkeleton 0 := by
    intro σ hne hcard
    exact mem_pathComplexFour_iff.mpr
      ⟨hne, Or.inl (by have := Finset.card_pos.mpr hne; omega)⟩
  let e01 : pathComplexFour.RealizationCell 1 :=
    ⟨⟨{0, 1}, mem_pathComplexFour_iff.mpr ⟨by simp, Or.inr (Or.inl rfl)⟩⟩, by decide⟩
  let e12 : pathComplexFour.RealizationCell 1 :=
    ⟨⟨{1, 2}, mem_pathComplexFour_iff.mpr ⟨by simp, Or.inr (Or.inr (Or.inl rfl))⟩⟩, by decide⟩
  let e23 : pathComplexFour.RealizationCell 1 :=
    ⟨⟨{2, 3}, mem_pathComplexFour_iff.mpr ⟨by simp, Or.inr (Or.inr (Or.inr rfl))⟩⟩, by decide⟩
  have hcell_cases : ∀ c : pathComplexFour.RealizationCell 1,
      c = e01 ∨ c = e12 ∨ c = e23 := by
    intro c
    rcases (mem_pathComplexFour_iff.mp c.val.property).2 with h1 | h | h | h
    · have := c.property; omega
    · exact Or.inl (RealizationCell.ext h)
    · exact Or.inr (Or.inl (RealizationCell.ext h))
    · exact Or.inr (Or.inr (RealizationCell.ext h))
  have hcard : Nat.card (pathComplexFour.RealizationCell 1) =
      (Fintype.card (Fin 4) - 1).choose 1 := by
    let e : pathComplexFour.RealizationCell 1 ≃ Fin 3 :=
      { toFun := fun c ↦
          if c.val.val = {0, 1} then 0 else if c.val.val = {1, 2} then 1 else 2
        invFun := fun i ↦
          match i with
          | ⟨0, _⟩ => e01
          | ⟨1, _⟩ => e12
          | ⟨2, _⟩ => e23
        left_inv := fun c ↦ by
          rcases hcell_cases c with rfl | rfl | rfl <;> decide
        right_inv := fun i ↦ by
          fin_cases i <;> decide }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have htree : pathComplexFour.IsHypertree 1 := by
    rw [isHypertree_iff_ker_eq_bot (by omega) hdim hskel hcard, eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    have hbd0 : TauCeti.OrderedSimplicialChain.boundary (K := pathComplexFour) ℚ 0 z = 0 :=
      LinearMap.mem_ker.mp hz
    have hsum : z = Finsupp.single e01 (z e01) + Finsupp.single e12 (z e12) +
        Finsupp.single e23 (z e23) := by
      ext c
      have hne01_12 : e01 ≠ e12 := fun h ↦ by
        have := congrArg (fun d ↦ d.val.val) h; revert this; decide
      have hne01_23 : e01 ≠ e23 := fun h ↦ by
        have := congrArg (fun d ↦ d.val.val) h; revert this; decide
      have hne12_23 : e12 ≠ e23 := fun h ↦ by
        have := congrArg (fun d ↦ d.val.val) h; revert this; decide
      rcases hcell_cases c with rfl | rfl | rfl <;>
        simp [hne01_12, hne01_12.symm, hne01_23, hne01_23.symm, hne12_23, hne12_23.symm]
    have hcoeff : ∀ v : Fin 4,
        z e01 * TauCeti.OrderedSimplicialChain.boundaryCell ℚ e01
            (RealizationCell.vertex pathComplexFour v) +
        z e12 * TauCeti.OrderedSimplicialChain.boundaryCell ℚ e12
            (RealizationCell.vertex pathComplexFour v) +
        z e23 * TauCeti.OrderedSimplicialChain.boundaryCell ℚ e23
            (RealizationCell.vertex pathComplexFour v) = 0 := by
      intro v
      let vv := RealizationCell.vertex pathComplexFour v
      have hv := congrArg (fun f ↦ f vv) hbd0
      rw [hsum, map_add, map_add, add_apply, add_apply, FunLike.coe_zero,
        Pi.zero_apply] at hv
      have heval : ∀ e : pathComplexFour.RealizationCell 1,
          TauCeti.OrderedSimplicialChain.boundary (K := pathComplexFour) ℚ 0
            (Finsupp.single e (z e)) vv =
          z e * TauCeti.OrderedSimplicialChain.boundaryCell ℚ e vv := fun e ↦ by
        rw [← Finsupp.smul_single_one, map_smul,
          TauCeti.OrderedSimplicialChain.boundary_single_one, smul_apply, smul_eq_mul]
      rw [heval e01, heval e12, heval e23] at hv
      exact hv
    have hzero_not_mem : ∀ (e : pathComplexFour.RealizationCell 1) (v : Fin 4), v ∉ e.val.val →
        TauCeti.OrderedSimplicialChain.boundaryCell ℚ e
          (RealizationCell.vertex pathComplexFour v) = 0 := fun e v hv ↦
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℚ e _
        (by rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]; exact hv)
    have hz01 : z e01 = 0 := by
      have hc := hcoeff 0
      rw [hzero_not_mem e12 0 (by decide), hzero_not_mem e23 0 (by decide),
        mul_zero, mul_zero, add_zero, add_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_right (boundaryCell_pathFour_edge_face e01 0 (by decide))
    have hz23 : z e23 = 0 := by
      have hc := hcoeff 3
      rw [hzero_not_mem e01 3 (by decide), hzero_not_mem e12 3 (by decide),
        mul_zero, mul_zero, zero_add, zero_add] at hc
      exact (mul_eq_zero.mp hc).resolve_right (boundaryCell_pathFour_edge_face e23 3 (by decide))
    have hz12 : z e12 = 0 := by
      have hc := hcoeff 1
      rw [hz01, hz23, zero_mul, zero_mul, zero_add, add_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_right (boundaryCell_pathFour_edge_face e12 1 (by decide))
    rw [hsum, hz01, hz12, hz23]
    simp
  refine ⟨htree, fun τ ↦ ?_⟩
  rw [faceDegree_eq_card_filter]
  have hfilt_eq : Finset.univ.filter (fun σ : Finset (Fin 4) ↦
        σ ∈ pathComplexFour ∧ σ.card = 2 ∧ τ.val.val ⊆ σ) =
      Finset.univ.filter (fun σ : Finset (Fin 4) ↦
        (σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {2, 3}) ∧ τ.val.val ⊆ σ) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pathComplexFour_iff]
    constructor
    · rintro ⟨⟨_, h1 | h⟩, h2, hsub⟩
      · omega
      · exact ⟨h, hsub⟩
    · rintro ⟨h, hsub⟩
      rcases h with rfl | rfl | rfl
      · exact ⟨⟨by simp, Or.inr (Or.inl rfl)⟩, by decide, hsub⟩
      · exact ⟨⟨by simp, Or.inr (Or.inr (Or.inl rfl))⟩, by decide, hsub⟩
      · exact ⟨⟨by simp, Or.inr (Or.inr (Or.inr rfl))⟩, by decide, hsub⟩
  rw [hfilt_eq]
  have hdeg : ∀ s : Finset (Fin 4), s.card = 1 →
      (Finset.univ.filter (fun σ : Finset (Fin 4) ↦
        (σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {2, 3}) ∧ s ⊆ σ)).card ≤ 2 := by
    decide
  exact hdeg τ.val.val τ.property

end Hyperstar

end AbstractSimplicialComplex
