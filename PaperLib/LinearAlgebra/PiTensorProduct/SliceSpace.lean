module

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Three-Way Tensor Slice Spaces, Rank-One Spans, and Kruskal's Mode-One Bound

This module develops the slice-matrix representation, mode-one slice spaces, mode-one contractions,
rank-one span characterizations of canonical polyadic (CP) tensor rank, and Kruskal's mode-one
lower bound for three-way coordinate tensors `(⨂[R] k : Fin 3, threeSlotFamily R ι₀ ι₁ ι₂ k)`
identified with slice families `ι₀ → Matrix ι₁ ι₂ R` (Kruskal 1977; Bürgisser–Clausen–Shokrollahi
1997; Byrne–Neri–Ravagnani–Sheekey 2019):

1. Three-way slot families, the linear equivalence `PiTensorProduct.threeTensorSliceEquiv` with
   matrix slice families `ι₀ → Matrix ι₁ ι₂ R`, pure three-way tensors, and `sliceTensorRank`.
2. First slice subspaces `PiTensorProduct.firstSliceSpace` and mode-one nondegeneracy
   `PiTensorProduct.IsModeOneNondegenerate` characterized by slice linear independence.
3. Mode-one matrix maps `PiTensorProduct.modeOneMatrixMap`, vector contractions
   `PiTensorProduct.modeOneContraction`, and equality of single-slice tensor rank with
   `Matrix.rank`.
4. Characterization of `sliceTensorRank K X ≤ R` via rank-one matrix families spanning the first
   slice space, together with Kruskal's mode-one rank lower bound (`kruskal_modeOne_bound`) and
   concrete rational `2 × 2 × 2` witnesses demonstrating joint satisfiability and sharpness.

## Main declarations

* `PiTensorProduct.threeIndexFamily`, `PiTensorProduct.threeSlotFamily`,
  `PiTensorProduct.coordThreeSliceEquiv`, `PiTensorProduct.threeTensorSliceEquiv`,
  `PiTensorProduct.pureThreeTensor`, `PiTensorProduct.sliceTensorRank`.
* `PiTensorProduct.firstSliceSpace`, `PiTensorProduct.IsModeOneNondegenerate`,
  `PiTensorProduct.isModeOneNondegenerate_iff_linearIndependent`.
* `PiTensorProduct.modeOneMatrixMap`, `PiTensorProduct.sliceTensorRank_modeOneMatrixMap_le`,
  `PiTensorProduct.modeOneContraction`, `PiTensorProduct.sliceTensorRank_unique_eq_matrix_rank`,
  `PiTensorProduct.sliceTensorRank_fin_one_eq_matrix_rank`,
  `PiTensorProduct.sliceTensorRank_modeOneContraction_eq_matrix_rank`.
* `PiTensorProduct.sliceTensorRank_le_iff_exists_rank_one_span`,
  `PiTensorProduct.sliceTensorRank_eq_iff_isLeast_rank_one_span`.
* `PiTensorProduct.kruskal_modeOne_bound`, `PiTensorProduct.kruskal_modeOne_matrix_rank_bound`,
  `PiTensorProduct.exists_fin_two_rat_isModeOneNondegenerate_and_rank_two`,
  `PiTensorProduct.exists_fin_two_rat_not_isModeOneNondegenerate_and_rank_one`.

## References

* Daniele Bartoli, Giovanni Zini, Ferdinando Zullo, *Non-minimum tensor rank Gabidulin codes*,
  arXiv:2201.08242 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix TensorProduct

namespace PiTensorProduct

universe u v

/-! ### Three-way slot families, slice-matrix equivalence, and slice tensor rank -/

section ThreeTensorSliceEquiv

/-- Three-slot index family `(ι₀, ι₁, ι₂)` indexed by `Fin 3`. -/
@[expose] def threeIndexFamily (ι₀ ι₁ ι₂ : Type u) : Fin 3 → Type u :=
  Fin.cons ι₀ (Fin.cons ι₁ (Fin.cons ι₂ finZeroElim))

/-- Unfolding definition of `PiTensorProduct.threeIndexFamily`. -/
theorem threeIndexFamily_def (ι₀ ι₁ ι₂ : Type u) :
    threeIndexFamily ι₀ ι₁ ι₂ = Fin.cons ι₀ (Fin.cons ι₁ (Fin.cons ι₂ finZeroElim)) := rfl

/-- Slot `0` of `PiTensorProduct.threeIndexFamily` is `ι₀`. -/
@[simp] theorem threeIndexFamily_zero (ι₀ ι₁ ι₂ : Type u) :
    threeIndexFamily ι₀ ι₁ ι₂ 0 = ι₀ := rfl

/-- Slot `1` of `PiTensorProduct.threeIndexFamily` is `ι₁`. -/
@[simp] theorem threeIndexFamily_one (ι₀ ι₁ ι₂ : Type u) :
    threeIndexFamily ι₀ ι₁ ι₂ 1 = ι₁ := rfl

/-- Slot `2` of `PiTensorProduct.threeIndexFamily` is `ι₂`. -/
@[simp] theorem threeIndexFamily_two (ι₀ ι₁ ι₂ : Type u) :
    threeIndexFamily ι₀ ι₁ ι₂ 2 = ι₂ := rfl

/-- `Fintype` instance on each slot of `PiTensorProduct.threeIndexFamily`. -/
instance instFintypeThreeIndexFamily {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] :
    ∀ k : Fin 3, Fintype (threeIndexFamily ι₀ ι₁ ι₂ k) :=
  Fin.cases (motive := fun k ↦ Fintype (threeIndexFamily ι₀ ι₁ ι₂ k))
    (inferInstanceAs (Fintype ι₀))
    (Fin.cases (inferInstanceAs (Fintype ι₁))
      (Fin.cases (inferInstanceAs (Fintype ι₂)) finZeroElim))

/-- Three-slot coordinate module family `(ι₀ → R, ι₁ → R, ι₂ → R)` indexed by `Fin 3`. -/
@[expose] def threeSlotFamily (R : Type v) (ι₀ ι₁ ι₂ : Type u) : Fin 3 → Type (max u v) :=
  fun k ↦ threeIndexFamily ι₀ ι₁ ι₂ k → R

/-- Unfolding definition of `PiTensorProduct.threeSlotFamily`. -/
theorem threeSlotFamily_def (R : Type v) (ι₀ ι₁ ι₂ : Type u) :
    threeSlotFamily R ι₀ ι₁ ι₂ = fun k ↦ threeIndexFamily ι₀ ι₁ ι₂ k → R := rfl

/-- Slot `0` of `PiTensorProduct.threeSlotFamily` is `ι₀ → R`. -/
@[simp] theorem threeSlotFamily_zero (R : Type v) (ι₀ ι₁ ι₂ : Type u) :
    threeSlotFamily R ι₀ ι₁ ι₂ 0 = (ι₀ → R) := rfl

/-- Slot `1` of `PiTensorProduct.threeSlotFamily` is `ι₁ → R`. -/
@[simp] theorem threeSlotFamily_one (R : Type v) (ι₀ ι₁ ι₂ : Type u) :
    threeSlotFamily R ι₀ ι₁ ι₂ 1 = (ι₁ → R) := rfl

/-- Slot `2` of `PiTensorProduct.threeSlotFamily` is `ι₂ → R`. -/
@[simp] theorem threeSlotFamily_two (R : Type v) (ι₀ ι₁ ι₂ : Type u) :
    threeSlotFamily R ι₀ ι₁ ι₂ 2 = (ι₂ → R) := rfl

/-- Pointwise `AddCommMonoid` structure on each slot of `PiTensorProduct.threeSlotFamily`. -/
instance instAddCommMonoidThreeSlotFamily {R : Type v} [AddCommMonoid R] {ι₀ ι₁ ι₂ : Type u}
    (k : Fin 3) : AddCommMonoid (threeSlotFamily R ι₀ ι₁ ι₂ k) := Pi.addCommMonoid

/-- Pointwise `Module` structure on each slot of `PiTensorProduct.threeSlotFamily`. -/
instance instModuleThreeSlotFamily {R : Type v} [Semiring R] {ι₀ ι₁ ι₂ : Type u} (k : Fin 3) :
    Module R (threeSlotFamily R ι₀ ι₁ ι₂ k) := Pi.module _ _ _

/-- Linear equivalence identifying three-way coordinate arrays with matrix slice families
`ι₀ → Matrix ι₁ ι₂ R`. -/
def coordThreeSliceEquiv (R : Type v) [Semiring R] (ι₀ ι₁ ι₂ : Type u) :
    ((∀ k : Fin 3, threeIndexFamily ι₀ ι₁ ι₂ k) → R) ≃ₗ[R] (ι₀ → Matrix ι₁ ι₂ R) where
  toFun F l := Matrix.of fun i j ↦ F (Fin.cons l (Fin.cons i (Fin.cons j finZeroElim)))
  invFun X p := X (p 0) (p 1) (p 2)
  left_inv F := funext fun p ↦ congrArg F (funext fun k ↦ by fin_cases k <;> rfl)
  right_inv X := funext fun l ↦ Matrix.ext fun i j ↦ rfl
  map_add' _ _ := funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl

/-- Forward evaluation of `PiTensorProduct.coordThreeSliceEquiv`. -/
@[simp, grind =] theorem coordThreeSliceEquiv_apply {R : Type v} [Semiring R] {ι₀ ι₁ ι₂ : Type u}
    (F : (∀ k : Fin 3, threeIndexFamily ι₀ ι₁ ι₂ k) → R) (l : ι₀) (i : ι₁) (j : ι₂) :
    coordThreeSliceEquiv R ι₀ ι₁ ι₂ F l i j =
      F (Fin.cons l (Fin.cons i (Fin.cons j finZeroElim))) := by rfl

/-- Inverse evaluation of `PiTensorProduct.coordThreeSliceEquiv`. -/
@[simp, grind =] theorem coordThreeSliceEquiv_symm_apply {R : Type v} [Semiring R]
    {ι₀ ι₁ ι₂ : Type u} (X : ι₀ → Matrix ι₁ ι₂ R) (p : ∀ k : Fin 3, threeIndexFamily ι₀ ι₁ ι₂ k) :
    (coordThreeSliceEquiv R ι₀ ι₁ ι₂).symm X p = X (p 0) (p 1) (p 2) := by rfl

/-- Canonical `R`-linear equivalence between the three-way tensor product
`⨂[R] k : Fin 3, threeSlotFamily R ι₀ ι₁ ι₂ k` and matrix slice families `ι₀ → Matrix ι₁ ι₂ R`. -/
noncomputable def threeTensorSliceEquiv (R : Type v) [CommSemiring R] (ι₀ ι₁ ι₂ : Type u)
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] :
    (⨂[R] k : Fin 3, threeSlotFamily R ι₀ ι₁ ι₂ k) ≃ₗ[R] (ι₀ → Matrix ι₁ ι₂ R) :=
  (piFunEquiv (R := R) (threeIndexFamily ι₀ ι₁ ι₂)).trans (coordThreeSliceEquiv R ι₀ ι₁ ι₂)

/-- Unfolding definition of `PiTensorProduct.threeTensorSliceEquiv`. -/
theorem threeTensorSliceEquiv_def (R : Type v) [CommSemiring R] (ι₀ ι₁ ι₂ : Type u)
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] :
    threeTensorSliceEquiv R ι₀ ι₁ ι₂ =
      (piFunEquiv (R := R) (threeIndexFamily ι₀ ι₁ ι₂)).trans
        (coordThreeSliceEquiv R ι₀ ι₁ ι₂) := by rfl

/-- On a pure tensor `⨂ₜ[R] k, f k`, the `l`-th matrix slice is `f 0 l • Matrix.vecMulVec (f 1)
(f 2)`. -/
@[simp, grind =] theorem threeTensorSliceEquiv_tprod_apply {R : Type v} [CommSemiring R]
    {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (f : ∀ k : Fin 3, threeSlotFamily R ι₀ ι₁ ι₂ k) (l : ι₀) :
    threeTensorSliceEquiv R ι₀ ι₁ ι₂ (⨂ₜ[R] k, f k) l =
      f 0 l • Matrix.vecMulVec (f 1) (f 2) := by
  ext i j
  let f' : ∀ k : Fin 3, threeIndexFamily ι₀ ι₁ ι₂ k → R := f
  have h1 : threeTensorSliceEquiv R ι₀ ι₁ ι₂ (⨂ₜ[R] k, f k) l i j =
      piFunEquiv (R := R) (threeIndexFamily ι₀ ι₁ ι₂) (tprod R f')
        (Fin.cons l (Fin.cons i (Fin.cons j finZeroElim))) := rfl
  rw [h1, piFunEquiv_tprod_apply, Fin.prod_univ_three]
  simp only [f', mul_assoc]; rfl

/-- Unapplied slice formula for `PiTensorProduct.threeTensorSliceEquiv` on a pure tensor. -/
theorem threeTensorSliceEquiv_tprod {R : Type v} [CommSemiring R] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] (f : ∀ k : Fin 3, threeSlotFamily R ι₀ ι₁ ι₂ k) :
    threeTensorSliceEquiv R ι₀ ι₁ ι₂ (⨂ₜ[R] k, f k) =
      fun l ↦ f 0 l • Matrix.vecMulVec (f 1) (f 2) :=
  funext (threeTensorSliceEquiv_tprod_apply f)

/-- Pure three-way tensor `u ⊗ₜ v ⊗ₜ w` inside `⨂[R] k : Fin 3, threeSlotFamily R ι₀ ι₁ ι₂ k`. -/
noncomputable def pureThreeTensor (R : Type v) [CommSemiring R] {ι₀ ι₁ ι₂ : Type u}
    (u : ι₀ → R) (v : ι₁ → R) (w : ι₂ → R) :
    ⨂[R] k : Fin 3, threeSlotFamily R ι₀ ι₁ ι₂ k :=
  ⨂ₜ[R] k, Fin.cons (α := threeSlotFamily R ι₀ ι₁ ι₂) u (Fin.cons v (Fin.cons w finZeroElim)) k

/-- Unfolding definition of `PiTensorProduct.pureThreeTensor`. -/
theorem pureThreeTensor_def (R : Type v) [CommSemiring R] {ι₀ ι₁ ι₂ : Type u}
    (u : ι₀ → R) (v : ι₁ → R) (w : ι₂ → R) :
    pureThreeTensor R u v w =
      ⨂ₜ[R] k, Fin.cons (α := threeSlotFamily R ι₀ ι₁ ι₂) u
        (Fin.cons v (Fin.cons w finZeroElim)) k := by rfl

/-- `PiTensorProduct.threeTensorSliceEquiv` maps `pureThreeTensor R u v w` to the slice family
`fun l ↦ u l • Matrix.vecMulVec v w`. -/
@[simp, grind =] theorem threeTensorSliceEquiv_pureThreeTensor {R : Type v} [CommSemiring R]
    {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (u : ι₀ → R) (v : ι₁ → R) (w : ι₂ → R) :
    threeTensorSliceEquiv R ι₀ ι₁ ι₂ (pureThreeTensor R u v w) =
      fun l ↦ u l • Matrix.vecMulVec v w := by
  ext l i j; rw [pureThreeTensor_def, threeTensorSliceEquiv_tprod_apply]; rfl

/-- Inverse image of a rank-at-most-one slice family `fun l ↦ u l • Matrix.vecMulVec v w` under
`PiTensorProduct.threeTensorSliceEquiv`. -/
@[simp] theorem threeTensorSliceEquiv_symm_smul_vecMulVec {R : Type v} [CommSemiring R]
    {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (u : ι₀ → R) (v : ι₁ → R) (w : ι₂ → R) :
    (threeTensorSliceEquiv R ι₀ ι₁ ι₂).symm (fun l ↦ u l • Matrix.vecMulVec v w) =
      pureThreeTensor R u v w :=
  (threeTensorSliceEquiv R ι₀ ι₁ ι₂).symm_apply_eq.mpr
    (threeTensorSliceEquiv_pureThreeTensor u v w).symm

/-- Canonical polyadic tensor rank of a three-way matrix slice family `X : ι₀ → Matrix ι₁ ι₂ R`,
transported from `PiTensorProduct.tensorRank` along `PiTensorProduct.threeTensorSliceEquiv`. -/
noncomputable def sliceTensorRank (R : Type v) [CommSemiring R] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] (X : ι₀ → Matrix ι₁ ι₂ R) : ℕ :=
  tensorRank R (threeSlotFamily R ι₀ ι₁ ι₂) ((threeTensorSliceEquiv R ι₀ ι₁ ι₂).symm X)

/-- Unfolding definition of `PiTensorProduct.sliceTensorRank`. -/
theorem sliceTensorRank_def (R : Type v) [CommSemiring R] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] (X : ι₀ → Matrix ι₁ ι₂ R) :
    sliceTensorRank R X =
      tensorRank R (threeSlotFamily R ι₀ ι₁ ι₂)
        ((threeTensorSliceEquiv R ι₀ ι₁ ι₂).symm X) := by rfl

/-- `sliceTensorRank` on `threeTensorSliceEquiv R ι₀ ι₁ ι₂ T` agrees with `tensorRank R _ T`. -/
@[simp, grind =] theorem sliceTensorRank_threeTensorSliceEquiv {R : Type v} [CommSemiring R]
    {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (T : ⨂[R] k : Fin 3, threeSlotFamily R ι₀ ι₁ ι₂ k) :
    sliceTensorRank R (threeTensorSliceEquiv R ι₀ ι₁ ι₂ T) =
      tensorRank R (threeSlotFamily R ι₀ ι₁ ι₂) T := by
  rw [sliceTensorRank_def, LinearEquiv.symm_apply_apply]

/-- Explicit outer-product decomposition characterization of `sliceTensorRank R X ≤ r`. -/
theorem sliceTensorRank_le_iff {R : Type v} [CommSemiring R] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] {X : ι₀ → Matrix ι₁ ι₂ R} {r : ℕ} :
    sliceTensorRank R X ≤ r ↔
      ∃ (u : Fin r → ι₀ → R) (v : Fin r → ι₁ → R) (w : Fin r → ι₂ → R),
        ∀ l, X l = ∑ a : Fin r, u a l • Matrix.vecMulVec (v a) (w a) := by
  rw [sliceTensorRank_def, tensorRank_le_iff, hasTensorRankAtMost_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun a ↦ f a 0, fun a ↦ f a 1, fun a ↦ f a 2, fun l ↦ ?_⟩
    have hX := congrFun (congrArg (threeTensorSliceEquiv R ι₀ ι₁ ι₂) hf) l
    simp only [map_sum, Finset.sum_apply, threeTensorSliceEquiv_tprod_apply,
      LinearEquiv.apply_symm_apply] at hX
    exact hX.symm
  · rintro ⟨u, v, w, hX⟩
    refine ⟨fun a ↦ Fin.cons (α := threeSlotFamily R ι₀ ι₁ ι₂) (u a)
      (Fin.cons (v a) (Fin.cons (w a) finZeroElim)), ?_⟩
    apply (threeTensorSliceEquiv R ι₀ ι₁ ι₂).injective
    ext l i j
    simp only [map_sum, Finset.sum_apply, threeTensorSliceEquiv_tprod_apply,
      LinearEquiv.apply_symm_apply, hX l]; rfl

/-- `sliceTensorRank R X = 0` holds if and only if `X = 0`. -/
@[simp] theorem sliceTensorRank_eq_zero_iff {R : Type v} [CommSemiring R] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] {X : ι₀ → Matrix ι₁ ι₂ R} :
    sliceTensorRank R X = 0 ↔ X = 0 := by
  rw [sliceTensorRank_def, tensorRank_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

/-- The zero slice family has tensor rank `0`. -/
@[simp, grind =] theorem sliceTensorRank_zero (R : Type v) [CommSemiring R] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] :
    sliceTensorRank R (0 : ι₀ → Matrix ι₁ ι₂ R) = 0 :=
  sliceTensorRank_eq_zero_iff.mpr rfl

end ThreeTensorSliceEquiv

/-! ### First slice space and mode-one nondegeneracy -/

section FirstSliceSpace

/-- The first slice space $\mathcal{S}_1(X) = \mathrm{span}_R \{X_l : l \in \iota_0\} \subseteq
\mathrm{Mat}_{\iota_1 \times \iota_2}(R)$ of a three-way slice family `X`. -/
def firstSliceSpace (R : Type*) [CommSemiring R] {ι₀ ι₁ ι₂ : Type*}
    (X : ι₀ → Matrix ι₁ ι₂ R) : Submodule R (Matrix ι₁ ι₂ R) :=
  Submodule.span R (Set.range X)

/-- Unfolding definition of `PiTensorProduct.firstSliceSpace`. -/
theorem firstSliceSpace_def (R : Type*) [CommSemiring R] {ι₀ ι₁ ι₂ : Type*}
    (X : ι₀ → Matrix ι₁ ι₂ R) :
    firstSliceSpace R X = Submodule.span R (Set.range X) := by rfl

/-- Membership characterization of `PiTensorProduct.firstSliceSpace`. -/
@[simp, grind =] theorem mem_firstSliceSpace_iff {R : Type*} [CommSemiring R] {ι₀ ι₁ ι₂ : Type*}
    {X : ι₀ → Matrix ι₁ ι₂ R} {M : Matrix ι₁ ι₂ R} :
    M ∈ firstSliceSpace R X ↔ M ∈ Submodule.span R (Set.range X) := by rfl

/-- Every slice `X l` belongs to `PiTensorProduct.firstSliceSpace R X`. -/
theorem slice_mem_firstSliceSpace {R : Type*} [CommSemiring R] {ι₀ ι₁ ι₂ : Type*}
    (X : ι₀ → Matrix ι₁ ι₂ R) (l : ι₀) : X l ∈ firstSliceSpace R X :=
  Submodule.subset_span ⟨l, rfl⟩

/-- Over a finite first index type `ι₀`, membership in `firstSliceSpace R X` is equivalent to
being an `R`-linear combination `∑ l, u l • X l` of the slices. -/
theorem mem_firstSliceSpace_iff_exists_sum {R : Type*} [CommSemiring R] {ι₀ ι₁ ι₂ : Type*}
    [Fintype ι₀] {X : ι₀ → Matrix ι₁ ι₂ R} {M : Matrix ι₁ ι₂ R} :
    M ∈ firstSliceSpace R X ↔ ∃ u : ι₀ → R, ∑ l : ι₀, u l • X l = M := by
  rw [firstSliceSpace_def, Submodule.mem_span_range_iff_exists_fun]

/-- `firstSliceSpace R X` is trivial (`⊥`) if and only if `X = 0`. -/
@[simp] theorem firstSliceSpace_eq_bot_iff {R : Type*} [CommSemiring R] {ι₀ ι₁ ι₂ : Type*}
    {X : ι₀ → Matrix ι₁ ι₂ R} : firstSliceSpace R X = ⊥ ↔ X = 0 := by
  rw [firstSliceSpace_def, Submodule.span_eq_bot]
  exact ⟨fun h ↦ funext fun l ↦ h (X l) ⟨l, rfl⟩, fun h ↦ by subst h; rintro _ ⟨l, rfl⟩; rfl⟩

/-- The first slice space of the zero slice family is `⊥`. -/
@[simp] theorem firstSliceSpace_zero (R : Type*) [CommSemiring R] {ι₀ ι₁ ι₂ : Type*} :
    firstSliceSpace R (0 : ι₀ → Matrix ι₁ ι₂ R) = ⊥ :=
  firstSliceSpace_eq_bot_iff.mpr rfl

/-- Mode-one nondegeneracy (`1`-nondegeneracy) of a slice family `X : ι₀ → Matrix ι₁ ι₂ K` over a
field `K`: the first slice space has full dimension `Fintype.card ι₀`. -/
def IsModeOneNondegenerate (K : Type*) [Field K] {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀]
    (X : ι₀ → Matrix ι₁ ι₂ K) : Prop :=
  Module.finrank K (firstSliceSpace K X) = Fintype.card ι₀

/-- Unfolding definition of `PiTensorProduct.IsModeOneNondegenerate`. -/
theorem isModeOneNondegenerate_def (K : Type*) [Field K] {ι₀ ι₁ ι₂ : Type*} [Fintype ι₀]
    (X : ι₀ → Matrix ι₁ ι₂ K) :
    IsModeOneNondegenerate K X ↔ Module.finrank K (firstSliceSpace K X) = Fintype.card ι₀ := by
  rfl

/-- Logical characterization of `PiTensorProduct.IsModeOneNondegenerate`. -/
@[simp, grind =] theorem isModeOneNondegenerate_iff {K : Type*} [Field K] {ι₀ ι₁ ι₂ : Type*}
    [Fintype ι₀] {X : ι₀ → Matrix ι₁ ι₂ K} :
    IsModeOneNondegenerate K X ↔ Module.finrank K (firstSliceSpace K X) = Fintype.card ι₀ := by
  rfl

/-- Over a field `K`, a slice family `X : ι₀ → Matrix ι₁ ι₂ K` is mode-one nondegenerate if and
only if its slices are `K`-linearly independent. -/
theorem isModeOneNondegenerate_iff_linearIndependent {K : Type*} [Field K] {ι₀ ι₁ ι₂ : Type*}
    [Fintype ι₀] {X : ι₀ → Matrix ι₁ ι₂ K} :
    IsModeOneNondegenerate K X ↔ LinearIndependent K X := by
  rw [isModeOneNondegenerate_iff, firstSliceSpace_def, linearIndependent_iff_card_eq_finrank_span]
  exact eq_comm

end FirstSliceSpace

/-! ### Mode-one contractions and single-slice matrix rank -/

section ModeOneContraction

/-- Mode-one matrix contraction map sending `X : ι₀ → Matrix ι₁ ι₂ R` and `A : Matrix σ ι₀ R` to
the contracted slice family `fun s ↦ ∑ l : ι₀, A s l • X l`. -/
def modeOneMatrixMap (R : Type*) [CommSemiring R] {σ ι₀ ι₁ ι₂ : Type*} [Fintype ι₀]
    (A : Matrix σ ι₀ R) (X : ι₀ → Matrix ι₁ ι₂ R) : σ → Matrix ι₁ ι₂ R :=
  fun s ↦ ∑ l : ι₀, A s l • X l

/-- Unfolding definition of `PiTensorProduct.modeOneMatrixMap`. -/
theorem modeOneMatrixMap_def (R : Type*) [CommSemiring R] {σ ι₀ ι₁ ι₂ : Type*} [Fintype ι₀]
    (A : Matrix σ ι₀ R) (X : ι₀ → Matrix ι₁ ι₂ R) :
    modeOneMatrixMap R A X = fun s ↦ ∑ l : ι₀, A s l • X l := by rfl

/-- Evaluation formula for `PiTensorProduct.modeOneMatrixMap`. -/
@[simp, grind =] theorem modeOneMatrixMap_apply {R : Type*} [CommSemiring R] {σ ι₀ ι₁ ι₂ : Type*}
    [Fintype ι₀] (A : Matrix σ ι₀ R) (X : ι₀ → Matrix ι₁ ι₂ R) (s : σ) :
    modeOneMatrixMap R A X s = ∑ l : ι₀, A s l • X l := by rfl

/-- `modeOneMatrixMap R A` acts on the first factor of `pureThreeTensor R u v w` as `A *ᵥ u`. -/
theorem modeOneMatrixMap_threeTensorSliceEquiv_pureThreeTensor {R : Type v} [CommSemiring R]
    {σ ι₀ ι₁ ι₂ : Type u} [Fintype σ] [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (A : Matrix σ ι₀ R) (u : ι₀ → R) (v : ι₁ → R) (w : ι₂ → R) :
    modeOneMatrixMap R A (threeTensorSliceEquiv R ι₀ ι₁ ι₂ (pureThreeTensor R u v w)) =
      threeTensorSliceEquiv R σ ι₁ ι₂ (pureThreeTensor R (A *ᵥ u) v w) := by
  ext s i j
  simp only [modeOneMatrixMap_apply, threeTensorSliceEquiv_pureThreeTensor, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

/-- Mode-one matrix contraction does not increase `sliceTensorRank`. -/
theorem sliceTensorRank_modeOneMatrixMap_le {R : Type v} [CommSemiring R] {σ ι₀ ι₁ ι₂ : Type u}
    [Fintype σ] [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (A : Matrix σ ι₀ R) (X : ι₀ → Matrix ι₁ ι₂ R) :
    sliceTensorRank R (modeOneMatrixMap R A X) ≤ sliceTensorRank R X := by
  obtain ⟨u, v, w, hX⟩ := sliceTensorRank_le_iff.mp (le_refl (sliceTensorRank R X))
  refine sliceTensorRank_le_iff.mpr ⟨fun a ↦ A *ᵥ u a, v, w, fun s ↦ ?_⟩
  ext i j
  simp only [modeOneMatrixMap_apply, hX, Finset.smul_sum, smul_smul, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_comm

/-- Mode-one vector contraction $m_1(u, X)$ contracting `X : ι₀ → Matrix ι₁ ι₂ R` with `u : ι₀ → R`
into a single-slice tensor indexed by `PUnit`. -/
def modeOneContraction (R : Type v) [CommSemiring R] {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀]
    (u : ι₀ → R) (X : ι₀ → Matrix ι₁ ι₂ R) : PUnit.{u + 1} → Matrix ι₁ ι₂ R :=
  modeOneMatrixMap R (Matrix.replicateRow PUnit.{u + 1} u) X

/-- Unfolding definition of `PiTensorProduct.modeOneContraction`. -/
theorem modeOneContraction_def (R : Type v) [CommSemiring R] {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀]
    (u : ι₀ → R) (X : ι₀ → Matrix ι₁ ι₂ R) :
    modeOneContraction R u X = modeOneMatrixMap R (Matrix.replicateRow PUnit.{u + 1} u) X := by rfl

/-- Evaluation formula for `PiTensorProduct.modeOneContraction`. -/
@[simp, grind =] theorem modeOneContraction_apply {R : Type v} [CommSemiring R]
    {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀] (u : ι₀ → R) (X : ι₀ → Matrix ι₁ ι₂ R) (s : PUnit.{u + 1}) :
    modeOneContraction R u X s = ∑ l : ι₀, u l • X l := by
  simp [modeOneContraction_def]

private lemma rank_finset_sum_smul_vecMulVec_le {K : Type v} [Field K] {ι₁ ι₂ : Type u}
    [Finite ι₂] {α : Type*} (s : Finset α) (c : α → K) (v : α → ι₁ → K) (w : α → ι₂ → K) :
    (∑ a ∈ s, c a • Matrix.vecMulVec (v a) (w a)).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hhead : (c a • Matrix.vecMulVec (v a) (w a)).rank ≤ 1 := by
      have hsmul : c a • Matrix.vecMulVec (v a) (w a) = Matrix.vecMulVec (c a • v a) (w a) := by
        ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
      rw [hsmul]; exact Matrix.rank_vecMulVec_le (c a • v a) (w a)
    exact (Matrix.rank_add_le _ _).trans (by omega)

/-- Over a field `K`, the tensor rank of a single-slice family `fun _ : σ ↦ M` (`[Unique σ]`)
equals the matrix rank `M.rank`. -/
theorem sliceTensorRank_unique_eq_matrix_rank {K : Type v} [Field K] {σ ι₁ ι₂ : Type u}
    [Fintype σ] [Unique σ] [Fintype ι₁] [Fintype ι₂] (M : Matrix ι₁ ι₂ K) :
    sliceTensorRank K (fun _ : σ ↦ M) = M.rank := by
  apply le_antisymm
  · obtain ⟨L, R, hM⟩ := M.exists_eq_mul_fin_rank
    refine sliceTensorRank_le_iff.mpr ⟨fun _ _ ↦ 1, fun a i ↦ L i a, fun a j ↦ R a j, fun _ ↦ ?_⟩
    ext i j; simp [hM, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  · obtain ⟨u, v, w, hM⟩ := sliceTensorRank_le_iff.mp
      (le_refl (sliceTensorRank K (fun _ : σ ↦ M)))
    conv_lhs => rw [hM default]
    simpa using rank_finset_sum_smul_vecMulVec_le Finset.univ (fun a ↦ u a default) v w

/-- Single-slice `PUnit` specialization of `sliceTensorRank_unique_eq_matrix_rank`. -/
@[simp] theorem sliceTensorRank_punit_eq_matrix_rank {K : Type v} [Field K] {ι₁ ι₂ : Type u}
    [Fintype ι₁] [Fintype ι₂] (M : Matrix ι₁ ι₂ K) :
    sliceTensorRank K (fun _ : PUnit.{u + 1} ↦ M) = M.rank :=
  sliceTensorRank_unique_eq_matrix_rank M

/-- Single-slice `Fin 1` specialization of `sliceTensorRank_unique_eq_matrix_rank`. -/
@[simp] theorem sliceTensorRank_fin_one_eq_matrix_rank {K : Type v} [Field K] {ι₁ ι₂ : Type}
    [Fintype ι₁] [Fintype ι₂] (M : Matrix ι₁ ι₂ K) :
    sliceTensorRank K (fun _ : Fin 1 ↦ M) = M.rank :=
  sliceTensorRank_unique_eq_matrix_rank M

/-- The slice tensor rank of `modeOneContraction K u X` equals the matrix rank of
`∑ l : ι₀, u l • X l`. -/
@[simp] theorem sliceTensorRank_modeOneContraction_eq_matrix_rank {K : Type v} [Field K]
    {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    (u : ι₀ → K) (X : ι₀ → Matrix ι₁ ι₂ K) :
    sliceTensorRank K (modeOneContraction K u X) = (∑ l : ι₀, u l • X l).rank := by
  rw [funext (modeOneContraction_apply u X), sliceTensorRank_punit_eq_matrix_rank]

end ModeOneContraction

/-! ### Rank-one span characterization of three-way tensor rank -/

section RankOneSpan

private lemma exists_matrix_rank_eq_one (K : Type v) [Field K] (ι₁ ι₂ : Type u)
    [Finite ι₂] [Nonempty ι₁] [Nonempty ι₂] : ∃ E : Matrix ι₁ ι₂ K, E.rank = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι₁›; obtain ⟨j₀⟩ := ‹Nonempty ι₂›
  exact ⟨Matrix.vecMulVec (Pi.single i₀ 1) (Pi.single j₀ 1),
    Matrix.rank_vecMulVec_eq_one_of_isUnit (i := i₀) (j := j₀)
      (by simp [Matrix.vecMulVec_apply])⟩

private lemma exists_vecMulVec_of_rank_eq_one {K : Type v} [Field K] {ι₁ ι₂ : Type u}
    [Finite ι₂] {A : Matrix ι₁ ι₂ K} (hA : A.rank = 1) :
    ∃ (v : ι₁ → K) (w : ι₂ → K), A = Matrix.vecMulVec v w := by
  obtain ⟨L, R, hmul⟩ := A.exists_eq_mul_fin_rank
  let e : Fin 1 ≃ Fin A.rank := finCongr hA.symm
  refine ⟨fun i ↦ L i (e 0), fun j ↦ R (e 0) j, Matrix.ext fun i j ↦ ?_⟩
  rw [congrFun (congrFun hmul i) j, Matrix.mul_apply, ← e.sum_comp, Fin.sum_univ_one,
    Matrix.vecMulVec_apply]

/-- Rank-one span characterization of three-way tensor rank over a field `K` when `ι₁` and `ι₂`
are nonempty (Bürgisser–Clausen–Shokrollahi, Proposition 14.45): `sliceTensorRank K X ≤ R` holds
if and only if there exist `R` matrices of rank `1` whose span contains `firstSliceSpace K X`. -/
theorem sliceTensorRank_le_iff_exists_rank_one_span {K : Type v} [Field K] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    {X : ι₀ → Matrix ι₁ ι₂ K} {R : ℕ} :
    sliceTensorRank K X ≤ R ↔
      ∃ A : Fin R → Matrix ι₁ ι₂ K,
        (∀ r, (A r).rank = 1) ∧ firstSliceSpace K X ≤ Submodule.span K (Set.range A) := by
  classical
  constructor
  · intro hR
    obtain ⟨u, v, w, hX⟩ := sliceTensorRank_le_iff.mp hR
    obtain ⟨E, hE⟩ := exists_matrix_rank_eq_one K ι₁ ι₂
    let B : Fin R → Matrix ι₁ ι₂ K := fun r ↦ Matrix.vecMulVec (v r) (w r)
    let A : Fin R → Matrix ι₁ ι₂ K := fun r ↦ if B r = 0 then E else B r
    refine ⟨A, fun r ↦ ?_, ?_⟩
    · by_cases h0 : B r = 0
      · simp [A, h0, hE]
      · simp only [A, h0, ↓reduceIte]
        have hle : (B r).rank ≤ 1 := Matrix.rank_vecMulVec_le (v r) (w r)
        have hpos : 0 < (B r).rank := Nat.pos_of_ne_zero (Matrix.rank_eq_zero_iff.not.mpr h0)
        omega
    · rw [firstSliceSpace_def, Submodule.span_le]
      rintro _ ⟨l, rfl⟩; rw [hX l]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      by_cases h0 : B r = 0
      · change u r l • B r ∈ _; rw [h0, smul_zero]; exact Submodule.zero_mem _
      · have hAr : B r = A r := by simp [A, h0]
        change u r l • B r ∈ _; rw [hAr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rintro ⟨A, hA_rank, hspan⟩
    choose v w hvw using fun r ↦ exists_vecMulVec_of_rank_eq_one (hA_rank r)
    have hmem : ∀ l : ι₀, ∃ c : Fin R → K, ∑ r : Fin R, c r • A r = X l := fun l ↦
      (mem_firstSliceSpace_iff_exists_sum (R := K) (X := A)).mp
        (by rw [firstSliceSpace_def]; exact hspan (slice_mem_firstSliceSpace X l))
    choose c hc using hmem
    refine sliceTensorRank_le_iff.mpr ⟨fun r l ↦ c l r, v, w, fun l ↦ ?_⟩
    simpa [hvw] using (hc l).symm

/-- Exact rank characterization: `sliceTensorRank K X = R` holds if and only if `R` is the least
cardinality of a rank-one matrix family whose span contains `firstSliceSpace K X`. -/
theorem sliceTensorRank_eq_iff_isLeast_rank_one_span {K : Type v} [Field K] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Nonempty ι₁] [Nonempty ι₂]
    {X : ι₀ → Matrix ι₁ ι₂ K} {R : ℕ} :
    sliceTensorRank K X = R ↔
      IsLeast {R' : ℕ | ∃ A : Fin R' → Matrix ι₁ ι₂ K,
        (∀ r, (A r).rank = 1) ∧ firstSliceSpace K X ≤ Submodule.span K (Set.range A)} R := by
  simp only [IsLeast, Set.mem_ofPred_eq, lowerBounds, ← sliceTensorRank_le_iff_exists_rank_one_span]
  exact ⟨fun h ↦ ⟨h.le, fun _ h' ↦ h ▸ h'⟩, fun ⟨hle, hlb⟩ ↦ le_antisymm hle (hlb le_rfl)⟩

end RankOneSpan

/-! ### Kruskal's mode-one rank lower bound -/

section KruskalModeOneBound

private lemma dual_apply_eq_sum_single {K : Type v} [CommSemiring K] {ι₀ : Type u} [Fintype ι₀]
    [DecidableEq ι₀] (ψ : (ι₀ → K) →ₗ[K] K) (z : ι₀ → K) :
    ∑ l : ι₀, ψ (Pi.single l 1) * z l = ψ z := by
  have hz : z = ∑ l : ι₀, z l • Pi.single l (1 : K) := by ext j; simp [Pi.single_apply]
  conv_rhs => rw [hz]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_smul_slices_eq {K : Type v} [CommSemiring K] {ι₀ ι₁ ι₂ : Type u} [Fintype ι₀]
    {X : ι₀ → Matrix ι₁ ι₂ K} {R : ℕ} {u : Fin R → ι₀ → K} {v : Fin R → ι₁ → K}
    {w : Fin R → ι₂ → K} (hdecomp : ∀ l, X l = ∑ r : Fin R, u r l • Matrix.vecMulVec (v r) (w r))
    (ξ : ι₀ → K) :
    ∑ l : ι₀, ξ l • X l =
      ∑ r : Fin R, (∑ l : ι₀, ξ l * u r l) • Matrix.vecMulVec (v r) (w r) := by
  calc ∑ l : ι₀, ξ l • X l
      = ∑ l : ι₀, ∑ r : Fin R, (ξ l * u r l) • Matrix.vecMulVec (v r) (w r) :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [hdecomp l, Finset.smul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ smul_smul (ξ l) (u r l) _
    _ = ∑ r : Fin R, (∑ l : ι₀, ξ l * u r l) • Matrix.vecMulVec (v r) (w r) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm

private lemma span_range_modeOne_factors_eq_top {K : Type v} [Field K] {ι₀ ι₁ ι₂ : Type u}
    [Finite ι₀] {X : ι₀ → Matrix ι₁ ι₂ K} (hX : LinearIndependent K X) {R : ℕ}
    {u : Fin R → ι₀ → K} {v : Fin R → ι₁ → K} {w : Fin R → ι₂ → K}
    (hdecomp : ∀ l, X l = ∑ r : Fin R, u r l • Matrix.vecMulVec (v r) (w r)) :
    Submodule.span K (Set.range u) = ⊤ := by
  classical
  cases nonempty_fintype ι₀
  by_contra hne
  let W : Submodule K (ι₀ → K) := Submodule.span K (Set.range u)
  have hex : ∃ x : ι₀ → K, x ∉ W := by
    by_contra! hall; exact hne (eq_top_iff.mpr fun x _ ↦ hall x)
  rcases hex with ⟨x, hx⟩
  have hqx : W.mkQ x ≠ 0 := by
    rw [Submodule.mkQ_apply]; exact (Submodule.Quotient.mk_eq_zero W).not.mpr hx
  obtain ⟨α, hα⟩ := Module.Projective.exists_dual_eq_one K hqx
  let ψ : (ι₀ → K) →ₗ[K] K := α.comp W.mkQ
  let ξ : ι₀ → K := fun l ↦ ψ (Pi.single l 1)
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have hξ0 : ∀ l, ψ (Pi.single l 1) = 0 := congrFun h0
    have hx0 : ψ x = 0 := by rw [← dual_apply_eq_sum_single ψ x]; simp [hξ0]
    exact one_ne_zero (hα.symm.trans hx0)
  have hψ_u : ∀ r : Fin R, ∑ l : ι₀, ξ l * u r l = 0 := fun r ↦ by
    rw [dual_apply_eq_sum_single ψ (u r)]
    have hmem : u r ∈ W := Submodule.subset_span ⟨r, rfl⟩
    simp [ψ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hmem]
  have hsum_X : ∑ l : ι₀, ξ l • X l = 0 := by
    rw [sum_smul_slices_eq hdecomp ξ]; simp [hψ_u]
  exact hξ_ne (funext (Fintype.linearIndependent_iff.mp hX ξ hsum_X))

/-- Kruskal's mode-one tensor rank lower bound (Kruskal 1977, Corollary 1): for any mode-one
nondegenerate slice family `X : ι₀ → Matrix ι₁ ι₂ K` over a field `K` with `ι₀` nonempty,
`Fintype.card ι₀ + min_{u ≠ 0} sliceTensorRank K (modeOneContraction K u X) - 1 ≤
sliceTensorRank K X`. -/
theorem kruskal_modeOne_bound {K : Type v} [Field K] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Nonempty ι₀] {X : ι₀ → Matrix ι₁ ι₂ K}
    (hX : IsModeOneNondegenerate K X) :
    Fintype.card ι₀ +
      sInf {r : ℕ | ∃ u : ι₀ → K, u ≠ 0 ∧ sliceTensorRank K (modeOneContraction K u X) = r} -
        1 ≤ sliceTensorRank K X := by
  classical
  set R := sliceTensorRank K X
  obtain ⟨u, v, w, hdecomp⟩ := sliceTensorRank_le_iff.mp (le_refl R)
  have hX_li : LinearIndependent K X := isModeOneNondegenerate_iff_linearIndependent.mp hX
  have hspan_top : Submodule.span K (Set.range u) = ⊤ :=
    span_range_modeOne_factors_eq_top hX_li hdecomp
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range u)
  rw [hspan_top] at hb_span
  let instFinB : Fintype b := (Set.Finite.subset (Set.finite_range u) hb_sub).fintype
  have hb_top : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : b → ι₀ → K)) := by
    simp only [Subtype.range_coe, hb_span, le_rfl]
  let B : Module.Basis b K (ι₀ → K) := Module.Basis.mk hb_li hb_top
  have hcard_b : Fintype.card b = Fintype.card ι₀ := by
    simpa [Module.finrank_pi] using (Module.finrank_eq_card_basis B).symm
  choose idx hidx using fun y : b ↦ hb_sub y.property
  have hidx_inj : Function.Injective idx := fun y₁ y₂ heq ↦
    Subtype.ext ((hidx y₁).symm.trans (by rw [heq, hidx y₂]))
  have hcard_le : Fintype.card ι₀ ≤ R := by
    simpa [hcard_b] using Fintype.card_le_of_injective idx hidx_inj
  have hpos_ι₀ : 0 < Fintype.card ι₀ := Fintype.card_pos
  obtain ⟨y₀⟩ : Nonempty b := Fintype.card_pos_iff.mp (by omega)
  let φ : (ι₀ → K) →ₗ[K] K := B.coord y₀
  let ξ : ι₀ → K := fun l ↦ φ (Pi.single l 1)
  have hφ_y₀ : φ (B y₀) = 1 := by simp [φ]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have hξ0 : ∀ l, φ (Pi.single l 1) = 0 := congrFun h0
    have hz : φ (B y₀) = 0 := by rw [← dual_apply_eq_sum_single φ (B y₀)]; simp [hξ0]
    exact one_ne_zero (hφ_y₀.symm.trans hz)
  let drop : Finset (Fin R) := (Finset.univ.erase y₀).map ⟨idx, hidx_inj⟩
  have hdrop_card : drop.card = Fintype.card ι₀ - 1 := by simp [drop, hcard_b]
  have hdrop_zero : ∀ r ∈ drop, ∑ l : ι₀, ξ l * u r l = 0 := by
    intro r hr
    simp only [drop, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Function.Embedding.coeFn_mk] at hr
    rcases hr with ⟨y, hy_ne, rfl⟩
    rw [dual_apply_eq_sum_single φ (u (idx y)), hidx y]
    have hBy : (y : ι₀ → K) = B y := (Module.Basis.mk_apply hb_li hb_top y).symm
    rw [hBy]; simp [φ, hy_ne]
  let keep : Finset (Fin R) := Finset.univ \ drop
  have hkeep_card : keep.card = R - (Fintype.card ι₀ - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ drop), Finset.card_univ,
      Fintype.card_fin, hdrop_card]
  have hsum_keep : ∑ l : ι₀, ξ l • X l =
      ∑ r ∈ keep, (∑ l : ι₀, ξ l * u r l) • Matrix.vecMulVec (v r) (w r) := by
    rw [sum_smul_slices_eq hdecomp ξ, ← Finset.sdiff_union_of_subset (Finset.subset_univ drop),
      Finset.sum_union Finset.sdiff_disjoint]
    have hzero_part : (∑ r ∈ drop, (∑ l : ι₀, ξ l * u r l) • Matrix.vecMulVec (v r) (w r)) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by rw [hdrop_zero r hr, zero_smul]
    change (∑ r ∈ keep, _) + _ = _; rw [hzero_part, add_zero]
  have hcontr_le : sliceTensorRank K (modeOneContraction K ξ X) ≤ R - (Fintype.card ι₀ - 1) := by
    rw [sliceTensorRank_modeOneContraction_eq_matrix_rank, hsum_keep, ← hkeep_card]
    exact rank_finset_sum_smul_vecMulVec_le keep (fun r ↦ ∑ l : ι₀, ξ l * u r l) v w
  have hmem_s : sliceTensorRank K (modeOneContraction K ξ X) ∈
      {r : ℕ | ∃ u' : ι₀ → K, u' ≠ 0 ∧ sliceTensorRank K (modeOneContraction K u' X) = r} :=
    ⟨ξ, hξ_ne, rfl⟩
  have hsInf_le := (Nat.sInf_le hmem_s).trans hcontr_le
  omega

/-- Matrix-rank formulation of Kruskal's mode-one lower bound (Kruskal 1977, Corollary 1). -/
theorem kruskal_modeOne_matrix_rank_bound {K : Type v} [Field K] {ι₀ ι₁ ι₂ : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Nonempty ι₀] {X : ι₀ → Matrix ι₁ ι₂ K}
    (hX : IsModeOneNondegenerate K X) :
    Fintype.card ι₀ +
      sInf {r : ℕ | ∃ u : ι₀ → K, u ≠ 0 ∧ (∑ l : ι₀, u l • X l).rank = r} - 1 ≤
        sliceTensorRank K X := by
  simpa only [sliceTensorRank_modeOneContraction_eq_matrix_rank] using kruskal_modeOne_bound hX

end KruskalModeOneBound

/-! ### Concrete non-vacuity and sharpness witnesses on `Fin 2 → Matrix (Fin 2) (Fin 2) ℚ` -/

section Witnesses

/-- Concrete rational `2 × 2 × 2` witness that is mode-one nondegenerate and achieves
`sliceTensorRank = 2`, demonstrating joint satisfiability and equality in
`PiTensorProduct.kruskal_modeOne_bound`. -/
theorem exists_fin_two_rat_isModeOneNondegenerate_and_rank_two :
    ∃ X : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ,
      IsModeOneNondegenerate ℚ X ∧ sliceTensorRank ℚ X = 2 := by
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
    fun l ↦ Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1)
  have hli : LinearIndependent ℚ X := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    have heval := congrFun (congrFun hg l) l
    fin_cases l <;> simpa [X, Fin.sum_univ_two, Matrix.vecMulVec_apply] using heval
  have hnondeg : IsModeOneNondegenerate ℚ X :=
    isModeOneNondegenerate_iff_linearIndependent.mpr hli
  have hle : sliceTensorRank ℚ X ≤ 2 := by
    refine sliceTensorRank_le_iff.mpr
      ⟨fun a ↦ Pi.single a 1, fun a ↦ Pi.single a 1, fun a ↦ Pi.single a 1, fun l ↦ ?_⟩
    ext i j
    fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [X, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  have hsInf_pos :
      1 ≤ sInf {r : ℕ | ∃ u : Fin 2 → ℚ, u ≠ 0 ∧ (∑ l : Fin 2, u l • X l).rank = r} := by
    have hne_set :
        {r : ℕ | ∃ u : Fin 2 → ℚ, u ≠ 0 ∧ (∑ l : Fin 2, u l • X l).rank = r}.Nonempty :=
      ⟨_, Pi.single 0 1, by simp, rfl⟩
    rw [le_csInf_iff ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hne_set]
    rintro _ ⟨u, hu, rfl⟩
    have hsum_ne : ∑ l : Fin 2, u l • X l ≠ 0 := fun h0 ↦
      hu (funext (Fintype.linearIndependent_iff.mp hli u h0))
    exact Nat.pos_of_ne_zero (Matrix.rank_eq_zero_iff.not.mpr hsum_ne)
  have hge : 2 ≤ sliceTensorRank ℚ X := by
    have hkruskal := kruskal_modeOne_matrix_rank_bound hnondeg
    simp only [Fintype.card_fin] at hkruskal; omega
  exact ⟨X, hnondeg, le_antisymm hle hge⟩

/-- Concrete rational `2 × 2 × 2` witness with all slices nonzero for which mode-one
nondegeneracy fails and `sliceTensorRank = 1 < Fintype.card (Fin 2)`, demonstrating sharpness of
the `IsModeOneNondegenerate` hypothesis in `PiTensorProduct.kruskal_modeOne_bound`. -/
theorem exists_fin_two_rat_not_isModeOneNondegenerate_and_rank_one :
    ∃ Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ,
      (∀ l, Y l ≠ 0) ∧ ¬ IsModeOneNondegenerate ℚ Y ∧ sliceTensorRank ℚ Y = 1 := by
  let E : Matrix (Fin 2) (Fin 2) ℚ := Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1)
  let Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := fun _ ↦ E
  have hE_ne : E ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [E, Matrix.vecMulVec_apply] at h00
  have hnot_nondeg : ¬ IsModeOneNondegenerate ℚ Y := by
    rw [isModeOneNondegenerate_iff_linearIndependent, Fintype.linearIndependent_iff]
    push Not
    refine ⟨![1, -1], ?_, 0, by simp⟩
    ext i j; simp [Y, Fin.sum_univ_two]
  have hle : sliceTensorRank ℚ Y ≤ 1 := by
    refine sliceTensorRank_le_iff.mpr
      ⟨fun _ _ ↦ 1, fun _ ↦ Pi.single 0 1, fun _ ↦ Pi.single 0 1, fun _ ↦ ?_⟩
    simp [Y, E]
  have hne_zero : sliceTensorRank ℚ Y ≠ 0 := by
    rw [Ne, sliceTensorRank_eq_zero_iff]
    exact fun hY0 ↦ hE_ne (congrFun hY0 0)
  exact ⟨Y, fun _ ↦ hE_ne, hnot_nondeg, by omega⟩

end Witnesses

end PiTensorProduct
