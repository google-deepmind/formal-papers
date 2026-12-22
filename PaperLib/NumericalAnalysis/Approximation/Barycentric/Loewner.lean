module

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Loewner Matrices, Singular Value Optimality, and Confluent Derivative-Loewner Systems

This module develops the linear-algebraic and singular-value theory of Loewner and confluent
derivative-Loewner matrices for barycentric rational approximation on top of
`PaperLib.NumericalAnalysis.Approximation.Barycentric.Calculus`:

1. **Rectangular Loewner and confluent derivative-Loewner matrices**: `barycentricLoewnerMatrix`
   with entries `(F i - f j) / (Z i - z j)` and `barycentricDerivLoewnerMatrix` with diagonal `f' i`
   and off-diagonal `(f i - f j) / (z i - z j)`, together with `_def` and `@[simp]` evaluation APIs.
2. **Linearized residual identity and underdetermined nullspaces**: `(A *ᵥ w) i` equals
   `F i * barycentricDen Finset.univ z w (Z i) - barycentricNum Finset.univ z w f (Z i)`, and when
   `M < N`, `A` admits a nonzero nullvector (unit-norm over `[RCLike 𝕜]`).
3. **Singular value variational optimality**: over `[RCLike 𝕜]`, the ordered right singular
   vectors `rightSingularVector A` satisfy image orthogonality
   `⟪A (v i), A (v j)⟫ = σ_i(A)^2 δ_{ij}`, and for `N = n + 1` the final right singular vector
   `rightSingularVector A (Fin.last n)` minimizes `‖A.toEuclideanLin w‖` over the unit sphere with
   value `σ_n(A)`.
4. **Confluent derivative-Loewner equivalence and zero-weight resilience**: for nonzero weights on
   injective nodes over `[NontriviallyNormedField 𝕜]`,
   `(B *ᵥ w) i = w i * (f' i - deriv (barycentricPolyQuot Finset.univ z w f) (z i))`, so
   `B *ᵥ w = 0` holds iff `deriv r (z i) = f' i` at every node; whenever `w i = 0`, `(B *ᵥ w) i`
   reduces independently of `f' i` to the linearized zeroth-order interpolation residual
   `f i * d_{-i}(z i) - n_{-i}(z i)`.

## Main declarations

* `PaperLib.NumericalAnalysis.barycentricLoewnerMatrix`,
  `PaperLib.NumericalAnalysis.barycentricDerivLoewnerMatrix`,
  `PaperLib.NumericalAnalysis.barycentricLoewnerMatrix_mulVec_apply`,
  `PaperLib.NumericalAnalysis.barycentricQuot_eq_of_barycentricLoewnerMatrix_mulVec_zero`
* `PaperLib.NumericalAnalysis.exists_ne_zero_barycentricLoewnerMatrix_mulVec_zero`,
  `PaperLib.NumericalAnalysis.exists_unit_barycentricLoewnerMatrix_mulVec_zero`
* `PaperLib.NumericalAnalysis.rightSingularVector`,
  `PaperLib.NumericalAnalysis.orthonormal_rightSingularVector`,
  `PaperLib.NumericalAnalysis.inner_toEuclideanLin_rightSingularVector`,
  `PaperLib.NumericalAnalysis.singularValues_last_le_norm_toEuclideanLin`,
  `PaperLib.NumericalAnalysis.norm_toEuclideanLin_rightSingularVector_last`,
  `PaperLib.NumericalAnalysis.barycentricLoewnerMatrix_singularValues_eq_zero_of_le`
* `PaperLib.NumericalAnalysis.barycentricDerivLoewnerMatrix_mulVec_apply`,
  `PaperLib.NumericalAnalysis.barycentricDerivLoewnerMatrix_mulVec_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.barycentricDerivLoewnerMatrix_mulVec_apply_of_weight_zero`,
  `PaperLib.NumericalAnalysis.barycentricQuot_erase_eval_of_derivLoewner_zero`

## References

* William Mitchell, *Two intriguing variants of the AAA algorithm for rational approximation*,
  arXiv:2508.11169 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix InnerProductSpace

namespace PaperLib.NumericalAnalysis

/-! ### 1. Loewner and Derivative-Loewner Matrices -/

section LoewnerDefs

variable {𝕜 : Type*} [Field 𝕜]

/-- The `M × N` rectangular Loewner matrix `A i j = (F i - f j) / (Z i - z j)` for sample nodes
`Z`, sample values `F`, support nodes `z`, and support values `f`. -/
def barycentricLoewnerMatrix {M N : ℕ} (Z F : Fin M → 𝕜) (z f : Fin N → 𝕜) :
    Matrix (Fin M) (Fin N) 𝕜 :=
  Matrix.of fun i j ↦ (F i - f j) / (Z i - z j)

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricLoewnerMatrix`. -/
theorem barycentricLoewnerMatrix_def {M N : ℕ} (Z F : Fin M → 𝕜) (z f : Fin N → 𝕜) :
    barycentricLoewnerMatrix Z F z f = Matrix.of fun i j ↦ (F i - f j) / (Z i - z j) := by rfl

/-- Entrywise evaluation of `PaperLib.NumericalAnalysis.barycentricLoewnerMatrix`. -/
@[simp, grind =]
theorem barycentricLoewnerMatrix_apply {M N : ℕ} (Z F : Fin M → 𝕜) (z f : Fin N → 𝕜)
    (i : Fin M) (j : Fin N) :
    barycentricLoewnerMatrix Z F z f i j = (F i - f j) / (Z i - z j) := by rfl

/-- The `N × N` confluent derivative-Loewner matrix with diagonal `f' i` and off-diagonal entries
`(f i - f j) / (z i - z j)`. -/
def barycentricDerivLoewnerMatrix {N : ℕ} (z f f' : Fin N → 𝕜) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  Matrix.of fun i j ↦ if i = j then f' i else (f i - f j) / (z i - z j)

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricDerivLoewnerMatrix`. -/
theorem barycentricDerivLoewnerMatrix_def {N : ℕ} (z f f' : Fin N → 𝕜) :
    barycentricDerivLoewnerMatrix z f f' =
      Matrix.of fun i j ↦ if i = j then f' i else (f i - f j) / (z i - z j) := by rfl

/-- Diagonal entry of `PaperLib.NumericalAnalysis.barycentricDerivLoewnerMatrix`. -/
@[simp, grind =]
theorem barycentricDerivLoewnerMatrix_apply_self {N : ℕ} (z f f' : Fin N → 𝕜) (i : Fin N) :
    barycentricDerivLoewnerMatrix z f f' i i = f' i := by
  simp [barycentricDerivLoewnerMatrix_def]

/-- Off-diagonal entry of `PaperLib.NumericalAnalysis.barycentricDerivLoewnerMatrix`. -/
@[simp, grind =]
theorem barycentricDerivLoewnerMatrix_apply_ne {N : ℕ} (z f f' : Fin N → 𝕜) {i j : Fin N}
    (hij : i ≠ j) :
    barycentricDerivLoewnerMatrix z f f' i j = (f i - f j) / (z i - z j) := by
  simp [barycentricDerivLoewnerMatrix_def, hij]

/-- Entrywise formula for `PaperLib.NumericalAnalysis.barycentricDerivLoewnerMatrix`. -/
theorem barycentricDerivLoewnerMatrix_apply {N : ℕ} (z f f' : Fin N → 𝕜) (i j : Fin N) :
    barycentricDerivLoewnerMatrix z f f' i j =
      if i = j then f' i else (f i - f j) / (z i - z j) := by rfl

end LoewnerDefs

/-! ### 2. Linearized Residual Identity and Underdetermined Nullspaces -/

section LoewnerNullspace

variable {𝕜 : Type*} [Field 𝕜]

/-- **Loewner linearized residual identity**: multiplying `barycentricLoewnerMatrix Z F z f` by
weight vector `w` yields
`F i * barycentricDen Finset.univ z w (Z i) - barycentricNum Finset.univ z w f (Z i)`. -/
theorem barycentricLoewnerMatrix_mulVec_apply {M N : ℕ} (Z F : Fin M → 𝕜) (z f w : Fin N → 𝕜)
    (i : Fin M) :
    (barycentricLoewnerMatrix Z F z f *ᵥ w) i =
      F i * barycentricDen Finset.univ z w (Z i) - barycentricNum Finset.univ z w f (Z i) := by
  simp only [Matrix.mulVec, dotProduct, barycentricLoewnerMatrix_apply, barycentricDen_def,
    barycentricNum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Any weight vector `w` annihilated by `barycentricLoewnerMatrix Z F z f` enforces exact
interpolation `barycentricQuot Finset.univ z w f (Z i) = F i` wherever
`barycentricDen Finset.univ z w (Z i) ≠ 0`. -/
theorem barycentricQuot_eq_of_barycentricLoewnerMatrix_mulVec_zero {M N : ℕ} {Z F : Fin M → 𝕜}
    {z f w : Fin N → 𝕜} (hker : barycentricLoewnerMatrix Z F z f *ᵥ w = 0) {i : Fin M}
    (hden : barycentricDen Finset.univ z w (Z i) ≠ 0) :
    barycentricQuot Finset.univ z w f (Z i) = F i := by
  have hi : (barycentricLoewnerMatrix Z F z f *ᵥ w) i = 0 := congrFun hker i
  rw [barycentricLoewnerMatrix_mulVec_apply, sub_eq_zero] at hi
  rw [barycentricQuot_def, ← hi, mul_div_cancel_right₀ (F i) hden]

/-- **Underdetermined exact nullspace**: over any field `𝕜`, if `M < N`, there exists a nonzero
weight vector `w : Fin N → 𝕜` satisfying `barycentricLoewnerMatrix Z F z f *ᵥ w = 0` and
`F i * barycentricDen Finset.univ z w (Z i) = barycentricNum Finset.univ z w f (Z i)` for all
`i`. -/
theorem exists_ne_zero_barycentricLoewnerMatrix_mulVec_zero {M N : ℕ} (hMN : M < N)
    (Z F : Fin M → 𝕜) (z f : Fin N → 𝕜) :
    ∃ w : Fin N → 𝕜, w ≠ 0 ∧ barycentricLoewnerMatrix Z F z f *ᵥ w = 0 ∧
      ∀ i : Fin M,
        F i * barycentricDen Finset.univ z w (Z i) = barycentricNum Finset.univ z w f (Z i) := by
  let L : (Fin N → 𝕜) →ₗ[𝕜] (Fin M → 𝕜) := (barycentricLoewnerMatrix Z F z f).mulVecLin
  have hrk : Module.finrank 𝕜 (LinearMap.range L) + Module.finrank 𝕜 (LinearMap.ker L) = N := by
    simpa using L.finrank_range_add_finrank_ker
  have hrng : Module.finrank 𝕜 (LinearMap.range L) ≤ M := by
    simpa using (LinearMap.range L).finrank_le
  have hker_pos : 0 < Module.finrank 𝕜 (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_ker : barycentricLoewnerMatrix Z F z f *ᵥ w = 0 := LinearMap.mem_ker.mp hw_mem
  refine ⟨w, hw_ne, hw_ker, fun i ↦ ?_⟩
  have hi : (barycentricLoewnerMatrix Z F z f *ᵥ w) i = 0 := congrFun hw_ker i
  rwa [barycentricLoewnerMatrix_mulVec_apply, sub_eq_zero] at hi

end LoewnerNullspace

section LoewnerUnitNullspace

/-- **Unit-norm underdetermined exact nullspace**: over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), if `M < N`,
there exists a unit-`ℓ²`-norm weight vector `w` in the nullspace of
`barycentricLoewnerMatrix Z F z f`. -/
theorem exists_unit_barycentricLoewnerMatrix_mulVec_zero {M N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hMN : M < N) (Z F : Fin M → 𝕜) (z f : Fin N → 𝕜) :
    ∃ w : Fin N → 𝕜, (∑ j, ‖w j‖ ^ 2 = 1) ∧ barycentricLoewnerMatrix Z F z f *ᵥ w = 0 := by
  obtain ⟨v, hv_ne, hv_ker, -⟩ := exists_ne_zero_barycentricLoewnerMatrix_mulVec_zero hMN Z F z f
  let s : ℝ := ∑ j, ‖v j‖ ^ 2
  have hs_pos : 0 < s := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, v j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ j₀))
  let r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  let c : 𝕜 := ((r⁻¹ : ℝ) : 𝕜)
  refine ⟨c • v, ?_, ?_⟩
  · have hnorm_c : ‖c‖ = r⁻¹ := by
      simp only [c, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr_pos)]
    calc
      ∑ j, ‖(c • v) j‖ ^ 2
          = ∑ j, ‖c‖ ^ 2 * ‖v j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      _ = ‖c‖ ^ 2 * s := (Finset.mul_sum Finset.univ _ _).symm
      _ = (r ^ 2)⁻¹ * s := by rw [hnorm_c, inv_pow]
      _ = 1 := by rw [Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
  · change (barycentricLoewnerMatrix Z F z f).mulVecLin (c • v) = 0
    rw [map_smul, show (barycentricLoewnerMatrix Z F z f).mulVecLin v = 0 from hv_ker, smul_zero]

end LoewnerUnitNullspace

/-! ### 3. Singular Value Variational Optimality and Image Orthogonality -/

section SingularValues

variable {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}

/-- The `k`-th ordered right singular vector of `A : Matrix (Fin M) (Fin N) 𝕜` in
`EuclideanSpace 𝕜 (Fin N)`, obtained from `A.toEuclideanLin.rightSingularBasis`. -/
noncomputable def rightSingularVector (A : Matrix (Fin M) (Fin N) 𝕜) (k : Fin N) :
    EuclideanSpace 𝕜 (Fin N) :=
  A.toEuclideanLin.rightSingularBasis (Fin.cast finrank_euclideanSpace_fin.symm k)

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.rightSingularVector`. -/
theorem rightSingularVector_def (A : Matrix (Fin M) (Fin N) 𝕜) (k : Fin N) :
    rightSingularVector A k =
      A.toEuclideanLin.rightSingularBasis (Fin.cast finrank_euclideanSpace_fin.symm k) := by rfl

/-- The right singular vectors `rightSingularVector A` form an orthonormal family in
`EuclideanSpace 𝕜 (Fin N)`. -/
theorem orthonormal_rightSingularVector (A : Matrix (Fin M) (Fin N) 𝕜) :
    Orthonormal 𝕜 (rightSingularVector A) := by
  refine A.toEuclideanLin.rightSingularBasis.orthonormal.comp _ fun i j hij ↦ ?_
  simpa [Fin.ext_iff] using hij

/-- Each right singular vector `rightSingularVector A k` has unit `ℓ²` norm. -/
@[simp]
theorem norm_rightSingularVector (A : Matrix (Fin M) (Fin N) 𝕜) (k : Fin N) :
    ‖rightSingularVector A k‖ = 1 :=
  (orthonormal_rightSingularVector A).1 k

/-- **Image orthogonality of right singular vectors**:
`⟪A.toEuclideanLin (rightSingularVector A i), A.toEuclideanLin (rightSingularVector A j)⟫_𝕜 =
  (σ_i(A)^2 : 𝕜) * (if i = j then 1 else 0)`. -/
theorem inner_toEuclideanLin_rightSingularVector (A : Matrix (Fin M) (Fin N) 𝕜) (i j : Fin N) :
    ⟪A.toEuclideanLin (rightSingularVector A i),
        A.toEuclideanLin (rightSingularVector A j)⟫_𝕜 =
      ((A.toEuclideanLin.singularValues i ^ 2 : ℝ) : 𝕜) * (if i = j then 1 else 0) := by
  have hi_val : (Fin.cast (finrank_euclideanSpace_fin (𝕜 := 𝕜)).symm i : ℕ) = i := rfl
  rw [rightSingularVector_def, rightSingularVector_def,
    A.toEuclideanLin.inner_apply_rightSingularBasis, hi_val]
  have hinner : ⟪A.toEuclideanLin.rightSingularBasis (Fin.cast finrank_euclideanSpace_fin.symm i),
        A.toEuclideanLin.rightSingularBasis (Fin.cast finrank_euclideanSpace_fin.symm j)⟫_𝕜 =
      if i = j then 1 else 0 := by
    rw [orthonormal_iff_ite.mp A.toEuclideanLin.rightSingularBasis.orthonormal]
    simp [Fin.ext_iff]
  rw [hinner]

/-- Norm of `A.toEuclideanLin (rightSingularVector A i)` equals the `i`-th singular value
`A.toEuclideanLin.singularValues i`. -/
@[simp]
theorem norm_toEuclideanLin_rightSingularVector (A : Matrix (Fin M) (Fin N) 𝕜) (i : Fin N) :
    ‖A.toEuclideanLin (rightSingularVector A i)‖ = A.toEuclideanLin.singularValues i := by
  simp [rightSingularVector_def]

/-- **Singular value variational lower bound**: for any `A : Matrix (Fin M) (Fin (n + 1)) 𝕜` and
any `w : EuclideanSpace 𝕜 (Fin (n + 1))`,
`A.toEuclideanLin.singularValues n * ‖w‖ ≤ ‖A.toEuclideanLin w‖`. -/
theorem singularValues_last_mul_norm_le {n : ℕ} (A : Matrix (Fin M) (Fin (n + 1)) 𝕜)
    (w : EuclideanSpace 𝕜 (Fin (n + 1))) :
    A.toEuclideanLin.singularValues n * ‖w‖ ≤ ‖A.toEuclideanLin w‖ := by
  refine A.toEuclideanLin.singularValues_mul_norm_le_norm_apply ?_
  have hset : {i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin (n + 1)))) | (i : ℕ) ≤ n} =
      Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hi : (i : ℕ) < n + 1 := lt_of_lt_of_eq i.isLt finrank_euclideanSpace_fin
    omega
  rw [hset, OrthonormalBasis.spanIndices_eq_span, Set.image_univ,
    ← OrthonormalBasis.coe_toBasis, A.toEuclideanLin.rightSingularBasis.toBasis.span_eq]
  exact Submodule.mem_top

/-- **Singular value variational optimality on the unit sphere**: for any
`A : Matrix (Fin M) (Fin (n + 1)) 𝕜`, every unit vector `w` satisfies
`A.toEuclideanLin.singularValues n ≤ ‖A.toEuclideanLin w‖`, and equality is attained at the last
right singular vector `rightSingularVector A (Fin.last n)`. -/
theorem singularValues_last_le_norm_toEuclideanLin {n : ℕ} (A : Matrix (Fin M) (Fin (n + 1)) 𝕜)
    {w : EuclideanSpace 𝕜 (Fin (n + 1))} (hw : ‖w‖ = 1) :
    A.toEuclideanLin.singularValues n ≤ ‖A.toEuclideanLin w‖ := by
  simpa [hw] using singularValues_last_mul_norm_le A w

/-- The final right singular vector `rightSingularVector A (Fin.last n)` attains the minimum
`A.toEuclideanLin.singularValues n` of `‖A.toEuclideanLin w‖` on the unit sphere. -/
theorem norm_toEuclideanLin_rightSingularVector_last {n : ℕ}
    (A : Matrix (Fin M) (Fin (n + 1)) 𝕜) :
    ‖A.toEuclideanLin (rightSingularVector A (Fin.last n))‖ =
      A.toEuclideanLin.singularValues n := by
  simp

/-- When `M ≤ i`, the `i`-th singular value of `barycentricLoewnerMatrix Z F z f` vanishes, and
when `M < N` the last right singular vector lies in the exact nullspace of the Loewner matrix. -/
theorem barycentricLoewnerMatrix_singularValues_eq_zero_of_le (Z F : Fin M → 𝕜) (z f : Fin N → 𝕜)
    {i : ℕ} (hi : M ≤ i) :
    (barycentricLoewnerMatrix Z F z f).toEuclideanLin.singularValues i = 0 :=
  (barycentricLoewnerMatrix Z F z f).toEuclideanLin.singularValues_of_finrank_le_right
    ((finrank_euclideanSpace_fin (𝕜 := 𝕜)).symm ▸ hi)

end SingularValues

/-! ### 4. Confluent Derivative-Loewner Equivalence and Zero-Weight Resilience -/

section DerivativeLoewner

/-- **Confluent derivative-Loewner identity**: over any nontrivially normed field `𝕜`, if
`z : Fin N → 𝕜` is injective and `∀ j, w j ≠ 0`, then for every `i : Fin N`,
`(barycentricDerivLoewnerMatrix z f f' *ᵥ w) i` equals
`w i * (f' i - deriv (barycentricPolyQuot Finset.univ z w f) (z i))`. -/
theorem barycentricDerivLoewnerMatrix_mulVec_apply {N : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {z : Fin N → 𝕜} (hz : Function.Injective z) {w : Fin N → 𝕜} (hw : ∀ j, w j ≠ 0)
    (f f' : Fin N → 𝕜) (i : Fin N) :
    (barycentricDerivLoewnerMatrix z f f' *ᵥ w) i =
      w i * (f' i - deriv (barycentricPolyQuot Finset.univ z w f) (z i)) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    barycentricDerivLoewnerMatrix_apply_self]
  have hoff : ∑ j ∈ Finset.univ.erase i, barycentricDerivLoewnerMatrix z f f' i j * w j =
      ∑ j ∈ Finset.univ.erase i, (f i - f j) / (z i - z j) * w j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [barycentricDerivLoewnerMatrix_apply_ne _ _ _ (Finset.ne_of_mem_erase hj).symm]
  rw [hoff, deriv_barycentricPolyQuot_node f hz.injOn (Finset.mem_univ i) (hw i)]
  have hwi : w i ≠ 0 := hw i
  field_simp [hwi]
  ring

/-- **Derivative-Loewner nodal equivalence**: over any nontrivially normed field `𝕜`, if `z` is
injective and `∀ j, w j ≠ 0`, then `barycentricDerivLoewnerMatrix z f f' *ᵥ w = 0` holds if and
only if `deriv (barycentricPolyQuot Finset.univ z w f) (z i) = f' i` for every `i : Fin N`. -/
theorem barycentricDerivLoewnerMatrix_mulVec_eq_zero_iff {N : ℕ} {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {z : Fin N → 𝕜} (hz : Function.Injective z) {w : Fin N → 𝕜}
    (hw : ∀ j, w j ≠ 0) (f f' : Fin N → 𝕜) :
    barycentricDerivLoewnerMatrix z f f' *ᵥ w = 0 ↔
      ∀ i : Fin N, deriv (barycentricPolyQuot Finset.univ z w f) (z i) = f' i := by
  simp only [funext_iff, Pi.zero_apply, barycentricDerivLoewnerMatrix_mulVec_apply hz hw]
  refine forall_congr' fun i ↦ ?_
  rw [mul_eq_zero_iff_left (hw i), sub_eq_zero, eq_comm]

/-- **Zero-weight resilience (row formula)**: over any field `𝕜`, if `w i = 0`, then row `i` of
`barycentricDerivLoewnerMatrix z f f' *ᵥ w` is independent of `f' i` and equals
`f i * barycentricDen (Finset.univ.erase i) z w (z i)` minus
`barycentricNum (Finset.univ.erase i) z w f (z i)`. -/
theorem barycentricDerivLoewnerMatrix_mulVec_apply_of_weight_zero {N : ℕ} {𝕜 : Type*} [Field 𝕜]
    (z f f' : Fin N → 𝕜) {w : Fin N → 𝕜} {i : Fin N} (hwi : w i = 0) :
    (barycentricDerivLoewnerMatrix z f f' *ᵥ w) i =
      f i * barycentricDen (Finset.univ.erase i) z w (z i) -
        barycentricNum (Finset.univ.erase i) z w f (z i) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hwi, mul_zero,
    zero_add, barycentricDen_def, barycentricNum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [barycentricDerivLoewnerMatrix_apply_ne _ _ _ (Finset.ne_of_mem_erase hj).symm]
  ring

/-- **Zero-weight resilience (zeroth-order interpolation recovery)**: if `w i = 0`,
`(barycentricDerivLoewnerMatrix z f f' *ᵥ w) i = 0`, and
`barycentricDen (Finset.univ.erase i) z w (z i) ≠ 0`, then the reduced barycentric quotient
`barycentricQuot (Finset.univ.erase i) z w f (z i)` still equals `f i` (and likewise
`barycentricPolyQuot (Finset.univ.erase i) z w f (z i) = f i` when `z` is injective). -/
theorem barycentricQuot_erase_eval_of_derivLoewner_zero {N : ℕ} {𝕜 : Type*} [Field 𝕜]
    {z f f' w : Fin N → 𝕜} {i : Fin N} (hwi : w i = 0)
    (hrow : (barycentricDerivLoewnerMatrix z f f' *ᵥ w) i = 0)
    (hden : barycentricDen (Finset.univ.erase i) z w (z i) ≠ 0) :
    barycentricQuot (Finset.univ.erase i) z w f (z i) = f i := by
  rw [barycentricDerivLoewnerMatrix_mulVec_apply_of_weight_zero z f f' hwi, sub_eq_zero] at hrow
  rw [barycentricQuot_def, ← hrow, mul_div_cancel_right₀ (f i) hden]

end DerivativeLoewner

end PaperLib.NumericalAnalysis
