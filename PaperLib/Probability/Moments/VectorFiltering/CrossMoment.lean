module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Sqrt

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse

/-!
# Cross-Moment Calculus and Matrix Operators on Vector `L²` Spaces

This module develops the cross-moment matrix calculus, induced matrix operators, Frobenius
inner-product transfer identities, matrix Cauchy–Schwarz inequality, positive semidefiniteness of
auto-moment matrices, unconditional Moore–Penrose normal equations, positive-semidefinite
square-root pseudoinverse identities, and empirical finite-sample probability realizations on
`MeasureTheory.Lp (EuclideanSpace ℝ m) 2 μ`.

## Main declarations

All public declarations live in `namespace PaperLib.ProbabilityTheory`:

- `crossMoment`: cross-moment matrix `E_{xy} ∈ Matrix m n ℝ` with entries `∫ ω, x ω i * y ω j ∂μ`.
- `applyMatrixLp`: bounded linear operator `L²(μ, ℝ^n) →L[ℝ] L²(μ, ℝ^m)` induced by pointwise
  matrix multiplication `y(ω) ↦ M *ᵥ y(ω)`.
- `inner_applyMatrixLp_eq_frobenius_inner`, `norm_sq_applyMatrixLp`: transfer of `L²` inner
  products and squared norms to Frobenius inner products and norms with
  `CFC.sqrt (crossMoment μ y y)`.
- `posSemidef_crossMoment_self`, `frobenius_norm_sq_crossMoment_le`: positive semidefiniteness of
  auto-moment matrices and the matrix Cauchy–Schwarz bound `‖E_{xy}‖_F^2 ≤ ‖x‖_{L²}^2 * ‖y‖_{L²}^2`.
- `crossMoment_mul_one_sub_mul_pinv`, `crossMoment_mul_pinv_mul_self`,
  `pinv_cfc_sqrt_eq_pinv_mul_sqrt`, `crossMoment_mul_pinv_sqrt_mul_sqrt`: unconditional normal
  equations via Albert's generalized Schur complement and square-root pseudoinverse identities.
- `empiricalMeasure`, `sampleSignalLp`, `crossMoment_sampleSignalLp`, `norm_sq_sampleSignalLp`:
  empirical sample realization on `Fin N` (accompanied by a private non-vacuity witness).

## References

* Anatoli Torokhti, *Interpolation Estimator for Infinite Sets of Random Vectors*,
  arXiv:2111.02141 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace PaperLib.ProbabilityTheory

local instance instNonUnitalCFCMatrixReal (n : Type*) [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint := by
  classical
  infer_instance

/-! ### Square-root Moore–Penrose pseudoinverse identities -/

section SqrtPinv

variable {n : Type*} [Fintype n]

/-- For a Hermitian real matrix `A`, `Matrix.hermitianPseudoInverse A` coincides with
`Matrix.pinv A`. -/
theorem hermitianPseudoInverse_eq_pinv [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Matrix.hermitianPseudoInverse A = A.pinv :=
  (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨Matrix.mul_hermitianPseudoInverse_mul hA, Matrix.hermitianPseudoInverse_mul_self_mul A,
      Matrix.isHermitian_mul_hermitianPseudoInverse A,
      Matrix.isHermitian_hermitianPseudoInverse_mul A⟩).symm

/-- For a positive-semidefinite real matrix `S`, `(CFC.sqrt S).pinv = S.pinv * CFC.sqrt S`. -/
theorem pinv_cfc_sqrt_eq_pinv_mul_sqrt {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (CFC.sqrt S).pinv = S.pinv * CFC.sqrt S := by
  classical
  let R : Matrix n n ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hcomm : Commute R S.pinv := by
    rw [← hermitianPseudoInverse_eq_pinv hS.isHermitian]
    simpa only [R, Matrix.hermitianPseudoInverse_def, Matrix.cfc_sqrt_eq_cfc_real_sqrt hS] using
      cfc_commute_cfc Real.sqrt (fun x : ℝ ↦ x⁻¹) S
  have hrproj : R * Matrix.hermitianPseudoInverse R = S * S.pinv := by
    rw [← Matrix.hermitianRangeProj_def, Matrix.hermitianRangeProj_cfc_sqrt hS,
      Matrix.hermitianRangeProj_def, hermitianPseudoInverse_eq_pinv hS.isHermitian]
  have hSR : S.pinv * S * R = R := by
    calc S.pinv * S * R
        = S * S.pinv * R := by
            rw [← hermitianPseudoInverse_eq_pinv hS.isHermitian,
              (Matrix.commute_hermitianPseudoInverse S).eq]
      _ = R * Matrix.hermitianPseudoInverse R * R := by rw [hrproj]
      _ = R := Matrix.mul_hermitianPseudoInverse_mul hR_herm
  have hRSR : R * (S.pinv * R) = S.pinv * S := by
    calc R * (S.pinv * R)
        = (R * S.pinv) * R := (Matrix.mul_assoc R S.pinv R).symm
      _ = (S.pinv * R) * R := by rw [hcomm.eq]
      _ = S.pinv * (R * R) := Matrix.mul_assoc S.pinv R R
      _ = S.pinv * S := by rw [hRR]
  have hSRR : (S.pinv * R) * R = S.pinv * S := by
    rw [Matrix.mul_assoc, hRR]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hRSR, hSR]
  · calc (S.pinv * R) * R * (S.pinv * R)
        = (S.pinv * S) * (S.pinv * R) := by rw [hSRR]
      _ = (S.pinv * S * S.pinv) * R := by simp only [Matrix.mul_assoc]
      _ = S.pinv * R := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hRSR]; exact Matrix.isHermitian_pinv_mul S
  · rw [hSRR]; exact Matrix.isHermitian_pinv_mul S

/-- For a positive-semidefinite real matrix `S`, `(CFC.sqrt S).pinv = CFC.sqrt S * S.pinv`. -/
theorem pinv_cfc_sqrt_eq_sqrt_mul_pinv {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (CFC.sqrt S).pinv = CFC.sqrt S * S.pinv := by
  classical
  have hcomm : Commute (CFC.sqrt S) S.pinv := by
    rw [← hermitianPseudoInverse_eq_pinv hS.isHermitian]
    simpa only [Matrix.hermitianPseudoInverse_def, Matrix.cfc_sqrt_eq_cfc_real_sqrt hS] using
      cfc_commute_cfc Real.sqrt (fun x : ℝ ↦ x⁻¹) S
  rw [pinv_cfc_sqrt_eq_pinv_mul_sqrt hS, hcomm.eq]

/-- For a positive-semidefinite real matrix `S`,
`CFC.sqrt S * (CFC.sqrt S).pinv = S * S.pinv`. -/
theorem cfc_sqrt_mul_pinv_cfc_sqrt {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S).pinv = S * S.pinv := by
  rw [pinv_cfc_sqrt_eq_sqrt_mul_pinv hS, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- For a positive-semidefinite real matrix `S`,
`(CFC.sqrt S).pinv * CFC.sqrt S = S.pinv * S`. -/
theorem pinv_cfc_sqrt_mul_cfc_sqrt {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (CFC.sqrt S).pinv * CFC.sqrt S = S.pinv * S := by
  rw [pinv_cfc_sqrt_eq_pinv_mul_sqrt hS, Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- For a positive-semidefinite real matrix `S`, `(1 - S * S.pinv) * CFC.sqrt S = 0`. -/
theorem one_sub_mul_pinv_mul_cfc_sqrt [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (1 - S * S.pinv) * CFC.sqrt S = 0 := by
  rw [← cfc_sqrt_mul_pinv_cfc_sqrt hS, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_pinv_mul_self (CFC.sqrt S), sub_self]

/-- For a positive-semidefinite real matrix `S`, `CFC.sqrt S * (1 - S * S.pinv) = 0`. -/
theorem cfc_sqrt_mul_one_sub_mul_pinv [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * (1 - S * S.pinv) = 0 := by
  have hcomm : S * S.pinv = S.pinv * S := by
    rw [← hermitianPseudoInverse_eq_pinv hS.isHermitian]
    exact (Matrix.commute_hermitianPseudoInverse S).eq
  rw [hcomm, ← pinv_cfc_sqrt_mul_cfc_sqrt hS, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_pinv_mul_self (CFC.sqrt S), sub_self]

end SqrtPinv

/-! ### Cross-moment matrices and matrix operators on vector `L²` spaces -/

section CrossMomentCore

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private def coordCLM (m : Type*) (i : m) : EuclideanSpace ℝ m →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma memLp_coord {m : Type*} [Fintype m]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (i : m) :
    MemLp (fun ω ↦ x ω i) 2 μ := by
  have hmem := Lp.memLp ((coordCLM m i).compLpL 2 μ x)
  have hae : (fun ω ↦ ((coordCLM m i).compLpL 2 μ x) ω) =ᵐ[μ] (fun ω ↦ x ω i) := by
    filter_upwards [(coordCLM m i).coeFn_compLpL x] with ω hω
    simpa [coordCLM] using hω
  exact hmem.ae_eq hae

private lemma integrable_coord_mul {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) (i : m) (j : n) :
    Integrable (fun ω ↦ x ω i * y ω j) μ :=
  (memLp_coord μ x i).integrable_mul (memLp_coord μ y j)

private lemma integrable_sum_of {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ r ∈ s, Integrable (f r) μ) :
    Integrable (fun ω ↦ ∑ r ∈ s, f r ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma integral_sum_of {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ r ∈ s, Integrable (f r) μ) :
    ∫ ω, (∑ r ∈ s, f r ω) ∂μ = ∑ r ∈ s, ∫ ω, f r ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_of μ s f fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)),
        ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)]

/-- The cross-moment matrix `E_{xy} ∈ Matrix m n ℝ` of two square-integrable random vectors
`x : Lp (EuclideanSpace ℝ m) 2 μ` and `y : Lp (EuclideanSpace ℝ n) 2 μ`, with entries
`∫ ω, x ω i * y ω j ∂μ`. -/
@[expose]
def crossMoment {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ∫ ω, x ω i * y ω j ∂μ

/-- Definitional entry formula for `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_def {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x y = Matrix.of fun i j ↦ ∫ ω, x ω i * y ω j ∂μ := rfl

/-- Entry evaluation for `PaperLib.ProbabilityTheory.crossMoment`. -/
@[simp, grind =]
theorem crossMoment_apply {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) (i : m) (j : n) :
    crossMoment μ x y i j = ∫ ω, x ω i * y ω j ∂μ := rfl

/-- Bounded linear operator on vector `L²` spaces induced by pointwise multiplication by a
matrix `M : Matrix m n ℝ`. -/
@[expose]
def applyMatrixLp {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ m) 2 μ :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (WithLp.equiv 2 (m → ℝ)).symm (fun i ↦ ∑ j, M i j * v j)
      map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }).compLpL 2 μ

/-- Definitional characterization of `PaperLib.ProbabilityTheory.applyMatrixLp`. -/
theorem applyMatrixLp_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    applyMatrixLp μ M = (LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (WithLp.equiv 2 (m → ℝ)).symm (fun i ↦ ∑ j, M i j * v j)
        map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }).compLpL 2 μ := rfl

/-- Pointwise almost-everywhere action of `PaperLib.ProbabilityTheory.applyMatrixLp`. -/
theorem applyMatrixLp_apply_ae {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ i, (applyMatrixLp μ M y) ω i = ∑ j, M i j * y ω j := by
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (WithLp.equiv 2 (m → ℝ)).symm (fun i ↦ ∑ j, M i j * v j)
      map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }
  filter_upwards [L.coeFn_compLpL y] with ω hω i
  change (L.compLpL 2 μ y) ω i = ∑ j, M i j * y ω j
  rw [hω]
  rfl

/-- Transpose symmetry `(crossMoment μ x y)ᵀ = crossMoment μ y x`. -/
theorem crossMoment_transpose {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    (crossMoment μ x y)ᵀ = crossMoment μ y x := by
  ext j i
  simp only [Matrix.transpose_apply, crossMoment_apply, mul_comm]

/-- Left zero law for `PaperLib.ProbabilityTheory.crossMoment`. -/
@[simp]
theorem crossMoment_zero_left {m n : Type*} [Fintype m] [Fintype n]
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ (0 : Lp (EuclideanSpace ℝ m) 2 μ) y = 0 := by
  ext i j
  simp only [crossMoment_apply, Matrix.zero_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ m) 2 μ] with ω hω
  rw [hω]
  simp

/-- Right zero law for `PaperLib.ProbabilityTheory.crossMoment`. -/
@[simp]
theorem crossMoment_zero_right {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) :
    crossMoment μ x (0 : Lp (EuclideanSpace ℝ n) 2 μ) = 0 := by
  rw [← Matrix.transpose_transpose (crossMoment μ x 0), crossMoment_transpose,
    crossMoment_zero_left, Matrix.transpose_zero]

/-- Left additivity of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_add_left {m n : Type*} [Fintype m] [Fintype n]
    (x₁ x₂ : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ (x₁ + x₂) y = crossMoment μ x₁ y + crossMoment μ x₂ y := by
  ext i j
  simp only [crossMoment_apply, Matrix.add_apply]
  rw [← integral_add (integrable_coord_mul μ x₁ y i j) (integrable_coord_mul μ x₂ y i j)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add x₁ x₂] with ω hω
  rw [hω]
  simp [add_mul]

/-- Right additivity of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_add_right {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y₁ y₂ : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x (y₁ + y₂) = crossMoment μ x y₁ + crossMoment μ x y₂ := by
  rw [← Matrix.transpose_transpose (crossMoment μ x (y₁ + y₂)), crossMoment_transpose,
    crossMoment_add_left, Matrix.transpose_add, crossMoment_transpose, crossMoment_transpose]

/-- Left negation of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_neg_left {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ (-x) y = -crossMoment μ x y := by
  ext i j
  simp only [crossMoment_apply, Matrix.neg_apply, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg x] with ω hω
  rw [hω]
  simp

/-- Right negation of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_neg_right {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x (-y) = -crossMoment μ x y := by
  rw [← Matrix.transpose_transpose (crossMoment μ x (-y)), crossMoment_transpose,
    crossMoment_neg_left, Matrix.transpose_neg, crossMoment_transpose]

/-- Left subtraction of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_sub_left {m n : Type*} [Fintype m] [Fintype n]
    (x₁ x₂ : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ (x₁ - x₂) y = crossMoment μ x₁ y - crossMoment μ x₂ y := by
  rw [sub_eq_add_neg, crossMoment_add_left, crossMoment_neg_left, ← sub_eq_add_neg]

/-- Right subtraction of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_sub_right {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y₁ y₂ : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x (y₁ - y₂) = crossMoment μ x y₁ - crossMoment μ x y₂ := by
  rw [sub_eq_add_neg, crossMoment_add_right, crossMoment_neg_right, ← sub_eq_add_neg]

/-- Left scalar multiplication of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ (c • x) y = c • crossMoment μ x y := by
  ext i j
  simp only [crossMoment_apply, Matrix.smul_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c x] with ω hω
  rw [hω]
  simp [mul_assoc]

/-- Right scalar multiplication of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x (c • y) = c • crossMoment μ x y := by
  rw [← Matrix.transpose_transpose (crossMoment μ x (c • y)), crossMoment_transpose,
    crossMoment_smul_left, Matrix.transpose_smul, crossMoment_transpose]

/-- Left finite-sum linearity of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_sum_left {ι m n : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (x : ι → Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ (∑ k ∈ s, x k) y = ∑ k ∈ s, crossMoment μ (x k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, crossMoment_add_left, ih]

/-- Right finite-sum linearity of `PaperLib.ProbabilityTheory.crossMoment`. -/
theorem crossMoment_sum_right {ι m n : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : ι → Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x (∑ k ∈ s, y k) = ∑ k ∈ s, crossMoment μ x (y k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, crossMoment_add_right, ih]

/-- Zero matrix operator vanishes in `L²`. -/
@[simp]
theorem applyMatrixLp_zero {m n : Type*} [Fintype m] [Fintype n] :
    applyMatrixLp μ (0 : Matrix m n ℝ) = 0 := by
  refine ContinuousLinearMap.ext fun y ↦ Lp.ext_iff.mpr ?_
  filter_upwards [applyMatrixLp_apply_ae μ (0 : Matrix m n ℝ) y,
    Lp.coeFn_zero (EuclideanSpace ℝ m) 2 μ] with ω hω hz
  ext i
  simp only [zero_apply]
  rw [hz]
  simp [hω i]

/-- Identity matrix operator acts as the identity on `L²`. -/
@[simp]
theorem applyMatrixLp_one {n : Type*} [Fintype n] [DecidableEq n]
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    applyMatrixLp μ (1 : Matrix n n ℝ) y = y := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [applyMatrixLp_apply_ae μ (1 : Matrix n n ℝ) y] with ω hω
  ext i
  simp [hω i, Matrix.one_apply]

/-- Additivity of `PaperLib.ProbabilityTheory.applyMatrixLp` in the matrix argument. -/
theorem applyMatrixLp_add {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    applyMatrixLp μ (A + B) y = applyMatrixLp μ A y + applyMatrixLp μ B y := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [applyMatrixLp_apply_ae μ (A + B) y, applyMatrixLp_apply_ae μ A y,
    applyMatrixLp_apply_ae μ B y,
    Lp.coeFn_add (applyMatrixLp μ A y) (applyMatrixLp μ B y)] with ω hAB hA hB hadd
  ext i
  have hadd' : (applyMatrixLp μ A y + applyMatrixLp μ B y) ω i =
      (applyMatrixLp μ A y) ω i + (applyMatrixLp μ B y) ω i :=
    congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hadd
  rw [hadd', hAB i, hA i, hB i]
  simp [add_mul, Finset.sum_add_distrib]

/-- Negation of `PaperLib.ProbabilityTheory.applyMatrixLp` in the matrix argument. -/
theorem applyMatrixLp_neg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    applyMatrixLp μ (-A) y = -applyMatrixLp μ A y := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [applyMatrixLp_apply_ae μ (-A) y, applyMatrixLp_apply_ae μ A y,
    Lp.coeFn_neg (applyMatrixLp μ A y)] with ω hnA hA hneg
  ext i
  have hneg' : (-applyMatrixLp μ A y) ω i = -(applyMatrixLp μ A y) ω i :=
    congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hneg
  rw [hneg', hnA i, hA i]
  simp

/-- Subtraction of `PaperLib.ProbabilityTheory.applyMatrixLp` in the matrix argument. -/
theorem applyMatrixLp_sub {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    applyMatrixLp μ (A - B) y = applyMatrixLp μ A y - applyMatrixLp μ B y := by
  rw [sub_eq_add_neg, applyMatrixLp_add, applyMatrixLp_neg, ← sub_eq_add_neg]

/-- Scalar multiplication of `PaperLib.ProbabilityTheory.applyMatrixLp` in the matrix argument. -/
theorem applyMatrixLp_smul {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A : Matrix m n ℝ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    applyMatrixLp μ (c • A) y = c • applyMatrixLp μ A y := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [applyMatrixLp_apply_ae μ (c • A) y, applyMatrixLp_apply_ae μ A y,
    Lp.coeFn_smul c (applyMatrixLp μ A y)] with ω hcA hA hsmul
  ext i
  have hsmul' : (c • applyMatrixLp μ A y) ω i = c * (applyMatrixLp μ A y) ω i :=
    congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hsmul
  rw [hsmul', hcA i, hA i]
  simp [mul_assoc, Finset.mul_sum]

/-- Multiplicative composition law:
`applyMatrixLp μ (A * B) y = applyMatrixLp μ A (applyMatrixLp μ B y)`. -/
theorem applyMatrixLp_mul {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    (A : Matrix k m ℝ) (B : Matrix m n ℝ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    applyMatrixLp μ (A * B) y = applyMatrixLp μ A (applyMatrixLp μ B y) := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [applyMatrixLp_apply_ae μ (A * B) y,
    applyMatrixLp_apply_ae μ A (applyMatrixLp μ B y),
    applyMatrixLp_apply_ae μ B y] with ω hAB hA hB
  ext i
  rw [hAB i, hA i]
  simp only [Matrix.mul_apply, hB, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Left matrix multiplication pulls out of `PaperLib.ProbabilityTheory.crossMoment`:
`crossMoment μ (applyMatrixLp μ A x) y = A * crossMoment μ x y`. -/
@[simp]
theorem crossMoment_applyMatrixLp_left {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    (A : Matrix k m ℝ) (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ (applyMatrixLp μ A x) y = A * crossMoment μ x y := by
  ext i j
  simp only [crossMoment_apply, Matrix.mul_apply, ← integral_const_mul]
  rw [← integral_sum_of μ Finset.univ (fun r ω ↦ A i r * (x ω r * y ω j))
    (fun r _ ↦ (integrable_coord_mul μ x y r j).const_mul (A i r))]
  refine integral_congr_ae ?_
  filter_upwards [applyMatrixLp_apply_ae μ A x] with ω hω
  rw [hω i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _

/-- Right matrix multiplication pulls out transposed on the right of
`PaperLib.ProbabilityTheory.crossMoment`:
`crossMoment μ x (applyMatrixLp μ B y) = crossMoment μ x y * Bᵀ`. -/
@[simp]
theorem crossMoment_applyMatrixLp_right {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (B : Matrix k n ℝ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x (applyMatrixLp μ B y) = crossMoment μ x y * Bᵀ := by
  rw [← Matrix.transpose_transpose (crossMoment μ x (applyMatrixLp μ B y)),
    crossMoment_transpose, crossMoment_applyMatrixLp_left, Matrix.transpose_mul,
    crossMoment_transpose]

/-- Inner product transfer identity:
`⟪applyMatrixLp μ A y, x⟫_ℝ = ⟪A, crossMoment μ x y⟫_ℝ` under the Frobenius inner product. -/
theorem inner_applyMatrixLp_eq_frobenius_inner {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    ⟪applyMatrixLp μ A y, x⟫_ℝ = ⟪A, crossMoment μ x y⟫_ℝ := by
  rw [L2.inner_def, Matrix.frobenius_real_inner_eq_sum_mul]
  have hint : ∀ i ∈ (Finset.univ : Finset m),
      Integrable (fun ω ↦ (∑ j, A i j * y ω j) * x ω i) μ :=
    fun i _ ↦ by
      simpa only [Finset.sum_mul] using integrable_sum_of μ Finset.univ
        (fun j ω ↦ A i j * y ω j * x ω i) fun j _ ↦ by
          have h := (integrable_coord_mul μ x y i j).const_mul (A i j)
          simpa only [mul_assoc, mul_comm (x _ i)] using h
  have hswap : ∑ i, ∑ j, A i j * crossMoment μ x y i j =
      ∫ ω, ∑ i, (∑ j, A i j * y ω j) * x ω i ∂μ := by
    rw [integral_sum_of μ Finset.univ (fun i ω ↦ (∑ j, A i j * y ω j) * x ω i) hint]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [crossMoment_apply, ← integral_const_mul]
    rw [← integral_sum_of μ Finset.univ (fun j ω ↦ A i j * (x ω i * y ω j))
      (fun j _ ↦ (integrable_coord_mul μ x y i j).const_mul (A i j))]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hswap]
  refine integral_congr_ae ?_
  filter_upwards [applyMatrixLp_apply_ae μ A y] with ω hω
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hω i, mul_comm (x ω i)]

/-- Inner product between two matrix-transformed `L²` vectors in terms of the cross-moment
matrix: `⟪applyMatrixLp μ A x, applyMatrixLp μ B y⟫_ℝ = (A * crossMoment μ x y * Bᵀ).trace`. -/
theorem inner_applyMatrixLp_applyMatrixLp {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    (A : Matrix k n ℝ) (B : Matrix k m ℝ)
    (x : Lp (EuclideanSpace ℝ n) 2 μ) (y : Lp (EuclideanSpace ℝ m) 2 μ) :
    ⟪applyMatrixLp μ A x, applyMatrixLp μ B y⟫_ℝ = (A * crossMoment μ x y * Bᵀ).trace := by
  rw [inner_applyMatrixLp_eq_frobenius_inner, crossMoment_applyMatrixLp_left,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← crossMoment_transpose μ x y, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- The squared `L²` norm of `x` equals the trace of its auto-moment matrix `crossMoment μ x x`. -/
theorem norm_sq_eq_trace_crossMoment {m : Type*} [Fintype m]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) :
    ‖x‖ ^ 2 = (crossMoment μ x x).trace := by
  classical
  have h := inner_applyMatrixLp_applyMatrixLp μ (1 : Matrix m m ℝ) (1 : Matrix m m ℝ) x x
  rw [applyMatrixLp_one, real_inner_self_eq_norm_sq, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one] at h
  exact h

/-- The auto-moment matrix `crossMoment μ y y` is symmetric. -/
theorem isSymm_crossMoment_self {n : Type*} [Fintype n]
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    (crossMoment μ y y).IsSymm :=
  crossMoment_transpose μ y y

/-- The auto-moment matrix `crossMoment μ y y` is positive semidefinite. -/
theorem posSemidef_crossMoment_self {n : Type*} [Fintype n]
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    (crossMoment μ y y).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_crossMoment_self μ y)) fun v ↦ ?_
  have hint : ∀ i ∈ (Finset.univ : Finset n),
      Integrable (fun ω ↦ v i * ∑ j, v j * (y ω i * y ω j)) μ :=
    fun i _ ↦ (integrable_sum_of μ Finset.univ _ fun j _ ↦
      (integrable_coord_mul μ y y i j).const_mul (v j)).const_mul (v i)
  have heq : dotProduct (star v) (Matrix.mulVec (crossMoment μ y y) v) =
      ∫ ω, (∑ i, v i * y ω i) ^ 2 ∂μ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, crossMoment_apply]
    have hsum : ∑ i, v i * ∑ j, (∫ ω, y ω i * y ω j ∂μ) * v j =
        ∫ ω, ∑ i, v i * ∑ j, v j * (y ω i * y ω j) ∂μ := by
      rw [integral_sum_of μ Finset.univ (fun i ω ↦ v i * ∑ j, v j * (y ω i * y ω j)) hint]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← integral_mul_const]
      rw [← integral_sum_of μ Finset.univ (fun j ω ↦ y ω i * y ω j * v j)
        (fun j _ ↦ (integrable_coord_mul μ y y i j).mul_const (v j)), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- The squared `L²` norm of `x` equals the squared Frobenius norm of
`CFC.sqrt (crossMoment μ x x)`. -/
theorem norm_sq_eq_frobenius_norm_sq_sqrt {m : Type*} [Fintype m]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) :
    ‖x‖ ^ 2 = ‖CFC.sqrt (crossMoment μ x x)‖ ^ 2 := by
  classical
  have hS := posSemidef_crossMoment_self μ x
  rw [norm_sq_eq_trace_crossMoment, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.trace_mul_comm, hS.sqrt_mul_transpose_sqrt]

/-- Squared `L²` norm of a matrix-transformed random vector in terms of the Frobenius norm:
`‖applyMatrixLp μ A y‖ ^ 2 = ‖A * CFC.sqrt (crossMoment μ y y)‖ ^ 2`. -/
theorem norm_sq_applyMatrixLp {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    ‖applyMatrixLp μ A y‖ ^ 2 = ‖A * CFC.sqrt (crossMoment μ y y)‖ ^ 2 := by
  classical
  have hS := posSemidef_crossMoment_self μ y
  rw [← real_inner_self_eq_norm_sq, inner_applyMatrixLp_applyMatrixLp,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.trace_mul_comm ((CFC.sqrt (crossMoment μ y y))ᵀ * Aᵀ),
    ← Matrix.mul_assoc (A * CFC.sqrt (crossMoment μ y y)),
    Matrix.mul_assoc A (CFC.sqrt (crossMoment μ y y)), hS.sqrt_mul_transpose_sqrt]

private lemma sum_coord_sq_eq_norm_sq {k : Type*} [Fintype k]
    (z : Lp (EuclideanSpace ℝ k) 2 μ) :
    ∑ i, ∫ ω, (z ω i) ^ 2 ∂μ = ‖z‖ ^ 2 := by
  rw [← integral_sum_of μ Finset.univ (fun i ω ↦ (z ω i) ^ 2)
    (fun i _ ↦ by simpa only [sq] using integrable_coord_mul μ z z i i),
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq]

/-- Matrix Cauchy–Schwarz inequality for cross-moment matrices:
`‖crossMoment μ x y‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2`. -/
theorem frobenius_norm_sq_crossMoment_le {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    ‖crossMoment μ x y‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hnorm : ‖crossMoment μ x y‖ ^ 2 = ∑ i, ∑ j, (∫ ω, x ω i * y ω j ∂μ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [crossMoment_apply, sq]
  have hcs : ∀ i j, (∫ ω, x ω i * y ω j ∂μ) ^ 2 ≤
      (∫ ω, (x ω i) ^ 2 ∂μ) * (∫ ω, (y ω j) ^ 2 ∂μ) := by
    intro i j
    let xi : Lp ℝ 2 μ := (coordCLM m i).compLpL 2 μ x
    let yj : Lp ℝ 2 μ := (coordCLM n j).compLpL 2 μ y
    have h1 : ∫ ω, x ω i * y ω j ∂μ = ⟪xi, yj⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(coordCLM m i).coeFn_compLpL x,
        (coordCLM n j).coeFn_compLpL y] with ω hω1 hω2
      have h1' : xi ω = x ω i := hω1
      have h2' : yj ω = y ω j := hω2
      rw [h1', h2']
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : ∫ ω, (x ω i) ^ 2 ∂μ = ‖xi‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(coordCLM m i).coeFn_compLpL x] with ω hω
      have h1' : xi ω = x ω i := hω
      rw [h1']
      simp only [RCLike.inner_apply, conj_trivial, sq]
    have h3 : ∫ ω, (y ω j) ^ 2 ∂μ = ‖yj‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(coordCLM n j).coeFn_compLpL y] with ω hω
      have h2' : yj ω = y ω j := hω
      rw [h2']
      simp only [RCLike.inner_apply, conj_trivial, sq]
    rw [h1, h2, h3, sq, ← real_inner_self_eq_norm_sq xi, ← real_inner_self_eq_norm_sq yj]
    exact real_inner_mul_inner_self_le xi yj
  rw [hnorm, ← sum_coord_sq_eq_norm_sq μ x, ← sum_coord_sq_eq_norm_sq μ y, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hcs i j

/-- Joint continuity of `PaperLib.ProbabilityTheory.crossMoment` on `L² × L²`. -/
theorem continuous_crossMoment {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (fun p : Lp (EuclideanSpace ℝ m) 2 μ × Lp (EuclideanSpace ℝ n) 2 μ ↦
      crossMoment μ p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun p : Lp (EuclideanSpace ℝ m) 2 μ × Lp (EuclideanSpace ℝ n) 2 μ ↦
      crossMoment μ p.1 p.2 i j) =
      fun p ↦ ⟪(coordCLM m i).compLpL 2 μ p.1, (coordCLM n j).compLpL 2 μ p.2⟫_ℝ := by
    ext ⟨x, y⟩
    rw [crossMoment_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(coordCLM m i).coeFn_compLpL x,
      (coordCLM n j).coeFn_compLpL y] with ω hω1 hω2
    have h1 : ((coordCLM m i).compLpL (2 : ℝ≥0∞) μ x) ω = x ω i := hω1
    have h2 : ((coordCLM n j).compLpL (2 : ℝ≥0∞) μ y) ω = y ω j := hω2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq]
  exact Continuous.inner (((coordCLM m i).compLpL 2 μ).continuous.comp continuous_fst)
    (((coordCLM n j).compLpL 2 μ).continuous.comp continuous_snd)

private def sumInlCLM (m n : Type*) [Fintype m] [Fintype n] :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ (m ⊕ n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (WithLp.equiv 2 (m ⊕ n → ℝ)).symm (Sum.elim v 0)
      map_add' := fun u v ↦ by ext x; cases x <;> simp
      map_smul' := fun c v ↦ by ext x; cases x <;> simp }

private def sumInrCLM (m n : Type*) [Fintype m] [Fintype n] :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ (m ⊕ n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (WithLp.equiv 2 (m ⊕ n → ℝ)).symm (Sum.elim 0 w)
      map_add' := fun u w ↦ by ext x; cases x <;> simp
      map_smul' := fun c w ↦ by ext x; cases x <;> simp }

/-- Unconditional orthogonal-projection annihilation for cross-moment matrices:
`crossMoment μ x y * (1 - crossMoment μ y y * (crossMoment μ y y).pinv) = 0`. -/
theorem crossMoment_mul_one_sub_mul_pinv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x y * (1 - crossMoment μ y y * (crossMoment μ y y).pinv) = 0 := by
  let z : Lp (EuclideanSpace ℝ (m ⊕ n)) 2 μ :=
    (sumInlCLM m n).compLpL (2 : ℝ≥0∞) μ x + (sumInrCLM m n).compLpL (2 : ℝ≥0∞) μ y
  have hae : ∀ᵐ ω ∂μ, z ω = (WithLp.equiv 2 (m ⊕ n → ℝ)).symm (Sum.elim (x ω) (y ω)) := by
    filter_upwards [Lp.coeFn_add ((sumInlCLM m n).compLpL (2 : ℝ≥0∞) μ x)
        ((sumInrCLM m n).compLpL (2 : ℝ≥0∞) μ y),
      (sumInlCLM m n).coeFn_compLpL x,
      (sumInrCLM m n).coeFn_compLpL y] with ω h1 h2 h3
    ext s
    have h1' : z ω s = ((sumInlCLM m n).compLpL (2 : ℝ≥0∞) μ x) ω s +
        ((sumInrCLM m n).compLpL (2 : ℝ≥0∞) μ y) ω s :=
      congrArg (fun v : EuclideanSpace ℝ (m ⊕ n) ↦ v s) h1
    have h2' : ((sumInlCLM m n).compLpL (2 : ℝ≥0∞) μ x) ω s = sumInlCLM m n (x ω) s :=
      congrArg (fun v : EuclideanSpace ℝ (m ⊕ n) ↦ v s) h2
    have h3' : ((sumInrCLM m n).compLpL (2 : ℝ≥0∞) μ y) ω s = sumInrCLM m n (y ω) s :=
      congrArg (fun v : EuclideanSpace ℝ (m ⊕ n) ↦ v s) h3
    change z ω s = _
    rw [h1', h2', h3']
    rcases s with i | j <;> simp [sumInlCLM, sumInrCLM]
  have hblocks : crossMoment μ z z =
      Matrix.fromBlocks (crossMoment μ x x) (crossMoment μ x y)
        (crossMoment μ x y)ᵀ (crossMoment μ y y) := by
    ext s t
    rcases s with i | j <;> rcases t with i' | j'
    · simp only [crossMoment_apply, Matrix.fromBlocks_apply₁₁]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    · simp only [crossMoment_apply, Matrix.fromBlocks_apply₁₂]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    · simp only [crossMoment_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω, mul_comm]
    · simp only [crossMoment_apply, Matrix.fromBlocks_apply₂₂]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
  have hpsd : (Matrix.fromBlocks (crossMoment μ x x) (crossMoment μ x y)
      (crossMoment μ x y)ᵀ (crossMoment μ y y)).PosSemidef :=
    hblocks ▸ posSemidef_crossMoment_self μ z
  have halbert :=
    (Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp hpsd).2.1
  rwa [hermitianPseudoInverse_eq_pinv
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_crossMoment_self μ y))] at halbert

/-- Unconditional Moore–Penrose normal equation for cross-moment matrices:
`crossMoment μ x y * (crossMoment μ y y).pinv * crossMoment μ y y = crossMoment μ x y`. -/
theorem crossMoment_mul_pinv_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x y * (crossMoment μ y y).pinv * crossMoment μ y y = crossMoment μ x y := by
  classical
  have h := crossMoment_mul_one_sub_mul_pinv μ x y
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
  have hcomm : (crossMoment μ y y).pinv * crossMoment μ y y =
      crossMoment μ y y * (crossMoment μ y y).pinv := by
    rw [← hermitianPseudoInverse_eq_pinv
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_crossMoment_self μ y))]
    exact (Matrix.commute_hermitianPseudoInverse (crossMoment μ y y)).symm.eq
  rw [Matrix.mul_assoc, hcomm, ← h]

/-- Unconditional Moore–Penrose normal equation against the auto-moment square root:
`crossMoment μ x y * (CFC.sqrt (crossMoment μ y y)).pinv * CFC.sqrt (crossMoment μ y y) =
crossMoment μ x y`. -/
theorem crossMoment_mul_pinv_sqrt_mul_sqrt {m n : Type*} [Fintype m] [Fintype n]
    (x : Lp (EuclideanSpace ℝ m) 2 μ) (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMoment μ x y * (CFC.sqrt (crossMoment μ y y)).pinv * CFC.sqrt (crossMoment μ y y) =
      crossMoment μ x y := by
  rw [Matrix.mul_assoc, pinv_cfc_sqrt_mul_cfc_sqrt (posSemidef_crossMoment_self μ y),
    ← Matrix.mul_assoc, crossMoment_mul_pinv_mul_self]

end CrossMomentCore

/-! ### Empirical finite-sample measure realization and non-vacuity witness -/

section EmpiricalSample

/-- Uniform empirical probability measure `(N : ℝ≥0∞)⁻¹ • Measure.count` on `Fin N`. -/
@[expose]
def empiricalMeasure (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional characterization of `PaperLib.ProbabilityTheory.empiricalMeasure`. -/
theorem empiricalMeasure_def (N : ℕ) :
    empiricalMeasure N = (N : ℝ≥0∞)⁻¹ • Measure.count := rfl

/-- `empiricalMeasure N` is a finite measure on `Fin N` for every `N : ℕ`. -/
instance instIsFiniteMeasureEmpiricalMeasure (N : ℕ) :
    IsFiniteMeasure (empiricalMeasure N) := by
  refine ⟨?_⟩
  simp only [empiricalMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  by_cases hN : N = 0
  · subst hN; simp
  · rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N)]
    exact ENNReal.one_lt_top

/-- For `N ≥ 1`, `empiricalMeasure N` is a probability measure on `Fin N`. -/
theorem isProbabilityMeasure_empiricalMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (empiricalMeasure N) := by
  refine ⟨?_⟩
  simp only [empiricalMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)

/-- Embeds a sample matrix `X : Matrix m (Fin N) ℝ` (with `N` columns of realizations in `ℝ^m`)
into `Lp (EuclideanSpace ℝ m) 2 (empiricalMeasure N)`. -/
@[expose]
def sampleSignalLp {m : Type*} [Fintype m] {N : ℕ} (X : Matrix m (Fin N) ℝ) :
    Lp (EuclideanSpace ℝ m) 2 (empiricalMeasure N) :=
  MemLp.toLp (fun s : Fin N ↦ WithLp.toLp 2 (fun i : m ↦ X i s))
    (MemLp.of_discrete (μ := empiricalMeasure N))

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.sampleSignalLp`. -/
theorem sampleSignalLp_apply_ae {m : Type*} [Fintype m] {N : ℕ} (X : Matrix m (Fin N) ℝ) :
    ∀ᵐ s ∂(empiricalMeasure N),
      sampleSignalLp X s = WithLp.toLp 2 (fun i : m ↦ X i s) :=
  MemLp.coeFn_toLp (MemLp.of_discrete (μ := empiricalMeasure N))

/-- The cross-moment matrix of two sample matrices `X : Matrix m (Fin N) ℝ` and
`Y : Matrix n (Fin N) ℝ` under `empiricalMeasure N` equals `(N : ℝ)⁻¹ • (X * Yᵀ)`. -/
theorem crossMoment_sampleSignalLp {m n : Type*} [Fintype m] [Fintype n] {N : ℕ}
    (X : Matrix m (Fin N) ℝ) (Y : Matrix n (Fin N) ℝ) :
    crossMoment (empiricalMeasure N) (sampleSignalLp X) (sampleSignalLp Y) =
      (N : ℝ)⁻¹ • (X * Yᵀ) := by
  ext i j
  simp only [crossMoment_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hcongr : ∫ s : Fin N, sampleSignalLp X s i * sampleSignalLp Y s j ∂(empiricalMeasure N) =
      ∫ s : Fin N, X i s * Y j s ∂(empiricalMeasure N) := by
    refine integral_congr_ae ?_
    filter_upwards [sampleSignalLp_apply_ae X, sampleSignalLp_apply_ae Y] with s hXs hYs
    simp [hXs, hYs]
  rw [hcongr, empiricalMeasure, integral_smul_measure,
    integral_fintype (μ := Measure.count) Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, Finset.mul_sum]

/-- The squared `L²` norm of `sampleSignalLp X` under `empiricalMeasure N` equals
`(N : ℝ)⁻¹ * ‖X‖ ^ 2`. -/
theorem norm_sq_sampleSignalLp {m : Type*} [Fintype m] {N : ℕ}
    (X : Matrix m (Fin N) ℝ) :
    ‖sampleSignalLp X‖ ^ 2 = (N : ℝ)⁻¹ * ‖X‖ ^ 2 := by
  rw [norm_sq_eq_trace_crossMoment, crossMoment_sampleSignalLp, Matrix.trace_smul, smul_eq_mul,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]

/-- Concrete non-degenerate witness on `Fin 4` with `empiricalMeasure 4`: two correlated
zero-mean random vectors in `ℝ^2` with singular rank-1 auto-moment matrix `E_{yy} = diag(1, 0)`,
demonstrating exact normal equation satisfaction `E_{xy} E_{yy}⁺ E_{yy} = E_{xy}` despite
non-invertibility of `E_{yy}`. -/
private theorem exists_nondegenerate_crossMoment_witness :
    ∃ (x y : Lp (EuclideanSpace ℝ (Fin 2)) 2 (empiricalMeasure 4)),
      crossMoment (empiricalMeasure 4) y y ≠ 0 ∧
      (crossMoment (empiricalMeasure 4) y y).det = 0 ∧
      crossMoment (empiricalMeasure 4) x y ≠ 0 ∧
      crossMoment (empiricalMeasure 4) x y * (crossMoment (empiricalMeasure 4) y y).pinv *
        crossMoment (empiricalMeasure 4) y y = crossMoment (empiricalMeasure 4) x y := by
  let X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i s ↦
    if i = 0 then (if s.val < 2 then 1 else -1)
    else (if s.val = 0 ∨ s.val = 2 then 1 else -1)
  let Y : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i s ↦
    if i = 0 then (if s.val < 2 then 1 else -1) else 0
  let x := sampleSignalLp X
  let y := sampleSignalLp Y
  have hEyy : crossMoment (empiricalMeasure 4) y y =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    rw [crossMoment_sampleSignalLp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hExy : crossMoment (empiricalMeasure 4) x y =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    rw [crossMoment_sampleSignalLp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  refine ⟨x, y, ?_, ?_, ?_, crossMoment_mul_pinv_mul_self (empiricalMeasure 4) x y⟩
  · intro h
    have h00 := congrFun (congrFun (hEyy ▸ h) 0) 0
    simp at h00
  · simp [Matrix.det_fin_two, hEyy]
  · intro h
    have h00 := congrFun (congrFun (hExy ▸ h) 0) 0
    simp at h00

end EmpiricalSample

end PaperLib.ProbabilityTheory
