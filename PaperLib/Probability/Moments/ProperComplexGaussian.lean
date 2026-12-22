module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Quadratic Forms and Matrix Moments for Proper Complex Gaussian Measures

Building on the upstream complex covariance and Isserlis fourth-moment theorems for
`TauCeti.Probability.properComplexGaussianMeasure μ C`, this module evaluates first and second
moments of matrix quadratic forms `zᴴ A z` for arbitrary complex matrices `A` and positive
semidefinite Hermitian covariances `C`, provides `HasLaw` transfer lemmas on arbitrary measurable
spaces, and derives expectation formulas for entrywise products, bilinear forms, and fourth-order
traces of standard complex Gaussian random matrices.

## Main declarations

- **Quadratic-form moments**: `integrable_star_dotProduct_mulVec_properComplexGaussianMeasure`,
  `integral_star_dotProduct_mulVec_properComplexGaussianMeasure`,
  `integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure`,
  `integral_mul_star_dotProduct_mulVec_properComplexGaussianMeasure`.
- **`HasLaw` vector transfers**: `HasLaw.integrable_mul_conj_properComplexGaussianMeasure_zero`,
  `HasLaw.integral_mul_conj_properComplexGaussianMeasure_zero`,
  `HasLaw.integrable_mul_conj_mul_conj_properComplexGaussianMeasure_zero`,
  `HasLaw.integral_mul_conj_mul_conj_properComplexGaussianMeasure_zero`,
  `HasLaw.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure`,
  `HasLaw.integral_star_dotProduct_mulVec_properComplexGaussianMeasure`,
  `HasLaw.integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure`,
  `HasLaw.integral_mul_star_dotProduct_mulVec_properComplexGaussianMeasure`.
- **Standard complex Gaussian matrices & sharpness witnesses**:
  `HasLaw.integrable_entry_mul_conj_stdComplexGaussianMatrix`,
  `HasLaw.integral_entry_mul_conj_stdComplexGaussianMatrix`,
  `HasLaw.integrable_entry_four_stdComplexGaussianMatrix`,
  `HasLaw.integral_entry_four_stdComplexGaussianMatrix`,
  `HasLaw.integrable_conjTranspose_mul_mul_dotProduct_stdComplexGaussianMatrix`,
  `HasLaw.integral_conjTranspose_mul_mul_dotProduct_stdComplexGaussianMatrix`,
  `HasLaw.integrable_mul_mul_conjTranspose_dotProduct_stdComplexGaussianMatrix`,
  `HasLaw.integral_mul_mul_conjTranspose_dotProduct_stdComplexGaussianMatrix`,
  `HasLaw.integrable_mul_trace_stdComplexGaussianMatrix`,
  `HasLaw.integral_mul_trace_stdComplexGaussianMatrix`,
  `HasLaw.integrable_trace_four_stdComplexGaussianMatrix`,
  `HasLaw.integral_trace_four_stdComplexGaussianMatrix`,
  `integral_norm_pow_four_properComplexGaussianMeasure_finOne`,
  `integral_norm_pow_four_properComplexGaussianMeasure_ne_real`,
  `integral_sq_norm_sq_properComplexGaussianMeasure_finTwo`.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, *STAR-RIS-Assisted
  Communication Radar Coexistence: Analysis and Optimization*, arXiv:2404.16394 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Matrix TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal

namespace ProbabilityTheory

private lemma complex_integral_re {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℂ} (hf : Integrable f ν) :
    (∫ x, f x ∂ν).re = ∫ x, (f x).re ∂ν := by
  simpa only [RCLike.re_eq_complex_re] using (integral_re hf).symm

/-! ### 1. First and Second Moments of Matrix Quadratic Forms -/

private lemma star_dotProduct_mulVec_eq_sum {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    star z ⬝ᵥ (A *ᵥ z) = ∑ i, ∑ j, A i j * (z j * star (z i)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mul_star_dotProduct_mulVec_eq_sum {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (z : ι → ℂ) :
    (star z ⬝ᵥ (A *ᵥ z)) * (star z ⬝ᵥ (B *ᵥ z)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) * (z j * star (z i) * z l * star (z k)) := by
  rw [star_dotProduct_mulVec_eq_sum A z, star_dotProduct_mulVec_eq_sum B z, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

section QuadraticFormMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem integrable_mul_conj_properComplexGaussianMeasure_zero
    (C : Matrix ι ι ℂ) (i j : ι) :
    Integrable (fun z : ι → ℂ ↦ z i * star (z j)) (properComplexGaussianMeasure 0 C) := by
  simpa using integrable_mul_conj_sub_properComplexGaussianMeasure 0 C i j

private theorem integral_mul_conj_properComplexGaussianMeasure_zero
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) :
    ∫ z : ι → ℂ, z i * star (z j) ∂properComplexGaussianMeasure 0 C = C i j := by
  simpa using integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j

private theorem integrable_mul_conj_mul_conj_properComplexGaussianMeasure_zero
    (C : Matrix ι ι ℂ) (i j k l : ι) :
    Integrable (fun z : ι → ℂ ↦ z i * star (z j) * z k * star (z l))
      (properComplexGaussianMeasure 0 C) :=
  (integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) C
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ![i, k] ![j, l] 0 0).congr
    (Filter.Eventually.of_forall fun z ↦ by simp [Fin.prod_univ_two]; ring)

private theorem integral_mul_conj_mul_conj_properComplexGaussianMeasure_zero
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j k l : ι) :
    ∫ z : ι → ℂ, z i * star (z j) * z k * star (z l) ∂properComplexGaussianMeasure 0 C =
      C i j * C k l + C i l * C k j := by
  calc ∫ z : ι → ℂ, z i * star (z j) * z k * star (z l) ∂properComplexGaussianMeasure 0 C
      = ∫ z : ι → ℂ, (∏ a : Fin 2, (z (![i, k] a) - (0 : ι → ℂ) (![i, k] a))) *
          ∏ b : Fin 2, star (z (![j, l] b) - (0 : ι → ℂ) (![j, l] b))
          ∂properComplexGaussianMeasure 0 C :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          simp [Fin.prod_univ_two]; ring)
    _ = (C.submatrix ![i, k] ![j, l]).permanent :=
        integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
          (0 : ι → ℂ) hC ![i, k] ![j, l]
    _ = C i j * C k l + C i l * C k j := by
        rw [Matrix.permanent_succ_column _ 0, Fin.sum_univ_two, Matrix.submatrix_submatrix,
          Matrix.submatrix_submatrix, Matrix.permanent_eq_elem_of_subsingleton _ 0,
          Matrix.permanent_eq_elem_of_subsingleton _ 0, Matrix.submatrix_apply,
          Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
        exact congrArg (C i j * C k l + ·) (mul_comm (C k j) (C i l))

/-- Every matrix sesquilinear quadratic form `z ↦ star z ⬝ᵥ (A *ᵥ z)` is integrable under a
centered proper complex Gaussian law at all covariance parameters. -/
theorem integrable_star_dotProduct_mulVec_properComplexGaussianMeasure
    (C A : Matrix ι ι ℂ) :
    Integrable (fun z : ι → ℂ ↦ star z ⬝ᵥ (A *ᵥ z)) (properComplexGaussianMeasure 0 C) := by
  simp_rw [star_dotProduct_mulVec_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_mul_conj_properComplexGaussianMeasure_zero C j i).const_mul (A i j)

/-- For a Hermitian positive semidefinite covariance `C` and any complex matrix `A`, the mean of
the quadratic form `star z ⬝ᵥ (A *ᵥ z)` under `properComplexGaussianMeasure 0 C` is
`(A * C).trace`. -/
theorem integral_star_dotProduct_mulVec_properComplexGaussianMeasure
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (A : Matrix ι ι ℂ) :
    ∫ z, star z ⬝ᵥ (A *ᵥ z) ∂properComplexGaussianMeasure 0 C = (A * C).trace := by
  simp_rw [star_dotProduct_mulVec_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_mul_conj_properComplexGaussianMeasure_zero C j i).const_mul (A i j)]
  simp_rw [integral_finsetSum _ fun j _ ↦
      (integrable_mul_conj_properComplexGaussianMeasure_zero C j _).const_mul _,
    integral_const_mul, integral_mul_conj_properComplexGaussianMeasure_zero hC]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Products of two matrix quadratic forms `(star z ⬝ᵥ (A *ᵥ z)) * (star z ⬝ᵥ (B *ᵥ z))` are
integrable under every centered proper complex Gaussian law. -/
theorem integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure
    (C A B : Matrix ι ι ℂ) :
    Integrable (fun z : ι → ℂ ↦ (star z ⬝ᵥ (A *ᵥ z)) * (star z ⬝ᵥ (B *ᵥ z)))
      (properComplexGaussianMeasure 0 C) := by
  simp_rw [mul_star_dotProduct_mulVec_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (integrable_mul_conj_mul_conj_properComplexGaussianMeasure_zero C j i l k).const_mul
        (A i j * B k l)

/-- For a Hermitian positive semidefinite covariance `C` and arbitrary complex matrices `A` and
`B`, the second mixed moment of `star z ⬝ᵥ (A *ᵥ z)` and `star z ⬝ᵥ (B *ᵥ z)` under
`properComplexGaussianMeasure 0 C` equals
`(A * C).trace * (B * C).trace + (A * C * B * C).trace`. -/
theorem integral_mul_star_dotProduct_mulVec_properComplexGaussianMeasure
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (A B : Matrix ι ι ℂ) :
    ∫ z, (star z ⬝ᵥ (A *ᵥ z)) * (star z ⬝ᵥ (B *ᵥ z)) ∂properComplexGaussianMeasure 0 C =
      (A * C).trace * (B * C).trace + (A * C * B * C).trace := by
  have hint (i j k l : ι) :
      Integrable (fun z : ι → ℂ ↦ (A i j * B k l) * (z j * star (z i) * z l * star (z k)))
        (properComplexGaussianMeasure 0 C) :=
    (integrable_mul_conj_mul_conj_properComplexGaussianMeasure_zero C j i l k).const_mul
      (A i j * B k l)
  simp_rw [mul_star_dotProduct_mulVec_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j k l]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hint _ j k l,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint _ _ k l,
    integral_finsetSum _ fun l _ ↦ hint _ _ _ l,
    integral_const_mul, integral_mul_conj_mul_conj_properComplexGaussianMeasure_zero hC]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    have hmid : (∑ k, ∑ j, ∑ l, A i j * B k l * (C j k * C l i)) =
        ∑ k, ∑ l, ∑ j, A i j * B k l * (C j k * C l i) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    rw [hmid, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring

end QuadraticFormMoments

/-! ### 2. `HasLaw` Transfer Lemmas for Proper Complex Gaussian Vectors -/

section HasLawTransfers

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}

/-- Pairwise conjugate products `ω ↦ Z ω i * star (Z ω j)` are integrable for any random vector
with law `properComplexGaussianMeasure 0 C`. -/
theorem HasLaw.integrable_mul_conj_properComplexGaussianMeasure_zero
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i j : ι) :
    Integrable (fun ω ↦ Z ω i * star (Z ω j)) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_mul_conj_properComplexGaussianMeasure_zero C i j)

/-- For `Z` having law `properComplexGaussianMeasure 0 C` with `C.PosSemidef`, the covariance
entry `∫ ω, Z ω i * star (Z ω j) ∂P` equals `C i j`. -/
theorem HasLaw.integral_mul_conj_properComplexGaussianMeasure_zero
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef) (i j : ι) :
    ∫ ω, Z ω i * star (Z ω j) ∂P = C i j :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_mul_conj_properComplexGaussianMeasure_zero
      C i j).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_mul_conj_properComplexGaussianMeasure_zero hC i j)

/-- Four-fold mixed products `ω ↦ Z ω i * star (Z ω j) * Z ω k * star (Z ω l)` are integrable for
any random vector with law `properComplexGaussianMeasure 0 C`. -/
theorem HasLaw.integrable_mul_conj_mul_conj_properComplexGaussianMeasure_zero
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i j k l : ι) :
    Integrable (fun ω ↦ Z ω i * star (Z ω j) * Z ω k * star (Z ω l)) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_mul_conj_mul_conj_properComplexGaussianMeasure_zero C i j k l)

/-- Complex Isserlis fourth-moment formula transferred along `HasLaw`: for `Z` with law
`properComplexGaussianMeasure 0 C` (`C.PosSemidef`),
`∫ ω, Z ω i * star (Z ω j) * Z ω k * star (Z ω l) ∂P = C i j * C k l + C i l * C k j`. -/
theorem HasLaw.integral_mul_conj_mul_conj_properComplexGaussianMeasure_zero
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef) (i j k l : ι) :
    ∫ ω, Z ω i * star (Z ω j) * Z ω k * star (Z ω l) ∂P = C i j * C k l + C i l * C k j :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_mul_conj_mul_conj_properComplexGaussianMeasure_zero
      C i j k l).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_mul_conj_mul_conj_properComplexGaussianMeasure_zero hC i j k l)

/-- Quadratic forms `ω ↦ star (Z ω) ⬝ᵥ (A *ᵥ Z ω)` are integrable for any random vector with law
`properComplexGaussianMeasure 0 C`. -/
theorem HasLaw.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (A : Matrix ι ι ℂ) :
    Integrable (fun ω ↦ star (Z ω) ⬝ᵥ (A *ᵥ Z ω)) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure C A)

/-- First moment of a quadratic form transferred along `HasLaw`: for `Z` with law
`properComplexGaussianMeasure 0 C` (`C.PosSemidef`),
`∫ ω, star (Z ω) ⬝ᵥ (A *ᵥ Z ω) ∂P = (A * C).trace`. -/
theorem HasLaw.integral_star_dotProduct_mulVec_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef) (A : Matrix ι ι ℂ) :
    ∫ ω, star (Z ω) ⬝ᵥ (A *ᵥ Z ω) ∂P = (A * C).trace :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure
      C A).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_star_dotProduct_mulVec_properComplexGaussianMeasure hC A)

/-- Products of quadratic forms `ω ↦ (star (Z ω) ⬝ᵥ (A *ᵥ Z ω)) * (star (Z ω) ⬝ᵥ (B *ᵥ Z ω))`
are integrable for any random vector with law `properComplexGaussianMeasure 0 C`. -/
theorem HasLaw.integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (A B : Matrix ι ι ℂ) :
    Integrable (fun ω ↦ (star (Z ω) ⬝ᵥ (A *ᵥ Z ω)) * (star (Z ω) ⬝ᵥ (B *ᵥ Z ω))) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure C A B)

/-- Second mixed moment of two quadratic forms transferred along `HasLaw`: for `Z` with law
`properComplexGaussianMeasure 0 C` (`C.PosSemidef`),
`∫ ω, (star (Z ω) ⬝ᵥ (A *ᵥ Z ω)) * (star (Z ω) ⬝ᵥ (B *ᵥ Z ω)) ∂P` equals
`(A * C).trace * (B * C).trace + (A * C * B * C).trace`. -/
theorem HasLaw.integral_mul_star_dotProduct_mulVec_properComplexGaussianMeasure
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef) (A B : Matrix ι ι ℂ) :
    ∫ ω, (star (Z ω) ⬝ᵥ (A *ᵥ Z ω)) * (star (Z ω) ⬝ᵥ (B *ᵥ Z ω)) ∂P =
      (A * C).trace * (B * C).trace + (A * C * B * C).trace :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure
      C A B).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_mul_star_dotProduct_mulVec_properComplexGaussianMeasure hC A B)

end HasLawTransfers

/-! ### 3. Standard Complex Gaussian Random Matrix Moments and Traces -/

private def vecQuadMatrix {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  Matrix.of fun p q ↦ A p.1 q.1 * B q.2 p.2

private lemma star_dotProduct_vecQuadMatrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (M : Matrix m n ℂ) :
    star (fun p : m × n ↦ M p.1 p.2) ⬝ᵥ (vecQuadMatrix A B *ᵥ fun p ↦ M p.1 p.2) =
      (A * M * B * Mᴴ).trace := by
  simp only [dotProduct, Matrix.mulVec, vecQuadMatrix, Matrix.of_apply, Pi.star_apply,
    Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring

private lemma trace_vecQuadMatrix {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (vecQuadMatrix A B).trace = A.trace * B.trace := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag, vecQuadMatrix, Matrix.of_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

private lemma trace_vecQuadMatrix_mul {m n : Type*} [Fintype m] [Fintype n]
    (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) :
    (vecQuadMatrix A B * vecQuadMatrix C D).trace = (A * C).trace * (B * D).trace := by
  calc
    (vecQuadMatrix A B * vecQuadMatrix C D).trace
      = ∑ i₁ : m, ∑ j₂ : n, ∑ i₂ : m, ∑ j₁ : n, A i₁ i₂ * B j₁ j₂ * (C i₂ i₁ * D j₂ j₁) := by
        rw [Matrix.trace, Fintype.sum_prod_type]
        simp only [Matrix.diag, Matrix.mul_apply, vecQuadMatrix, Matrix.of_apply,
          Fintype.sum_prod_type]
    _ = ∑ i₁ : m, ∑ i₂ : m, ∑ j₁ : n, ∑ j₂ : n,
          (A i₁ i₂ * C i₂ i₁) * (B j₁ j₂ * D j₂ j₁) := by
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
    _ = (∑ i₁ : m, ∑ i₂ : m, A i₁ i₂ * C i₂ i₁) *
          (∑ j₁ : n, ∑ j₂ : n, B j₁ j₂ * D j₂ j₁) := by
        symm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
    _ = (A * C).trace * (B * D).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private lemma conjTranspose_mul_mul_dotProduct_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (u v : n → ℂ) (M : Matrix m n ℂ) :
    star u ⬝ᵥ ((Mᴴ * A * M) *ᵥ v) =
      (A * M * (Matrix.of (fun l j ↦ v l * star (u j)) : Matrix n n ℂ) * Mᴴ).trace := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ by ring

private lemma mul_mul_conjTranspose_dotProduct_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix n n ℂ) (x y : m → ℂ) (M : Matrix m n ℂ) :
    star x ⬝ᵥ ((M * B * Mᴴ) *ᵥ y) =
      ((Matrix.of (fun k i ↦ y k * star (x i)) : Matrix m m ℂ) * M * B * Mᴴ).trace := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private def elemMatrix {m : Type*} [DecidableEq m] (s r : m) : Matrix m m ℂ :=
  Matrix.of fun p q ↦ if p = s ∧ q = r then 1 else 0

private lemma trace_elemMatrix_mul {m : Type*} [Fintype m] [DecidableEq m]
    (s r : m) (W : Matrix m m ℂ) :
    (elemMatrix s r * W).trace = W r s := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, elemMatrix, ite_and]

private lemma trace_elemMatrix_mul_elemMatrix_mul {m : Type*} [Fintype m] [DecidableEq m]
    (s r : m) (A C : Matrix m m ℂ) :
    ((elemMatrix s r * A) * (elemMatrix r s * C)).trace = A r r * C s s := by
  have hassoc : (elemMatrix s r * A) * (elemMatrix r s * C) =
      elemMatrix s r * (A * (elemMatrix r s * C)) := by simp only [Matrix.mul_assoc]
  rw [hassoc, trace_elemMatrix_mul]
  simp [Matrix.mul_apply, elemMatrix, ite_and]

private lemma trace_four_eq_sum_mul_trace {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) (M : Matrix m n ℂ) :
    (A * M * B * Mᴴ * C * M * D * Mᴴ).trace =
      ∑ r : m, ∑ s : m,
        ((elemMatrix s r * A) * M * B * Mᴴ).trace *
          ((elemMatrix r s * C) * M * D * Mᴴ).trace := by
  let X := A * M * B * Mᴴ
  let Y := C * M * D * Mᴴ
  have hassoc : A * M * B * Mᴴ * C * M * D * Mᴴ = X * Y := by simp only [X, Y, Matrix.mul_assoc]
  have hx (r s : m) : ((elemMatrix s r * A) * M * B * Mᴴ).trace = X r s := by
    have ha : (elemMatrix s r * A) * M * B * Mᴴ = elemMatrix s r * X := by
      simp only [X, Matrix.mul_assoc]
    rw [ha, trace_elemMatrix_mul]
  have hy (r s : m) : ((elemMatrix r s * C) * M * D * Mᴴ).trace = Y s r := by
    have hc : (elemMatrix r s * C) * M * D * Mᴴ = elemMatrix r s * Y := by
      simp only [Y, Matrix.mul_assoc]
    rw [hc, trace_elemMatrix_mul]
  rw [hassoc, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, hx, hy]

section StdComplexGaussianMatrix

variable {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Matrix m n ℂ}

/-- Pairwise conjugate entry products `Z ω i j * star (Z ω k l)` are integrable for any random
matrix `Z` whose entry map has law `properComplexGaussianMeasure 0 1`. -/
theorem HasLaw.integrable_entry_mul_conj_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (i : m) (j : n) (k : m) (l : n) :
    Integrable (fun ω ↦ Z ω i j * star (Z ω k l)) P :=
  hZ.integrable_mul_conj_properComplexGaussianMeasure_zero (i, j) (k, l)

/-- Orthonormality of entries of a standard complex Gaussian random matrix:
`∫ ω, Z ω i j * star (Z ω k l) ∂P = if i = k ∧ j = l then 1 else 0`. -/
theorem HasLaw.integral_entry_mul_conj_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (i : m) (j : n) (k : m) (l : n) :
    ∫ ω, Z ω i j * star (Z ω k l) ∂P = if i = k ∧ j = l then 1 else 0 := by
  simpa only [Matrix.one_apply, Prod.mk.injEq] using
    hZ.integral_mul_conj_properComplexGaussianMeasure_zero Matrix.PosSemidef.one (i, j) (k, l)

/-- Four-fold entry products `Z ω a b * star (Z ω c d) * Z ω e f * star (Z ω g h)` are integrable
for any standard complex Gaussian random matrix `Z`. -/
theorem HasLaw.integrable_entry_four_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (a : m) (b : n) (c : m) (d : n) (e : m) (f : n) (g : m) (h : n) :
    Integrable (fun ω ↦ Z ω a b * star (Z ω c d) * Z ω e f * star (Z ω g h)) P :=
  hZ.integrable_mul_conj_mul_conj_properComplexGaussianMeasure_zero (a, b) (c, d) (e, f) (g, h)

/-- Complex Isserlis fourth-moment formula for entries of a standard complex Gaussian random
matrix `Z`. -/
theorem HasLaw.integral_entry_four_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (a : m) (b : n) (c : m) (d : n) (e : m) (f : n) (g : m) (h : n) :
    ∫ ω, Z ω a b * star (Z ω c d) * Z ω e f * star (Z ω g h) ∂P =
      (if a = c ∧ b = d then 1 else 0) * (if e = g ∧ f = h then 1 else 0) +
        (if a = g ∧ b = h then 1 else 0) * (if e = c ∧ f = d then 1 else 0) := by
  simpa only [Matrix.one_apply, Prod.mk.injEq] using
    hZ.integral_mul_conj_mul_conj_properComplexGaussianMeasure_zero Matrix.PosSemidef.one
      (a, b) (c, d) (e, f) (g, h)

private theorem integrable_trace_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    Integrable (fun ω ↦ (A * Z ω * B * (Z ω)ᴴ).trace) P := by
  simpa only [star_dotProduct_vecQuadMatrix_mulVec] using
    hZ.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure (vecQuadMatrix A B)

private theorem integral_trace_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ∫ ω, (A * Z ω * B * (Z ω)ᴴ).trace ∂P = A.trace * B.trace := by
  simpa only [star_dotProduct_vecQuadMatrix_mulVec, mul_one, trace_vecQuadMatrix] using
    hZ.integral_star_dotProduct_mulVec_properComplexGaussianMeasure
      Matrix.PosSemidef.one (vecQuadMatrix A B)

/-- Bilinear forms `ω ↦ star u ⬝ᵥ (((Z ω)ᴴ * A * Z ω) *ᵥ v)` are integrable for any standard
complex Gaussian random matrix `Z`. -/
theorem HasLaw.integrable_conjTranspose_mul_mul_dotProduct_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (A : Matrix m m ℂ) (u v : n → ℂ) :
    Integrable (fun ω ↦ star u ⬝ᵥ (((Z ω)ᴴ * A * Z ω) *ᵥ v)) P := by
  simp_rw [conjTranspose_mul_mul_dotProduct_eq_trace]
  exact integrable_trace_stdComplexGaussianMatrix hZ A (Matrix.of fun l j ↦ v l * star (u j))

/-- Expectation of `star u ⬝ᵥ (((Z ω)ᴴ * A * Z ω) *ᵥ v)` for a standard complex Gaussian random
matrix `Z`: `∫ ω, star u ⬝ᵥ (((Z ω)ᴴ * A * Z ω) *ᵥ v) ∂P = A.trace * (star u ⬝ᵥ v)`. -/
theorem HasLaw.integral_conjTranspose_mul_mul_dotProduct_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (A : Matrix m m ℂ) (u v : n → ℂ) :
    ∫ ω, star u ⬝ᵥ (((Z ω)ᴴ * A * Z ω) *ᵥ v) ∂P = A.trace * (star u ⬝ᵥ v) := by
  simp_rw [conjTranspose_mul_mul_dotProduct_eq_trace]
  rw [integral_trace_stdComplexGaussianMatrix hZ]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bilinear forms `ω ↦ star x ⬝ᵥ ((Z ω * B * (Z ω)ᴴ) *ᵥ y)` are integrable for any standard
complex Gaussian random matrix `Z`. -/
theorem HasLaw.integrable_mul_mul_conjTranspose_dotProduct_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (B : Matrix n n ℂ) (x y : m → ℂ) :
    Integrable (fun ω ↦ star x ⬝ᵥ ((Z ω * B * (Z ω)ᴴ) *ᵥ y)) P := by
  simp_rw [mul_mul_conjTranspose_dotProduct_eq_trace]
  exact integrable_trace_stdComplexGaussianMatrix hZ (Matrix.of fun k i ↦ y k * star (x i)) B

/-- Expectation of `star x ⬝ᵥ ((Z ω * B * (Z ω)ᴴ) *ᵥ y)` for a standard complex Gaussian random
matrix `Z`: `∫ ω, star x ⬝ᵥ ((Z ω * B * (Z ω)ᴴ) *ᵥ y) ∂P = B.trace * (star x ⬝ᵥ y)`. -/
theorem HasLaw.integral_mul_mul_conjTranspose_dotProduct_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (B : Matrix n n ℂ) (x y : m → ℂ) :
    ∫ ω, star x ⬝ᵥ ((Z ω * B * (Z ω)ᴴ) *ᵥ y) ∂P = B.trace * (star x ⬝ᵥ y) := by
  simp_rw [mul_mul_conjTranspose_dotProduct_eq_trace]
  rw [integral_trace_stdComplexGaussianMatrix hZ]
  have htr : (Matrix.of fun k i ↦ y k * star (x i)).trace = star x ⬝ᵥ y := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [htr, mul_comm]

/-- Products of quadratic matrix traces `(A * Z ω * B * (Z ω)ᴴ).trace *
(C * Z ω * D * (Z ω)ᴴ).trace` are integrable for any standard complex Gaussian random matrix `Z`. -/
theorem HasLaw.integrable_mul_trace_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) :
    Integrable (fun ω ↦ (A * Z ω * B * (Z ω)ᴴ).trace * (C * Z ω * D * (Z ω)ᴴ).trace) P := by
  simpa only [star_dotProduct_vecQuadMatrix_mulVec] using
    hZ.integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure
      (vecQuadMatrix A B) (vecQuadMatrix C D)

/-- Fourth-order product-of-traces identity for a standard complex Gaussian random matrix `Z`:
`∫ ω, (A * Z ω * B * (Z ω)ᴴ).trace * (C * Z ω * D * (Z ω)ᴴ).trace ∂P` equals
`A.trace * C.trace * B.trace * D.trace + (A * C).trace * (B * D).trace`. -/
theorem HasLaw.integral_mul_trace_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) :
    ∫ ω, (A * Z ω * B * (Z ω)ᴴ).trace * (C * Z ω * D * (Z ω)ᴴ).trace ∂P =
      A.trace * C.trace * B.trace * D.trace + (A * C).trace * (B * D).trace := by
  have h := hZ.integral_mul_star_dotProduct_mulVec_properComplexGaussianMeasure
    Matrix.PosSemidef.one (vecQuadMatrix A B) (vecQuadMatrix C D)
  simp only [star_dotProduct_vecQuadMatrix_mulVec, mul_one, trace_vecQuadMatrix,
    trace_vecQuadMatrix_mul] at h
  linear_combination h

/-- Fourth-order alternating traces `(A * Z ω * B * (Z ω)ᴴ * C * Z ω * D * (Z ω)ᴴ).trace` are
integrable for any standard complex Gaussian random matrix `Z`. -/
theorem HasLaw.integrable_trace_four_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) :
    Integrable (fun ω ↦ (A * Z ω * B * (Z ω)ᴴ * C * Z ω * D * (Z ω)ᴴ).trace) P := by
  simp_rw [trace_four_eq_sum_mul_trace]
  exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
    hZ.integrable_mul_trace_stdComplexGaussianMatrix (elemMatrix s r * A) (elemMatrix r s * C) B D

/-- Fourth-order single-trace expectation for a standard complex Gaussian random matrix `Z`:
`∫ ω, (A * Z ω * B * (Z ω)ᴴ * C * Z ω * D * (Z ω)ᴴ).trace ∂P` equals
`(A * C).trace * B.trace * D.trace + A.trace * C.trace * (B * D).trace`. -/
theorem HasLaw.integral_trace_four_stdComplexGaussianMatrix
    (hZ : HasLaw (fun ω (p : m × n) ↦ Z ω p.1 p.2) (properComplexGaussianMeasure 0 1) P)
    (A C : Matrix m m ℂ) (B D : Matrix n n ℂ) :
    ∫ ω, (A * Z ω * B * (Z ω)ᴴ * C * Z ω * D * (Z ω)ᴴ).trace ∂P =
      (A * C).trace * B.trace * D.trace + A.trace * C.trace * (B * D).trace := by
  simp_rw [trace_four_eq_sum_mul_trace]
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
    hZ.integrable_mul_trace_stdComplexGaussianMatrix (elemMatrix s r * A) (elemMatrix r s * C) B D]
  simp_rw [integral_finsetSum _ fun s _ ↦
      hZ.integrable_mul_trace_stdComplexGaussianMatrix
        (elemMatrix s _ * A) (elemMatrix _ s * C) B D,
    hZ.integral_mul_trace_stdComplexGaussianMatrix, trace_elemMatrix_mul,
    trace_elemMatrix_mul_elemMatrix_mul]
  simp only [Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  · rw [show A.trace = ∑ r : m, A r r from rfl, show C.trace = ∑ s : m, C s s from rfl,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]

end StdComplexGaussianMatrix

/-! ### 4. Concrete Sharpness and Base-Case Witnesses -/

section SharpnessWitnesses

/-- For a standard circular scalar complex Gaussian (`Fin 1 → ℂ` with covariance `1`), the fourth
modulus moment equals `2` (the two complex Wick pairings `1 * 1 + 1 * 1`), contrasting with `3`
for a standard real Gaussian. -/
theorem integral_norm_pow_four_properComplexGaussianMeasure_finOne :
    ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 4 ∂properComplexGaussianMeasure 0 1 = 2 := by
  have hint := integrable_mul_conj_mul_conj_properComplexGaussianMeasure_zero
    (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 0 0
  have hval := integral_mul_conj_mul_conj_properComplexGaussianMeasure_zero
    (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef) 0 0 0 0
  have hre := (complex_integral_re hint).symm.trans (congrArg Complex.re hval)
  have hpt (z : Fin 1 → ℂ) : (z 0 * star (z 0) * z 0 * star (z 0)).re = ‖z 0‖ ^ 4 := by
    have hmul : z 0 * star (z 0) = ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc (z 0 * star (z 0)), hmul]
    norm_cast; ring
  simp_rw [hpt] at hre
  simp only [Matrix.one_apply, ↓reduceIte, mul_one, Complex.add_re, Complex.one_re] at hre
  norm_num at hre
  exact hre

/-- Circular complex vs. real Gaussian kurtosis separation: the fourth absolute moment `2` of the
standard circular complex Gaussian strictly differs from the fourth moment `3` of the standard
real Gaussian `gaussianReal 0 1`. -/
theorem integral_norm_pow_four_properComplexGaussianMeasure_ne_real :
    (∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 4 ∂properComplexGaussianMeasure 0 1) ≠
      ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 := by
  have hreal : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using integral_sub_pow_four_gaussianReal 0 1
  rw [integral_norm_pow_four_properComplexGaussianMeasure_finOne, hreal]
  norm_num

/-- In two complex dimensions (`Fin 2 → ℂ` with identity covariance `1`), the second moment of the
squared Euclidean norm `∑ i, ‖z i‖ ^ 2` equals `6 = 2 ^ 2 + 2`, witnessing both terms
`(A * C).trace ^ 2` and `(A * C * A * C).trace` in the quadratic-form second-moment identity. -/
theorem integral_sq_norm_sq_properComplexGaussianMeasure_finTwo :
    ∫ z : Fin 2 → ℂ, (∑ i : Fin 2, ‖z i‖ ^ 2) ^ 2 ∂properComplexGaussianMeasure 0 1 = 6 := by
  have hint := integrable_mul_star_dotProduct_mulVec_properComplexGaussianMeasure
    (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hval := integral_mul_star_dotProduct_mulVec_properComplexGaussianMeasure
    (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
    (1 : Matrix (Fin 2) (Fin 2) ℂ) 1
  have hre := (complex_integral_re hint).symm.trans (congrArg Complex.re hval)
  have hpt (z : Fin 2 → ℂ) :
      ((star z ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ z)) *
        (star z ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ z))).re =
        (∑ i : Fin 2, ‖z i‖ ^ 2) ^ 2 := by
    have hquad : star z ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ z) =
        ((∑ i : Fin 2, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hquad]; norm_cast; ring
  simp_rw [hpt] at hre
  rw [hre]
  simp only [mul_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  norm_num

end SharpnessWitnesses

end ProbabilityTheory
