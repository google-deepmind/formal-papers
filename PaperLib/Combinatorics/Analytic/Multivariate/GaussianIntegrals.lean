module

public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Probability.Distributions.StdNormal.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Gaussian Integrals, Orthant Identities, and Simple-Pole Wick Transforms

Upper-tail Gaussian integral representation of the canonical standard normal cumulative
distribution function `ProbabilityTheory.stdNormalCDF`, positive-orthant Gaussian integrals
including Ruben's equicorrelated covariance reduction, full-space real and shifted-complex
multivariate Gaussian integrals over positive-definite quadratic forms, and Fourier--Laplace
simple-pole Wick moment identities.

## Main declarations

- `ProbabilityTheory.one_sub_stdNormalCDF_eq_integral`: semi-infinite scaled Gaussian tail
  integral representation of `1 - ProbabilityTheory.stdNormalCDF x`.
- `Matrix.equicorrelatedCov`, `Matrix.equicorrelatedInv`, `Matrix.inv_equicorrelatedCov`,
  `Matrix.posDef_equicorrelatedCov`, `Matrix.det_equicorrelatedCov`: equicorrelated covariance
  matrix $H_d = \frac{1}{6}(I_d + \frac{1}{2} J_d)$, inverse, positive definiteness, determinant.
- `MvPowerSeries.gaussianOrthantIntegral_of_isEmpty`,
  `MvPowerSeries.gaussianOrthantIntegral_unique`,
  `MvPowerSeries.gaussianOrthantIntegral_diag_congr`,
  `MvPowerSeries.equicorrelated_gaussianOrthantIntegral_eq_stdNormalCDF_integral`: orthant Gaussian
  evaluations, positive diagonal congruence invariance, and Ruben's normal-tail reduction.
- `Matrix.PosDef.integral_exp_neg_dotProduct_mulVec_div_two`,
  `Matrix.PosDef.integral_cexp_neg_quad_add_linear`: full-space real and shifted-complex
  multivariate Gaussian integrals.
- `Complex.poleShift`, `Matrix.wickListPoly`, `Matrix.wickMomentPoly`,
  `Matrix.PosDef.integral_cexp_poleShift_div_prod`,
  `Matrix.PosDef.integral_linear_mul_cexp_poleShift_div_prod`,
  `Matrix.PosDef.integral_cubic_mul_cexp_poleShift_div_prod`,
  `Matrix.PosDef.integral_monomial_mul_cexp_poleShift_div_prod`,
  `Matrix.integral_monomial_mul_cexp_eq_zero_of_odd`: simple-pole Fourier--Laplace Wick identities.

## Formalization notes

None.

## References

* Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana, *Probability
  of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*,
  arXiv:2505.06028 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter
open scoped Topology Matrix

namespace ProbabilityTheory

/-- Semi-infinite scaled Gaussian integral representation of the upper standard normal tail. -/
theorem one_sub_stdNormalCDF_eq_integral (x : ℝ) :
    1 - stdNormalCDF x = Real.sqrt (3 / Real.pi) *
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((x + Real.sqrt 6 * u) ^ 2) / 2) := by
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt 6 = Real.sqrt (3 / Real.pi) := by
    rw [inv_mul_eq_div, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6)]
    exact congr_arg Real.sqrt (by field_simp [Real.pi_ne_zero]; ring)
  let f : ℝ → ℝ := fun u ↦ stdNormalCDF (x + Real.sqrt 6 * u)
  let f' : ℝ → ℝ := fun u ↦ Real.sqrt (3 / Real.pi) * Real.exp (-((x + Real.sqrt 6 * u) ^ 2) / 2)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' u) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun v : ℝ ↦ x + Real.sqrt 6 * v) (Real.sqrt 6) u := by
      simpa using ((hasDerivAt_id u).const_mul (Real.sqrt 6)).const_add x
    refine ((hasDerivAt_stdNormalCDF (x + Real.sqrt 6 * u)).comp u hlin).congr_deriv ?_
    dsimp only [f']
    rw [stdNormalPDF_eq, ← hconst]
    ring
  have htop : Tendsto f atTop (𝓝 1) := tendsto_stdNormalCDF_atTop.comp
    (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num))
      tendsto_id))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_deriv_of_nonneg'
    hderiv (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) htop) htop
  rw [show f 0 = stdNormalCDF x by simp [f]] at hftc
  rw [← hftc, ← MeasureTheory.integral_const_mul]

end ProbabilityTheory

private lemma dot_mulVec_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (y w : Fin d → ℝ) :
    dotProduct (A.mulVec y) w = dotProduct y (A.transpose.mulVec w) := by
  rw [Matrix.dotProduct_mulVec y A.transpose w, ← Matrix.mulVec_transpose A.transpose y,
    Matrix.transpose_transpose]

private lemma integral_mulVec_det {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) {s : Set (Fin d → ℝ)} (hs : MeasurableSet s)
    (g : (Fin d → ℝ) → E) :
    ∫ x in (fun y ↦ A.mulVec y) '' s, g x = ∫ y in s, |A.det| • g (A.mulVec y) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := A.mulVecLin.toContinuousLinearMap
  have hinj : Set.InjOn L s := fun x _ y _ hxy ↦ by
    have hmul : A.mulVec (x - y) = 0 := by simpa [L, Matrix.mulVec_sub, sub_eq_zero] using hxy
    have hinv : A⁻¹.mulVec (A.mulVec (x - y)) = 0 := by rw [hmul, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec] at hinv
    exact sub_eq_zero.mp hinv
  have hdet : L.det = A.det := Matrix.det_mulVecLin A
  change ∫ x in L '' s, g x = _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun _ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj g, hdet]; rfl

private noncomputable def quadFormℂ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℂ) : ℂ :=
  ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * z j * z k

private lemma ofReal_dot_mulVec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    ((dotProduct x (H.mulVec x) : ℝ) : ℂ) = quadFormℂ H (fun j ↦ (x j : ℂ)) := by
  simp only [quadFormℂ, dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma int_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]; rw [integral_add (hf a (by simp)) (int_sum' t hft), ih hft]

private lemma cont_sum' {X ι R : Type*} [TopologicalSpace X] [AddCommMonoid R] [TopologicalSpace R]
    [ContinuousAdd R] (s : Finset ι) {f : ι → X → R} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cont_prod' {X ι R : Type*} [TopologicalSpace X] [CommMonoid R] [TopologicalSpace R]
    [ContinuousMul R] (s : Finset ι) {f : ι → X → R} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact (hf a (by simp)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace Matrix

/-- The $d \times d$ equicorrelated Gaussian covariance matrix $H_d = \frac{1}{6}(I_d + \frac{1}{2}
J_d)$. -/
noncomputable def equicorrelatedCov (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 6 : ℝ) • (1 + (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)))

/-- Unfolding definition of `Matrix.equicorrelatedCov`. -/
theorem equicorrelatedCov_def (d : ℕ) :
    equicorrelatedCov d = (1 / 6 : ℝ) • (1 + (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by rfl

@[simp, grind =] theorem equicorrelatedCov_apply (d : ℕ) (j k : Fin d) :
    equicorrelatedCov d j k = (1 / 6 : ℝ) * ((if j = k then 1 else 0) + 1 / 2) := by
  simp [equicorrelatedCov_def, Matrix.one_apply]

/-- The explicit inverse $H_d^{-1} = 6(I_d - \frac{1}{d + 2} J_d)$ of `Matrix.equicorrelatedCov`. -/
noncomputable def equicorrelatedInv (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (6 : ℝ) • (1 - (1 / ((d : ℝ) + 2)) • Matrix.of (fun _ _ ↦ (1 : ℝ)))

/-- Unfolding definition of `Matrix.equicorrelatedInv`. -/
theorem equicorrelatedInv_def (d : ℕ) :
    equicorrelatedInv d =
      (6 : ℝ) • (1 - (1 / ((d : ℝ) + 2)) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by rfl

@[simp, grind =] theorem equicorrelatedInv_apply (d : ℕ) (j k : Fin d) :
    equicorrelatedInv d j k = 6 * ((if j = k then 1 else 0) - 1 / ((d : ℝ) + 2)) := by
  simp [equicorrelatedInv_def, Matrix.one_apply]

private lemma dot_smul_allOnes (d : ℕ) (a c : ℝ) (u : Fin d → ℝ) :
    dotProduct u ((a • (1 + c • Matrix.of (fun (_ _ : Fin d) ↦ (1 : ℝ)))).mulVec u) =
      a * ((∑ j : Fin d, u j ^ 2) + c * (∑ j : Fin d, u j) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, mul_one]
  rw [show (∑ j : Fin d, u j * ∑ k : Fin d, a * ((if j = k then 1 else 0) + c) * u k) =
      a * ∑ j : Fin d, (u j * ∑ k : Fin d, (if j = k then (1 : ℝ) else 0) * u k +
        c * (u j * ∑ k : Fin d, u k)) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (∑ k : Fin d, a * ((if j = k then 1 else 0) + c) * u k) =
      a * ((∑ k : Fin d, (if j = k then (1 : ℝ) else 0) * u k) + c * ∑ k : Fin d, u k) by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  exact congr_arg _ (congr_arg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by simp [sq]))

/-- Right-inverse identity $H_d H_d^{-1} = I_d$ for the equicorrelated covariance matrix. -/
theorem equicorrelatedCov_mul_equicorrelatedInv (d : ℕ) :
    Matrix.equicorrelatedCov d * Matrix.equicorrelatedInv d = 1 := by
  set J : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hJJ : J * J = (d : ℝ) • J := by ext j k; simp [J, Matrix.mul_apply]
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [equicorrelatedCov_def, equicorrelatedInv_def]
  change (1 / 6 : ℝ) • (1 + (1 / 2 : ℝ) • J) * ((6 : ℝ) • (1 - (1 / ((d : ℝ) + 2)) • J)) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 6 : ℝ) * 6 = 1 by norm_num, one_smul]
  have hmul : (1 + (1 / 2 : ℝ) • J) * (1 - (1 / ((d : ℝ) + 2)) • J) =
      1 + (1 / 2 - 1 / ((d : ℝ) + 2) - (1 / 2) * (1 / ((d : ℝ) + 2)) * (d : ℝ)) • J := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hJJ, smul_smul, smul_smul]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hmul, show 1 / 2 - 1 / ((d : ℝ) + 2) - (1 / 2) * (1 / ((d : ℝ) + 2)) * (d : ℝ) = 0 by
    field_simp [hd2]; ring, zero_smul, add_zero]

/-- Left-inverse identity $H_d^{-1} H_d = I_d$ for the equicorrelated covariance matrix. -/
theorem equicorrelatedInv_mul_equicorrelatedCov (d : ℕ) :
    Matrix.equicorrelatedInv d * Matrix.equicorrelatedCov d = 1 := by
  have h1 : (Matrix.equicorrelatedCov d)ᵀ = Matrix.equicorrelatedCov d := by
    ext j k; simp [equicorrelatedCov_apply, eq_comm]
  have h2 : (Matrix.equicorrelatedInv d)ᵀ = Matrix.equicorrelatedInv d := by
    ext j k; simp [equicorrelatedInv_apply, eq_comm]
  rw [← h2, ← h1, ← Matrix.transpose_mul, equicorrelatedCov_mul_equicorrelatedInv,
    Matrix.transpose_one]

/-- The nonsingular matrix inverse of `Matrix.equicorrelatedCov d` is `Matrix.equicorrelatedInv`. -/
theorem inv_equicorrelatedCov (d : ℕ) :
    (Matrix.equicorrelatedCov d)⁻¹ = Matrix.equicorrelatedInv d :=
  Matrix.inv_eq_right_inv (equicorrelatedCov_mul_equicorrelatedInv d)

/-- The equicorrelated covariance matrix `Matrix.equicorrelatedCov d` is symmetric. -/
theorem isSymm_equicorrelatedCov (d : ℕ) : (Matrix.equicorrelatedCov d).IsSymm := by
  ext j k; simp [equicorrelatedCov_apply, eq_comm]

/-- Quadratic-form decomposition for the equicorrelated covariance matrix. -/
theorem dotProduct_equicorrelatedCov_mulVec (d : ℕ) (u : Fin d → ℝ) :
    dotProduct u ((Matrix.equicorrelatedCov d).mulVec u) =
      (1 / 6 : ℝ) * ((∑ j : Fin d, u j ^ 2) + (1 / 2 : ℝ) * (∑ j : Fin d, u j) ^ 2) :=
  dot_smul_allOnes d (1 / 6) (1 / 2) u

/-- Quadratic-form decomposition for the inverse equicorrelated covariance matrix. -/
theorem dotProduct_equicorrelatedInv_mulVec (d : ℕ) (u : Fin d → ℝ) :
    dotProduct u ((Matrix.equicorrelatedInv d).mulVec u) =
      6 * ((∑ j : Fin d, u j ^ 2) - (1 / ((d : ℝ) + 2)) * (∑ j : Fin d, u j) ^ 2) := by
  rw [show Matrix.equicorrelatedInv d =
    (6 : ℝ) • (1 + (-(1 / ((d : ℝ) + 2))) • Matrix.of (fun (_ _ : Fin d) ↦ (1 : ℝ))) by
      rw [equicorrelatedInv_def, neg_smul, sub_eq_add_neg], dot_smul_allOnes]; ring

/-- The equicorrelated covariance matrix `Matrix.equicorrelatedCov d` is positive definite. -/
theorem posDef_equicorrelatedCov (d : ℕ) : (Matrix.equicorrelatedCov d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_equicorrelatedCov d)) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_equicorrelatedCov_mulVec]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, u j₀ ≠ 0 := Function.ne_iff.mp hu
  have hsq_pos : 0 < ∑ j : Fin d, u j ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ j₀))
  have hsum_nn : 0 ≤ (1 / 2 : ℝ) * (∑ j : Fin d, u j) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  positivity

/-- Action of `Matrix.equicorrelatedInv d` on the all-ones vector. -/
theorem equicorrelatedInv_mulVec_ones (d : ℕ) :
    (Matrix.equicorrelatedInv d).mulVec (fun _ ↦ (1 : ℝ)) = fun _ ↦ 12 / ((d : ℝ) + 2) := by
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  ext j; simp only [Matrix.mulVec, dotProduct, equicorrelatedInv_apply, mul_one, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd2]; ring

/-- Determinant of the rank-one perturbation $I_d + c J_d$: $\det(I_d + c J_d) = 1 + d c$. -/
theorem det_one_add_smul_allOnes (d : ℕ) (c : ℝ) :
    (1 + c • Matrix.of (fun (_ _ : Fin d) ↦ (1 : ℝ))).det = 1 + (d : ℝ) * c := by
  rw [show c • Matrix.of (fun (_ _ : Fin d) ↦ (1 : ℝ)) =
    Matrix.replicateCol Unit (fun _ : Fin d ↦ c) *
      Matrix.replicateRow Unit (fun _ : Fin d ↦ (1 : ℝ)) by ext j k; simp [Matrix.mul_apply],
    Matrix.det_one_add_replicateCol_mul_replicateRow]; simp [dotProduct]

/-- Determinant of `Matrix.equicorrelatedCov d`: $\det H_d = \frac{d + 2}{2 \cdot 6^d}$. -/
theorem det_equicorrelatedCov (d : ℕ) :
    (Matrix.equicorrelatedCov d).det = ((d : ℝ) + 2) / (2 * (6 : ℝ) ^ d) := by
  rw [equicorrelatedCov_def, Matrix.det_smul, Fintype.card_fin, det_one_add_smul_allOnes,
    one_div, inv_pow]; field_simp [pow_ne_zero d (by norm_num : (6 : ℝ) ≠ 0)]; ring

/-- Reflection vanishing of odd-degree multivariate Gaussian moments when $C = \emptyset$. -/
theorem integral_monomial_mul_cexp_eq_zero_of_odd {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    {m : Fin d →₀ ℕ} (hodd : Odd (∑ j : Fin d, m j)) :
    (∫ s : Fin d → ℝ, (∏ j : Fin d, (s j : ℂ) ^ (m j)) *
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
        (H j k : ℂ) * (s j : ℂ) * (s k : ℂ))) = 0 := by
  let g : (Fin d → ℝ) → ℂ := fun s ↦
    (∏ j : Fin d, (s j : ℂ) ^ (m j)) * Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (fun j ↦ (s j : ℂ)))
  let A : Matrix (Fin d) (Fin d) ℝ := -1
  have hdet : |A.det| = 1 := by simp [A, Matrix.det_neg, Fintype.card_fin, abs_pow]
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp (by rw [hdet]; norm_num))
  have hsurj : (fun y ↦ A.mulVec y) '' Set.univ = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨-x, trivial, by simp [A, Matrix.neg_mulVec,
      Matrix.mulVec_neg]⟩⟩
  have hcov := integral_mulVec_det hAunit MeasurableSet.univ g
  rw [hsurj, hdet] at hcov; simp only [A, setIntegral_univ, one_smul, Matrix.neg_mulVec,
    Matrix.one_mulVec] at hcov
  have hneg_g : ∀ s : Fin d → ℝ, g (-s) = -g s := fun s ↦ by
    simp only [g, quadFormℂ, Pi.neg_apply, Complex.ofReal_neg]
    have hmon : (∏ j : Fin d, (-(s j : ℂ)) ^ (m j)) = -(∏ j : Fin d, (s j : ℂ) ^ (m j)) := by
      simp_rw [neg_pow (s _ : ℂ), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Odd.neg_one_pow hodd, neg_one_mul]
    have hquad : (∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * -(s j : ℂ) * -(s k : ℂ)) =
        ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * (s j : ℂ) * (s k : ℂ) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmon, hquad, neg_mul]
  simp_rw [hneg_g, integral_neg] at hcov
  change ∫ s : Fin d → ℝ, g s = 0; linear_combination (1 / 2 : ℂ) * hcov

end Matrix

namespace Matrix.PosDef

private lemma spectral_props {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    let U : Matrix (Fin d) (Fin d) ℝ := hH.isHermitian.eigenvectorUnitary
    let ev : Fin d → ℝ := hH.isHermitian.eigenvalues
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ |U.det| = 1 ∧ Uᵀ * H * U = Matrix.diagonal ev ∧
      H⁻¹ = U * Matrix.diagonal (fun i ↦ (ev i)⁻¹) * Uᵀ ∧
      ∀ y : Fin d → ℝ, dotProduct (U.mulVec y) (H.mulVec (U.mulVec y)) =
        ∑ i : Fin d, ev i * y i ^ 2 := by
  intro U ev
  have hstarU : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    rw [← hstarU]; exact Matrix.mem_unitaryGroup_iff'.mp hH.isHermitian.eigenvectorUnitary.prop
  have hUUt : U * Uᵀ = 1 := by
    rw [← hstarU]; exact Matrix.mem_unitaryGroup_iff.mp hH.isHermitian.eigenvectorUnitary.prop
  have habs : |U.det| = 1 := by
    have hsq : U.det * U.det = 1 := by
      nth_rw 1 [← Matrix.det_transpose U]; rw [← Matrix.det_mul, hUtU, Matrix.det_one]
    nlinarith [abs_nonneg U.det, sq_abs U.det]
  have hspec : H = U * Matrix.diagonal ev * Uᵀ := by
    have hs := hH.isHermitian.spectral_theorem
    change H = U * Matrix.diagonal ev * star U at hs; rwa [hstarU] at hs
  have hdiag : Uᵀ * H * U = Matrix.diagonal ev := by
    calc Uᵀ * H * U = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by
          rw [hspec]; simp [Matrix.mul_assoc]
      _ = Matrix.diagonal ev := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hright : H * (U * Matrix.diagonal (fun i ↦ (ev i)⁻¹) * Uᵀ) = 1 := by
    have h1 : Matrix.diagonal ev * Matrix.diagonal (fun i ↦ (ev i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact mul_inv_cancel₀ (hH.eigenvalues_pos i).ne'
      · simp [hij]
    calc H * (U * Matrix.diagonal (fun i ↦ (ev i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (ev i)⁻¹)) * Uᵀ := by
            rw [hspec]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, h1, Matrix.mul_one, hUUt]
  refine ⟨hUtU, hUUt, habs, hdiag, Matrix.inv_eq_right_inv hright, fun y ↦ ?_⟩
  rw [dot_mulVec_left U y, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec_diagonal]; ring

/-- Full-space shifted complex multivariate Gaussian integral for positive-definite real $H$. -/
theorem integral_cexp_neg_quad_add_linear {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (w : Fin d → ℂ) :
    (∫ s : Fin d → ℝ,
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * (s j : ℂ) * (s k : ℂ) +
        ∑ j : Fin d, w j * (s j : ℂ))) =
      ((Real.sqrt ((2 * Real.pi) ^ d / H.det) : ℝ) : ℂ) *
        Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H⁻¹ j k : ℂ) * w j * w k) := by
  let U : Matrix (Fin d) (Fin d) ℝ := hH.isHermitian.eigenvectorUnitary
  let ev : Fin d → ℝ := hH.isHermitian.eigenvalues
  obtain ⟨_, hUUt, habs, _, hHinv, hquad⟩ := spectral_props hH
  have hUunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp (by rw [habs]; norm_num))
  have hsurj : (fun y ↦ U.mulVec y) '' Set.univ = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨Uᵀ.mulVec x, trivial, by dsimp only; rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]⟩⟩
  have hcov := integral_mulVec_det hUunit MeasurableSet.univ (fun s : Fin d → ℝ ↦
    Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (fun j ↦ (s j : ℂ)) + ∑ j : Fin d, w j * (s j : ℂ)))
  rw [hsurj, habs] at hcov; simp only [setIntegral_univ, one_smul] at hcov
  change (∫ s : Fin d → ℝ,
    Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (fun j ↦ (s j : ℂ)) + ∑ j : Fin d, w j * (s j : ℂ))) = _
  rw [hcov]
  let b : Fin d → ℂ := fun i ↦ ((ev i / 2 : ℝ) : ℂ)
  let c : Fin d → ℂ := fun i ↦ ∑ j : Fin d, (U j i : ℂ) * w j
  have hb : ∀ i, 0 < (b i).re := fun i ↦ by
    simp only [b, Complex.ofReal_re]; linarith [hH.eigenvalues_pos i]
  have heq : (fun y : Fin d → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (fun j ↦ ((U.mulVec y) j : ℂ)) +
        ∑ j : Fin d, w j * ((U.mulVec y) j : ℂ))) =
      fun y ↦ Complex.exp (-∑ i : Fin d, b i * (y i : ℂ) ^ 2 + ∑ i : Fin d, c i * (y i : ℂ)) := by
    ext y; congr 1; rw [← ofReal_dot_mulVec H (U.mulVec y), hquad y]
    rw [show ∑ j : Fin d, w j * ((U.mulVec y) j : ℂ) = ∑ i : Fin d, c i * (y i : ℂ) by
      simp only [c, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]; congr 1
    simp only [b, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_ofNat, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq, GaussianFourier.integral_cexp_neg_sum_mul_add hb c, Finset.prod_mul_distrib,
    ← Complex.exp_sum]
  congr 1
  · rw [show (∏ i : Fin d, ((Real.pi : ℂ) / b i) ^ (1 / 2 : ℂ)) =
        ((∏ i : Fin d, Real.sqrt (2 * Real.pi / ev i) : ℝ) : ℂ) by
      rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hev_pos : 0 < ev i := hH.eigenvalues_pos i
      rw [show ((Real.pi : ℂ) / b i) = ((2 * Real.pi / ev i : ℝ) : ℂ) by
        simp only [b]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hev_pos.ne'],
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hev_pos.le),
        Real.sqrt_eq_rpow]]; congr 1
    have hdet : H.det = ∏ i : Fin d, ev i := hH.isHermitian.det_eq_prod_eigenvalues
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := mul_nonneg zero_le_two Real.pi_pos.le
    rw [Finset.prod_congr rfl (fun i _ ↦ Real.sqrt_div h2pi_nn (ev i)), Finset.prod_div_distrib,
      ← Real.sqrt_prod _ (fun _ _ ↦ h2pi_nn),
      ← Real.sqrt_prod _ (fun i _ ↦ (hH.eigenvalues_pos i).le), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hdet, Real.sqrt_div (pow_nonneg h2pi_nn d)]
  · refine congr_arg Complex.exp ?_
    change (∑ i : Fin d, c i ^ 2 / (4 * b i)) = (1 / 2 : ℂ) * quadFormℂ H⁻¹ w
    have hterm : ∀ i : Fin d,
        c i ^ 2 / (4 * b i) = (1 / 2 : ℂ) * ((((ev i)⁻¹ : ℝ) : ℂ) * c i ^ 2) := fun i ↦ by
      simp only [b, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr (hH.eigenvalues_pos i).ne']; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]; congr 1; unfold quadFormℂ
    have hHinv_entry : ∀ j k : Fin d, H⁻¹ j k = ∑ i : Fin d, U j i * (ev i)⁻¹ * U k i :=
      fun j k ↦ by
        rw [hHinv, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hHinv_entry j k]]
    simp only [c, sq, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Integrability of the shifted complex Gaussian integrand for positive-definite real $H$. -/
theorem integrable_cexp_neg_quad_add_linear {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (w : Fin d → ℂ) :
    Integrable (fun s : Fin d → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * (s j : ℂ) * (s k : ℂ) +
        ∑ j : Fin d, w j * (s j : ℂ))) := by
  by_contra hnot
  have heval := hH.integral_cexp_neg_quad_add_linear w; rw [integral_undef hnot] at heval
  have hpos : 0 < Real.sqrt ((2 * Real.pi) ^ d / H.det) :=
    Real.sqrt_pos.mpr (div_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) d) hH.det_pos)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') (Complex.exp_ne_zero _) heval.symm

/-- Integrability of $\exp(-\frac{1}{2} x^T H x)$ over $\mathbb{R}^d$ for positive-definite $H$. -/
theorem integrable_exp_neg_dotProduct_mulVec_div_two {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    Integrable (fun x : Fin d → ℝ ↦ Real.exp (-(dotProduct x (H.mulVec x)) / 2)) := by
  refine (Complex.reCLM.integrable_comp (hH.integrable_cexp_neg_quad_add_linear 0)).congr
    (Eventually.of_forall fun x ↦ ?_)
  change (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
    (H j k : ℂ) * (x j : ℂ) * (x k : ℂ) + ∑ j : Fin d, (0 : ℂ) * (x j : ℂ))).re = _
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  change (Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (fun j ↦ (x j : ℂ)))).re = _
  rw [← ofReal_dot_mulVec H x, show -(1 / 2 : ℂ) * ((dotProduct x (H.mulVec x) : ℝ) : ℂ) =
    ((-(dotProduct x (H.mulVec x)) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]

/-- Full-space real multivariate Gaussian integral $\sqrt{(2\pi)^d / \det H}$. -/
theorem integral_exp_neg_dotProduct_mulVec_div_two {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) : (∫ x : Fin d → ℝ, Real.exp (-(dotProduct x (H.mulVec x)) / 2)) =
      Real.sqrt ((2 * Real.pi) ^ d / H.det) := by
  rw [← Complex.ofReal_inj]
  have hc := hH.integral_cexp_neg_quad_add_linear 0
  change (∫ s : Fin d → ℝ, Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (fun j ↦ (s j : ℂ)) +
    ∑ j : Fin d, (0 : ℂ) * (s j : ℂ))) = _ * Complex.exp ((1 / 2 : ℂ) *
    ∑ j : Fin d, ∑ k : Fin d, ((H⁻¹ j k : ℝ) : ℂ) * (0 : ℂ) * (0 : ℂ)) at hc
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, Complex.exp_zero, mul_one, add_zero] at hc
  rw [← hc]; change Complex.ofRealLI (∫ x : Fin d → ℝ, _) = _
  rw [← Complex.ofRealLI.integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (Real.exp (-(dotProduct x (H.mulVec x)) / 2) : ℂ) =
    Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (fun j ↦ (x j : ℂ)))
  rw [Complex.ofReal_exp, ← ofReal_dot_mulVec H x]; congr 1; push_cast; ring

end Matrix.PosDef

namespace MvPowerSeries

/-- Over an empty index type, the positive-orthant Gaussian integral equals $1$. -/
theorem gaussianOrthantIntegral_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (M : Matrix ι ι ℝ) : gaussianOrthantIntegral M = 1 := by
  rw [gaussianOrthantIntegral_def, show Set.pi Set.univ (fun _ : ι ↦ Set.Ioi (0 : ℝ)) = Set.univ
    by ext u; simp, setIntegral_univ, volume_pi,
    show (fun u : ι → ℝ ↦ Real.exp (-(dotProduct u (M.mulVec u)) / 2)) =
      fun u : ι → ℝ ↦ ∏ i : ι, Real.exp (-(u i ^ 2)) by ext u; simp [dotProduct],
    integral_fintype_prod_eq_prod (f := fun (_ : ι) (t : ℝ) ↦ Real.exp (-(t ^ 2)))]; simp

/-- Over a singleton index type, for $M_{0,0} > 0$, the orthant Gaussian integral is
$\sqrt{\pi / (2 M_{0,0})}$. -/
theorem gaussianOrthantIntegral_unique {ι : Type*} [Fintype ι] [Unique ι] {M : Matrix ι ι ℝ}
    (hM : 0 < M default default) :
    gaussianOrthantIntegral M = Real.sqrt (Real.pi / (2 * M default default)) := by
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  rw [gaussianOrthantIntegral_def]
  let e : (ι → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique ι ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique ι ℝ
  have hpre : e ⁻¹' Set.Ioi (0 : ℝ) = Set.pi Set.univ (fun _ : ι ↦ Set.Ioi (0 : ℝ)) := by
    ext u; simp [e, Unique.forall_iff]
  have huniv : (Finset.univ : Finset ι) = {default} := by ext i; simp [Unique.eq_default i]
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(M default default / 2) * t ^ 2)
  have heq : (fun u : ι → ℝ ↦ Real.exp (-(dotProduct u (M.mulVec u)) / 2)) = fun u ↦ g (e u) := by
    ext u; simp only [g, e, MeasurableEquiv.funUnique_apply, dotProduct, Matrix.mulVec, huniv,
      Finset.sum_singleton]; congr 1; ring
  rw [← hpre, heq, hmp.setIntegral_preimage_emb e.measurableEmbedding g (Set.Ioi 0)]
  simp only [g, integral_gaussian_Ioi]
  have hlhs_nn : 0 ≤ Real.sqrt (Real.pi / (M default default / 2)) / 2 := by positivity
  rw [← Real.sqrt_sq hlhs_nn]; congr 1; rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp [hM.ne']

/-- Positive diagonal congruence invariance of the normalized Gaussian orthant integral. -/
theorem gaussianOrthantIntegral_diag_congr {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {w : Fin d → ℝ} (hw : ∀ j, 0 < w j) :
    (1 / Real.sqrt (Matrix.diagonal w * H * Matrix.diagonal w).det) *
        gaussianOrthantIntegral (Matrix.diagonal w * H * Matrix.diagonal w)⁻¹ =
      (1 / Real.sqrt H.det) * gaussianOrthantIntegral H⁻¹ := by
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal w
  let Dinv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun j ↦ (w j)⁻¹)
  let R : Matrix (Fin d) (Fin d) ℝ := D * H * D
  have hDdet_pos : 0 < D.det := by rw [Matrix.det_diagonal]; exact Finset.prod_pos fun j _ ↦ hw j
  have hDunit : IsUnit D.det := isUnit_iff_ne_zero.mpr hDdet_pos.ne'
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext j k; by_cases hjk : j = k
    · subst hjk; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (hw j).ne'
    · simp [hjk]
  have hHunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hRinv : R⁻¹ = Dinv * H⁻¹ * Dinv := Matrix.inv_eq_right_inv <| by
    calc (D * H * D) * (Dinv * H⁻¹ * Dinv) = D * H * (D * Dinv) * H⁻¹ * Dinv := by
          simp [Matrix.mul_assoc]
      _ = D * (H * H⁻¹) * Dinv := by rw [hDDinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv H hHunit, Matrix.mul_one, hDDinv]
  let orth : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))
  have horth_meas : MeasurableSet orth := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have horth_img : (fun v ↦ D.mulVec v) '' orth = orth := by
    ext u; simp only [orth, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨fun ⟨v, hv, hvu⟩ j ↦ by
      rw [← hvu]; simpa [D, Matrix.mulVec_diagonal] using mul_pos (hw j) (hv j), fun hu ↦ ?_⟩
    refine ⟨fun j ↦ (w j)⁻¹ * u j, fun j ↦ mul_pos (inv_pos.mpr (hw j)) (hu j), ?_⟩
    ext j; simp [D, Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (hw j).ne']
  have hint_eq : gaussianOrthantIntegral R⁻¹ = D.det * gaussianOrthantIntegral H⁻¹ := by
    rw [gaussianOrthantIntegral_def, gaussianOrthantIntegral_def]
    change (∫ u in orth, Real.exp (-(dotProduct u (R⁻¹.mulVec u)) / 2)) = _
    rw [← horth_img, integral_mulVec_det hDunit horth_meas, abs_of_pos hDdet_pos]
    simp_rw [smul_eq_mul]; rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun horth_meas fun v _ ↦ ?_; congr 2
    have hDv : ∀ x : Fin d → ℝ, Dinv.mulVec (D.mulVec x) = x := fun x ↦ by
      ext j; simp [D, Dinv, Matrix.mulVec_diagonal, inv_mul_cancel_left₀ (hw j).ne']
    have hDDv : ∀ x : Fin d → ℝ, D.mulVec (Dinv.mulVec x) = x := fun x ↦ by
      ext j; simp [D, Dinv, Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (hw j).ne']
    rw [show R⁻¹.mulVec (D.mulVec v) = Dinv.mulVec (H⁻¹.mulVec v) by
      rw [hRinv, ← Matrix.mulVec_mulVec, hDv v, ← Matrix.mulVec_mulVec],
      dot_mulVec_left D v, show D.transpose = D from Matrix.diagonal_transpose w, hDDv]
  have hRdet : Real.sqrt R.det = D.det * Real.sqrt H.det := by
    rw [show R.det = D.det ^ 2 * H.det by simp only [R, Matrix.det_mul]; ring,
      Real.sqrt_mul (sq_nonneg D.det), Real.sqrt_sq hDdet_pos.le]
  change (1 / Real.sqrt R.det) * gaussianOrthantIntegral R⁻¹ = _
  rw [hint_eq, hRdet]; field_simp [hDdet_pos.ne', Real.sqrt_ne_zero'.mpr hH.det_pos]

private noncomputable def rubenK (d : ℕ) (u : ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.exp (-(((d : ℝ) + 2) / 2) * (u + (Real.sqrt 6 / ((d : ℝ) + 2)) * ∑ j : Fin d, v j) ^ 2) *
    Real.exp (-(dotProduct v ((Matrix.equicorrelatedInv d).mulVec v)) / 2)

/-- Ruben's identity for the equicorrelated Gaussian orthant integral. -/
theorem equicorrelated_gaussianOrthantIntegral_eq_stdNormalCDF_integral (d : ℕ) :
    (1 / Real.sqrt ((2 * Real.pi) ^ d * (Matrix.equicorrelatedCov d).det)) *
        MvPowerSeries.gaussianOrthantIntegral (Matrix.equicorrelatedCov d)⁻¹ =
      (1 / Real.sqrt Real.pi) *
        ∫ u : ℝ, Real.exp (-(u ^ 2)) * (1 - ProbabilityTheory.stdNormalCDF u) ^ d := by
  let orth : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))
  let μorth : Measure (Fin d → ℝ) := volume.restrict orth
  have hμpi : μorth = Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ioi (0 : ℝ))) :=
    Measure.restrict_pi_pi (μ := fun _ ↦ volume) (fun _ : Fin d ↦ Set.Ioi (0 : ℝ))
  have hpow_int : ∀ u : ℝ, (1 - ProbabilityTheory.stdNormalCDF u) ^ d =
    Real.sqrt (3 / Real.pi) ^ d *
      ∫ v : Fin d → ℝ, (∏ j : Fin d, Real.exp (-((u + Real.sqrt 6 * v j) ^ 2) / 2)) ∂μorth := by
    intro u; rw [ProbabilityTheory.one_sub_stdNormalCDF_eq_integral u, mul_pow, hμpi]; congr 1
    simpa [Fintype.card_fin] using (integral_fintype_prod_eq_pow (ι := Fin d)
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (fun t : ℝ ↦ Real.exp (-((u + Real.sqrt 6 * t) ^ 2) / 2))).symm
  have hsquare : ∀ (u : ℝ) (v : Fin d → ℝ),
      Real.exp (-(u ^ 2)) * (∏ j : Fin d, Real.exp (-((u + Real.sqrt 6 * v j) ^ 2) / 2)) =
        rubenK d u v := fun u v ↦ by
    rw [rubenK, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [Matrix.dotProduct_equicorrelatedInv_mulVec]
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hterm : ∀ j : Fin d, -((u + Real.sqrt 6 * v j) ^ 2) / 2 =
        -(1 / 2 : ℝ) * u ^ 2 - Real.sqrt 6 * u * v j - 3 * v j ^ 2 := fun j ↦ by
      rw [show (u + Real.sqrt 6 * v j) ^ 2 =
        u ^ 2 + 2 * Real.sqrt 6 * u * v j + Real.sqrt 6 ^ 2 * v j ^ 2 by ring, h6]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd2]; ring_nf; rw [h6]; ring
  have hHinv_posDef : (Matrix.equicorrelatedInv d).PosDef := by
    rw [← Matrix.inv_equicorrelatedCov]; exact (Matrix.posDef_equicorrelatedCov d).inv
  have h_u : ∀ v : Fin d → ℝ, (∫ u : ℝ, rubenK d u v) = Real.sqrt (2 * Real.pi / ((d : ℝ) + 2)) *
      Real.exp (-(dotProduct v ((Matrix.equicorrelatedInv d).mulVec v)) / 2) := fun v ↦ by
    unfold rubenK; rw [integral_mul_const, integral_add_right_eq_self
      (fun u : ℝ ↦ Real.exp (-(((d : ℝ) + 2) / 2) * u ^ 2)), integral_gaussian (((d : ℝ) + 2) / 2)]
    congr 2; have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hd2]
  have hF_int : Integrable (Function.uncurry (rubenK d)) (volume.prod μorth) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry (rubenK d)) (volume.prod μorth) := by
      refine Continuous.aestronglyMeasurable ?_
      unfold Function.uncurry rubenK; simp only [dotProduct, Matrix.mulVec]; fun_prop
    rw [integrable_prod_iff' hmeas]; refine ⟨Eventually.of_forall fun v ↦ ?_, ?_⟩
    · dsimp only [Function.uncurry]; unfold rubenK
      exact Integrable.mul_const
        ((integrable_exp_neg_mul_sq (by positivity : 0 < ((d : ℝ) + 2) / 2)).comp_add_right _) _
    · rw [show (fun v : Fin d → ℝ ↦ ∫ u : ℝ, ‖Function.uncurry (rubenK d) (u, v)‖) =
          fun v ↦ Real.sqrt (2 * Real.pi / ((d : ℝ) + 2)) *
            Real.exp (-(dotProduct v ((Matrix.equicorrelatedInv d).mulVec v)) / 2) by
        ext v; rw [← h_u v]; exact integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only [Function.uncurry]; unfold rubenK
          exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))]
      exact (hHinv_posDef.integrable_exp_neg_dotProduct_mulVec_div_two.const_mul _).integrableOn
  have hrhs : (∫ u : ℝ, Real.exp (-(u ^ 2)) * (1 - ProbabilityTheory.stdNormalCDF u) ^ d) =
      Real.sqrt (3 / Real.pi) ^ d * (Real.sqrt (2 * Real.pi / ((d : ℝ) + 2)) *
        gaussianOrthantIntegral (Matrix.equicorrelatedCov d)⁻¹) := by
    rw [show (fun u : ℝ ↦ Real.exp (-(u ^ 2)) * (1 - ProbabilityTheory.stdNormalCDF u) ^ d) =
        fun u : ℝ ↦ Real.sqrt (3 / Real.pi) ^ d * ∫ v : Fin d → ℝ, rubenK d u v ∂μorth by
      ext u; rw [hpow_int u, ← mul_left_comm, ← integral_const_mul]
      exact congr_arg _ (integral_congr_ae (Eventually.of_forall fun v ↦ hsquare u v)),
      integral_const_mul, integral_integral_swap hF_int, funext h_u, integral_const_mul,
      Matrix.inv_equicorrelatedCov, gaussianOrthantIntegral_def]
  rw [hrhs, ← mul_assoc, ← mul_assoc]; congr 1
  have hL_pos : 0 ≤ 1 / Real.sqrt ((2 * Real.pi) ^ d * (Matrix.equicorrelatedCov d).det) := by
    positivity
  have hR_pos : 0 ≤ 1 / Real.sqrt Real.pi * Real.sqrt (3 / Real.pi) ^ d *
      Real.sqrt (2 * Real.pi / ((d : ℝ) + 2)) := by positivity
  rw [← Real.sqrt_sq hL_pos, ← Real.sqrt_sq hR_pos]; congr 1; rw [Matrix.det_equicorrelatedCov]
  have hd2_pos : 0 < (d : ℝ) + 2 := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqL : (1 / Real.sqrt ((2 * Real.pi) ^ d * (((d : ℝ) + 2) / (2 * 6 ^ d)))) ^ 2 =
      1 / ((2 * Real.pi) ^ d * (((d : ℝ) + 2) / (2 * 6 ^ d))) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hsqR : (1 / Real.sqrt Real.pi * Real.sqrt (3 / Real.pi) ^ d *
      Real.sqrt (2 * Real.pi / ((d : ℝ) + 2))) ^ 2 =
      (1 / Real.pi) * (3 / Real.pi) ^ d * (2 * Real.pi / ((d : ℝ) + 2)) := by
    rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hpi_pos.le, ← pow_mul, mul_comm d 2,
      pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [hsqL, hsqR, show (6 : ℝ) ^ d = 2 ^ d * 3 ^ d by rw [← mul_pow]; norm_num,
    mul_pow 2 Real.pi d, div_pow 3 Real.pi d]
  field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0), pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0),
    pow_ne_zero d hpi_pos.ne', hd2_pos.ne', hpi_pos.ne']

end MvPowerSeries

namespace Complex
/-- Coordinatewise imaginary pole shift $t_C(s)_j = s_j + \mathbf{1}_{j \in C} \, i$. -/
def poleShift {d : ℕ} (C : Finset (Fin d)) (s : Fin d → ℝ) (j : Fin d) : ℂ :=
  (s j : ℂ) + if j ∈ C then Complex.I else 0

/-- Unfolding definition of `Complex.poleShift`. -/
theorem poleShift_def {d : ℕ} (C : Finset (Fin d)) (s : Fin d → ℝ) (j : Fin d) :
    poleShift C s j = (s j : ℂ) + if j ∈ C then Complex.I else 0 := by rfl

@[simp, grind =] theorem poleShift_apply {d : ℕ} (C : Finset (Fin d)) (s : Fin d → ℝ) (j : Fin d) :
    poleShift C s j = (s j : ℂ) + if j ∈ C then Complex.I else 0 := by rfl

/-- On the empty critical set, `Complex.poleShift ∅ s j` equals `(s j : ℂ)`. -/
theorem poleShift_empty {d : ℕ} (s : Fin d → ℝ) (j : Fin d) :
    poleShift ∅ s j = (s j : ℂ) := by simp
end Complex

namespace Matrix

/-- Recursive multivariate Wick moment polynomial associated to $G$ and coordinate list $L$. -/
noncomputable def wickListPoly {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    List (Fin d) → MvPolynomial (Fin d) ℂ
  | [] => 1
  | j₀ :: L => MvPolynomial.C Complex.I * MvPolynomial.X j₀ * wickListPoly G L +
      ∑ idx : Fin L.length,
        MvPolynomial.C ((G j₀ (L.get idx) : ℝ) : ℂ) * wickListPoly G (L.eraseIdx idx)
termination_by L => L.length
decreasing_by
  · simp_wf
  · simp_wf; exact List.length_eraseIdx_le _ _

@[simp] theorem wickListPoly_nil {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) : wickListPoly G [] = 1 :=
  by rw [wickListPoly.eq_1]

/-- Unfolding recurrence for `Matrix.wickListPoly` on `j₀ :: L`. -/
theorem wickListPoly_cons {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (j₀ : Fin d) (L : List (Fin d)) :
    wickListPoly G (j₀ :: L) = MvPolynomial.C Complex.I * MvPolynomial.X j₀ * wickListPoly G L +
      ∑ idx : Fin L.length,
        MvPolynomial.C ((G j₀ (L.get idx) : ℝ) : ℂ) * wickListPoly G (L.eraseIdx idx) := by
  rw [wickListPoly.eq_2]

/-- Canonical list of coordinate indices realizing a multi-index $m : \mathrm{Fin}\,d \to_0
\mathbb{N}$. -/
def monomialIndexList {d : ℕ} (m : Fin d →₀ ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun j ↦ List.replicate (m j) j

/-- Multivariate Wick moment polynomial associated to $G$ and $m : \mathrm{Fin}\,d \to_0
\mathbb{N}$. -/
noncomputable def wickMomentPoly {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (m : Fin d →₀ ℕ) :
    MvPolynomial (Fin d) ℂ := wickListPoly G (monomialIndexList m)

/-- Unfolding definition of `Matrix.wickMomentPoly`. -/
theorem wickMomentPoly_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (m : Fin d →₀ ℕ) :
    wickMomentPoly G m = wickListPoly G (monomialIndexList m) := by rfl

end Matrix

namespace Matrix.PosDef

private noncomputable def padC {d : ℕ} (C : Finset (Fin d)) (u : C → ℝ) (k : Fin d) : ℝ :=
  if hk : k ∈ C then u ⟨k, hk⟩ else 0

private noncomputable def prodP {d : ℕ} (C : Finset (Fin d)) (L : List (Fin d))
    (s : Fin d → ℝ) : ℂ := (L.map (Complex.poleShift C s)).prod

private noncomputable def denomP {d : ℕ} (C : Finset (Fin d)) (s : Fin d → ℝ) : ℂ :=
  ∏ j ∈ C, ((s j : ℂ) + Complex.I)

private noncomputable def orthG {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (C : Finset (Fin d))
    (u : C → ℝ) : ℝ :=
  Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2)

private noncomputable def wickEval {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (C : Finset (Fin d))
    (L : List (Fin d)) (u : C → ℝ) : ℂ :=
  MvPolynomial.eval (fun j ↦ ((H⁻¹.mulVec (padC C u) j : ℝ) : ℂ)) (Matrix.wickListPoly H⁻¹ L)

private lemma cont_pole {d : ℕ} (C : Finset (Fin d)) (j : Fin d) :
    Continuous (fun s : Fin d → ℝ ↦ Complex.poleShift C s j) :=
  (Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const

private lemma cont_padC {d : ℕ} (C : Finset (Fin d)) (j : Fin d) :
    Continuous (fun u : C → ℝ ↦ padC C u j) := by
  by_cases hj : j ∈ C
  · simpa [padC, hj] using continuous_apply (⟨j, hj⟩ : C)
  · simpa [padC, hj] using continuous_const

private lemma cont_prodP {d : ℕ} (C : Finset (Fin d)) (L : List (Fin d)) : Continuous (prodP C L) :=
  by induction L with | nil => exact continuous_const | cons a tl ih => exact (cont_pole C a).mul ih

private lemma prod_monomialList {d : ℕ} {R : Type*} [CommMonoid R] (z : Fin d → R)
    (m : Fin d →₀ ℕ) : ((Matrix.monomialIndexList m).map z).prod = ∏ j : Fin d, z j ^ (m j) := by
  rw [Matrix.monomialIndexList]
  have haux : ∀ l : List (Fin d), ((l.flatMap fun j ↦ List.replicate (m j) j).map z).prod =
      (l.map fun j ↦ z j ^ (m j)).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, ih]
  rw [haux, ← Fin.prod_univ_def]

private lemma count_to_monomial {d : ℕ} {C : Finset (Fin d)} (L : List (Fin d)) :
    ∃ m : Fin d →₀ ℕ, ∀ s : Fin d → ℝ,
      ‖prodP C L s‖ = ∏ j : Fin d, ‖Complex.poleShift C s j‖ ^ (m j) := by
  unfold prodP; induction L with
  | nil => exact ⟨0, fun _ ↦ by simp⟩
  | cons a tl ih =>
    obtain ⟨m, hm⟩ := ih; refine ⟨m + Finsupp.single a 1, fun s ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, norm_mul, hm s, add_apply, pow_add,
      Finset.prod_mul_distrib]
    rw [mul_comm ‖Complex.poleShift C s a‖]; congr 1; rw [Finset.prod_eq_single a]; · simp
    · intro j _ hj; simp [hj.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma hasDerivAt_poleUpd {d : ℕ} (C : Finset (Fin d)) (s : Fin d → ℝ) (k m : Fin d) :
    HasDerivAt (fun x : ℝ ↦ Complex.poleShift C (Function.update s k x) m)
      (if m = k then (1 : ℂ) else 0) (s k) := by
  by_cases hmk : m = k
  · subst hmk; simp only [Complex.poleShift_apply, Function.update_self, ↓reduceIte]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s m)).add_const (if m ∈ C then Complex.I else 0)
  · simp only [hmk, ↓reduceIte, show (fun x ↦ Complex.poleShift C (Function.update s k x) m) =
      fun _ ↦ Complex.poleShift C s m by ext x; simp [Function.update_of_ne hmk]]
    exact hasDerivAt_const (s k) (Complex.poleShift C s m)

private lemma hasDerivAt_prodP {d : ℕ} (C : Finset (Fin d)) (L : List (Fin d)) (s : Fin d → ℝ)
    (k : Fin d) : HasDerivAt (fun x : ℝ ↦ prodP C L (Function.update s k x))
      (∑ idx : Fin L.length,
        (if L.get idx = k then (1 : ℂ) else 0) * prodP C (L.eraseIdx idx) s) (s k) := by
  induction L with
  | nil => simpa [prodP] using hasDerivAt_const (s k) (1 : ℂ)
  | cons a tl ih =>
    change HasDerivAt (fun x : ℝ ↦ Complex.poleShift C (Function.update s k x) a *
      prodP C tl (Function.update s k x)) _ (s k)
    refine ((hasDerivAt_poleUpd C s k a).mul ih).congr_deriv ?_; rw [Function.update_eq_self k s]
    have hsum : (∑ idx : Fin (a :: tl).length,
        (if (a :: tl).get idx = k then (1 : ℂ) else 0) * prodP C ((a :: tl).eraseIdx idx) s) =
        (if a = k then (1 : ℂ) else 0) * prodP C tl s + ∑ idx : Fin tl.length,
          (if tl.get idx = k then (1 : ℂ) else 0) *
            (Complex.poleShift C s a * prodP C (tl.eraseIdx idx) s) :=
      Fin.sum_univ_succ fun idx : Fin (tl.length + 1) ↦
        (if (a :: tl).get idx = k then (1 : ℂ) else 0) * prodP C ((a :: tl).eraseIdx idx) s
    change (if a = k then (1 : ℂ) else 0) * prodP C tl s + Complex.poleShift C s a * _ = _
    rw [hsum, Finset.mul_sum]; exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma posDef_lower {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    ∃ c > 0, ∀ s : Fin d → ℝ, c * ∑ j : Fin d, s j ^ 2 ≤ dotProduct s (H.mulVec s) := by
  let U : Matrix (Fin d) (Fin d) ℝ := hH.isHermitian.eigenvectorUnitary
  let ev : Fin d → ℝ := hH.isHermitian.eigenvalues
  obtain ⟨hUtU, hUUt, _, _, _, hquad⟩ := spectral_props hH
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun _ ↦ by simp [dotProduct]⟩
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd))
    refine ⟨Finset.univ.inf' hne ev, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hH.eigenvalues_pos i,
      fun s ↦ ?_⟩
    let y : Fin d → ℝ := Uᵀ.mulVec s
    have hsy : s = U.mulVec y := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have hnorm : ∑ j : Fin d, s j ^ 2 = ∑ i : Fin d, y i ^ 2 := by
      calc ∑ j : Fin d, s j ^ 2 = dotProduct (U.mulVec y) (U.mulVec y) := by
            rw [← hsy]; simp [dotProduct, sq]
        _ = dotProduct y ((Uᵀ * U).mulVec y) := by rw [dot_mulVec_left U y, Matrix.mulVec_mulVec]
        _ = ∑ i : Fin d, y i ^ 2 := by rw [hUtU, Matrix.one_mulVec]; simp [dotProduct, sq]
    rw [hnorm, hsy, hquad y, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg _)

/-- Integrability of $(\prod_j \|t_C(s)_j\|^{m_j}) \exp(-\frac{1}{2} s^T H s)$ on $\mathbb{R}^d$. -/
theorem integrable_prod_norm_poleShift_pow_mul_exp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (m : Fin d →₀ ℕ) :
    Integrable (fun s : Fin d → ℝ ↦
      (∏ j : Fin d, ‖Complex.poleShift C s j‖ ^ (m j)) *
        Real.exp (-(dotProduct s (H.mulVec s)) / 2)) := by
  obtain ⟨c, hc_pos, hbound⟩ := posDef_lower hH
  have hcoord : ∀ j : Fin d,
      Integrable (fun t : ℝ ↦ (|t| + 1) ^ (m j) * Real.exp (-(c / 2) * t ^ 2)) := fun j ↦ by
    let n : ℕ := m j
    let B : ℝ := Real.exp ((n : ℝ) ^ 2 / c)
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < c / 4)).const_mul B).mono'
      (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) n) (Real.exp_pos _).le)]
    have hpow : (|t| + 1) ^ n ≤ Real.exp ((n : ℝ) * |t|) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |t|]) n
    have hsq : ((n : ℝ) ^ 2 / c + -(c / 4) * t ^ 2) - ((n : ℝ) * |t| + -(c / 2) * t ^ 2) =
        (c / 2 * |t| - (n : ℝ)) ^ 2 / c := by
      rw [← sq_abs t]; field_simp [hc_pos.ne']; ring
    have hexp_le : (n : ℝ) * |t| + -(c / 2) * t ^ 2 ≤ (n : ℝ) ^ 2 / c + -(c / 4) * t ^ 2 := by
      linarith [hsq, div_nonneg (sq_nonneg (c / 2 * |t| - (n : ℝ))) hc_pos.le]
    calc (|t| + 1) ^ n * Real.exp (-(c / 2) * t ^ 2)
        ≤ Real.exp ((n : ℝ) * |t|) * Real.exp (-(c / 2) * t ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * |t| + -(c / 2) * t ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((n : ℝ) ^ 2 / c + -(c / 4) * t ^ 2) := Real.exp_le_exp.mpr hexp_le
      _ = B * Real.exp (-(c / 4) * t ^ 2) := Real.exp_add _ _
  have hcont_quad : Continuous (fun s : Fin d → ℝ ↦ dotProduct s (H.mulVec s)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact cont_sum' _ fun j _ ↦ (continuous_apply j).mul
      (cont_sum' _ fun k _ ↦ continuous_const.mul (continuous_apply k))
  have hcont : Continuous (fun s : Fin d → ℝ ↦
      (∏ j : Fin d, ‖Complex.poleShift C s j‖ ^ (m j)) *
        Real.exp (-(dotProduct s (H.mulVec s)) / 2)) :=
    (cont_prod' _ fun j _ ↦ ((cont_pole C j).norm).pow (m j)).mul
      (Real.continuous_exp.comp (hcont_quad.neg.div_const 2))
  refine (Integrable.fintype_prod (μ := fun _ ↦ volume) hcoord).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) _)
    (Real.exp_pos _).le), Finset.prod_mul_distrib, ← Real.exp_sum]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by positivity) _)
  · refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦ ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) _
    rw [Complex.norm_real, Real.norm_eq_abs]; split_ifs <;> simp
  · refine Real.exp_le_exp.mpr ?_
    rw [show ∑ j : Fin d, -(c / 2) * s j ^ 2 = -(c * ∑ j : Fin d, s j ^ 2) / 2 by
      rw [← Finset.mul_sum]; ring]
    linarith [hbound s]

private lemma integral_part_zero {d : ℕ} {f f' : (Fin d → ℝ) → ℂ} (k : Fin d)
    (hderiv : ∀ s : Fin d → ℝ, HasDerivAt (fun x : ℝ ↦ f (Function.update s k x)) (f' s) (s k))
    (hf : Integrable f) (hf' : Integrable f') : (∫ s : Fin d → ℝ, f' s) = 0 := by
  cases d with
  | zero => exact k.elim0
  | succ n =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))
      k).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
    let ins : ℝ → (Fin n → ℝ) → (Fin (n + 1) → ℝ) := @Fin.insertNth n (fun _ ↦ ℝ) k
    have hf_prod : Integrable (f ∘ e) (volume.prod (Measure.pi fun _ ↦ volume)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr (by rwa [← volume_pi])
    have hf'_prod : Integrable (f' ∘ e) (volume.prod (Measure.pi fun _ ↦ volume)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr (by rwa [← volume_pi])
    rw [volume_pi, ← hmp.integral_comp']
    change (∫ z, (f' ∘ e) z ∂(volume.prod (Measure.pi fun _ ↦ volume))) = 0
    rw [integral_prod_symm (f' ∘ e) hf'_prod]
    have hae_zero : ∀ᵐ y : Fin n → ℝ ∂(Measure.pi fun _ ↦ volume), (∫ x : ℝ, (f' ∘ e) (x, y)) = 0 :=
      by
      filter_upwards [hf_prod.prod_left_ae, hf'_prod.prod_left_ae] with y hyf hyf'
      refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x ↦ f (ins x y)) (fun x ↦ ?_)
        hyf' hyf
      have hupd : ∀ z : ℝ, Function.update (ins x y) k z = ins z y := fun z ↦ by
        ext j; dsimp only [ins]; rcases lt_trichotomy j k with hlt | rfl | hgt
        · rw [Function.update_of_ne hlt.ne, Fin.insertNth_apply_below hlt, Fin.insertNth_apply_below
          hlt]
        · rw [Function.update_self, Fin.insertNth_apply_same]
        · rw [Function.update_of_ne hgt.ne', Fin.insertNth_apply_above hgt,
          Fin.insertNth_apply_above hgt]
      have hd := hderiv (ins x y)
      have hsame : ins x y k = x := @Fin.insertNth_apply_same n (fun _ ↦ ℝ) k x y
      rw [hsame] at hd; simp_rw [hupd] at hd; exact hd
    rw [integral_congr_ae hae_zero, integral_zero]

private noncomputable def kernP {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (C : Finset (Fin d)) (u : C → ℝ) (s : Fin d → ℝ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s) +
    Complex.I * ∑ j : Fin d, (padC C u j : ℂ) * Complex.poleShift C s j)

private lemma sum_coe_dot_ind {d : ℕ} (C : Finset (Fin d)) (u : C → ℝ) :
    ∑ j : C, u j = dotProduct (padC C u) (fun j ↦ if j ∈ C then 1 else 0) := by
  simp only [dotProduct, padC]
  rw [← Finset.sum_subset (Finset.subset_univ C), ← Finset.sum_coe_sort C]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [j.property]
  · intro j _ hj; simp [hj]

private lemma kernP_exp_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (C : Finset (Fin d)) (u : C → ℝ) (s : Fin d → ℝ) :
    let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
    (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s) +
      Complex.I * ∑ j : Fin d, (padC C u j : ℂ) * Complex.poleShift C s j) =
      (-(1 / 2 : ℂ) * quadFormℂ H (fun j ↦ (s j : ℂ)) +
        ∑ j : Fin d, (Complex.I * ((padC C u j - H.mulVec ind j : ℝ) : ℂ)) * (s j : ℂ)) +
      (((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind) - ∑ j : C, u j : ℝ) : ℂ) := by
  intro ind
  have hsymm : ∀ j k, H j k = H k j := fun j k ↦
    congr_fun (congr_fun (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian).symm j) k
  have hpole : ∀ j : Fin d, Complex.poleShift C s j = (s j : ℂ) + Complex.I * (ind j : ℂ) :=
    fun j ↦ by simp [Complex.poleShift_apply, ind]; split_ifs <;> simp
  simp only [quadFormℂ]; simp_rw [hpole, sum_coe_dot_ind C u]
  have hsym_sum : (∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * (ind j : ℂ) * (s k : ℂ)) =
      ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * (s j : ℂ) * (ind k : ℂ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hsymm k j]; ring
  have hquad : (∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * ((s j : ℂ) + Complex.I * (ind j : ℂ)) *
      ((s k : ℂ) + Complex.I * (ind k : ℂ))) = quadFormℂ H (fun j ↦ (s j : ℂ)) -
      quadFormℂ H (fun j ↦ (ind j : ℂ)) + 2 * Complex.I * ∑ j : Fin d, ∑ k : Fin d,
        (H j k : ℂ) * (s j : ℂ) * (ind k : ℂ) := by
    calc _ = quadFormℂ H (fun j ↦ (s j : ℂ)) - quadFormℂ H (fun j ↦ (ind j : ℂ)) +
          Complex.I * ((∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * (s j : ℂ) * (ind k : ℂ)) +
            (∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * (ind j : ℂ) * (s k : ℂ))) := by
          simp only [quadFormℂ, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            ring_nf; rw [Complex.I_sq]; ring
      _ = _ := by rw [hsym_sum]; ring
  have hlin : Complex.I * (∑ j : Fin d, (padC C u j : ℂ) * ((s j : ℂ) + Complex.I * (ind j : ℂ))) =
      (∑ j : Fin d, Complex.I * (padC C u j : ℂ) * (s j : ℂ)) - ((dotProduct (padC C u) ind : ℝ) :
        ℂ) := by
    rw [Finset.mul_sum]; simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf; rw [Complex.I_sq]; ring
  rw [hquad, hlin, ← ofReal_dot_mulVec H ind]
  simp only [quadFormℂ, Matrix.mulVec, dotProduct, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [show (∑ j : Fin d,
        (Complex.I * ((padC C u j : ℂ) - ∑ k : Fin d, (H j k : ℂ) * (ind k : ℂ))) * (s j : ℂ)) =
      (∑ j : Fin d, Complex.I * (padC C u j : ℂ) * (s j : ℂ)) -
        Complex.I * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * (s j : ℂ) * (ind k : ℂ) by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Complex.I * ((padC C u j : ℂ) - ∑ k : Fin d, (H j k : ℂ) * (ind k : ℂ))) * (s j : ℂ) =
      Complex.I * (padC C u j : ℂ) * (s j : ℂ) -
        Complex.I * ((∑ k : Fin d, (H j k : ℂ) * (ind k : ℂ)) * (s j : ℂ)) by ring]
    congr 2; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  push_cast; ring

private lemma norm_kernP_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (C : Finset (Fin d)) (u : C → ℝ) (s : Fin d → ℝ) :
    let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
    ‖kernP H C u s‖ = Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind)) *
      Real.exp (-(dotProduct s (H.mulVec s)) / 2) * Real.exp (-∑ j : C, u j) := by
  intro ind
  have hexp := kernP_exp_eq hH C u s; dsimp only at hexp
  rw [kernP, hexp, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]; congr 1
  rw [← ofReal_dot_mulVec H s, Complex.add_re, Complex.add_re,
    show (∑ j : Fin d, (Complex.I * ((padC C u j - H.mulVec ind j : ℝ) : ℂ)) * (s j : ℂ)).re = 0 by
      rw [Complex.re_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Complex.mul_re],
    add_zero, Complex.ofReal_re, show -(1 / 2 : ℂ) * ((dotProduct s (H.mulVec s) : ℝ) : ℂ) =
      ((-(dotProduct s (H.mulVec s)) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]; ring

private lemma integral_kernP {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (C : Finset (Fin d)) (u : C → ℝ) :
    (∫ s : Fin d → ℝ, kernP H C u s) =
      ((Real.sqrt ((2 * Real.pi) ^ d / H.det) : ℝ) : ℂ) * ((orthG H C u : ℝ) : ℂ) := by
  let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
  let v : Fin d → ℝ := padC C u - H.mulVec ind
  let w : Fin d → ℂ := fun j ↦ Complex.I * (v j : ℂ)
  have hexp_eq : ∀ s : Fin d → ℝ, kernP H C u s =
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * (s j : ℂ) * (s k : ℂ) +
        ∑ j : Fin d, w j * (s j : ℂ)) *
      Complex.exp (((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind) - ∑ j : C, u j : ℝ)) := fun s ↦ by
    rw [kernP, kernP_exp_eq hH C u s, Complex.exp_add]; rfl
  have hw_eval := hH.integral_cexp_neg_quad_add_linear w
  change _ = ((Real.sqrt ((2 * Real.pi) ^ d / H.det) : ℝ) : ℂ) *
    Complex.exp ((1 / 2 : ℂ) * quadFormℂ H⁻¹ w) at hw_eval
  simp_rw [hexp_eq, integral_mul_const, hw_eval, mul_assoc, ← Complex.exp_add]
  congr 1; unfold orthG; rw [Complex.ofReal_exp]; congr 1
  rw [show (1 / 2 : ℂ) * quadFormℂ H⁻¹ w = ((-(1 / 2 : ℝ) * dotProduct v (H⁻¹.mulVec v) : ℝ) : ℂ) by
    rw [Complex.ofReal_mul, ofReal_dot_mulVec H⁻¹ v]
    simp only [quadFormℂ, w, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring_nf; rw [Complex.I_sq]; ring, ← Complex.ofReal_add]; congr 1
  have hHunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hv_expand : dotProduct v (H⁻¹.mulVec v) = dotProduct (padC C u) (H⁻¹.mulVec (padC C u))
      - 2 * ∑ j : C, u j + dotProduct ind (H.mulVec ind) := by
    simp only [v, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
      show H⁻¹.mulVec (H.mulVec ind) = ind by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hHunit, Matrix.one_mulVec]]
    have hsym_dot : dotProduct (H.mulVec ind) (H⁻¹.mulVec (padC C u)) =
        dotProduct (padC C u) ind := by
      rw [dot_mulVec_left H ind, Matrix.isHermitian_iff_isSymm.mp hH.isHermitian,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hHunit, Matrix.one_mulVec, dotProduct_comm]
    linarith [dotProduct_comm (H.mulVec ind) ind, sum_coe_dot_ind C u]
  have hsub : dotProduct (padC C u) (H⁻¹.mulVec (padC C u)) =
      dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u) := by
    simp only [dotProduct, Matrix.mulVec, padC]
    rw [← Finset.sum_subset (Finset.subset_univ C), ← Finset.sum_coe_sort C]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [j.property, ↓reduceDIte]; congr 1
      rw [← Finset.sum_subset (Finset.subset_univ C), ← Finset.sum_coe_sort C]
      · exact Finset.sum_congr rfl fun k _ ↦ by simp [k.property, Matrix.submatrix_apply]
      · intro k _ hk; simp [hk]
    · intro j _ hj; simp [hj]
  rw [hv_expand, hsub]; ring

private lemma int_prodP_kernP {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (u : C → ℝ) (L : List (Fin d)) :
    Integrable (fun s : Fin d → ℝ ↦ prodP C L s * kernP H C u s) := by
  obtain ⟨m, hm⟩ := count_to_monomial (C := C) L
  let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
  let K : ℝ := Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind)) * Real.exp (-∑ j : C, u j)
  have hcont : Continuous (fun s : Fin d → ℝ ↦ prodP C L s * kernP H C u s) :=
    (cont_prodP C L).mul (Complex.continuous_exp.comp ((continuous_const.mul (cont_sum' _ fun j _ ↦
      cont_sum' _ fun k _ ↦ (continuous_const.mul (cont_pole C j)).mul (cont_pole C k))).add
      (continuous_const.mul (cont_sum' _ fun j _ ↦ continuous_const.mul (cont_pole C j)))))
  refine ((hH.integrable_prod_norm_poleShift_pow_mul_exp C m).const_mul K).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul, norm_kernP_eq hH C u s, hm s]; exact le_of_eq (by ring)

private lemma hasDerivAt_kernP {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (C : Finset (Fin d)) (u : C → ℝ) (s : Fin d → ℝ) (k : Fin d) :
    HasDerivAt (fun x : ℝ ↦ kernP H C u (Function.update s k x))
      ((-(∑ m : Fin d, (H k m : ℂ) * Complex.poleShift C s m) + Complex.I * (padC C u k : ℂ)) *
        kernP H C u s) (s k) := by
  have hsymm : ∀ j m, H j m = H m j := fun j m ↦
    congr_fun (congr_fun (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian).symm j) m
  have hp := hasDerivAt_poleUpd C s k
  have hq : HasDerivAt (fun x : ℝ ↦ quadFormℂ H (Complex.poleShift C (Function.update s k x)))
      (2 * ∑ m : Fin d, (H k m : ℂ) * Complex.poleShift C s m) (s k) := by
    unfold quadFormℂ; refine (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun m _ ↦
      ((hp j).const_mul (H j m : ℂ)).mul (hp m)).congr_deriv ?_
    rw [Function.update_eq_self k s]; simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ j : Fin d, ∑ m : Fin d,
          (H j m : ℂ) * (if j = k then 1 else 0) * Complex.poleShift C s m) =
        ∑ m : Fin d, (H k m : ℂ) * Complex.poleShift C s m := by
      rw [Finset.sum_eq_single k]; · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h2 : (∑ j : Fin d, ∑ m : Fin d,
          (H j m : ℂ) * Complex.poleShift C s j * (if m = k then 1 else 0)) =
        ∑ m : Fin d, (H k m : ℂ) * Complex.poleShift C s m := by
      calc _ = ∑ j : Fin d, (H j k : ℂ) * Complex.poleShift C s j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_eq_single k]; · simp
            · intro m _ hmk; simp [hmk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
        _ = ∑ m : Fin d, (H k m : ℂ) * Complex.poleShift C s m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hsymm m k]
    rw [h1, h2]; ring
  have hl : HasDerivAt (fun x : ℝ ↦ ∑ m : Fin d, (padC C u m : ℂ) *
      Complex.poleShift C (Function.update s k x) m) (padC C u k : ℂ) (s k) := by
    refine (HasDerivAt.fun_sum fun m _ ↦ (hp m).const_mul (padC C u m : ℂ)).congr_deriv ?_
    rw [Finset.sum_eq_single k]; · simp
    · intro m _ hmk; simp [hmk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hexp : HasDerivAt (fun x : ℝ ↦ kernP H C u (Function.update s k x))
      (Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C (Function.update s k (s k))) +
        Complex.I * ∑ m : Fin d, (padC C u m : ℂ) *
          Complex.poleShift C (Function.update s k (s k)) m) *
      (-(1 / 2 : ℂ) * (2 * ∑ m : Fin d, (H k m : ℂ) * Complex.poleShift C s m) +
        Complex.I * (padC C u k : ℂ))) (s k) :=
    HasDerivAt.cexp (((hq.const_mul (-(1 / 2 : ℂ))).add (hl.const_mul Complex.I)))
  rw [Function.update_eq_self k s] at hexp; exact hexp.congr_deriv (by unfold kernP; ring)

private lemma stein_wick {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (C : Finset (Fin d)) (u : C → ℝ) (L : List (Fin d)) :
    (∫ s : Fin d → ℝ, prodP C L s * kernP H C u s) =
      wickEval H C L u * (∫ s : Fin d → ℝ, kernP H C u s) := by
  have hHunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  let invC : Fin d → Fin d → ℂ := fun j k ↦ ((H⁻¹ j k : ℝ) : ℂ)
  suffices ∀ n : ℕ, ∀ M : List (Fin d), M.length = n →
      (∫ s : Fin d → ℝ, prodP C M s * kernP H C u s) =
      wickEval H C M u * (∫ s : Fin d → ℝ, kernP H C u s) from this L.length L rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hlen; cases M with
    | nil => simp [prodP, wickEval]
    | cons j₀ tl =>
      have htl_lt : tl.length < n := by simp [← hlen]
      let g_k : Fin d → (Fin d → ℝ) → ℂ := fun k s ↦
        (∑ idx : Fin tl.length, (if tl.get idx = k then (1 : ℂ) else 0) *
          (prodP C (tl.eraseIdx idx) s * kernP H C u s)) -
          (∑ m : Fin d, ((H k m : ℝ) : ℂ) * (prodP C (m :: tl) s * kernP H C u s)) +
          (Complex.I * (padC C u k : ℂ)) * (prodP C tl s * kernP H C u s)
      have hg_int : ∀ k : Fin d, Integrable (g_k k) := fun k ↦
        Integrable.add (Integrable.sub
          (int_sum' _ fun idx _ ↦ (int_prodP_kernP hH C u (tl.eraseIdx idx)).const_mul _)
          (int_sum' _ fun m _ ↦ (int_prodP_kernP hH C u (m :: tl)).const_mul _))
          ((int_prodP_kernP hH C u tl).const_mul _)
      have hzero_k : ∀ k : Fin d, (∫ s : Fin d → ℝ, g_k k s) = 0 := fun k ↦
        integral_part_zero k (f := fun s ↦ prodP C tl s * kernP H C u s)
          (fun s ↦ by
            have hd := (hasDerivAt_prodP C tl s k).mul (hasDerivAt_kernP hH C u s k)
            rw [Function.update_eq_self k s] at hd; refine hd.congr_deriv ?_
            simp only [g_k, prodP, List.map_cons, List.prod_cons, Finset.sum_mul]
            rw [show ∀ A P Q R Z : ℂ, A + P * ((-Q + R) * Z) = A - Q * (P * Z) + R * (P * Z)
              from fun _ _ _ _ _ ↦ by ring]
            congr 1; congr 1
            · exact Finset.sum_congr rfl fun _ _ ↦ by ring
            · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
          (int_prodP_kernP hH C u tl) (hg_int k)
      have hsum_zero : (∫ s : Fin d → ℝ, ∑ k : Fin d, invC j₀ k * g_k k s) = 0 := by
        rw [integral_sum' _ fun k _ ↦ (hg_int k).const_mul _]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hzero_k k, mul_zero]
      let F1 : (Fin d → ℝ) → ℂ := fun s ↦ ∑ idx : Fin tl.length,
        invC j₀ (tl.get idx) * (prodP C (tl.eraseIdx idx) s * kernP H C u s)
      let F2 : (Fin d → ℝ) → ℂ := fun s ↦ prodP C (j₀ :: tl) s * kernP H C u s
      let F3 : (Fin d → ℝ) → ℂ := fun s ↦ (Complex.I * ((H⁻¹.mulVec (padC C u) j₀ : ℝ) : ℂ)) *
        (prodP C tl s * kernP H C u s)
      have hpt : ∀ s : Fin d → ℝ, (∑ k : Fin d, invC j₀ k * g_k k s) = F1 s - F2 s + F3 s :=
        fun s ↦ by
        simp only [g_k, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; congr 2
        · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [Finset.sum_eq_single (tl.get idx)]; · simp
          · intro k _ hk; rw [ite_eq_right_iff.mpr fun h ↦ (hk.symm h).elim, zero_mul, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          have hstep : ∀ m : Fin d, (∑ k : Fin d, invC j₀ k * (((H k m : ℝ) : ℂ) *
              (prodP C (m :: tl) s * kernP H C u s))) =
              (if j₀ = m then 1 else 0) * (prodP C (m :: tl) s * kernP H C u s) := fun m ↦ by
            simp_rw [← mul_assoc (invC j₀ _) ((H _ m : ℝ) : ℂ)]; rw [← Finset.sum_mul]; congr 1
            have hm1 := congr_fun (congr_fun (Matrix.nonsing_inv_mul H hHunit) j₀) m
            rw [Matrix.mul_apply, Matrix.one_apply] at hm1
            have hm2 := congr_arg (Complex.ofReal : ℝ → ℂ) hm1
            simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hm2
            split_ifs at hm2 ⊢ <;> simpa [invC] using hm2
          simp_rw [hstep]; rw [Finset.sum_eq_single j₀]; · simp [F2]
          · intro m _ hm; rw [ite_eq_right_iff.mpr fun h ↦ (hm.symm h).elim, zero_mul]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · simp only [F3, invC, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
            Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hpt] at hsum_zero
      have hint1 : Integrable F1 := int_sum' _ fun idx _ ↦
        (int_prodP_kernP hH C u (tl.eraseIdx idx)).const_mul _
      have hint2 : Integrable F2 := int_prodP_kernP hH C u (j₀ :: tl)
      have hint3 : Integrable F3 := (int_prodP_kernP hH C u tl).const_mul _
      have hlin : (∫ s, F1 s - F2 s + F3 s) = (∫ s, F1 s) - (∫ s, F2 s) + (∫ s, F3 s) :=
        (integral_add (hint1.sub hint2) hint3).trans (congrArg (· + _) (integral_sub hint1 hint2))
      have hF1 : ∫ s, F1 s = ∑ idx : Fin tl.length, invC j₀ (tl.get idx) *
          ∫ s, prodP C (tl.eraseIdx idx) s * kernP H C u s := by
        dsimp only [F1]; rw [integral_sum' Finset.univ (f := fun (idx : Fin tl.length) s ↦
          invC j₀ (tl.get idx) * (prodP C (tl.eraseIdx idx) s * kernP H C u s))
          (fun idx _ ↦ (int_prodP_kernP hH C u (tl.eraseIdx idx)).const_mul _)]
        exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
      rw [hlin, hF1, show ∫ s, F3 s = (Complex.I * ((H⁻¹.mulVec (padC C u) j₀ : ℝ) : ℂ)) *
        ∫ s, prodP C tl s * kernP H C u s from integral_const_mul _ _] at hsum_zero
      have herase : ∀ idx : Fin tl.length, (∫ s, prodP C (tl.eraseIdx idx) s * kernP H C u s) =
          wickEval H C (tl.eraseIdx idx) u * (∫ s, kernP H C u s) := fun idx ↦
        ih (tl.eraseIdx idx).length (Nat.lt_of_le_of_lt (List.length_eraseIdx_le tl idx) htl_lt)
          (tl.eraseIdx idx) rfl
      change (∫ s, F2 s) = _
      rw [show (∫ s, F2 s) = (Complex.I * ((H⁻¹.mulVec (padC C u) j₀ : ℝ) : ℂ)) *
          (∫ s, prodP C tl s * kernP H C u s) + ∑ idx : Fin tl.length, invC j₀ (tl.get idx) *
            ∫ s, prodP C (tl.eraseIdx idx) s * kernP H C u s by linear_combination -hsum_zero,
        ih tl.length htl_lt tl rfl]; simp_rw [herase]
      simp only [wickEval, invC, Matrix.wickListPoly_cons, map_add, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, map_sum, mul_assoc]; rw [add_mul, Finset.sum_mul]
      exact congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma laplace_pole1 (x : ℝ) : Complex.I / ((x : ℂ) + Complex.I) =
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ((x : ℂ) + Complex.I) * (u : ℂ)) := by
  let α : ℂ := Complex.I * ((x : ℂ) + Complex.I)
  have hα_re : α.re = -1 := by
    simp only [α, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      Complex.add_im, Complex.ofReal_im, Complex.I_im]; ring
  have hα_ne : α ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hα_re; norm_num at hα_re
  let f : ℝ → ℂ := fun u ↦ (1 / α) * Complex.exp (α * (u : ℂ))
  let f' : ℝ → ℂ := fun u ↦ Complex.exp (α * (u : ℂ))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' u) u := fun u _ ↦ by
    refine (((show HasDerivAt (fun v : ℝ ↦ α * (v : ℂ)) α u by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul α).cexp).const_mul (1 /
        α)).congr_deriv ?_
    simp only [f']; field_simp [hα_ne]
  have hnorm_exp : ∀ u : ℝ, ‖Complex.exp (α * (u : ℂ))‖ = Real.exp (-u) := fun u ↦ by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, hα_re]
  have htop : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      show (fun u : ℝ ↦ ‖f u‖) = fun u : ℝ ↦ ‖1 / α‖ * Real.exp (-u) by ext u; simp [f, hnorm_exp],
      show (0 : ℝ) = ‖1 / α‖ * 0 by ring]
    exact (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ((integrableOn_exp_neg_Ioi 0).mono'
    (by fun_prop) (Eventually.of_forall fun u ↦ by rw [hnorm_exp u])) htop
  rw [show f 0 = 1 / α by simp [f], zero_sub] at hftc
  change Complex.I / ((x : ℂ) + Complex.I) = ∫ u in Set.Ioi (0 : ℝ), f' u; rw [hftc]
  have hxI : (x : ℂ) + Complex.I ≠ 0 := fun h ↦ by have := congr_arg Complex.im h; simp at this
  simp only [α]; field_simp [hxI, Complex.I_ne_zero]; rw [Complex.I_sq]

private noncomputable def jointK {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (C : Finset (Fin d))
    (L : List (Fin d)) (s : Fin d → ℝ) (u : C → ℝ) : ℂ := prodP C L s * kernP H C u s

private lemma wickList_main {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (L : List (Fin d)) :
    Integrable (fun s : Fin d → ℝ ↦
      prodP C L s * Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) / denomP C s) ∧
    IntegrableOn (fun u : C → ℝ ↦ wickEval H C L u * ((orthG H C u : ℝ) : ℂ))
      (Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))) ∧
    (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
        (∫ s : Fin d → ℝ, prodP C L s * Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C
          s)) / denomP C s) =
      ((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det) : ℝ) : ℂ) *
        ∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)), wickEval H C L u * ((orthG H C u :
          ℝ) : ℂ) := by
  let orthC : Set (C → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))
  let μC : Measure (C → ℝ) := volume.restrict orthC
  have hμpi : μC = Measure.pi (fun _ : C ↦ volume.restrict (Set.Ioi (0 : ℝ))) :=
    Measure.restrict_pi_pi (μ := fun _ ↦ volume) (fun _ : C ↦ Set.Ioi (0 : ℝ))
  have hpole_prod : ∀ s : Fin d → ℝ, Complex.I ^ C.card / denomP C s =
      ∫ u : C → ℝ, Complex.exp (Complex.I * ∑ j : Fin d, (padC C u j : ℂ) * Complex.poleShift C s j)
        ∂μC := fun s ↦ by
    unfold denomP; rw [← Finset.prod_coe_sort C, ← Fintype.card_coe C,
      show Complex.I ^ Fintype.card C = ∏ _ : C, Complex.I by simp, ← Finset.prod_div_distrib]
    simp_rw [laplace_pole1]; rw [hμpi, ← integral_fintype_prod_eq_prod]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    change (∏ i : C, Complex.exp (Complex.I * ((s i.val : ℂ) + Complex.I) * (u i : ℂ))) =
      Complex.exp (Complex.I * ∑ j : Fin d, (padC C u j : ℂ) * Complex.poleShift C s j)
    rw [← Complex.exp_sum]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ C), ← Finset.sum_coe_sort C]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [padC, Complex.poleShift_apply, j.property]; ring
    · intro j _ hj; simp [padC, hj]
  have hF_int : Integrable (Function.uncurry (jointK H C L)) (volume.prod μC) := by
    obtain ⟨m, hm⟩ := count_to_monomial (C := C) L
    let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
    let f1 : (Fin d → ℝ) → ℝ := fun s ↦ Real.exp ((1 / 2 : ℝ) * dotProduct ind (H.mulVec ind)) *
      ((∏ j : Fin d, ‖Complex.poleShift C s j‖ ^ (m j)) * Real.exp (-(dotProduct s (H.mulVec s)) /
        2))
    let f2 : (C → ℝ) → ℝ := fun u ↦ Real.exp (-∑ j : C, u j)
    have hf1 : Integrable f1 volume := (hH.integrable_prod_norm_poleShift_pow_mul_exp C m).const_mul
      _
    have hf2 : Integrable f2 μC := by
      rw [hμpi, show f2 = fun u : C → ℝ ↦ ∏ j : C, Real.exp (-u j) by
        ext u; simp [f2, ← Real.exp_sum, Finset.sum_neg_distrib]]
      exact Integrable.fintype_prod (f := fun (_ : C) (t : ℝ) ↦ Real.exp (-t)) fun _ ↦
        (integrableOn_exp_neg_Ioi 0).integrable
    have hcontF : Continuous (Function.uncurry (jointK H C L)) :=
      ((cont_prodP C L).comp continuous_fst).mul (Complex.continuous_exp.comp
        ((continuous_const.mul (cont_sum' _ fun j _ ↦ cont_sum' _ fun k _ ↦
          (continuous_const.mul ((cont_pole C j).comp continuous_fst)).mul ((cont_pole C k).comp
            continuous_fst))).add
        (continuous_const.mul (cont_sum' _ fun j _ ↦
          (Complex.continuous_ofReal.comp ((cont_padC C j).comp continuous_snd)).mul ((cont_pole C
            j).comp continuous_fst)))))
    refine (hf1.mul_prod hf2).mono' hcontF.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, jointK, f1, f2, norm_mul, norm_kernP_eq hH C p.2 p.1, hm p.1]
    exact le_of_eq (by ring)
  have hpt_s : ∀ s : Fin d → ℝ, Complex.I ^ C.card * (prodP C L s *
      Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) / denomP C s) =
      ∫ u : C → ℝ, jointK H C L s u ∂μC := fun s ↦ by
    rw [show Complex.I ^ C.card * (prodP C L s *
          Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) / denomP C s) =
        (prodP C L s * Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s))) *
          (Complex.I ^ C.card / denomP C s) by ring, hpole_prod s, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by
      simp only [jointK, kernP, Complex.exp_add]; ring)
  have hint_s : Integrable (fun s : Fin d → ℝ ↦
      prodP C L s * Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) /
        denomP C s) := by
    have hI : Complex.I ^ C.card ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hint_prod := hF_int.integral_prod_left; simp_rw [Function.uncurry, ← hpt_s] at hint_prod
    simpa [← mul_assoc, inv_mul_cancel₀ hI] using hint_prod.const_mul (Complex.I ^ C.card)⁻¹
  have hinner : ∀ u : C → ℝ, (∫ s : Fin d → ℝ, jointK H C L s u) =
      ((Real.sqrt ((2 * Real.pi) ^ d / H.det) : ℝ) : ℂ) *
        (wickEval H C L u * ((orthG H C u : ℝ) : ℂ)) := fun u ↦ by
    simp only [jointK, stein_wick hH C u L, integral_kernP hH C u]; ring
  have h2pi_pos : 0 < (2 * Real.pi) ^ d := pow_pos (mul_pos zero_lt_two Real.pi_pos) d
  have hpre_pos : 0 < Real.sqrt ((2 * Real.pi) ^ d / H.det) :=
    Real.sqrt_pos.mpr (div_pos h2pi_pos hH.det_pos)
  have hint_u : IntegrableOn (fun u : C → ℝ ↦ wickEval H C L u * ((orthG H C u : ℝ) : ℂ)) orthC :=
    by
    have hprod_r : Integrable (fun u : C → ℝ ↦ ∫ s : Fin d → ℝ, jointK H C L s u) μC :=
      hF_int.swap.integral_prod_left
    simp_rw [hinner] at hprod_r
    have hne : ((Real.sqrt ((2 * Real.pi) ^ d / H.det) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpre_pos.ne'
    simpa [IntegrableOn, μC, ← mul_assoc, inv_mul_cancel₀ hne] using
      hprod_r.const_mul (((Real.sqrt ((2 * Real.pi) ^ d / H.det) : ℝ) : ℂ)⁻¹)
  refine ⟨hint_s, hint_u, ?_⟩
  rw [show (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) * (∫ s : Fin d → ℝ,
        prodP C L s * Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) /
          denomP C s) =
      (1 / ((2 * Real.pi : ℂ) ^ d)) * (Complex.I ^ C.card * ∫ s : Fin d → ℝ,
        prodP C L s * Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) /
          denomP C s) by ring,
    show Complex.I ^ C.card * (∫ s : Fin d → ℝ,
        prodP C L s * Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) /
          denomP C s) = ∫ s : Fin d → ℝ, ∫ u : C → ℝ, jointK H C L s u ∂μC by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall hpt_s),
    integral_integral_swap hF_int]
  simp_rw [hinner]; rw [integral_const_mul, ← mul_assoc]; congr 1
  have hreal_eq : (1 / (2 * Real.pi) ^ d) * Real.sqrt ((2 * Real.pi) ^ d / H.det) =
      1 / Real.sqrt ((2 * Real.pi) ^ d * H.det) := by
    rw [Real.sqrt_div h2pi_pos.le, Real.sqrt_mul h2pi_pos.le]
    have hsq := Real.sq_sqrt h2pi_pos.le
    field_simp [h2pi_pos.ne', Real.sqrt_ne_zero'.mpr h2pi_pos, Real.sqrt_ne_zero'.mpr hH.det_pos]
    linarith
  simpa using congr_arg (Complex.ofReal : ℝ → ℂ) hreal_eq

/-- Positive-orthant integrability of the Wick moment polynomial against the restricted Gaussian
density. -/
theorem integrableOn_wickMomentPoly_mul_exp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (m : Fin d →₀ ℕ) :
    IntegrableOn (fun u : C → ℝ ↦
      MvPolynomial.eval (fun j ↦
        ((H⁻¹.mulVec (fun k ↦ if hk : k ∈ C then u ⟨k, hk⟩ else 0) j : ℝ) : ℂ))
        (Matrix.wickMomentPoly H⁻¹ m) *
      ((Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2) : ℝ) : ℂ))
      (Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))) :=
  (wickList_main hH C (Matrix.monomialIndexList m)).2.1

/-- Simple-pole Fourier--Laplace Gaussian identity for a constant numerator ($P = 1$). -/
theorem integral_cexp_poleShift_div_prod {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) :
    (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
        (∫ s : Fin d → ℝ, Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
          (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
            (∏ j ∈ C, ((s j : ℂ) + Complex.I))) =
      (((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
        ∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
          Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2) : ℝ) :
        ℂ) := by
  have h := (wickList_main hH C []).2.2
  simp only [prodP, List.map_nil, List.prod_nil, one_mul, wickEval, Matrix.wickListPoly_nil,
    map_one, quadFormℂ, denomP, orthG] at h
  rw [h, Complex.ofReal_mul]; congr 1
  change _ = Complex.ofRealLI (∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)), _)
  rw [← Complex.ofRealLI.integral_comp_comm]; rfl

/-- Simple-pole Fourier--Laplace Wick identity for a linear numerator $\sum_j v_j t_C(s)_j$. -/
theorem integral_linear_mul_cexp_poleShift_div_prod {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (v : Fin d → ℝ) :
    (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
        (∫ s : Fin d → ℝ, (∑ j : Fin d, (v j : ℂ) * Complex.poleShift C s j) *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
            (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
          (∏ j ∈ C, ((s j : ℂ) + Complex.I))) =
      Complex.I * (((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
        ∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
          dotProduct v (H⁻¹.mulVec (fun k ↦ if hk : k ∈ C then u ⟨k, hk⟩ else 0)) *
            Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2) :
        ℝ) : ℂ) := by
  have h1 : ∀ j₀ : Fin d, Integrable (fun s : Fin d → ℝ ↦ Complex.poleShift C s j₀ *
      Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) / denomP C s) ∧
      (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) * (∫ s : Fin d → ℝ, Complex.poleShift C s j₀ *
        Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) / denomP C s) =
      ((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det) : ℝ) : ℂ) *
        ∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
          wickEval H C [j₀] u * ((orthG H C u : ℝ) : ℂ) := fun j₀ ↦ by
    have hw := wickList_main hH C [j₀]
    simp only [prodP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hw
    exact ⟨hw.1, hw.2.2⟩
  change (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) * (∫ s : Fin d → ℝ,
    (∑ j : Fin d, (v j : ℂ) * Complex.poleShift C s j) *
      Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) / denomP C s) = _
  rw [show (fun s : Fin d → ℝ ↦ (∑ j : Fin d, (v j : ℂ) * Complex.poleShift C s j) *
        Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) / denomP C s) =
      fun s ↦ ∑ j₀ : Fin d, (v j₀ : ℂ) * (Complex.poleShift C s j₀ *
        Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) / denomP C s) by
    ext s; simp only [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_sum' _ (fun j₀ _ ↦ (h1 j₀).1.const_mul _), Finset.mul_sum]
  have hcoord : ∀ j₀ : Fin d, (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
      (∫ s : Fin d → ℝ, (v j₀ : ℂ) * (Complex.poleShift C s j₀ *
        Complex.exp (-(1 / 2 : ℂ) * quadFormℂ H (Complex.poleShift C s)) / denomP C s)) =
      ((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det) : ℝ) : ℂ) *
        ∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
          (v j₀ : ℂ) * (wickEval H C [j₀] u * ((orthG H C u : ℝ) : ℂ)) := fun j₀ ↦ by
    rw [integral_const_mul, ← mul_left_comm (v j₀ : ℂ), (h1 j₀).2, ← mul_assoc,
      mul_comm (v j₀ : ℂ), mul_assoc, ← integral_const_mul]
  simp_rw [hcoord, ← Finset.mul_sum]
  rw [← integral_sum' _ (fun j₀ _ ↦ ((wickList_main hH C [j₀]).2.1).const_mul _)]
  have heval1 : ∀ u : C → ℝ,
      (∑ j₀ : Fin d, (v j₀ : ℂ) * (wickEval H C [j₀] u * ((orthG H C u : ℝ) : ℂ))) =
      Complex.I * (((dotProduct v (H⁻¹.mulVec (padC C u)) * orthG H C u : ℝ) : ℂ)) := fun u ↦ by
    simp only [wickEval, Matrix.wickListPoly_cons, List.length_nil, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Matrix.wickListPoly_nil, mul_one, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, dotProduct, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [heval1, integral_const_mul]; rw [← mul_left_comm Complex.I, Complex.ofReal_mul]; congr 2
  change _ = Complex.ofRealLI (∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)), _)
  rw [← Complex.ofRealLI.integral_comp_comm]; rfl

/-- Simple-pole Fourier--Laplace Wick identity for a cubic monomial $t_C(s)_{j_0} t_C(s)_{k_0}
t_C(s)_{l_0}$. -/
theorem integral_cubic_mul_cexp_poleShift_div_prod {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (j₀ k₀ l₀ : Fin d) :
    (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
        (∫ s : Fin d → ℝ, (Complex.poleShift C s j₀ * Complex.poleShift C s k₀ *
          Complex.poleShift C s l₀) *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
            (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
          (∏ j ∈ C, ((s j : ℂ) + Complex.I))) =
      Complex.I * (((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det)) *
        ∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
          (let μ := H⁻¹.mulVec (fun k ↦ if hk : k ∈ C then u ⟨k, hk⟩ else 0);
           -μ j₀ * μ k₀ * μ l₀ + (H⁻¹ k₀ l₀ * μ j₀ + H⁻¹ j₀ l₀ * μ k₀ + H⁻¹ j₀ k₀ * μ l₀)) *
            Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2) :
        ℝ) : ℂ) := by
  have h := (wickList_main hH C [j₀, k₀, l₀]).2.2
  simp only [prodP, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc, quadFormℂ, denomP] at h; rw [h]
  have heval : ∀ (G : Matrix (Fin d) (Fin d) ℝ) (μ : Fin d → ℝ),
      MvPolynomial.eval (fun j ↦ ((μ j : ℝ) : ℂ)) (Matrix.wickListPoly G [j₀, k₀, l₀]) =
        Complex.I * (((-μ j₀ * μ k₀ * μ l₀ +
          (G k₀ l₀ * μ j₀ + G j₀ l₀ * μ k₀ + G j₀ k₀ * μ l₀) : ℝ) : ℂ)) := fun G μ ↦ by
    have hw3 := Matrix.wickListPoly_cons G j₀ [k₀, l₀]
    dsimp only [List.length_cons, List.length_nil] at hw3; rw [Fin.sum_univ_two] at hw3
    simp only [Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero,
      List.tail_cons, Fin.val_one, List.getElem_cons_succ, List.eraseIdx_cons_succ] at hw3
    have hw2 := Matrix.wickListPoly_cons G k₀ [l₀]
    dsimp only [List.length_cons, List.length_nil] at hw2; rw [Fin.sum_univ_one] at hw2
    simp only [Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero,
      List.tail_cons, Matrix.wickListPoly_nil, mul_one] at hw2
    have hw1 : ∀ a : Fin d, Matrix.wickListPoly G [a] = MvPolynomial.C Complex.I * MvPolynomial.X a
      := fun a ↦ by simp [Matrix.wickListPoly_cons]
    rw [hw3, hw2, hw1 l₀, hw1 k₀]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
    ring_nf; rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]; ring
  have hpull : ∀ u : C → ℝ, wickEval H C [j₀, k₀, l₀] u * ((orthG H C u : ℝ) : ℂ) =
      Complex.I * (((let μ := H⁻¹.mulVec (padC C u);
        (-μ j₀ * μ k₀ * μ l₀ + (H⁻¹ k₀ l₀ * μ j₀ + H⁻¹ j₀ l₀ * μ k₀ + H⁻¹ j₀ k₀ * μ l₀)) *
          orthG H C u : ℝ) : ℂ)) := fun u ↦ by unfold wickEval; rw [heval H⁻¹]; push_cast; ring
  simp_rw [hpull, integral_const_mul]; rw [← mul_left_comm Complex.I, Complex.ofReal_mul]; congr 2
  change _ = Complex.ofRealLI (∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)), _)
  rw [← Complex.ofRealLI.integral_comp_comm]; rfl

/-- Simple-pole Fourier--Laplace Wick identity for an arbitrary monomial multi-index $m$. -/
theorem integral_monomial_mul_cexp_poleShift_div_prod {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (C : Finset (Fin d)) (m : Fin d →₀ ℕ) :
    (Complex.I ^ C.card / ((2 * Real.pi : ℂ) ^ d)) *
        (∫ s : Fin d → ℝ, (∏ j : Fin d, Complex.poleShift C s j ^ (m j)) *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
            (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) /
          (∏ j ∈ C, ((s j : ℂ) + Complex.I))) =
      ((1 / Real.sqrt ((2 * Real.pi) ^ d * H.det) : ℝ) : ℂ) *
        ∫ u : C → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
          MvPolynomial.eval (fun j ↦
            ((H⁻¹.mulVec (fun k ↦ if hk : k ∈ C then u ⟨k, hk⟩ else 0) j : ℝ) : ℂ))
            (Matrix.wickMomentPoly H⁻¹ m) *
          ((Real.exp (-(dotProduct u ((H⁻¹.submatrix Subtype.val Subtype.val).mulVec u)) / 2) :
            ℝ) : ℂ) := by
  have h := (wickList_main hH C (Matrix.monomialIndexList m)).2.2
  simp_rw [prodP, prod_monomialList, wickEval, ← Matrix.wickMomentPoly_def, quadFormℂ, denomP,
    orthG] at h
  exact h

end Matrix.PosDef

end
