module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments

/-!
# Uniform Rademacher-to-Gaussian Quadratic-Kernel Lower Bound

Explicit non-asymptotic comparison from the Gaussian quadratic-kernel expectation
`∫ ω, exp (-t * ‖n⁻¹/² • ∑ i, r_i ω • z_i‖²) ∂P` of a normalized Rademacher sum in
`EuclideanSpace ℝ (Fin k)` to the Laplace transform of the corresponding standard Gaussian
quadratic form:

1. **Quartic cosine lower bound (`namespace PaperLib.Real`)**: elementary bound
   `exp (-u - u²) ≤ 1 - u` on `[0, 1 / 2]` combined with `1 - x² / 2 ≤ cos x`, yielding
   `exp (-x² / 2 - x⁴ / 4) ≤ cos x` for `|x| ≤ 1` and `-x² / 2 - x⁴ / 4 ≤ log (cos x)` for
   `|x| ≤ 1 / 2`.
2. **Standard Gaussian fourth moment and PSD quadratic Laplace transform
   (`namespace PaperLib.ProbabilityTheory`)**: fourth-moment formula
   `∫ g, ‖g‖⁴ ∂stdGaussian (EuclideanSpace ℝ (Fin k)) = k * (k + 2)`, fourth-moment Markov tail
   bound, exact determinant formula `det (1 + (2 * t) • T) ^ (-1 / 2)` for
   `∫ g, exp (-t * (g ⬝ᵥ T *ᵥ g)) ∂stdGaussian` when `T.PosSemidef` and `0 ≤ t`, and isotropic
   AM–GM trace lower bound `(1 + 2 * t * b / k) ^ (-k / 2)` when `T.trace ≤ b`.
3. **Empirical Gram matrix and uniform Rademacher-to-Gaussian bound
   (`namespace PaperLib.ProbabilityTheory`)**: `empiricalGramMatrix z`, Gaussian cosine transform
   `∫ g, cos (√(2 * t) * ⟪g, x⟫_ℝ) ∂stdGaussian = exp (-t * ‖x‖²)`, exact Rademacher
   cosine-product identity, and explicit non-asymptotic bounds with constant `129` for general
   independent Rademacher families and on `Measure.pi (fun _ : Fin n ↦ rademacherMeasure)`.
4. **Concrete `Fin 2` witnesses (`namespace PaperLib.ProbabilityTheory`)**: exact evaluations at
   `z = 0` versus an orthonormal-scaled boundary pair `‖z i‖² = b` on `EuclideanSpace ℝ (Fin 2)`,
   strict finite-sample gap `exp (-t * b) < (1 + 2 * t * b / 2) ^ (-2 / 2)` demonstrating necessity
   of the `O(1 / n)` defect term, certified positive lower bound `4 / 5 < ...` at `n = 100`, and
   sharpness of mutual sign independence (`r_i = id` on `rademacherMeasure` at `n = 2100`).

## Main definitions

* `PaperLib.ProbabilityTheory.empiricalGramMatrix`: empirical `(Fin k) × (Fin k)` Gram matrix
  `n⁻¹ • ∑ i, z_i z_iᵀ` of `n` vectors in `EuclideanSpace ℝ (Fin k)`.

## Main results

* Quartic cosine bounds: `PaperLib.Real.exp_neg_add_sq_le_one_sub`,
  `PaperLib.Real.exp_neg_half_sq_sub_quarter_pow_four_le_cos`,
  `PaperLib.Real.cos_pos_of_abs_le_one`,
  `PaperLib.Real.log_cos_ge_neg_half_sq_sub_quarter_pow_four`.
* Standard Gaussian moments and PSD Laplace transform:
  `PaperLib.ProbabilityTheory.integral_norm_pow_four_stdGaussian_fin`,
  `PaperLib.ProbabilityTheory.measureReal_norm_gt_stdGaussian_le`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_quadForm_stdGaussian`,
  `PaperLib.ProbabilityTheory.le_integral_exp_neg_mul_quadForm_stdGaussian`.
* Empirical Gram matrix and Rademacher-to-Gaussian kernel bounds:
  `PaperLib.ProbabilityTheory.empiricalGramMatrix_posSemidef`,
  `PaperLib.ProbabilityTheory.quadForm_empiricalGramMatrix`,
  `PaperLib.ProbabilityTheory.integral_cos_sqrt_two_mul_inner_stdGaussian`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_norm_sq_rademacher_eq`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_norm_sq_rademacher_ge_det`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_norm_sq_rademacher_ge`,
  `PaperLib.ProbabilityTheory.integral_pi_rademacher_exp_neg_mul_norm_sq_eq`,
  `PaperLib.ProbabilityTheory.integral_pi_rademacher_exp_neg_mul_norm_sq_ge_det`,
  `PaperLib.ProbabilityTheory.integral_pi_rademacher_exp_neg_mul_norm_sq_ge`.
* `Fin 2` non-vacuity and sharpness witnesses:
  `PaperLib.ProbabilityTheory.integral_pi_rademacher_zero_eq_one`,
  `PaperLib.ProbabilityTheory.integral_pi_rademacher_fin_two_ortho_eq`,
  `PaperLib.ProbabilityTheory.integral_pi_rademacher_fin_two_ortho_lt_gaussian_limit`,
  `PaperLib.ProbabilityTheory.exists_fin_two_rademacher_kernel_pos_lower_bound`,
  `PaperLib.ProbabilityTheory.dependent_rademacher_fin_two_lt_lower_bound`.

## References

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959,
  DOI `10.1007/978-3-642-62035-5`.
* C. L. Siegel, *Lectures on the Geometry of Numbers*, Springer, 1989,
  DOI `10.1007/978-3-662-08287-4`.
* W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*,
  Math. Ann. **296** (1993), 625–635, DOI `10.1007/bf01445125`.
* O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Proc. 49th ACM STOC (2017),
  941–953, DOI `10.1145/3055399.3055434`; full version in Ann. of Math. **199** (2024), 1–49,
  DOI `10.4007/annals.2024.199.1.1`.
* Zijie Gu, *Gaussian Lower Bounds for Distinct Subset Sums in Higher Dimensions*,
  arXiv:2610.26970 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Real Set Matrix WithLp
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Quartic cosine lower bound -/

namespace PaperLib.Real

/-- On `[0, 1 / 2]`, `exp (-u - u ^ 2) ≤ 1 - u`. -/
theorem exp_neg_add_sq_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    _root_.Real.exp (-u - u ^ 2) ≤ 1 - u := by
  have hpos : 0 < 1 - u := by linarith
  rw [← _root_.Real.le_log_iff_exp_le hpos]
  have hrem := _root_.Real.neg_log_one_sub_sub_le hu0 (by linarith : u < 1)
  have hdiv : u ^ 2 / (2 * (1 - u)) ≤ u ^ 2 := div_le_self (sq_nonneg u) (by linarith)
  linarith

/-- Quartic exponential lower bound on cosine: for `|x| ≤ 1`,
`exp (-x ^ 2 / 2 - x ^ 4 / 4) ≤ cos x`. -/
theorem exp_neg_half_sq_sub_quarter_pow_four_le_cos {x : ℝ} (hx : |x| ≤ 1) :
    _root_.Real.exp (-x ^ 2 / 2 - x ^ 4 / 4) ≤ _root_.Real.cos x := by
  have hsq : x ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hexp := exp_neg_add_sq_le_one_sub (by positivity : 0 ≤ x ^ 2 / 2) (by linarith)
  rw [show -(x ^ 2 / 2) - (x ^ 2 / 2) ^ 2 = -x ^ 2 / 2 - x ^ 4 / 4 by ring] at hexp
  exact hexp.trans _root_.Real.one_sub_sq_div_two_le_cos

/-- Cosine is strictly positive on `[-1, 1]`. -/
theorem cos_pos_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : 0 < _root_.Real.cos x :=
  (_root_.Real.exp_pos _).trans_le (exp_neg_half_sq_sub_quarter_pow_four_le_cos hx)

/-- Quartic lower bound on `log (cos x)` for `|x| ≤ 1 / 2`:
`-x ^ 2 / 2 - x ^ 4 / 4 ≤ log (cos x)`. -/
theorem log_cos_ge_neg_half_sq_sub_quarter_pow_four {x : ℝ} (hx : |x| ≤ 1 / 2) :
    -x ^ 2 / 2 - x ^ 4 / 4 ≤ _root_.Real.log (_root_.Real.cos x) := by
  have hx1 : |x| ≤ 1 := hx.trans (by norm_num)
  rw [_root_.Real.le_log_iff_exp_le (cos_pos_of_abs_le_one hx1)]
  exact exp_neg_half_sq_sub_quarter_pow_four_le_cos hx1

end PaperLib.Real

/-! ### 2. Standard Gaussian fourth moment and PSD quadratic Laplace transform -/

namespace PaperLib.ProbabilityTheory

section StdGaussianMoments

/-- Fourth moment of the Euclidean norm under the standard Gaussian law on
`EuclideanSpace ℝ (Fin k)`: `∫ g, ‖g‖ ^ 4 ∂stdGaussian = k * (k + 2)`. -/
theorem integral_norm_pow_four_stdGaussian_fin (k : ℕ) :
    (∫ g : EuclideanSpace ℝ (Fin k), ‖g‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin k))) =
      (k : ℝ) * ((k : ℝ) + 2) := by
  rw [integral_norm_pow_four_stdGaussian, Fintype.card_fin]; ring

private lemma integrable_norm_pow_four_stdGaussian (k : ℕ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin k) ↦ ‖g‖ ^ 4)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  simpa [id_eq] using
    (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin k))) 4
      (by simp)).integrable_norm_pow (by positivity)

/-- Fourth-moment Markov tail bound for the Euclidean norm of a standard Gaussian vector in
`EuclideanSpace ℝ (Fin k)`: for `0 < r`,
`(stdGaussian _).real {g | r < ‖g‖} ≤ k * (k + 2) / r ^ 4`. -/
theorem measureReal_norm_gt_stdGaussian_le (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (stdGaussian (EuclideanSpace ℝ (Fin k))).real {g | r < ‖g‖} ≤
      (k : ℝ) * ((k : ℝ) + 2) / r ^ 4 := by
  set γ : Measure (EuclideanSpace ℝ (Fin k)) := stdGaussian (EuclideanSpace ℝ (Fin k))
  have hint := integrable_norm_pow_four_stdGaussian k
  have hmeas : MeasurableSet {g : EuclideanSpace ℝ (Fin k) | r < ‖g‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [le_div_iff₀' (pow_pos hr 4)]
  calc
    r ^ 4 * γ.real {g | r < ‖g‖}
        = ∫ _ in {g : EuclideanSpace ℝ (Fin k) | r < ‖g‖}, r ^ 4 ∂γ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ g in {g : EuclideanSpace ℝ (Fin k) | r < ‖g‖}, ‖g‖ ^ 4 ∂γ :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hmeas
            fun g hg ↦ pow_le_pow_left₀ hr.le (le_of_lt hg) 4
    _ ≤ ∫ g : EuclideanSpace ℝ (Fin k), ‖g‖ ^ 4 ∂γ :=
          setIntegral_le_integral hint (Eventually.of_forall fun g ↦ by positivity)
    _ = (k : ℝ) * ((k : ℝ) + 2) := integral_norm_pow_four_stdGaussian_fin k

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin k)) :
    g.ofLp ⬝ᵥ (T *ᵥ g.ofLp) = ⟪g, T.toEuclideanLin g⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct_comm]

/-- Exact Laplace transform of a positive-semidefinite quadratic form under `stdGaussian`:
for `T.PosSemidef` and `0 ≤ t`,
`∫ g, exp (-t * (g ⬝ᵥ T *ᵥ g)) ∂stdGaussian = det (1 + (2 * t) • T) ^ (-1 / 2)`. -/
theorem integral_exp_neg_mul_quadForm_stdGaussian {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : T.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (∫ g : EuclideanSpace ℝ (Fin k), Real.exp (-t * (g.ofLp ⬝ᵥ (T *ᵥ g.ofLp)))
        ∂stdGaussian (EuclideanSpace ℝ (Fin k))) =
      ((1 + (2 * t) • T).det) ^ (-1 / 2 : ℝ) := by
  have hH : T.IsHermitian := hT.isHermitian
  have hdom (j : Fin k) : 2 * (-t) * hH.eigenvalues j < 1 := by
    linarith [mul_nonneg (mul_nonneg zero_le_two ht) (hT.eigenvalues_nonneg j)]
  have hmgf := TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hH hdom
  rw [mgf] at hmgf
  have lhs_eq :
      (∫ g : EuclideanSpace ℝ (Fin k), Real.exp (-t * (g.ofLp ⬝ᵥ (T *ᵥ g.ofLp)))
          ∂stdGaussian (EuclideanSpace ℝ (Fin k))) =
        ∫ x : EuclideanSpace ℝ (Fin k), Real.exp (-t * ⟪x, T.toEuclideanLin x⟫_ℝ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin k)) :=
    integral_congr_ae (Eventually.of_forall fun g ↦ by
      dsimp only; rw [dotProduct_mulVec_eq_inner_toEuclideanLin])
  have hdet : (1 + (2 * t) • T).det = ∏ j : Fin k, (1 + 2 * t * hH.eigenvalues j) := by
    simpa [neg_smul, sub_neg_eq_add, neg_mul] using hH.det_one_sub_smul (-(2 * t))
  rw [lhs_eq, hmgf, hdet,
    ← Real.finsetProd_rpow Finset.univ (fun j ↦ 1 + 2 * t * hH.eigenvalues j)
      (fun j _ ↦ by have := hT.eigenvalues_nonneg j; positivity) (-1 / 2 : ℝ)]
  exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring

/-- Isotropic AM–GM trace lower bound on the standard Gaussian quadratic Laplace transform:
for `1 ≤ k`, `T.PosSemidef`, `0 ≤ b`, `0 ≤ t`, and `T.trace ≤ b`,
`(1 + 2 * t * b / k) ^ (-k / 2) ≤ ∫ g, exp (-t * (g ⬝ᵥ T *ᵥ g)) ∂stdGaussian`. -/
theorem le_integral_exp_neg_mul_quadForm_stdGaussian {k : ℕ} (hk : 1 ≤ k)
    {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.PosSemidef) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (htr : T.trace ≤ b) :
    (1 + 2 * t * b / (k : ℝ)) ^ (-(k : ℝ) / 2) ≤
      ∫ g : EuclideanSpace ℝ (Fin k), Real.exp (-t * (g.ofLp ⬝ᵥ (T *ᵥ g.ofLp)))
        ∂stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hH : T.IsHermitian := hT.isHermitian
  let u : Fin k → ℝ := fun j ↦ 1 + 2 * t * hH.eigenvalues j
  have hu_pos (j : Fin k) : 0 < u j := by have := hT.eigenvalues_nonneg j; dsimp [u]; positivity
  have hprod_pos : 0 < ∏ j : Fin k, u j := Finset.prod_pos fun j _ ↦ hu_pos j
  have hw_sum : ∑ _ : Fin k, ((k : ℝ)⁻¹) = 1 := by simp [hk_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin k ↦ (k : ℝ)⁻¹) u (fun _ _ ↦ by positivity) hw_sum (fun j _ ↦ (hu_pos j).le)
  rw [Real.finsetProd_rpow Finset.univ u (fun j _ ↦ (hu_pos j).le) ((k : ℝ)⁻¹)] at hamgm
  have hsum_eig : ∑ j : Fin k, hH.eigenvalues j = T.trace := by
    simpa using (hH.trace_pow_eq_sum_eigenvalues_pow 1).symm
  have harith : (∑ j : Fin k, (k : ℝ)⁻¹ * u j) ≤ 1 + 2 * t * b / (k : ℝ) := by
    have hcalc : (∑ j : Fin k, (k : ℝ)⁻¹ * u j) = 1 + 2 * t * T.trace / (k : ℝ) := by
      simp only [u, mul_add, Finset.sum_add_distrib, mul_one, hw_sum, ← Finset.mul_sum, hsum_eig]
      ring
    rw [hcalc]; gcongr
  have hrpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hprod_pos _)
    (hamgm.trans harith) (by linarith : -(k : ℝ) / 2 ≤ 0)
  rw [← Real.rpow_mul hprod_pos.le,
    show (k : ℝ)⁻¹ * (-(k : ℝ) / 2) = (-1 / 2 : ℝ) by field_simp [hk_pos.ne']] at hrpow
  have hdet : (1 + (2 * t) • T).det = ∏ j : Fin k, u j := by
    simpa [u, neg_smul, sub_neg_eq_add, neg_mul] using hH.det_one_sub_smul (-(2 * t))
  have hbase_nonneg : 0 ≤ 1 + 2 * t * b / (k : ℝ) :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg (mul_nonneg zero_le_two ht) hb) hk_pos.le)
  rw [integral_exp_neg_mul_quadForm_stdGaussian hT ht, hdet,
    ← Real.rpow_one (1 + 2 * t * b / (k : ℝ)), ← Real.rpow_mul hbase_nonneg, one_mul]
  exact hrpow

end StdGaussianMoments

/-! ### 3. Empirical Gram matrix and uniform Rademacher-to-Gaussian bound -/

section EmpiricalGramMatrix

/-- Empirical `(Fin k) × (Fin k)` Gram matrix `n⁻¹ • ∑ i, z_i z_iᵀ` of `n` vectors in
`EuclideanSpace ℝ (Fin k)`. -/
def empiricalGramMatrix {n k : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin k) ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp

/-- Explicit unfolding of `empiricalGramMatrix`. -/
theorem empiricalGramMatrix_def {n k : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin k)) :
    empiricalGramMatrix z =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp := by
  rw [empiricalGramMatrix]

@[simp, grind =]
theorem empiricalGramMatrix_apply {n k : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin k))
    (p q : Fin k) :
    empiricalGramMatrix z p q = ((n : ℝ)⁻¹) * ∑ i : Fin n, z i p * z i q := by
  simp [empiricalGramMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp]
theorem empiricalGramMatrix_zero (n k : ℕ) :
    empiricalGramMatrix (0 : Fin n → EuclideanSpace ℝ (Fin k)) = 0 := by
  ext p q; simp

@[simp]
theorem empiricalGramMatrix_zero_samples {k : ℕ} (z : Fin 0 → EuclideanSpace ℝ (Fin k)) :
    empiricalGramMatrix z = 0 := by
  ext p q; simp

@[simp]
theorem empiricalGramMatrix_transpose {n k : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin k)) :
    (empiricalGramMatrix z)ᵀ = empiricalGramMatrix z := by
  ext p q; simp [mul_comm]

/-- The empirical Gram matrix is real symmetric (`IsHermitian`). -/
theorem empiricalGramMatrix_isHermitian {n k : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin k)) :
    (empiricalGramMatrix z).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  exact empiricalGramMatrix_transpose z

@[simp]
theorem trace_empiricalGramMatrix {n k : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin k)) :
    (empiricalGramMatrix z).trace = ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖z i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, empiricalGramMatrix_apply, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

/-- Quadratic-form evaluation of `empiricalGramMatrix z` at `g : EuclideanSpace ℝ (Fin k)`. -/
theorem quadForm_empiricalGramMatrix {n k : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin k))
    (g : EuclideanSpace ℝ (Fin k)) :
    g.ofLp ⬝ᵥ (empiricalGramMatrix z *ᵥ g.ofLp) =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, ⟪g, z i⟫_ℝ ^ 2 := by
  simp only [dotProduct, mulVec, empiricalGramMatrix_apply]
  have hinner (i : Fin n) : ⟪g, z i⟫_ℝ = ∑ p : Fin k, g p * z i p := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun p _ ↦ by simp [mul_comm]
  simp_rw [hinner]
  calc
    ∑ p : Fin k, g p * ∑ q : Fin k, ((n : ℝ)⁻¹ * ∑ i : Fin n, z i p * z i q) * g q
        = (n : ℝ)⁻¹ * ∑ p : Fin k, ∑ q : Fin k, ∑ i : Fin n,
            (g p * z i p) * (g q * z i q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ p : Fin k, g p * z i p) ^ 2 := by
          refine congrArg ((n : ℝ)⁻¹ * ·) ?_
          have hswap :
              (∑ p : Fin k, ∑ q : Fin k, ∑ i : Fin n, (g p * z i p) * (g q * z i q)) =
                ∑ i : Fin n, ∑ q : Fin k, ∑ p : Fin k, (g p * z i p) * (g q * z i q) :=
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
              (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
          rw [hswap]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- The empirical Gram matrix is positive semidefinite for every sample family `z`. -/
theorem empiricalGramMatrix_posSemidef {n k : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin k)) :
    (empiricalGramMatrix z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨empiricalGramMatrix_isHermitian z, fun v ↦ ?_⟩
  have hv : 0 ≤ (toLp 2 v).ofLp ⬝ᵥ (empiricalGramMatrix z *ᵥ (toLp 2 v).ofLp) := by
    rw [quadForm_empiricalGramMatrix]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg ⟪toLp 2 v, z i⟫_ℝ)
  simpa using hv

/-- If `1 ≤ n` and every sample vector satisfies `‖z i‖ ^ 2 ≤ b`, then
`(empiricalGramMatrix z).trace ≤ b`. -/
theorem trace_empiricalGramMatrix_le {n k : ℕ} (hn : 1 ≤ n) {b : ℝ}
    {z : Fin n → EuclideanSpace ℝ (Fin k)} (hz : ∀ i, ‖z i‖ ^ 2 ≤ b) :
    (empiricalGramMatrix z).trace ≤ b := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [trace_empiricalGramMatrix]
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, b := by gcongr with i; exact hz i
    _ = b := by simp [hn_pos.ne']

end EmpiricalGramMatrix

section RademacherGaussianKernel

/-- Gaussian cosine identity on `EuclideanSpace ℝ (Fin k)`: for `0 ≤ t`,
`∫ g, cos (√(2 * t) * ⟪g, x⟫_ℝ) ∂stdGaussian = exp (-t * ‖x‖ ^ 2)`. -/
theorem integral_cos_sqrt_two_mul_inner_stdGaussian {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin k)) :
    (∫ g : EuclideanSpace ℝ (Fin k), Real.cos (√(2 * t) * ⟪g, x⟫_ℝ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin k))) =
      Real.exp (-t * ‖x‖ ^ 2) := by
  set γ : Measure (EuclideanSpace ℝ (Fin k)) := stdGaussian (EuclideanSpace ℝ (Fin k))
  have hcf := congrArg (RCLike.reCLM : ℂ →L[ℝ] ℝ)
    (charFun_stdGaussian (E := EuclideanSpace ℝ (Fin k)) (√(2 * t) • x))
  rw [charFun_apply] at hcf
  have hint : Integrable (fun g : EuclideanSpace ℝ (Fin k) ↦
      Complex.exp (↑⟪g, √(2 * t) • x⟫_ℝ * Complex.I)) γ :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun _ ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  rw [← RCLike.reCLM.integral_comp_comm hint] at hcf
  have hlhs :
      (∫ g : EuclideanSpace ℝ (Fin k),
          (RCLike.reCLM : ℂ →L[ℝ] ℝ) (Complex.exp (↑⟪g, √(2 * t) • x⟫_ℝ * Complex.I)) ∂γ) =
        ∫ g : EuclideanSpace ℝ (Fin k), Real.cos (√(2 * t) * ⟪g, x⟫_ℝ) ∂γ :=
    integral_congr_ae (Eventually.of_forall fun g ↦ by
      dsimp only
      rw [RCLike.reCLM_apply, RCLike.re_eq_complex_re, real_inner_smul_right,
        Complex.exp_ofReal_mul_I_re])
  have hrhs :
      (RCLike.reCLM : ℂ →L[ℝ] ℝ) (Complex.exp (-↑‖√(2 * t) • x‖ ^ 2 / 2)) =
        Real.exp (-t * ‖x‖ ^ 2) := by
    have hnorm : ‖√(2 * t) • x‖ ^ 2 = 2 * t * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity)]
    have hexp : (-↑‖√(2 * t) • x‖ ^ 2 / 2 : ℂ) = ↑(-t * ‖x‖ ^ 2) := by
      rw [← Complex.ofReal_pow, hnorm]; push_cast; ring
    rw [RCLike.reCLM_apply, RCLike.re_eq_complex_re, hexp, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  rw [hlhs, hrhs] at hcf
  exact hcf

private lemma charFun_rademacher_smul {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} (hε : HasLaw ε TauCeti.Probability.rademacherMeasure P)
    (v u : EuclideanSpace ℝ (Fin k)) :
    charFun (P.map (fun ω ↦ ε ω • v)) u = Real.cos ⟪v, u⟫_ℝ := by
  have hmap : P.map (fun ω ↦ ε ω • v) =
      TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ x • v) := by
    rw [← hε.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hε.aemeasurable]; rfl
  rw [hmap, charFun_apply, integral_map (by fun_prop) (by fun_prop),
    ← TauCeti.Probability.charFun_rademacherMeasure ⟪v, u⟫_ℝ, charFun_apply_real]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_left]; push_cast; ring_nf

private lemma iIndepFun_eval_pi_rademacher (n : ℕ) :
    iIndepFun (fun (i : Fin n) (r : Fin n → ℝ) ↦ r i)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
  iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

private lemma hasLaw_eval_pi_rademacher {n : ℕ} (i : Fin n) :
    HasLaw (fun r : Fin n → ℝ ↦ r i) TauCeti.Probability.rademacherMeasure
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩

/-- Exact Rademacher cosine-product identity: for `1 ≤ n`, `0 ≤ t`, vectors
`z : Fin n → EuclideanSpace ℝ (Fin k)`, and independent Rademacher variables `r`,
`∫ ω, exp (-t * ‖(√n)⁻¹ • ∑ i, r_i ω • z_i‖²) ∂P =
∫ g, (∏ i, cos (√(2 * t / n) * ⟪g, z_i⟫_ℝ)) ∂stdGaussian`. -/
theorem integral_exp_neg_mul_norm_sq_rademacher_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (z : Fin n → EuclideanSpace ℝ (Fin k)) {r : Fin n → Ω → ℝ} (hr_indep : iIndepFun r P)
    (hr_law : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure P) :
    (∫ ω, Real.exp (-t * ‖((Real.sqrt n)⁻¹) • ∑ i : Fin n, r i ω • z i‖ ^ 2) ∂P) =
      ∫ g : EuclideanSpace ℝ (Fin k),
        (∏ i : Fin n, Real.cos (√(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ))
        ∂stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprob : IsProbabilityMeasure P := hr_indep.isProbabilityMeasure
  set γ : Measure (EuclideanSpace ℝ (Fin k)) := stdGaussian (EuclideanSpace ℝ (Fin k))
  let X : Fin n → Ω → EuclideanSpace ℝ (Fin k) :=
    fun i ω ↦ r i ω • (((Real.sqrt n)⁻¹) • z i)
  let S : Ω → EuclideanSpace ℝ (Fin k) :=
    fun ω ↦ ((Real.sqrt n)⁻¹) • ∑ i : Fin n, r i ω • z i
  have hS_eq : S = fun ω ↦ ∑ i : Fin n, X i ω := by
    funext ω; simp only [S, X, Finset.smul_sum, smul_comm ((Real.sqrt (n : ℝ))⁻¹)]
  have hX_meas (i : Fin n) : AEMeasurable (X i) P :=
    ((continuous_id.smul continuous_const).measurable).comp_aemeasurable (hr_law i).aemeasurable
  have hS_meas : AEMeasurable S P := by
    rw [hS_eq]; exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_meas i
  have hX_indep : iIndepFun X P :=
    hr_indep.comp (fun i (x : ℝ) ↦ x • (((Real.sqrt n)⁻¹) • z i)) fun i ↦ by fun_prop
  set μ : Measure (EuclideanSpace ℝ (Fin k)) := P.map S
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hS_meas).mpr hprob
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      Real.cos (√(2 * t) * ⟪p.2, p.1⟫_ℝ)) :=
    Real.continuous_cos.comp (continuous_const.mul
      (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      Real.cos (√(2 * t) * ⟪p.2, p.1⟫_ℝ)) (μ.prod γ) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hinner_μ (g : EuclideanSpace ℝ (Fin k)) :
      (∫ x : EuclideanSpace ℝ (Fin k), Real.cos (√(2 * t) * ⟪g, x⟫_ℝ) ∂μ) =
        ∏ i : Fin n, Real.cos (√(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ) := by
    have hcf_prod := congrFun (hX_indep.charFun_map_fun_sum_eq_prod hX_meas) (√(2 * t) • g)
    rw [← hS_eq] at hcf_prod
    have hre := congrArg (RCLike.reCLM : ℂ →L[ℝ] ℝ) hcf_prod
    rw [charFun_apply] at hre
    have hint_cf : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
        Complex.exp (↑⟪x, √(2 * t) • g⟫_ℝ * Complex.I)) μ :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun _ ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    rw [← RCLike.reCLM.integral_comp_comm hint_cf] at hre
    have hlhs :
        (∫ x : EuclideanSpace ℝ (Fin k),
            (RCLike.reCLM : ℂ →L[ℝ] ℝ) (Complex.exp (↑⟪x, √(2 * t) • g⟫_ℝ * Complex.I)) ∂μ) =
          ∫ x : EuclideanSpace ℝ (Fin k), Real.cos (√(2 * t) * ⟪g, x⟫_ℝ) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [RCLike.reCLM_apply, RCLike.re_eq_complex_re, real_inner_smul_right, real_inner_comm g x,
          Complex.exp_ofReal_mul_I_re])
    have hrhs :
        (RCLike.reCLM : ℂ →L[ℝ] ℝ) ((∏ i : Fin n, charFun (P.map (X i))) (√(2 * t) • g)) =
          ∏ i : Fin n, Real.cos (√(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ) := by
      have hterm (i : Fin n) : charFun (P.map (X i)) (√(2 * t) • g) =
          (Real.cos (√(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ) : ℂ) := by
        rw [charFun_rademacher_smul (hr_law i)]
        congr 2
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm,
          Real.sqrt_div (by positivity : 0 ≤ 2 * t)]
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
      rw [RCLike.reCLM_apply, RCLike.re_eq_complex_re]
      simp_rw [Finset.prod_apply, hterm, ← Complex.ofReal_prod, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    exact hre
  calc
    (∫ ω, Real.exp (-t * ‖S ω‖ ^ 2) ∂P)
        = ∫ x : EuclideanSpace ℝ (Fin k), Real.exp (-t * ‖x‖ ^ 2) ∂μ := by
          rw [integral_map hS_meas (by fun_prop)]
    _ = ∫ x : EuclideanSpace ℝ (Fin k),
          (∫ g : EuclideanSpace ℝ (Fin k), Real.cos (√(2 * t) * ⟪g, x⟫_ℝ) ∂γ) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x ↦
            (integral_cos_sqrt_two_mul_inner_stdGaussian ht x).symm)
    _ = ∫ g : EuclideanSpace ℝ (Fin k),
          (∫ x : EuclideanSpace ℝ (Fin k), Real.cos (√(2 * t) * ⟪g, x⟫_ℝ) ∂μ) ∂γ := by
          rw [← integral_prod _ hint_prod, integral_prod_symm _ hint_prod]
    _ = ∫ g : EuclideanSpace ℝ (Fin k),
          (∏ i : Fin n, Real.cos (√(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ)) ∂γ :=
          integral_congr_ae (Eventually.of_forall fun g ↦ hinner_μ g)

/-- Product-measure form of the Rademacher cosine-product identity on
`Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)`. -/
theorem integral_pi_rademacher_exp_neg_mul_norm_sq_eq {k n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 0 ≤ t) (z : Fin n → EuclideanSpace ℝ (Fin k)) :
    (∫ r : Fin n → ℝ, Real.exp (-t * ‖((Real.sqrt n)⁻¹) • ∑ i : Fin n, r i • z i‖ ^ 2)
        ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) =
      ∫ g : EuclideanSpace ℝ (Fin k),
        (∏ i : Fin n, Real.cos (√(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ))
        ∂stdGaussian (EuclideanSpace ℝ (Fin k)) :=
  integral_exp_neg_mul_norm_sq_rademacher_eq hn ht z
    (iIndepFun_eval_pi_rademacher n) hasLaw_eval_pi_rademacher

private lemma pointwise_quad_sub_cos_prod_le_on_ball {k n : ℕ} (hn : 1 ≤ n) {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) {z : Fin n → EuclideanSpace ℝ (Fin k)}
    (hz : ∀ i, ‖z i‖ ^ 2 ≤ b) {g : EuclideanSpace ℝ (Fin k)}
    (hg : ‖g‖ ≤ √(n : ℝ) / (2 * √(2 * t * b))) :
    Real.exp (-t * (g.ofLp ⬝ᵥ (empiricalGramMatrix z *ᵥ g.ofLp))) -
        (∏ i : Fin n, Real.cos (√(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ)) ≤
      (t ^ 2 * b ^ 2 / (n : ℝ)) * ‖g‖ ^ 4 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let θ : Fin n → ℝ := fun i ↦ √(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ
  have hθ_abs (i : Fin n) : |θ i| ≤ 1 := by
    have hzi : ‖z i‖ ≤ √b := Real.le_sqrt_of_sq_le (hz i)
    calc
      |θ i| = √(2 * t / (n : ℝ)) * |⟪g, z i⟫_ℝ| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ √(2 * t / (n : ℝ)) * (‖g‖ * ‖z i‖) := by gcongr; exact abs_real_inner_le_norm g (z i)
      _ ≤ √(2 * t / (n : ℝ)) * ((√(n : ℝ) / (2 * √(2 * t * b))) * √b) := by gcongr
      _ = 1 / 2 := by
        rw [Real.sqrt_div (by positivity : 0 ≤ 2 * t),
          Real.sqrt_mul (by positivity : 0 ≤ 2 * t) b]
        have hsqrt2t : √(2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsqrtb : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
        field_simp [hsqrt_n_pos.ne', hsqrt2t, hsqrtb]
      _ ≤ 1 := by norm_num
  have hprod_ge :
      Real.exp (∑ i : Fin n, (-(θ i) ^ 2 / 2 - (θ i) ^ 4 / 4)) ≤
        ∏ i : Fin n, Real.cos (θ i) := by
    rw [Real.exp_sum]
    gcongr with i
    exact PaperLib.Real.exp_neg_half_sq_sub_quarter_pow_four_le_cos (hθ_abs i)
  have hsum_sq :
      (∑ i : Fin n, (θ i) ^ 2 / 2) = t * (g.ofLp ⬝ᵥ (empiricalGramMatrix z *ᵥ g.ofLp)) := by
    rw [quadForm_empiricalGramMatrix, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [θ]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * t / (n : ℝ))]
    field_simp [hn_pos.ne']
  have hsum_pow4 :
      (∑ i : Fin n, (θ i) ^ 4 / 4) ≤ (t ^ 2 * b ^ 2 / (n : ℝ)) * ‖g‖ ^ 4 := by
    have hterm (i : Fin n) : (θ i) ^ 4 / 4 ≤ (t ^ 2 * b ^ 2 / (n : ℝ) ^ 2) * ‖g‖ ^ 4 := by
      have hcs : ⟪g, z i⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * b := by
        calc
          ⟪g, z i⟫_ℝ ^ 2 = |⟪g, z i⟫_ℝ| ^ 2 := (sq_abs _).symm
          _ ≤ (‖g‖ * ‖z i‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g (z i)) 2
          _ = ‖g‖ ^ 2 * ‖z i‖ ^ 2 := mul_pow _ _ 2
          _ ≤ ‖g‖ ^ 2 * b := by gcongr; exact hz i
      have hcs4 : ⟪g, z i⟫_ℝ ^ 4 ≤ b ^ 2 * ‖g‖ ^ 4 := by
        calc
          ⟪g, z i⟫_ℝ ^ 4 = (⟪g, z i⟫_ℝ ^ 2) ^ 2 := by ring
          _ ≤ (‖g‖ ^ 2 * b) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
          _ = b ^ 2 * ‖g‖ ^ 4 := by ring
      have hθ4 : (θ i) ^ 4 / 4 = (t ^ 2 / (n : ℝ) ^ 2) * ⟪g, z i⟫_ℝ ^ 4 := by
        dsimp [θ]
        have hsq : √(2 * t / (n : ℝ)) ^ 4 = (2 * t / (n : ℝ)) ^ 2 := by
          rw [show √(2 * t / (n : ℝ)) ^ 4 = (√(2 * t / (n : ℝ)) ^ 2) ^ 2 by ring,
            Real.sq_sqrt (by positivity)]
        rw [mul_pow, hsq]; ring
      rw [hθ4]
      calc
        (t ^ 2 / (n : ℝ) ^ 2) * ⟪g, z i⟫_ℝ ^ 4
            ≤ (t ^ 2 / (n : ℝ) ^ 2) * (b ^ 2 * ‖g‖ ^ 4) := by gcongr
        _ = (t ^ 2 * b ^ 2 / (n : ℝ) ^ 2) * ‖g‖ ^ 4 := by ring
    calc
      (∑ i : Fin n, (θ i) ^ 4 / 4)
          ≤ ∑ _ : Fin n, (t ^ 2 * b ^ 2 / (n : ℝ) ^ 2) * ‖g‖ ^ 4 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * ((t ^ 2 * b ^ 2 / (n : ℝ) ^ 2) * ‖g‖ ^ 4) := by simp
      _ = (t ^ 2 * b ^ 2 / (n : ℝ)) * ‖g‖ ^ 4 := by field_simp [hn_pos.ne']
  set A : ℝ := t * (g.ofLp ⬝ᵥ (empiricalGramMatrix z *ᵥ g.ofLp))
  set Δ : ℝ := ∑ i : Fin n, (θ i) ^ 4 / 4
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    rw [quadForm_empiricalGramMatrix]
    exact mul_nonneg ht.le (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hΔ_nonneg : 0 ≤ Δ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hexpA_le_one : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_split :
      (∑ i : Fin n, (-(θ i) ^ 2 / 2 - (θ i) ^ 4 / 4)) = -A - Δ := by
    have hlin : (∑ i : Fin n, (-(θ i) ^ 2 / 2 - (θ i) ^ 4 / 4)) =
        -(∑ i : Fin n, (θ i) ^ 2 / 2) - ∑ i : Fin n, (θ i) ^ 4 / 4 := by
      simp [neg_div, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hlin, hsum_sq]
  have hlower : Real.exp (-A) - Δ ≤ ∏ i : Fin n, Real.cos (θ i) := by
    have h1 : 1 - Δ ≤ Real.exp (-Δ) := by linarith [Real.add_one_le_exp (-Δ)]
    have h2 : Real.exp (-A) * (1 - Δ) ≤ Real.exp (-A - Δ) := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-A)).le
      rwa [← Real.exp_add, ← sub_eq_add_neg] at hm
    have h3 : Real.exp (-A) - Δ ≤ Real.exp (-A) * (1 - Δ) := by
      linarith [mul_le_mul_of_nonneg_right hexpA_le_one hΔ_nonneg]
    exact (h3.trans h2).trans (by rwa [← hexp_split])
  rw [show -t * (g.ofLp ⬝ᵥ (empiricalGramMatrix z *ᵥ g.ofLp)) = -A by dsimp [A]; ring]
  change Real.exp (-A) - ∏ i : Fin n, Real.cos (θ i) ≤ (t ^ 2 * b ^ 2 / (n : ℝ)) * ‖g‖ ^ 4
  linarith

/-- Explicit non-asymptotic determinant lower bound for the Gaussian quadratic-kernel expectation
of a normalized Rademacher sum in `EuclideanSpace ℝ (Fin k)`: for `1 ≤ k`, `1 ≤ n`, `0 < b`,
`0 < t`, `∀ i, ‖z i‖ ^ 2 ≤ b`, and independent Rademacher variables `r`,
`det (1 + (2 * t) • empiricalGramMatrix z) ^ (-1 / 2) - 129 * t ^ 2 * b ^ 2 * k * (k + 2) / n ≤
∫ ω, exp (-t * ‖(√n)⁻¹ • ∑ i, r_i ω • z_i‖²) ∂P`. -/
theorem integral_exp_neg_mul_norm_sq_rademacher_ge_det {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    {z : Fin n → EuclideanSpace ℝ (Fin k)} (hz : ∀ i, ‖z i‖ ^ 2 ≤ b)
    {r : Fin n → Ω → ℝ} (hr_indep : iIndepFun r P)
    (hr_law : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure P) :
    ((1 + (2 * t) • empiricalGramMatrix z).det) ^ (-1 / 2 : ℝ) -
        129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
      ∫ ω, Real.exp (-t * ‖((Real.sqrt n)⁻¹) • ∑ i : Fin n, r i ω • z i‖ ^ 2) ∂P := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set γ : Measure (EuclideanSpace ℝ (Fin k)) := stdGaussian (EuclideanSpace ℝ (Fin k))
  let G : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun g ↦ Real.exp (-t * (g.ofLp ⬝ᵥ (empiricalGramMatrix z *ᵥ g.ofLp)))
  let F : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun g ↦ ∏ i : Fin n, Real.cos (√(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ)
  let R : ℝ := √(n : ℝ) / (2 * √(2 * t * b))
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let E : Set (EuclideanSpace ℝ (Fin k)) := {g | ‖g‖ ≤ R}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_norm measurable_const
  have hG_le_one (g : EuclideanSpace ℝ (Fin k)) : G g ≤ 1 := by
    dsimp [G]; rw [Real.exp_le_one_iff]
    have hq : 0 ≤ g.ofLp ⬝ᵥ (empiricalGramMatrix z *ᵥ g.ofLp) := by
      rw [quadForm_empiricalGramMatrix]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
  have hF_abs_le_one (g : EuclideanSpace ℝ (Fin k)) : |F g| ≤ 1 := by
    dsimp [F]; rw [Finset.abs_prod]
    calc
      ∏ i : Fin n, |Real.cos (√(2 * t / (n : ℝ)) * ⟪g, z i⟫_ℝ)|
          ≤ ∏ _ : Fin n, (1 : ℝ) := by gcongr with i; exact Real.abs_cos_le_one _
      _ = 1 := by simp
  have hG_int : Integrable G γ := by
    have hG_cont : Continuous G := by
      have hq_eq : G = fun g ↦
          Real.exp (-t * ⟪g, (empiricalGramMatrix z).toEuclideanLin g⟫_ℝ) := by
        funext g; simp [G, dotProduct_mulVec_eq_inner_toEuclideanLin]
      rw [hq_eq]
      exact Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.inner
          ((empiricalGramMatrix z).toEuclideanLin.continuous_of_finiteDimensional)))
    exact Integrable.of_bound hG_cont.aestronglyMeasurable 1 (Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hG_le_one g)
  have hF_int : Integrable F γ := by
    have hF_cont : Continuous F := by dsimp [F]; fun_prop
    exact Integrable.of_bound hF_cont.aestronglyMeasurable 1 (Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs]; exact hF_abs_le_one g)
  have hint_diff : Integrable (fun g ↦ G g - F g) γ := hG_int.sub hF_int
  have hint_pow4 := integrable_norm_pow_four_stdGaussian k
  have hInt_E :
      (∫ g in E, (G g - F g) ∂γ) ≤
        t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) := by
    have hdom_int : Integrable (fun g : EuclideanSpace ℝ (Fin k) ↦
        (t ^ 2 * b ^ 2 / (n : ℝ)) * ‖g‖ ^ 4) γ := hint_pow4.const_mul _
    calc
      (∫ g in E, (G g - F g) ∂γ)
          ≤ ∫ g in E, (t ^ 2 * b ^ 2 / (n : ℝ)) * ‖g‖ ^ 4 ∂γ :=
            setIntegral_mono_on hint_diff.integrableOn hdom_int.integrableOn hE_meas
              fun g hg ↦ pointwise_quad_sub_cos_prod_le_on_ball hn hb ht hz hg
      _ ≤ ∫ g : EuclideanSpace ℝ (Fin k), (t ^ 2 * b ^ 2 / (n : ℝ)) * ‖g‖ ^ 4 ∂γ :=
            setIntegral_le_integral hdom_int (Eventually.of_forall fun g ↦ by positivity)
      _ = (t ^ 2 * b ^ 2 / (n : ℝ)) * ∫ g : EuclideanSpace ℝ (Fin k), ‖g‖ ^ 4 ∂γ :=
            integral_const_mul _ _
      _ = t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) := by
            rw [integral_norm_pow_four_stdGaussian_fin]; ring
  have hInt_Ec :
      (∫ g in Eᶜ, (G g - F g) ∂γ) ≤
        128 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) := by
    have hEc_eq : Eᶜ = {g : EuclideanSpace ℝ (Fin k) | R < ‖g‖} := by ext g; simp [E]
    have hR4 : R ^ 4 = (n : ℝ) ^ 2 / (64 * t ^ 2 * b ^ 2) := by
      have hR2 : R ^ 2 = (n : ℝ) / (8 * t * b) := by
        dsimp [R]; rw [div_pow, Real.sq_sqrt hn_pos.le, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, hR2]; ring
    have htail := measureReal_norm_gt_stdGaussian_le k hR_pos
    rw [hR4] at htail
    have hnum_pos : 0 < 128 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) :=
      mul_pos (mul_pos (by positivity) hk_pos) (by positivity)
    calc
      (∫ g in Eᶜ, (G g - F g) ∂γ)
          ≤ ∫ _ in Eᶜ, (2 : ℝ) ∂γ :=
            setIntegral_mono_on hint_diff.integrableOn (integrableOn_const (by simp))
              hE_meas.compl fun g _ ↦ by
                linarith [neg_le_of_abs_le (hF_abs_le_one g), hG_le_one g]
      _ = 2 * γ.real {g : EuclideanSpace ℝ (Fin k) | R < ‖g‖} := by
            rw [hEc_eq, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * ((k : ℝ) * ((k : ℝ) + 2) / ((n : ℝ) ^ 2 / (64 * t ^ 2 * b ^ 2))) := by gcongr
      _ = 128 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ^ 2 := by
            field_simp [hn_pos.ne', ht.ne', hb.ne']; ring
      _ ≤ 128 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) :=
            div_le_div_of_nonneg_left hnum_pos.le hn_pos (by nlinarith)
  have hdiff :
      (∫ g, G g ∂γ) - (∫ g, F g ∂γ) ≤
        129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) := by
    rw [← integral_sub hG_int hF_int, ← integral_add_compl hE_meas hint_diff]
    exact (add_le_add hInt_E hInt_Ec).trans_eq (by ring)
  rw [integral_exp_neg_mul_norm_sq_rademacher_eq hn ht.le z hr_indep hr_law,
    ← integral_exp_neg_mul_quadForm_stdGaussian (empiricalGramMatrix_posSemidef z) ht.le]
  linarith

/-- Explicit non-asymptotic trace lower bound for the Gaussian quadratic-kernel expectation of a
normalized Rademacher sum in `EuclideanSpace ℝ (Fin k)`: for `1 ≤ k`, `1 ≤ n`, `0 < b`, `0 < t`,
`∀ i, ‖z i‖ ^ 2 ≤ b`, and independent Rademacher variables `r`,
`(1 + 2 * t * b / k) ^ (-k / 2) - 129 * t ^ 2 * b ^ 2 * k * (k + 2) / n ≤
∫ ω, exp (-t * ‖(√n)⁻¹ • ∑ i, r_i ω • z_i‖²) ∂P`. -/
theorem integral_exp_neg_mul_norm_sq_rademacher_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    {z : Fin n → EuclideanSpace ℝ (Fin k)} (hz : ∀ i, ‖z i‖ ^ 2 ≤ b)
    {r : Fin n → Ω → ℝ} (hr_indep : iIndepFun r P)
    (hr_law : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure P) :
    (1 + 2 * t * b / (k : ℝ)) ^ (-(k : ℝ) / 2) -
        129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
      ∫ ω, Real.exp (-t * ‖((Real.sqrt n)⁻¹) • ∑ i : Fin n, r i ω • z i‖ ^ 2) ∂P := by
  have hlead := le_integral_exp_neg_mul_quadForm_stdGaussian hk
    (empiricalGramMatrix_posSemidef z) hb.le ht.le (trace_empiricalGramMatrix_le hn hz)
  rw [integral_exp_neg_mul_quadForm_stdGaussian (empiricalGramMatrix_posSemidef z) ht.le] at hlead
  linarith [integral_exp_neg_mul_norm_sq_rademacher_ge_det hk hn hb ht hz hr_indep hr_law]

/-- Product-measure determinant lower bound directly on
`Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)`. -/
theorem integral_pi_rademacher_exp_neg_mul_norm_sq_ge_det {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) {z : Fin n → EuclideanSpace ℝ (Fin k)}
    (hz : ∀ i, ‖z i‖ ^ 2 ≤ b) :
    ((1 + (2 * t) • empiricalGramMatrix z).det) ^ (-1 / 2 : ℝ) -
        129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
      ∫ r : Fin n → ℝ, Real.exp (-t * ‖((Real.sqrt n)⁻¹) • ∑ i : Fin n, r i • z i‖ ^ 2)
        ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
  integral_exp_neg_mul_norm_sq_rademacher_ge_det hk hn hb ht hz
    (iIndepFun_eval_pi_rademacher n) hasLaw_eval_pi_rademacher

/-- Product-measure trace lower bound directly on
`Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)`. -/
theorem integral_pi_rademacher_exp_neg_mul_norm_sq_ge {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) {z : Fin n → EuclideanSpace ℝ (Fin k)}
    (hz : ∀ i, ‖z i‖ ^ 2 ≤ b) :
    (1 + 2 * t * b / (k : ℝ)) ^ (-(k : ℝ) / 2) -
        129 * t ^ 2 * b ^ 2 * (k : ℝ) * ((k : ℝ) + 2) / (n : ℝ) ≤
      ∫ r : Fin n → ℝ, Real.exp (-t * ‖((Real.sqrt n)⁻¹) • ∑ i : Fin n, r i • z i‖ ^ 2)
        ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
  integral_exp_neg_mul_norm_sq_rademacher_ge hk hn hb ht hz
    (iIndepFun_eval_pi_rademacher n) hasLaw_eval_pi_rademacher

end RademacherGaussianKernel

/-! ### 4. Concrete `Fin 2` witnesses and hypothesis sharpness -/

section FinTwoWitnesses

/-- At `z = 0`, the Rademacher Gaussian-kernel expectation on `EuclideanSpace ℝ (Fin 2)` equals
`1` for every sample size `n` and parameter `t`. -/
theorem integral_pi_rademacher_zero_eq_one (n : ℕ) (t : ℝ) :
    (∫ r : Fin n → ℝ,
        Real.exp (-t * ‖((Real.sqrt n)⁻¹) •
          ∑ i : Fin n, r i • (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
        ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) = 1 := by
  simp

/-- Exact evaluation on `EuclideanSpace ℝ (Fin 2)` for the orthogonal boundary pair
`z = ![single 0 √b, single 1 √b]` (`0 ≤ b` and arbitrary `t : ℝ`): every vector attains
`‖z i‖ ^ 2 = b` and the `Fin 2` Rademacher Gaussian-kernel expectation equals `exp (-t * b)`. -/
theorem integral_pi_rademacher_fin_two_ortho_eq {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 √b, EuclideanSpace.single 1 √b]
    (∀ i : Fin 2, ‖z i‖ ^ 2 = b) ∧
      (∫ r : Fin 2 → ℝ, Real.exp (-t * ‖((Real.sqrt (2 : ℕ))⁻¹) • ∑ i : Fin 2, r i • z i‖ ^ 2)
          ∂Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)) =
        Real.exp (-t * b) := by
  intro z
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [z, Real.sq_sqrt hb]
  · have hnorm (r : Fin 2 → ℝ) :
        Real.exp (-t * ‖((Real.sqrt (2 : ℕ))⁻¹) • ∑ i : Fin 2, r i • z i‖ ^ 2) =
          ∏ i : Fin 2, Real.exp (-t * b * r i ^ 2 / 2) := by
      have hsq : ‖((Real.sqrt (2 : ℕ))⁻¹) • ∑ i : Fin 2, r i • z i‖ ^ 2 =
          (r 0 ^ 2 * b + r 1 ^ 2 * b) / 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_inv,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℕ)),
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        have h0 : ((r 0 • z 0 + r 1 • z 1) 0) = r 0 * √b := by simp [z]
        have h1 : ((r 0 • z 0 + r 1 • z 1) 1) = r 1 * √b := by simp [z]
        rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow,
          Real.sq_sqrt hb]
        ring
      rw [hsq, Fin.prod_univ_two, ← Real.exp_add]; congr 1; ring
    simp_rw [hnorm]
    rw [integral_fintype_prod_eq_prod
      (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      (f := fun _ (u : ℝ) ↦ Real.exp (-t * b * u ^ 2 / 2)), Fin.prod_univ_two,
      TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, one_pow, even_two.neg_pow, mul_one]
    rw [show (1 / 2 : ℝ) * Real.exp (-t * b / 2) +
        (1 / 2 : ℝ) * Real.exp (-t * b / 2) = Real.exp (-t * b / 2) by ring,
      ← Real.exp_add]
    congr 1; ring

/-- Sharpness of the finite-sample defect on `EuclideanSpace ℝ (Fin 2)`: for `0 < b` and `0 < t`,
on the orthogonal boundary pair `z = ![single 0 √b, single 1 √b]` (`‖z i‖ ^ 2 = b`), the exact
Rademacher Gaussian-kernel expectation `exp (-t * b)` is strictly smaller than the unpenalized
Gaussian limit `(1 + 2 * t * b / 2) ^ (-2 / 2) = (1 + t * b)⁻¹` (whereas at `z = 0` it equals
`1 > (1 + t * b)⁻¹`), proving that a positive `O(1 / n)` error term cannot be omitted. -/
theorem integral_pi_rademacher_fin_two_ortho_lt_gaussian_limit {b t : ℝ} (hb : 0 < b)
    (ht : 0 < t) :
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 √b, EuclideanSpace.single 1 √b]
    (∫ r : Fin 2 → ℝ, Real.exp (-t * ‖((Real.sqrt (2 : ℕ))⁻¹) • ∑ i : Fin 2, r i • z i‖ ^ 2)
        ∂Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)) <
      (1 + 2 * t * b / (2 : ℝ)) ^ (-(2 : ℝ) / 2) := by
  intro z
  rw [(integral_pi_rademacher_fin_two_ortho_eq hb.le t).2]
  have htb : 0 < t * b := mul_pos ht hb
  have hrpow : (1 + 2 * t * b / (2 : ℝ)) ^ (-(2 : ℝ) / 2) = (1 + t * b)⁻¹ := by
    rw [show 1 + 2 * t * b / (2 : ℝ) = 1 + t * b by ring,
      show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  rw [hrpow, lt_inv_comm₀ (Real.exp_pos _) (by positivity), ← Real.exp_neg,
    show -(-t * b) = t * b by ring]
  linarith [Real.add_one_lt_exp htb.ne']

/-- Concrete intended-domain witness on `EuclideanSpace ℝ (Fin 2)` (`n = 100`, `b = 1`,
`t = 1 / 10`): there exists a boundary family `z : Fin 100 → EuclideanSpace ℝ (Fin 2)` with
`‖z i‖ ^ 2 = 1` for every `i` whose Rademacher Gaussian-kernel expectation satisfies the
certified strictly positive lower bound `4 / 5 < ∫ r, ...`. -/
theorem exists_fin_two_rademacher_kernel_pos_lower_bound :
    ∃ z : Fin 100 → EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 100, ‖z i‖ ^ 2 = 1) ∧
        (4 / 5 : ℝ) <
          ∫ r : Fin 100 → ℝ,
            Real.exp (-(1 / 10 : ℝ) *
              ‖((Real.sqrt (100 : ℕ))⁻¹) • ∑ i : Fin 100, r i • z i‖ ^ 2)
            ∂Measure.pi (fun _ : Fin 100 ↦ TauCeti.Probability.rademacherMeasure) := by
  let z : Fin 100 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if Even i.val then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  have hz_eq (i : Fin 100) : ‖z i‖ ^ 2 = 1 := by dsimp [z]; split_ifs <;> simp
  refine ⟨z, hz_eq, ?_⟩
  have hbound := integral_pi_rademacher_exp_neg_mul_norm_sq_ge
    (k := 2) (n := 100) (b := 1) (t := 1 / 10)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (z := z) (fun i ↦ (hz_eq i).le)
  have hval :
      (4 / 5 : ℝ) <
        (1 + 2 * (1 / 10 : ℝ) * 1 / (2 : ℕ)) ^ (-(2 : ℕ) / 2 : ℝ) -
          129 * (1 / 10 : ℝ) ^ 2 * 1 ^ 2 * (2 : ℕ) * ((2 : ℕ) + 2) / (100 : ℕ) := by
    rw [show (1 + 2 * (1 / 10 : ℝ) * 1 / (2 : ℕ)) = (11 / 10 : ℝ) by norm_num,
      show (-(2 : ℕ) / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    norm_num
  exact hval.trans_le hbound

/-- Sharpness of mutual Rademacher independence on `EuclideanSpace ℝ (Fin 2)` (`n = 2100`, `b = 1`,
`t = 1`): identical Rademacher variables `r_i = id` on `rademacherMeasure` each have marginal law
`rademacherMeasure`, and `z_i = single 0 1` satisfies `‖z_i‖ ^ 2 = 1 ≤ 1`, yet the dependent
expectation `exp (-2100)` strictly violates the independent trace lower bound `3 / 350`. -/
theorem dependent_rademacher_fin_two_lt_lower_bound :
    let z : Fin 2100 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    let r : Fin 2100 → ℝ → ℝ := fun _ u ↦ u
    (∀ i : Fin 2100, HasLaw (r i) TauCeti.Probability.rademacherMeasure
      TauCeti.Probability.rademacherMeasure) ∧
      (∀ i : Fin 2100, ‖z i‖ ^ 2 ≤ 1) ∧
        (∫ u : ℝ, Real.exp (-1 *
            ‖((Real.sqrt (2100 : ℕ))⁻¹) • ∑ i : Fin 2100, r i u • z i‖ ^ 2)
            ∂TauCeti.Probability.rademacherMeasure) <
          (1 + 2 * (1 : ℝ) * 1 / (2 : ℕ)) ^ (-(2 : ℕ) / 2 : ℝ) -
            129 * (1 : ℝ) ^ 2 * 1 ^ 2 * (2 : ℕ) * ((2 : ℕ) + 2) / (2100 : ℕ) := by
  intro z r
  refine ⟨fun _ ↦ ⟨aemeasurable_id, Measure.map_id⟩, fun _ ↦ by simp [z], ?_⟩
  have hsum (u : ℝ) :
      ‖((Real.sqrt (2100 : ℕ))⁻¹) • ∑ i : Fin 2100, r i u • z i‖ ^ 2 =
        (2100 : ℝ) * u ^ 2 := by
    have hs : (∑ i : Fin 2100, r i u • z i) = ((2100 : ℝ) * u) • EuclideanSpace.single 0 1 := by
      simp only [r, z, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ 2100, smul_smul]
      norm_num
    rw [hs, smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow, mul_one]
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2100 : ℕ))]
    push_cast
    ring
  simp_rw [hsum]
  rw [TauCeti.Probability.integral_rademacherMeasure]
  have hlhs :
      (1 / 2 : ℝ) • Real.exp (-1 * ((2100 : ℝ) * (-1) ^ 2)) +
          (1 / 2 : ℝ) • Real.exp (-1 * ((2100 : ℝ) * 1 ^ 2)) <
        3 / 350 := by
    simp only [smul_eq_mul, one_pow, even_two.neg_pow, mul_one, neg_one_mul]
    have hexp : Real.exp (-(2100 : ℝ)) ≤ (2101 : ℝ)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (2100 : ℝ)]
    linarith
  have hrhs :
      (3 / 350 : ℝ) =
        (1 + 2 * (1 : ℝ) * 1 / (2 : ℕ)) ^ (-(2 : ℕ) / 2 : ℝ) -
          129 * (1 : ℝ) ^ 2 * 1 ^ 2 * (2 : ℕ) * ((2 : ℕ) + 2) / (2100 : ℕ) := by
    rw [show (1 + 2 * (1 : ℝ) * 1 / (2 : ℕ)) = (2 : ℝ) by norm_num,
      show (-(2 : ℕ) / 2 : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    norm_num
  exact hlhs.trans_eq hrhs

end FinTwoWitnesses

end PaperLib.ProbabilityTheory
