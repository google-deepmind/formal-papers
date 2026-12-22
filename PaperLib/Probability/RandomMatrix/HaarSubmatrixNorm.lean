module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Probability.Distributions.Wishart.Bartlett
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Haar-Random Orthogonal Submatrix Spectral Norm Bounds

Under standard Lean axioms, this module formalizes Tropp's expected spectral-norm bound for
submatrices of Haar-random orthogonal matrices in `O(n)`:

1. **Chi-distribution mean (`ProbabilityTheory.chiDistMean`)**: evaluates the chi first moment,
   proves `chiDistMean m * chiDistMean (m + 1) = m` and `chiDistMean m ≤ chiDistMean (m + 1)`,
   deduces `√(m - 1 / 2) ≤ chiDistMean m`, and proves `sum_sqrt_sub_half_ge_tropp`.
2. **Cholesky vs. `CFC.sqrt` trace and Gaussian radial trace**: proves
   `trace_le_trace_cfcSqrt_of_mul_transpose_eq`, `integral_trace_cfcSqrt_transpose_mul_self_ge`,
   and `integral_cfcSqrt_transpose_mul_self_eq_smul_one`.
3. **Haar–Gaussian polar comparison and Tropp's submatrix norm bound**: proves
   `mul_integral_l2_opNorm_haar_le_stdGaussianMatrix`,
   `integral_l2_opNorm_submatrix_haarOrthogonalMeasure_le`,
   `integral_l2_opNorm_submatrix_emb_haarOrthogonalMeasure_le`, and boundary witnesses.

## References

* Jan Willem van Beek, Victorita Dolean, Ben Moseley, *Local Feature Filtering for Scalable and
  Well-Conditioned Domain-Decomposed Random Feature Methods*, arXiv:2506.17626 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace ProbabilityTheory
/-! ### Section 1: Chi-distribution mean and elementary lower bounds -/
/-- Expected value of a chi random variable with `m` degrees of freedom:
`√2 * Γ((m + 1) / 2) / Γ(m / 2)`. -/
@[expose] def chiDistMean (m : ℝ) : ℝ := √2 * Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2)

/-- Definitional unfolding of `chiDistMean`. -/
theorem chiDistMean_def (m : ℝ) :
    chiDistMean m = √2 * Real.Gamma ((m + 1) / 2) / Real.Gamma (m / 2) := rfl

/-- `chiDistMean m` is strictly positive for every `0 < m`. -/
theorem chiDistMean_pos {m : ℝ} (hm : 0 < m) : 0 < chiDistMean m := by
  rw [chiDistMean_def]; exact div_pos (mul_pos (by positivity)
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))

/-- **First moment of the chi distribution**: for `0 < m`, the mean of the chi density with `m`
degrees of freedom equals `chiDistMean m`. -/
theorem integral_withDensity_chi_id {m : ℝ} (hm : 0 < m) :
    ∫ t : ℝ, t ∂((volume.restrict (Set.Ioi 0)).withDensity fun t ↦ ENNReal.ofReal
        ((2 : ℝ) ^ (1 - m / 2) / Real.Gamma (m / 2) * t ^ (m - 1) * Real.exp (-t ^ 2 / 2))) =
      chiDistMean m := by
  rw [← TauCeti.Probability.map_sqrt_chiSquaredMeasure hm,
    integral_map (f := fun t : ℝ ↦ t) Real.continuous_sqrt.measurable.aemeasurable
      aestronglyMeasurable_id,
    show (∫ x, Real.sqrt x ∂TauCeti.Probability.chiSquaredMeasure m) =
      ∫ x : ℝ, x ^ (1 / 2 : ℝ) ∂TauCeti.Probability.chiSquaredMeasure m by
        simp only [Real.sqrt_eq_rpow],
    TauCeti.Probability.integral_rpow_chiSquaredMeasure hm (by linarith), chiDistMean_def,
    Real.sqrt_eq_rpow]; ring_nf

/-- Consecutive product identity: `chiDistMean m * chiDistMean (m + 1) = m` for `0 < m`. -/
theorem chiDistMean_mul_succ {m : ℝ} (hm : 0 < m) : chiDistMean m * chiDistMean (m + 1) = m := by
  have hm2 : 0 < m / 2 := by linarith
  rw [chiDistMean_def, chiDistMean_def,
    show Real.Gamma ((m + 1 + 1) / 2) = (m / 2) * Real.Gamma (m / 2) by
      rw [show (m + 1 + 1) / 2 = m / 2 + 1 by ring, Real.Gamma_add_one hm2.ne']]
  field_simp [(Real.Gamma_pos_of_pos hm2).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (m + 1) / 2)).ne']
  nlinarith [Real.mul_self_sqrt zero_le_two]

/-- Monotonicity of consecutive chi-distribution means: `chiDistMean m ≤ chiDistMean (m + 1)`
for `0 < m`, proved by quadratic Cauchy–Schwarz on `Real.Gamma_eq_integral`. -/
theorem chiDistMean_le_succ {m : ℝ} (hm : 0 < m) : chiDistMean m ≤ chiDistMean (m + 1) := by
  have hc_pos := Real.Gamma_pos_of_pos (by linarith : 0 < (m + 2) / 2)
  set a := Real.Gamma (m / 2); set b := Real.Gamma ((m + 1) / 2); set c := Real.Gamma ((m + 2) / 2)
  set r : ℝ := -b / c; let f : ℝ → ℝ → ℝ := fun p t ↦ Real.exp (-t) * t ^ (p - 1)
  have hint_nn : 0 ≤ ∫ t in Set.Ioi 0,
      (f (m / 2) t + 2 * r * f ((m + 1) / 2) t + r ^ 2 * f ((m + 2) / 2) t) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
    rw [show f (m / 2) t + 2 * r * f ((m + 1) / 2) t + r ^ 2 * f ((m + 2) / 2) t =
        f (m / 2) t * (1 + r * √t) ^ 2 by
      rw [show f ((m + 1) / 2) t = f (m / 2) t * √t by
          simp only [f, Real.sqrt_eq_rpow]; rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring,
        show f ((m + 2) / 2) t = f (m / 2) t * (√t) ^ 2 by
          rw [Real.sq_sqrt ht0.le]; simp only [f, mul_assoc]
          rw [← Real.rpow_add_one ht0.ne']; congr 2; ring]; ring]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)) (sq_nonneg _)
  have hcomb : ∫ t in Set.Ioi 0, (f (m / 2) t + 2 * r * f ((m + 1) / 2) t +
      r ^ 2 * f ((m + 2) / 2) t) = a + 2 * r * b + r ^ 2 * c := by
    have hf₀ : IntegrableOn (f (m / 2)) (Set.Ioi 0) := Real.GammaIntegral_convergent (by linarith)
    have hf1r : IntegrableOn (fun t ↦ 2 * r * f ((m + 1) / 2) t) (Set.Ioi 0) :=
      (Real.GammaIntegral_convergent (by linarith : 0 < (m + 1) / 2)).const_mul (2 * r)
    have hf₀1 : IntegrableOn (fun t ↦ f (m / 2) t + 2 * r * f ((m + 1) / 2) t) (Set.Ioi 0) :=
      hf₀.add hf1r
    have hf2r : IntegrableOn (fun t ↦ r ^ 2 * f ((m + 2) / 2) t) (Set.Ioi 0) :=
      (Real.GammaIntegral_convergent (by linarith : 0 < (m + 2) / 2)).const_mul (r ^ 2)
    rw [integral_add hf₀1 hf2r, integral_add hf₀ hf1r, integral_const_mul,
      integral_const_mul, ← Real.Gamma_eq_integral (by linarith),
      ← Real.Gamma_eq_integral (by linarith), ← Real.Gamma_eq_integral (by linarith)]
  have hcs : b ^ 2 ≤ a * c := by
    have hmul := mul_nonneg hc_pos.le (hcomb ▸ hint_nn)
    rw [show c * (a + 2 * r * b + r ^ 2 * c) = a * c - b ^ 2 by
      simp only [r]; field_simp [hc_pos.ne']; ring] at hmul; linarith
  rw [chiDistMean_def, chiDistMean_def, show (m + 1 + 1) / 2 = (m + 2) / 2 by ring]
  change √2 * b / a ≤ √2 * c / b
  rw [div_le_div_iff₀ (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))]
  nlinarith [Real.sqrt_nonneg 2]

private lemma sub_one_le_chiDistMean_sq {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) - 1 ≤ (chiDistMean m) ^ 2 := by
  by_cases hm1 : m = 1; · subst hm1; simp [sq_nonneg]
  · have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
    have hmul := chiDistMean_mul_succ hm1_pos; have hle := chiDistMean_le_succ hm1_pos
    rw [show (m : ℝ) - 1 + 1 = (m : ℝ) by ring] at hmul hle
    nlinarith [chiDistMean_pos (by linarith : (0 : ℝ) < m)]

private lemma chiDistMean_add_two {m : ℝ} (hm : 0 < m) :
    chiDistMean (m + 2) = (m + 1) / m * chiDistMean m := by
  have hm1 : 0 < (m + 1) / 2 := by linarith
  have hm2 : 0 < m / 2 := by linarith
  rw [chiDistMean_def, chiDistMean_def,
    show Real.Gamma ((m + 2 + 1) / 2) = ((m + 1) / 2) * Real.Gamma ((m + 1) / 2) by
      rw [show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by ring, Real.Gamma_add_one hm1.ne'],
    show Real.Gamma ((m + 2) / 2) = (m / 2) * Real.Gamma (m / 2) by
      rw [show (m + 2) / 2 = m / 2 + 1 by ring, Real.Gamma_add_one hm2.ne']]
  field_simp [hm.ne', (Real.Gamma_pos_of_pos hm1).ne', (Real.Gamma_pos_of_pos hm2).ne']

/-- **Sharp elementary lower bound for the chi-distribution mean**:
`√(m - 1 / 2) ≤ chiDistMean m` for every `m : ℕ` with `1 ≤ m`. -/
theorem chiDistMean_ge_sqrt_sub_half {m : ℕ} (hm : 1 ≤ m) :
    √((m : ℝ) - 1 / 2) ≤ chiDistMean m := by
  let q : ℕ → ℝ := fun k ↦
    (chiDistMean ((m + 2 * k : ℕ) : ℝ)) ^ 2 / (((m + 2 * k : ℕ) : ℝ) - 1 / 2)
  have hanti : Antitone q := antitone_nat_of_succ_le fun k ↦ by
    set M : ℝ := ((m + 2 * k : ℕ) : ℝ)
    have hM1 : (1 : ℝ) ≤ M :=
      show (1 : ℝ) ≤ ((m + 2 * k : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ m + 2 * k)
    have hMsub : 0 < M - 1 / 2 := by linarith
    rw [show q (k + 1) = (chiDistMean (M + 2)) ^ 2 / (M + 3 / 2) by
      simp only [q, show ((m + 2 * (k + 1) : ℕ) : ℝ) = M + 2 by simp only [M]; push_cast; ring]
      ring_nf, chiDistMean_add_two (by linarith)]
    have hcoeff : ((M + 1) / M) ^ 2 / (M + 3 / 2) ≤ 1 / (M - 1 / 2) := by
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hMsub]; nlinarith
    rw [show (((M + 1) / M) * chiDistMean M) ^ 2 / (M + 3 / 2) =
        (((M + 1) / M) ^ 2 / (M + 3 / 2)) * (chiDistMean M) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (chiDistMean M))).trans_eq
      (by simp only [q, M]; ring)
  have hq0_ge_one : 1 ≤ q 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * ε) + 1)
    set M : ℝ := ((m + 2 * k : ℕ) : ℝ)
    have hk_le : (k : ℝ) ≤ M :=
      show (k : ℝ) ≤ ((m + 2 * k : ℕ) : ℝ) by exact_mod_cast (by omega : k ≤ m + 2 * k)
    have hMsub : 0 < M - 1 / 2 := by linarith [show 0 < 1 / (2 * ε) by positivity]
    have hdiv : (1 / 2) / (M - 1 / 2) < ε := by
      rw [div_lt_iff₀ hMsub]; linarith [(div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp
        (by linarith : 1 / (2 * ε) < M - 1 / 2)]
    linarith [hanti (Nat.zero_le k),
      show (M - 1) / (M - 1 / 2) ≤ q k from
        div_le_div_of_nonneg_right (sub_one_le_chiDistMean_sq (by omega)) hMsub.le,
      show 1 - (1 / 2) / (M - 1 / 2) = (M - 1) / (M - 1 / 2) by rw [one_sub_div hMsub.ne']; ring]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (chiDistMean_pos (by exact_mod_cast hm)).le)
  rwa [show q 0 = (chiDistMean m) ^ 2 / ((m : ℝ) - 1 / 2) by simp [q],
    one_le_div (by linarith)] at hq0_ge_one

private lemma two_thirds_rpow_step_le_sqrt {j : ℕ} (hj : 1 ≤ j) :
    (2 / 3 : ℝ) * ((j : ℝ) * √(j : ℝ) - ((j - 1 : ℕ) : ℝ) * √((j - 1 : ℕ) : ℝ)) ≤
      √((j : ℝ) - 1 / 2) := by
  set x : ℝ := (j : ℝ) - 1 / 2
  have hx : 1 / 2 ≤ x := by simp only [x]; linarith [show (1 : ℝ) ≤ j from by exact_mod_cast hj]
  rw [Nat.cast_sub hj, Nat.cast_one, show (j : ℝ) - 1 = x - 1 / 2 by simp only [x]; ring,
    show (j : ℝ) = x + 1 / 2 by simp only [x]; ring]
  set a : ℝ := √(x + 1 / 2); set b : ℝ := √(x - 1 / 2); set c : ℝ := √x
  have ha2 : a ^ 2 = x + 1 / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = x - 1 / 2 := Real.sq_sqrt (by linarith)
  have hdiff : 0 ≤ (x + 1 / 2) * a - (x - 1 / 2) * b := by
    rw [show (x + 1 / 2) * a - (x - 1 / 2) * b = (a - b) * (a ^ 2 + a * b + b ^ 2) by
      linear_combination -a * ha2 + b * hb2]
    exact mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))) (by positivity)
  rw [show (2 / 3 : ℝ) * ((x + 1 / 2) * a - (x - 1 / 2) * b) ≤ c ↔
      2 * ((x + 1 / 2) * a - (x - 1 / 2) * b) ≤ 3 * c by constructor <;> intro h <;> linarith]
  refine (sq_le_sq₀ (mul_nonneg zero_le_two hdiff) (by positivity)).mp ?_
  rw [show (2 * ((x + 1 / 2) * a - (x - 1 / 2) * b)) ^ 2 =
      8 * x ^ 3 + 6 * x - 8 * (x ^ 2 - 1 / 4) * (a * b) by
    linear_combination 4 * (x + 1 / 2) ^ 2 * ha2 + 4 * (x - 1 / 2) ^ 2 * hb2,
    mul_pow, Real.sq_sqrt (by linarith : 0 ≤ x)]
  by_cases hneg : 8 * x ^ 2 - 3 ≤ 0
  · linarith [show x * (8 * x ^ 2 - 3) ≤ 8 * (x ^ 2 - 1 / 4) * (a * b) from
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg).trans
        (mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (by positivity))]
  · push Not at hneg
    linarith [(sq_le_sq₀ (mul_nonneg (show 0 ≤ x by linarith) hneg.le)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (show 0 ≤ x ^ 2 - 1 / 4 by nlinarith))
        (mul_nonneg (Real.sqrt_nonneg (x + 1 / 2)) (Real.sqrt_nonneg (x - 1 / 2))))).mp (by
      linarith [show 0 ≤ 3 * x ^ 2 - 1 by nlinarith,
        show (8 * (x ^ 2 - 1 / 4) * (a * b)) ^ 2 - (x * (8 * x ^ 2 - 3)) ^ 2 =
          3 * x ^ 2 - 1 by simp only [mul_pow, ha2, hb2]; ring])]

/-- **Tropp's midpoint-concavity sum lower bound**: for `1 ≤ K ≤ n`,
`K * √n / (1 + K / (2 * n)) ≤ ∑ i : Fin K, √(n - i - 1 / 2)`. -/
theorem sum_sqrt_sub_half_ge_tropp {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hKn : K ≤ n) :
    (K : ℝ) * √(n : ℝ) / (1 + (K : ℝ) / (2 * n)) ≤ ∑ i : Fin K, √((n : ℝ) - i.val - 1 / 2) := by
  have hsum_step : ∑ i ∈ Finset.range K, (2 / 3 : ℝ) * (((n - i : ℕ) : ℝ) * √((n - i : ℕ) : ℝ) -
      ((n - (i + 1) : ℕ) : ℝ) * √((n - (i + 1) : ℕ) : ℝ)) ≤
      ∑ i : Fin K, √((n : ℝ) - i.val - 1 / 2) := by
    conv_rhs => rw [Fin.sum_univ_eq_sum_range (fun i ↦ √((n : ℝ) - (i : ℝ) - 1 / 2))]
    refine Finset.sum_le_sum fun i hi ↦ ?_; have hiK : i < K := Finset.mem_range.mp hi
    have hstep := two_thirds_rpow_step_le_sqrt (by omega : 1 ≤ n - i)
    rw [show n - i - 1 = n - (i + 1) by omega] at hstep; rwa [← Nat.cast_sub (by omega : i ≤ n)]
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i ↦ ((n - i : ℕ) : ℝ) * √((n - i : ℕ) : ℝ)) K]
    at hsum_step; simp only [Nat.sub_zero] at hsum_step; refine le_trans ?_ hsum_step
  set u : ℝ := √(n : ℝ); set v : ℝ := √((n - K : ℕ) : ℝ)
  have hu2 : u ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hv2 : v ^ 2 = ((n - K : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hu0 : u ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  rw [div_le_iff₀ (by positivity : 0 < 1 + (K : ℝ) / (2 * n)), ← hu2, ← hv2,
    show (K : ℝ) = u ^ 2 - v ^ 2 by rw [hu2, hv2, Nat.cast_sub hKn]; ring]
  have hfact : (2 / 3 : ℝ) * (u ^ 2 * u - v ^ 2 * v) * (1 + (u ^ 2 - v ^ 2) / (2 * u ^ 2)) -
      (u ^ 2 - v ^ 2) * u = v ^ 2 * (u - v) ^ 2 * (2 * u + v) / (3 * u ^ 2) := by
    field_simp [hu0]; ring
  linarith [show 0 ≤ v ^ 2 * (u - v) ^ 2 * (2 * u + v) / (3 * u ^ 2) by positivity, hfact]

/-! ### Section 2: Cholesky vs. `CFC.sqrt` trace comparison and Gaussian radial trace -/

private lemma isUnit_det_cfcSqrt {K : ℕ} {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.PosDef) :
    IsUnit (CFC.sqrt W).det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
  have hpos := hW.det_pos; rw [← CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg, Matrix.det_mul,
    h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

private lemma measurable_matrix_transpose {m n : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
  Matrix.measurable_iff.mpr fun i j ↦ Matrix.measurable_apply (i := j) (j := i)

private lemma measurable_cfcSqrt_transpose_mul (n K : ℕ) :
    Measurable (fun G : Matrix (Fin n) (Fin K) ℝ ↦ CFC.sqrt (Gᵀ * G)) :=
  Matrix.measurable_cfc_sqrt.comp
    (TauCeti.measurable_matrix_mul.comp (measurable_matrix_transpose.prodMk measurable_id))

private lemma orth_transpose_mul_self {K : ℕ} (Q : Matrix.orthogonalGroup (Fin K) ℝ) :
    (Q : Matrix (Fin K) (Fin K) ℝ)ᵀ * (Q : Matrix (Fin K) (Fin K) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp Q.property)

private lemma l2_opNorm_le_one_of_conjTranspose_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have hsq : ‖A‖ * ‖A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h]; exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg A]

/-- **Cholesky vs. symmetric square-root trace inequality**: if `W` is positive definite and
`L * Lᵀ = W`, then `L.trace ≤ (CFC.sqrt W).trace`. -/
theorem trace_le_trace_cfcSqrt_of_mul_transpose_eq {K : ℕ} {W L : Matrix (Fin K) (Fin K) ℝ}
    (hW : W.PosDef) (hL : L * Lᵀ = W) : L.trace ≤ (CFC.sqrt W).trace := by
  let R : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt W
  have hR_sq : R * R = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hR_unit := isUnit_det_cfcSqrt hW
  have hR_pd : R.PosDef := (Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg W)).posDef_iff_det_ne_zero.mpr (isUnit_iff_ne_zero.mp hR_unit)
  have hR_herm := hR_pd.isHermitian; have hR_symm : Rᵀ = R := hR_herm.isSymm.eq
  let U₀ : Matrix (Fin K) (Fin K) ℝ := R⁻¹ * L
  have hU₀_mul_t : U₀ * U₀ᵀ = 1 := by
    dsimp only [U₀]
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hR_symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc L, hL, ← hR_sq, Matrix.mul_assoc R R R⁻¹,
      Matrix.mul_nonsing_inv R hR_unit, Matrix.mul_one, Matrix.nonsing_inv_mul R hR_unit]
  have hU₀_norm : ∀ v : EuclideanSpace ℝ (Fin K), ‖U₀.toEuclideanLin v‖ = ‖v‖ := fun v ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      nth_rw 2 [← show (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin (U₀.toEuclideanLin v) =
        U₀.toEuclideanLin v by simp [Matrix.toEuclideanLin]]
      rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_one, mul_eq_one_comm.mp hU₀_mul_t]; simp [Matrix.toEuclideanLin]
  let b := hR_herm.eigenvectorBasis
  obtain ⟨U, hU, hU_diag⟩ := Matrix.exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner L b
  rw [show L.trace = ∑ j : Fin K, ⟪b j, L.toEuclideanLin (b j)⟫ by
      rw [← show (U * L * star U).trace = L.trace by
        rw [Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem hU, Matrix.one_mul], Matrix.trace]
      exact Finset.sum_congr rfl fun j _ ↦ hU_diag j,
    show R.trace = ∑ j : Fin K, hR_herm.eigenvalues j by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hR_herm.trace_eq_sum_eigenvalues]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show ⟪b j, L.toEuclideanLin (b j)⟫ = hR_herm.eigenvalues j * ⟪b j, U₀.toEuclideanLin (b j)⟫ by
    rw [show L = R * U₀ by
        dsimp only [U₀]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_unit, Matrix.one_mul],
      Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm]
    dsimp [b]; rw [hR_herm.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_left]]
  exact mul_le_of_le_one_right (hR_pd.eigenvalues_pos j).le
    ((real_inner_le_norm _ _).trans_eq (by rw [hU₀_norm, b.orthonormal.norm_eq_one j, mul_one]))

private lemma l2_opNorm_cfcSqrt_transpose_mul_self {n K : ℕ} (G : Matrix (Fin n) (Fin K) ℝ) :
    ‖CFC.sqrt (Gᵀ * G)‖ = ‖G‖ := by
  have hsq : ‖CFC.sqrt (Gᵀ * G)‖ * ‖CFC.sqrt (Gᵀ * G)‖ = ‖G‖ * ‖G‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
      show (CFC.sqrt (Gᵀ * G))ᴴ * CFC.sqrt (Gᵀ * G) = Gᴴ * G by
        rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Gᵀ * G))).isHermitian.eq,
          CFC.sqrt_mul_sqrt_self (Gᵀ * G) (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial]
            using (Matrix.posSemidef_conjTranspose_mul_self G).nonneg),
          Matrix.conjTranspose_eq_transpose_of_trivial],
      Matrix.l2_opNorm_conjTranspose_mul_self]
  rcases mul_self_eq_mul_self_iff.mp hsq with h | h; · exact h
  · linarith [norm_nonneg (CFC.sqrt (Gᵀ * G)), norm_nonneg G]

private lemma integrable_l2_opNorm_stdGaussianMatrix (n K : ℕ) :
    Integrable (fun G : Matrix (Fin n) (Fin K) ℝ ↦ ‖G‖)
      (TauCeti.Probability.stdGaussianMatrix n K) := by
  have hdom : Integrable (fun G : Matrix (Fin n) (Fin K) ℝ ↦ ∑ i, ∑ j, |G i j|)
      (TauCeti.Probability.stdGaussianMatrix n K) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
      simpa [TauCeti.Probability.stdGaussianMatrix_def] using
        ((TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 1 1 i j 1).integrable le_rfl).abs
  refine hdom.mono' continuous_norm.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Matrix.l2_opNorm_def]
  have htr : (Gᵀ * G).trace = ∑ p : Fin n × Fin K, |G p.1 p.2| ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq_abs]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hsum_sq : ∑ p : Fin n × Fin K, |G p.1 p.2| ^ 2 ≤ (∑ i, ∑ j, |G i j|) ^ 2 := by
    rw [← Fintype.sum_prod_type' (f := fun i j ↦ |G i j|)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  calc ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ √(Gᵀ * G).trace :=
        TauCeti.Probability.l2_opNorm_le_sqrt_trace_transpose_mul G
    _ ≤ √((∑ i : Fin n, ∑ j : Fin K, |G i j|) ^ 2) := htr ▸ Real.sqrt_le_sqrt hsum_sq
    _ = ∑ i : Fin n, ∑ j : Fin K, |G i j| := Real.sqrt_sq
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma integrable_cfcSqrt_transpose_mul_self (n K : ℕ) :
    Integrable (fun G : Matrix (Fin n) (Fin K) ℝ ↦ CFC.sqrt (Gᵀ * G))
      (TauCeti.Probability.stdGaussianMatrix n K) :=
  (integrable_l2_opNorm_stdGaussianMatrix n K).mono'
    (measurable_cfcSqrt_transpose_mul n K).aestronglyMeasurable
    (ae_of_all _ fun G ↦ by rw [l2_opNorm_cfcSqrt_transpose_mul_self])

/-- **Tropp's Gaussian radial trace lower bound**: for `1 ≤ K ≤ n`,
`K * √n / (1 + K / (2 * n)) ≤ ∫ G, (CFC.sqrt (Gᵀ * G)).trace ∂stdGaussianMatrix n K`. -/
theorem integral_trace_cfcSqrt_transpose_mul_self_ge {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hKn : K ≤ n) :
    (K : ℝ) * √(n : ℝ) / (1 + (K : ℝ) / (2 * n)) ≤
      ∫ G : Matrix (Fin n) (Fin K) ℝ, (CFC.sqrt (Gᵀ * G)).trace
        ∂TauCeti.Probability.stdGaussianMatrix n K := by
  have hn_lt : (K : ℝ) - 1 < (n : ℝ) := by linarith [show (K : ℝ) ≤ n from by exact_mod_cast hKn]
  set μW := TauCeti.Probability.nonsingularWishartMeasure (p := K) (n : ℝ) 1
  set μP := μW.comap (Subtype.val :
    TauCeti.PosDefMatrix K → selfAdjoint.submodule ℝ (Matrix (Fin K) (Fin K) ℝ))
  have _ : IsProbabilityMeasure μP :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mp
      ((TauCeti.Probability.map_subtype_val_comap_nonsingularWishartMeasure (n : ℝ) 1).symm ▸
        TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
          (p := K) Matrix.PosDef.one hn_lt)
  have hbartlett := TauCeti.Probability.bartlett_nonsingularWishartMeasure (p := K) (n := (n : ℝ))
    hn_lt (A := id) (HasLaw.id (μ := μP))
  have hdiag_int : ∀ i : Fin K,
      Integrable (fun W : TauCeti.PosDefMatrix K ↦ (TauCeti.cholesky W).val i i) μP ∧
        ∫ W : TauCeti.PosDefMatrix K, (TauCeti.cholesky W).val i i ∂μP =
          chiDistMean ((n : ℝ) - i.val) := fun i ↦ by
    have hi_pos : 0 < (n : ℝ) - i.val := by
      have : (i.val : ℝ) + 1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt i.isLt
      linarith
    have hlaw := hbartlett.2.1 i
    have hint_rpow := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hi_pos (1 / 2)).mpr
      (by linarith)
    have hmeas_rpow := hint_rpow.aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · rw [show (fun W : TauCeti.PosDefMatrix K ↦ (TauCeti.cholesky W).val i i) =
          (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ∘
            (fun W : TauCeti.PosDefMatrix K ↦ (TauCeti.cholesky W).val i i ^ 2) by
        funext W; rw [Function.comp_apply, ← Real.sqrt_eq_rpow,
          Real.sqrt_sq ((TauCeti.cholesky W).property.2 i).le]]
      exact (integrable_map_measure (hlaw.map_eq.symm ▸ hmeas_rpow) hlaw.aemeasurable).mp
        (hlaw.map_eq.symm ▸ hint_rpow)
    · have hmap_int := integral_map hlaw.aemeasurable (hlaw.map_eq.symm ▸ hmeas_rpow)
      simp_rw [show ∀ W : TauCeti.PosDefMatrix K,
          ((TauCeti.cholesky (id W)).val i i ^ 2) ^ (1 / 2 : ℝ) = (TauCeti.cholesky W).val i i from
        fun W ↦ by dsimp only [id_eq]; rw [← Real.sqrt_eq_rpow,
          Real.sqrt_sq ((TauCeti.cholesky W).property.2 i).le]] at hmap_int
      rw [← hmap_int, hlaw.map_eq, TauCeti.Probability.integral_rpow_chiSquaredMeasure hi_pos
        (by linarith), chiDistMean_def, Real.sqrt_eq_rpow]; ring_nf
  let trW := fun W : selfAdjoint.submodule ℝ (Matrix (Fin K) (Fin K) ℝ) ↦
    (CFC.sqrt (W : Matrix (Fin K) (Fin K) ℝ)).trace
  have hmeas_W : Measurable trW :=
    ((Matrix.traceLinearMap (Fin K) ℝ ℝ).toContinuousLinearMap.measurable.comp
      Matrix.measurable_cfc_sqrt).comp measurable_subtypeVal
  have hmeas_gram : Measurable (TauCeti.Probability.gramSym ∘ Matrix.transpose) :=
    (TauCeti.Probability.measurable_gramSym K n).comp measurable_matrix_transpose
  have hW_μW : Integrable trW μW ∧ ∫ W, trW W ∂μW =
      ∫ G : Matrix (Fin n) (Fin K) ℝ, (CFC.sqrt (Gᵀ * G)).trace
        ∂TauCeti.Probability.stdGaussianMatrix n K := by
    rw [← show (TauCeti.Probability.stdGaussianMatrix n K).map
        (TauCeti.Probability.gramSym ∘ Matrix.transpose) = μW by
      rw [← Measure.map_map (TauCeti.Probability.measurable_gramSym K n)
          measurable_matrix_transpose, TauCeti.Probability.map_transpose_stdGaussianMatrix n K,
        TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure hKn]]
    refine ⟨(integrable_map_measure hmeas_W.aestronglyMeasurable hmeas_gram.aemeasurable).mpr ?_,
      ?_⟩
    · simpa [Function.comp_def, trW, TauCeti.Probability.coe_gramSym] using
        (Matrix.traceLinearMap (Fin K) ℝ ℝ).toContinuousLinearMap.integrable_comp
          (integrable_cfcSqrt_transpose_mul_self n K)
    · rw [integral_map hmeas_gram.aemeasurable hmeas_W.aestronglyMeasurable]
      simp [trW, TauCeti.Probability.coe_gramSym]
  have hμW_eq : μP.map Subtype.val = μW :=
    TauCeti.Probability.map_subtype_val_comap_nonsingularWishartMeasure (n : ℝ) 1
  rw [← hμW_eq] at hW_μW
  calc (K : ℝ) * √(n : ℝ) / (1 + (K : ℝ) / (2 * n)) ≤ ∑ i : Fin K, √((n : ℝ) - i.val - 1 / 2) :=
        sum_sqrt_sub_half_ge_tropp hn hK hKn
    _ ≤ ∑ i : Fin K, chiDistMean ((n : ℝ) - i.val) := Finset.sum_le_sum fun i _ ↦ by
        have hle := chiDistMean_ge_sqrt_sub_half (m := n - i.val) (by omega)
        rwa [Nat.cast_sub (by omega : i.val ≤ n)] at hle
    _ = ∫ W : TauCeti.PosDefMatrix K, (TauCeti.cholesky W).val.trace ∂μP := by
        simp_rw [Matrix.trace, Matrix.diag]
        rw [integral_finsetSum Finset.univ fun i _ ↦ (hdiag_int i).1]
        exact Finset.sum_congr rfl fun i _ ↦ (hdiag_int i).2.symm
    _ ≤ ∫ W : TauCeti.PosDefMatrix K, trW W.val ∂μP :=
        integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ (hdiag_int i).1)
          ((integrable_map_measure hmeas_W.aestronglyMeasurable
            measurable_subtypeVal.aemeasurable).mp hW_μW.1)
          fun W ↦ trace_le_trace_cfcSqrt_of_mul_transpose_eq W.property
              (TauCeti.cholesky_mul_transpose W)
    _ = ∫ G : Matrix (Fin n) (Fin K) ℝ, (CFC.sqrt (Gᵀ * G)).trace
          ∂TauCeti.Probability.stdGaussianMatrix n K :=
        (integral_map measurable_subtypeVal.aemeasurable
          hmeas_W.aestronglyMeasurable).symm.trans hW_μW.2

/-- **Isotropy of the Gaussian radial square-root factor**: `𝔼[CFC.sqrt (Gᵀ * G)]` is a scalar
multiple of the identity matrix. -/
theorem integral_cfcSqrt_transpose_mul_self_eq_smul_one {n K : ℕ} (hK : 1 ≤ K) :
    ∫ G : Matrix (Fin n) (Fin K) ℝ, CFC.sqrt (Gᵀ * G)
        ∂TauCeti.Probability.stdGaussianMatrix n K =
      ((K : ℝ)⁻¹ * ∫ G : Matrix (Fin n) (Fin K) ℝ, (CFC.sqrt (Gᵀ * G)).trace
        ∂TauCeti.Probability.stdGaussianMatrix n K) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
  let μG := TauCeti.Probability.stdGaussianMatrix n K
  set M : Matrix (Fin K) (Fin K) ℝ := ∫ G : Matrix (Fin n) (Fin K) ℝ, CFC.sqrt (Gᵀ * G) ∂μG
  have hint := integrable_cfcSqrt_transpose_mul_self n K
  have hconj : ∀ Q : Matrix.orthogonalGroup (Fin K) ℝ,
      M = (Q : Matrix (Fin K) (Fin K) ℝ)ᵀ * M * (Q : Matrix (Fin K) (Fin K) ℝ) := fun Q ↦ by
    let Qm : Matrix (Fin K) (Fin K) ℝ := Q
    have hmp := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := n)
      (orth_transpose_mul_self Q)
    have hpt : ∀ G : Matrix (Fin n) (Fin K) ℝ,
        CFC.sqrt ((G * Qm)ᵀ * (G * Qm)) = Qmᵀ * CFC.sqrt (Gᵀ * G) * Qm := fun G ↦ by
      have hpsd (A : Matrix (Fin n) (Fin K) ℝ) : (Aᵀ * A).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self A
      have hR_c : (Qmᵀ * CFC.sqrt (Gᵀ * G) * Qm).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Gᵀ * G))).mul_mul_conjTranspose_same
            Qmᵀ
      refine (CFC.sqrt_eq_iff _ _ (hpsd (G * Qm)).nonneg hR_c.nonneg).mpr ?_
      rw [show (Qmᵀ * CFC.sqrt (Gᵀ * G) * Qm) * (Qmᵀ * CFC.sqrt (Gᵀ * G) * Qm) =
          Qmᵀ * (CFC.sqrt (Gᵀ * G) * (Qm * Qmᵀ) * CFC.sqrt (Gᵀ * G)) * Qm by
        simp only [Matrix.mul_assoc], mul_eq_one_comm.mp (orth_transpose_mul_self Q),
        Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ (hpsd G).nonneg, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    let hL := (LinearMap.mulLeft ℝ Qmᵀ).toContinuousLinearMap.comp
      (LinearMap.mulRight ℝ Qm).toContinuousLinearMap
    calc M = ∫ G, CFC.sqrt ((G * Qm)ᵀ * (G * Qm)) ∂μG := by
          change ∫ G, CFC.sqrt (Gᵀ * G) ∂(TauCeti.Probability.stdGaussianMatrix n K) = _
          rw [← hmp.map_eq]
          exact integral_map hmp.measurable.aemeasurable
            (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)
      _ = ∫ G, hL (CFC.sqrt (Gᵀ * G)) ∂μG := by simp_rw [hpt]; simp [hL, Matrix.mul_assoc]
      _ = hL M := hL.integral_comp_comm hint
      _ = Qmᵀ * M * Qm := by simp [hL, Matrix.mul_assoc]
  have hoff : ∀ i j : Fin K, i ≠ j → M i j = 0 := fun i j hij ↦ by
    have hc := congrFun (congrFun (hconj (TauCeti.orthogonalDiagonalReflection ℝ i)) i) j
    simp only [TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_transpose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Function.update_self,
      Function.update_of_ne hij.symm, Pi.one_apply, mul_one, neg_mul] at hc; linarith
  have hdiag : ∀ i j : Fin K, M i i = M j j := fun i j ↦ by
    let σ := Equiv.swap i j
    have hswap : ∀ b : Fin K, (σ b = i) ↔ (b = j) := fun b ↦
      ⟨fun h ↦ σ.injective (h.trans (Equiv.swap_apply_right i j).symm),
        fun h ↦ h ▸ Equiv.swap_apply_right i j⟩
    simpa [σ, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, hswap] using
        congrFun (congrFun (hconj ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩) i) i
  have hM_eq : M = M ⟨0, hK⟩ ⟨0, hK⟩ • (1 : Matrix (Fin K) (Fin K) ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [hdiag i ⟨0, hK⟩]
    · simp [hij, hoff i j hij]
  have hM00 : M ⟨0, hK⟩ ⟨0, hK⟩ = (K : ℝ)⁻¹ * ∫ G, (CFC.sqrt (Gᵀ * G)).trace ∂μG := by
    rw [← show M.trace = ∫ G, (CFC.sqrt (Gᵀ * G)).trace ∂μG by
        simpa using ((Matrix.traceLinearMap (Fin K) ℝ ℝ).toContinuousLinearMap.integral_comp_comm
          hint).symm]
    nth_rw 2 [hM_eq]
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (K : ℝ) ≠ 0)]
  calc M = M ⟨0, hK⟩ ⟨0, hK⟩ • (1 : Matrix (Fin K) (Fin K) ℝ) := hM_eq
    _ = ((K : ℝ)⁻¹ * ∫ G, (CFC.sqrt (Gᵀ * G)).trace ∂μG) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
      rw [hM00]

/-! ### Section 3: Haar–Gaussian polar comparison and Tropp's submatrix norm bound -/

private lemma orthogonalGroup_submatrix_cols_norm_le_one {n K : ℕ} (hKn : K ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hKn)‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul <| Matrix.ext fun i j ↦ by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply] using congrFun (congrFun (orth_transpose_mul_self Q)
        (Fin.castLE hKn i)) (Fin.castLE hKn j)

private lemma exists_orth_extension_of_posDef_transpose_mul_self {n K : ℕ} (hKn : K ≤ n)
    {G : Matrix (Fin n) (Fin K) ℝ} (hG : (Gᵀ * G).PosDef) :
    ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
      (V : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hKn) =
        G * (CFC.sqrt (Gᵀ * G))⁻¹ := by
  let R : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt (Gᵀ * G)
  have hR_unit := isUnit_det_cfcSqrt hG
  have hR_symm : Rᵀ = R :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Gᵀ * G))).isHermitian.isSymm.eq
  have hR_sq : R * R = Gᵀ * G := CFC.sqrt_mul_sqrt_self (Gᵀ * G) hG.posSemidef.nonneg
  let U : Matrix (Fin n) (Fin K) ℝ := G * R⁻¹
  have hUtU : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hR_symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc Gᵀ, ← hR_sq, Matrix.mul_assoc R R R⁻¹,
      Matrix.mul_nonsing_inv R hR_unit, Matrix.mul_one, Matrix.nonsing_inv_mul R hR_unit]
  let s : Set (Fin n) := {i : Fin n | i.val < K}
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ if h : i.val < K then WithLp.toLp 2 (U.col ⟨i.val, h⟩) else 0
  have hv_ortho : Orthonormal ℝ (s.domRestrict v) := orthonormal_iff_ite.mpr fun a b ↦ by
    have ha : a.val.val < K := a.property; have hb : b.val.val < K := b.property
    have hdot : ⟪v a.val, v b.val⟫ = (Uᵀ * U) ⟨a.val.val, ha⟩ ⟨b.val.val, hb⟩ := by
      simp only [v, ha, hb, ↓reduceDIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [Set.domRestrict_apply, Set.domRestrict_apply, hdot, hUtU, Matrix.one_apply]
    simp [Subtype.ext_iff, Fin.ext_iff]
  obtain ⟨b, hb_ext⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).trans (Fintype.card_fin n).symm) hv_ortho
  refine ⟨⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _⟩, ?_⟩
  ext i j; simp only [Matrix.submatrix_apply, id_eq, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
  rw [hb_ext (Fin.castLE hKn j) j.isLt]
  simp only [v, Fin.val_castLE, j.isLt, ↓reduceDIte, WithLp.ofLp_toLp, Matrix.col_apply]; rfl

private lemma l2_opNorm_mul3_le {m n k p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {B : Matrix (Fin n) (Fin k) ℝ} (hB : ‖B‖ ≤ 1) (C : Matrix (Fin k) (Fin p) ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.l2_opNorm_mul A B).trans (mul_le_of_le_one_right (norm_nonneg A) hB)) (norm_nonneg C)

/-- **Haar–Gaussian polar comparison inequality**: for `K ≤ n` and any
`A : Matrix (Fin m) (Fin n) ℝ`,
`((K : ℝ)⁻¹ * 𝔼[tr CFC.sqrt (Gᵀ G)]) * 𝔼_{O(n)} ‖A * Q_{[K]}‖ ≤ 𝔼 ‖A * G‖`. -/
theorem mul_integral_l2_opNorm_haar_le_stdGaussianMatrix {m n K : ℕ} (hKn : K ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ((K : ℝ)⁻¹ * ∫ G : Matrix (Fin n) (Fin K) ℝ, (CFC.sqrt (Gᵀ * G)).trace
        ∂TauCeti.Probability.stdGaussianMatrix n K) *
      ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ‖A * (Q : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hKn)‖
          ∂haarOrthogonalMeasure n ≤
      ∫ G : Matrix (Fin n) (Fin K) ℝ, ‖A * G‖
        ∂TauCeti.Probability.stdGaussianMatrix n K := by
  by_cases hK0 : K = 0
  · subst hK0; simp [Subsingleton.elim _ (0 : Matrix (Fin n) (Fin 0) ℝ)]
  have hK : 1 ≤ K := Nat.pos_of_ne_zero hK0; let μG := TauCeti.Probability.stdGaussianMatrix n K
  let ν := haarOrthogonalMeasure n
  let R : Matrix (Fin n) (Fin K) ℝ → Matrix (Fin K) (Fin K) ℝ := fun G ↦ CFC.sqrt (Gᵀ * G)
  let QK : Matrix.orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin K) ℝ :=
    fun Q ↦ (Q : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hKn)
  let c : ℝ := (K : ℝ)⁻¹ * ∫ G, (R G).trace ∂μG
  have hc_nn : 0 ≤ c := mul_nonneg (by positivity)
    (integral_nonneg fun G ↦ (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).trace_nonneg)
  have hpt_Q : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      c * ‖A * QK Q‖ ≤ ∫ G, ‖A * QK Q * R G‖ ∂μG := fun Q ↦ by
    let LQ : Matrix (Fin K) (Fin K) ℝ →L[ℝ] Matrix (Fin m) (Fin K) ℝ :=
      LinearMap.toContinuousLinearMap
        ⟨⟨fun M ↦ (A * QK Q) * M, fun _ _ ↦ Matrix.mul_add _ _ _⟩, fun _ _ ↦ Matrix.mul_smul _ _ _⟩
    have hLQ_eq : LQ (∫ G, R G ∂μG) = c • (A * QK Q) := by
      rw [integral_cfcSqrt_transpose_mul_self_eq_smul_one (n := n) hK]; simp [LQ, c, R, μG]
    have hcomm : LQ (∫ G, R G ∂μG) = ∫ G, LQ (R G) ∂μG :=
      (LQ.integral_comp_comm (integrable_cfcSqrt_transpose_mul_self n K)).symm
    rw [show c * ‖A * QK Q‖ = ‖c • (A * QK Q)‖ by rw [norm_smul, Real.norm_of_nonneg hc_nn],
      ← hLQ_eq, hcomm]
    exact norm_integral_le_integral_norm _
  have hQK_cont : Continuous QK :=
    continuous_matrix fun i j ↦ continuous_subtypeVal.matrix_elem i (Fin.castLE hKn j)
  have hF_int : Integrable (Function.uncurry fun Q G ↦ ‖A * QK Q * R G‖) (ν.prod μG) := by
    refine (((integrable_l2_opNorm_stdGaussianMatrix n K).const_mul ‖A‖).comp_snd
      (μ := ν)).mono' (continuous_norm.measurable.comp (TauCeti.measurable_matrix_mul.comp
        (((continuous_const.matrix_mul hQK_cont).measurable.comp measurable_fst).prodMk
          ((measurable_cfcSqrt_transpose_mul n K).comp measurable_snd)))).aestronglyMeasurable
      (ae_of_all _ fun ⟨Q, G⟩ ↦ ?_)
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← l2_opNorm_cfcSqrt_transpose_mul_self G]
    exact l2_opNorm_mul3_le A (orthogonalGroup_submatrix_cols_norm_le_one hKn Q) (R G)
  calc c * ∫ Q, ‖A * QK Q‖ ∂ν
      ≤ ∫ G, (∫ Q, ‖A * QK Q * R G‖ ∂ν) ∂μG :=
        (integral_const_mul c _).symm.trans_le ((integral_mono (((continuous_norm.comp
          (continuous_const.matrix_mul hQK_cont)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul c) hF_int.integral_prod_left hpt_Q)
          |>.trans_eq (integral_integral_swap hF_int))
    _ = ∫ G, (∫ Q, ‖A * (Q : Matrix (Fin n) (Fin n) ℝ) * G‖ ∂ν) ∂μG := by
        have hae_pd : ∀ᵐ G ∂μG, (Gᵀ * G).PosDef := by
          have hae_T := TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hKn
          rw [← TauCeti.Probability.map_transpose_stdGaussianMatrix n K] at hae_T
          refine (ae_map_iff measurable_matrix_transpose.aemeasurable ?_).mp hae_T
            |>.mono fun G hG ↦ by simpa [Matrix.transpose_transpose] using hG
          rw [show {G : Matrix (Fin K) (Fin n) ℝ | (G * Gᵀ).PosDef} =
              TauCeti.Probability.gramSym (k := K) (n := n) ⁻¹' {W | W.val.PosDef} by
            ext G; simp [TauCeti.Probability.coe_gramSym]]
          exact (TauCeti.measurableSet_posDefMatrix K).preimage
            (TauCeti.Probability.measurable_gramSym K n)
        refine integral_congr_ae (hae_pd.mono fun G hG ↦ ?_)
        obtain ⟨V, hV⟩ := exists_orth_extension_of_posDef_transpose_mul_self hKn hG
        dsimp only; rw [← integral_mul_right_eq_self (fun Q ↦ ‖A * QK Q * R G‖) V]
        simp_rw [Matrix.mul_assoc A,
          show ∀ Q, QK (Q * V) * R G = (Q : Matrix (Fin n) (Fin n) ℝ) * G from fun Q ↦ by
            rw [show QK (Q * V) = (Q : Matrix (Fin n) (Fin n) ℝ) *
                (V : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hKn) by
              ext i j; simp [QK, Matrix.mul_apply], hV, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.nonsing_inv_mul (R G) (isUnit_det_cfcSqrt hG), Matrix.mul_one]]
    _ = ∫ G, ‖A * G‖ ∂μG := by
        rw [integral_integral_swap (by
          refine (((integrable_l2_opNorm_stdGaussianMatrix n K).const_mul ‖A‖).comp_fst
            (ν := ν)).mono' (continuous_norm.comp
              ((continuous_const.matrix_mul
                (continuous_subtypeVal.comp continuous_snd)).matrix_mul
                continuous_fst)).aestronglyMeasurable (ae_of_all _ fun ⟨G, Q⟩ ↦ ?_)
          simp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact l2_opNorm_mul3_le A
            (by simpa using orthogonalGroup_submatrix_cols_norm_le_one (le_refl n) Q) G)]
        suffices ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
            ∫ G, ‖A * (Q : Matrix (Fin n) (Fin n) ℝ) * G‖ ∂μG = ∫ G, ‖A * G‖ ∂μG by simp [this]
        intro Q
        have hmp := TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (n := K)
          (orth_transpose_mul_self Q)
        nth_rw 2 [← show μG.map (fun G ↦ (Q : Matrix (Fin n) (Fin n) ℝ) * G) = μG from hmp.map_eq]
        have hmeas_mul : AEStronglyMeasurable (fun X : Matrix (Fin n) (Fin K) ℝ ↦ ‖A * X‖)
            (μG.map (fun G ↦ (Q : Matrix (Fin n) (Fin n) ℝ) * G)) :=
          (continuous_norm.comp
            ((continuous_const (y := A)).matrix_mul continuous_id)).aestronglyMeasurable
        rw [integral_map hmp.measurable.aemeasurable hmeas_mul]
        simp_rw [Matrix.mul_assoc]

/-- **Tropp (2011) principal submatrix spectral-norm expectation bound**: for `1 ≤ n` and
`ℓ, K ≤ n`, `𝔼_{Q ~ O(n)} ‖Q_{[ℓ], [K]}‖ ≤ (1 + K / (2 * n)) * (√K + √ℓ) / √n`. -/
theorem integral_l2_opNorm_submatrix_haarOrthogonalMeasure_le {n ℓ K : ℕ}
    (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hK : K ≤ n) :
    ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK)‖
          ∂haarOrthogonalMeasure n ≤
      (1 + (K : ℝ) / (2 * n)) * (√(K : ℝ) + √(ℓ : ℝ)) / √(n : ℝ) := by
  by_cases hK0 : K = 0
  · subst hK0; simp only [Subsingleton.elim _ (0 : Matrix (Fin ℓ) (Fin 0) ℝ), norm_zero,
      integral_zero, CharP.cast_eq_zero, zero_div, add_zero, Real.sqrt_zero, zero_add, one_mul]
    positivity
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0; simp only [Subsingleton.elim _ (0 : Matrix (Fin 0) (Fin K) ℝ), norm_zero,
      integral_zero, CharP.cast_eq_zero, Real.sqrt_zero, add_zero]
    positivity
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  let Pℓ : Matrix (Fin ℓ) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) id
  have hPℓ_mul : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      Pℓ * (Q : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hK) =
        (Q : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK) := fun Q ↦ by
    ext i j; simp only [Pℓ, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.castLE hℓ i)] <;> simp +contextual [eq_comm]
  have hPℓ_gram : Pℓ * Pℓᴴ = 1 := by
    ext i j; simp only [Pℓ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply, star_trivial]
    rw [Finset.sum_eq_single (Fin.castLE hℓ i)] <;> simp +contextual [Fin.ext_iff, eq_comm]
  have hPℓ_tr : (Pℓᵀ * Pℓ).trace = (ℓ : ℝ) := by
    rw [Matrix.trace_mul_comm]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using congrArg Matrix.trace hPℓ_gram
  have hgc' : ∫ G : Matrix (Fin n) (Fin K) ℝ, ‖Pℓ * G‖
        ∂TauCeti.Probability.stdGaussianMatrix n K ≤ √(K : ℝ) + √(ℓ : ℝ) := by
    have hP_norm : ‖Pℓ.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
      change ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin ℓ) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap) Pℓ‖ ≤ 1
      rw [← Matrix.l2_opNorm_def, ← Matrix.l2_opNorm_conjTranspose]
      exact l2_opNorm_le_one_of_conjTranspose_mul (by rwa [Matrix.conjTranspose_conjTranspose])
    have h1_tr : ((1 : Matrix (Fin K) (Fin K) ℝ)ᵀ * 1).trace = (K : ℝ) := by simp
    calc ∫ G : Matrix (Fin n) (Fin K) ℝ, ‖Pℓ * G‖ ∂TauCeti.Probability.stdGaussianMatrix n K =
          ∫ G : Matrix (Fin n) (Fin K) ℝ,
            ‖(Pℓ * G * (1 : Matrix (Fin K) (Fin K) ℝ)).toEuclideanLin.toContinuousLinearMap‖
            ∂TauCeti.Probability.stdGaussianMatrix n K :=
          integral_congr_ae (ae_of_all _ fun G ↦ by
            dsimp only; rw [Matrix.mul_one]; exact Matrix.l2_opNorm_def (Pℓ * G))
      _ ≤ ‖Pℓ.toEuclideanLin.toContinuousLinearMap‖ *
              √((1 : Matrix (Fin K) (Fin K) ℝ)ᵀ * 1).trace +
            √(Pℓᵀ * Pℓ).trace *
              ‖(1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin.toContinuousLinearMap‖ :=
          TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le Pℓ 1
      _ ≤ 1 * √(K : ℝ) + √(ℓ : ℝ) * 1 := by
          have h1_norm :
              ‖(1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
            change ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin K) (n := Fin K)).trans
              LinearMap.toContinuousLinearMap) 1‖ ≤ 1
            rw [← Matrix.l2_opNorm_def]; exact Matrix.l2_opNorm_one_le
          rw [h1_tr, hPℓ_tr]; gcongr
      _ = √(K : ℝ) + √(ℓ : ℝ) := by ring
  have hpolar := mul_integral_l2_opNorm_haar_le_stdGaussianMatrix hK Pℓ
  simp_rw [hPℓ_mul] at hpolar
  have hc_lb : √(n : ℝ) / (1 + (K : ℝ) / (2 * n)) ≤
      (K : ℝ)⁻¹ * ∫ G : Matrix (Fin n) (Fin K) ℝ, (CFC.sqrt (Gᵀ * G)).trace
        ∂TauCeti.Probability.stdGaussianMatrix n K := by
    rw [show √(n : ℝ) / (1 + (K : ℝ) / (2 * n)) =
        (K : ℝ)⁻¹ * ((K : ℝ) * √(n : ℝ) / (1 + (K : ℝ) / (2 * n))) by
      field_simp [(Nat.cast_pos.mpr hK1).ne']]
    exact mul_le_mul_of_nonneg_left (integral_trace_cfcSqrt_transpose_mul_self_ge hn hK1 hK)
      (by positivity)
  have hstep := (mul_le_mul_of_nonneg_right hc_lb
    (integral_nonneg fun _ ↦ norm_nonneg _)).trans (hpolar.trans hgc')
  rwa [← le_div_iff₀' (by positivity : 0 < √(n : ℝ) / (1 + (K : ℝ) / (2 * n))),
    div_div_eq_mul_div, mul_comm] at hstep

/-- **Tropp (2011) arbitrary submatrix spectral-norm expectation bound**: for `1 ≤ n` and any
injective row/column embeddings `rIdx : Fin ℓ ↪ Fin n`, `cIdx : Fin K ↪ Fin n`,
`𝔼_{Q ~ O(n)} ‖Q.submatrix rIdx cIdx‖ ≤ (1 + K / (2 * n)) * (√K + √ℓ) / √n`. -/
theorem integral_l2_opNorm_submatrix_emb_haarOrthogonalMeasure_le {n ℓ K : ℕ} (hn : 1 ≤ n)
    (rIdx : Fin ℓ ↪ Fin n) (cIdx : Fin K ↪ Fin n) :
    ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix rIdx cIdx‖ ∂haarOrthogonalMeasure n ≤
      (1 + (K : ℝ) / (2 * n)) * (√(K : ℝ) + √(ℓ : ℝ)) / √(n : ℝ) := by
  have hℓ : ℓ ≤ n := by simpa using Fintype.card_le_of_embedding rIdx
  have hK : K ≤ n := by simpa using Fintype.card_le_of_embedding cIdx
  obtain ⟨σr, hσr⟩ :=
    Equiv.Perm.exists_extending_pair (Fin.castLE hℓ) rIdx (Fin.castLE_injective hℓ) rIdx.injective
  obtain ⟨σc, hσc⟩ :=
    Equiv.Perm.exists_extending_pair (Fin.castLE hK) cIdx (Fin.castLE_injective hK) cIdx.injective
  let Pr : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨σr.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σr⟩
  let Pc : Matrix.orthogonalGroup (Fin n) ℝ := ⟨(σc.permMatrix ℝ)ᵀ,
    Matrix.transpose_mem_unitaryGroup_iff.mpr (Matrix.permMatrix_mem_orthogonalGroup ℝ σc)⟩
  let f : Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
    fun Q ↦ ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK)‖
  have hsub_eq : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      ((Pr * Q * Pc : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).submatrix
          (Fin.castLE hℓ) (Fin.castLE hK) =
        (Q : Matrix (Fin n) (Fin n) ℝ).submatrix rIdx cIdx := fun Q ↦ by
    ext i j
    change (σr.permMatrix ℝ * (Q : Matrix (Fin n) (Fin n) ℝ) * (σc.permMatrix ℝ)ᵀ)
      (Fin.castLE hℓ i) (Fin.castLE hK j) = (Q : Matrix (Fin n) (Fin n) ℝ) (rIdx i) (cIdx j)
    rw [Matrix.mul_apply, Finset.sum_eq_single (cIdx j), Matrix.mul_apply,
      Finset.sum_eq_single (rIdx i)] <;>
      simp +contextual [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        hσr i, hσc j, eq_comm]
  calc ∫ Q, ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix rIdx cIdx‖ ∂haarOrthogonalMeasure n =
        ∫ Q, f (Pr * Q * Pc) ∂haarOrthogonalMeasure n :=
        integral_congr_ae (ae_of_all _ fun Q ↦ congrArg norm (hsub_eq Q).symm)
    _ = ∫ Q, (fun X ↦ f (Pr * X)) (Q * Pc) ∂haarOrthogonalMeasure n := by simp_rw [mul_assoc]
    _ = ∫ Q, f (Pr * Q) ∂haarOrthogonalMeasure n :=
        integral_mul_right_eq_self (fun X ↦ f (Pr * X)) Pc
    _ = ∫ Q, f Q ∂haarOrthogonalMeasure n := integral_mul_left_eq_self f Pr
    _ ≤ _ := integral_l2_opNorm_submatrix_haarOrthogonalMeasure_le hn hℓ hK

/-! ### Section 4: Boundary and non-vacuity witnesses -/

/-- **One-dimensional boundary witness (`n = 1, ℓ = 1, K = 1`)**: every `Q ∈ O(1)` has
`|Q 0 0| = 1`, so the expected spectral norm is `1 ≤ 3`. -/
theorem integral_l2_opNorm_submatrix_fin_one_witness :
    ∫ Q : Matrix.orthogonalGroup (Fin 1) ℝ,
        ‖(Q : Matrix (Fin 1) (Fin 1) ℝ).submatrix (Fin.castLE le_rfl) (Fin.castLE le_rfl)‖
          ∂haarOrthogonalMeasure 1 = 1 ∧
      (1 + (1 : ℝ) / (2 * 1)) * (√(1 : ℝ) + √(1 : ℝ)) / √(1 : ℝ) = 3 :=
  ⟨by simp, by simp [Real.sqrt_one]; norm_num⟩

/-- **Zero-row boundary witness (`ℓ = 0`)**: extracting `0` rows yields expectation `0`. -/
theorem integral_l2_opNorm_submatrix_zero_left_witness {n K : ℕ} (hK : K ≤ n) :
    ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE (Nat.zero_le n)) (Fin.castLE hK)‖
          ∂haarOrthogonalMeasure n = 0 := by
  simp [Subsingleton.elim _ (0 : Matrix (Fin 0) (Fin K) ℝ)]

/-- **Zero-column boundary witness (`K = 0`)**: extracting `0` columns yields expectation `0`. -/
theorem integral_l2_opNorm_submatrix_zero_right_witness {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE (Nat.zero_le n))‖
          ∂haarOrthogonalMeasure n = 0 := by
  simp [Subsingleton.elim _ (0 : Matrix (Fin ℓ) (Fin 0) ℝ)]

/-- **Non-vacuity witness (`n = 2, ℓ = 1, K = 1`)**: `1 / 2 ≤ 𝔼 ‖Q_{[1],[1]}‖ ≤ 5 / (4 * √2)`. -/
theorem integral_l2_opNorm_submatrix_fin_two_witness :
    (1 / 2 : ℝ) ≤ ∫ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
        ‖(Q : Matrix (Fin 2) (Fin 2) ℝ).submatrix (Fin.castLE (by decide : 1 ≤ 2))
            (Fin.castLE (by decide : 1 ≤ 2))‖ ∂haarOrthogonalMeasure 2 ∧
      ∫ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
          ‖(Q : Matrix (Fin 2) (Fin 2) ℝ).submatrix (Fin.castLE (by decide : 1 ≤ 2))
              (Fin.castLE (by decide : 1 ≤ 2))‖ ∂haarOrthogonalMeasure 2 ≤
        (1 + (1 : ℝ) / (2 * 2)) * (√(1 : ℝ) + √(1 : ℝ)) / √(2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have htr : ∫ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
        ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 ∂haarOrthogonalMeasure 2 = 1 / 2 := by
      simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, sq] using
        integral_entry_zero_zero_transpose_mul_hermitian_mul_haarOrthogonalMeasure
          (by decide : 1 ≤ 2) (Matrix.isHermitian_diagonal_of_self_adjoint ![1, 0]
            (funext fun _ ↦ star_trivial _))
    refine htr.symm.trans_le (integral_mono
      (((continuous_subtypeVal.matrix_elem 0 0).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_norm.comp (continuous_matrix fun i j ↦ continuous_subtypeVal.matrix_elem
        (Fin.castLE (by decide) i) (Fin.castLE (by decide) j))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun Q ↦ ?_)
    have h1 : |(Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0| ≤
        ‖(Q : Matrix (Fin 2) (Fin 2) ℝ).submatrix (Fin.castLE (by decide : 1 ≤ 2))
          (Fin.castLE (by decide : 1 ≤ 2))‖ := by
      simpa using Matrix.norm_apply_le_l2_opNorm
        ((Q : Matrix (Fin 2) (Fin 2) ℝ).submatrix (Fin.castLE (by decide : 1 ≤ 2))
          (Fin.castLE (by decide : 1 ≤ 2))) 0 0
    have hx_sq : ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 ≤
        |(Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0| := by
      nlinarith [entry_norm_bound_of_unitary Q.property 0 0,
        Real.norm_eq_abs ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
        sq_abs ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
        abs_nonneg ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0)]
    exact hx_sq.trans h1
  · simpa using integral_l2_opNorm_submatrix_haarOrthogonalMeasure_le
      (n := 2) (ℓ := 1) (K := 1) (by decide) (by decide) (by decide)
end ProbabilityTheory
