module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Characteristic Taylor Remainders and the Fréchet–Shohat Method of Moments

Arbitrary-order Taylor polynomial approximations of characteristic functions at `0`, pointwise
imaginary-exponential Taylor bounds, moment integrability and characteristic Taylor remainder
estimates, Billingsley's two-measure characteristic comparison inequality, the unrestricted
Fréchet–Shohat method of moments across countably generated filters, and its univariate Gaussian
specialization.

## Main declarations

* `ProbabilityTheory.charFunTaylorPoly`, `ProbabilityTheory.charFunTaylorPoly_def`,
  `ProbabilityTheory.charFunTaylorPoly_zero_right`, `ProbabilityTheory.charFunTaylorPoly_zero_left`,
  `ProbabilityTheory.charFunTaylorPoly_zero_measure`, `ProbabilityTheory.charFunTaylorPoly_succ`,
  `ProbabilityTheory.continuous_charFunTaylorPoly`,
  `ProbabilityTheory.differentiable_charFunTaylorPoly`,
  `ProbabilityTheory.exists_charFunTaylorPoly_ne_zero_and_distinct`.
* `ProbabilityTheory.norm_exp_I_mul_sub_sum_range_le`,
  `ProbabilityTheory.memLp_id_of_integrable_abs_pow`,
  `ProbabilityTheory.integrable_pow_of_integrable_abs_pow`,
  `ProbabilityTheory.iteratedDeriv_charFun_zero_of_integrable_abs_pow`,
  `ProbabilityTheory.charFunTaylorPoly_eq_sum_iteratedDeriv`,
  `ProbabilityTheory.charFunTaylorPoly_eq_taylorWithinEval`,
  `ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le`,
  `ProbabilityTheory.norm_charFun_sub_charFun_le_of_integrable_pow_two_mul`.
* `MeasureTheory.ProbabilityMeasure.tendsto_charFun_of_moments`,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_moments`,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_moments_of_summable`,
  `MeasureTheory.tendstoInDistribution_of_moments`,
  `ProbabilityTheory.tendsto_even_moment_div_factorial_gaussianReal`,
  `ProbabilityTheory.tendsto_probabilityMeasure_gaussianReal_of_moments`,
  `ProbabilityTheory.tendstoInDistribution_gaussianReal_of_moments`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Characteristic-Function Moment Taylor Polynomial -/

/-- The degree-`n` characteristic moment Taylor polynomial of a measure `μ` on `ℝ` at `0`:
`P_{μ, n}(t) = ∑ k ∈ range (n + 1), ((I * t) ^ k / k!) * ∫ x, x ^ k ∂μ`. -/
@[pp_nodot] noncomputable def charFunTaylorPoly (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((Complex.I * t) ^ k / (k.factorial : ℂ)) * ((∫ x, x ^ k ∂μ : ℝ) : ℂ)

/-- Unfolding equation for `ProbabilityTheory.charFunTaylorPoly`. -/
theorem charFunTaylorPoly_def (μ : Measure ℝ) (n : ℕ) (t : ℝ) :
    charFunTaylorPoly μ n t = ∑ k ∈ Finset.range (n + 1),
      ((Complex.I * t) ^ k / (k.factorial : ℂ)) * ((∫ x : ℝ, x ^ k ∂μ : ℝ) : ℂ) := by rfl

/-- Evaluating `charFunTaylorPoly μ n` at frequency `0` gives the total real mass
`μ.real Set.univ`. -/
@[simp, grind =] theorem charFunTaylorPoly_zero_right (μ : Measure ℝ) (n : ℕ) :
    charFunTaylorPoly μ n 0 = μ.real Set.univ := by
  rw [charFunTaylorPoly_def, Finset.sum_eq_single 0] <;>
    [simp; (intro k _ hk; simp [zero_pow hk]); simp]

/-- The degree-`0` characteristic Taylor polynomial `charFunTaylorPoly μ 0` is identically
`μ.real Set.univ`. -/
@[simp, grind =] theorem charFunTaylorPoly_zero_left (μ : Measure ℝ) (t : ℝ) :
    charFunTaylorPoly μ 0 t = μ.real Set.univ := by simp [charFunTaylorPoly_def]

/-- The characteristic Taylor polynomial of the zero measure vanishes identically. -/
@[simp] theorem charFunTaylorPoly_zero_measure (n : ℕ) (t : ℝ) :
    charFunTaylorPoly (0 : Measure ℝ) n t = 0 := by simp [charFunTaylorPoly_def]

/-- Degree recurrence for `charFunTaylorPoly` from degree `n` to `n + 1`. -/
theorem charFunTaylorPoly_succ (μ : Measure ℝ) (n : ℕ) (t : ℝ) :
    charFunTaylorPoly μ (n + 1) t = charFunTaylorPoly μ n t +
      ((Complex.I * t) ^ (n + 1) / ((n + 1).factorial : ℂ)) * ((∫ x, x ^ (n + 1) ∂μ : ℝ) : ℂ) := by
  rw [charFunTaylorPoly_def, Finset.sum_range_succ, ← charFunTaylorPoly_def]

/-- For every Borel measure `μ` on `ℝ` and `n : ℕ`, `charFunTaylorPoly μ n` is continuous. -/
@[fun_prop] theorem continuous_charFunTaylorPoly (μ : Measure ℝ) (n : ℕ) :
    Continuous (charFunTaylorPoly μ n) := by rw [funext (charFunTaylorPoly_def μ n)]; fun_prop

/-- For every Borel measure `μ` on `ℝ` and `n : ℕ`, `charFunTaylorPoly μ n` is differentiable. -/
@[fun_prop] theorem differentiable_charFunTaylorPoly (μ : Measure ℝ) (n : ℕ) :
    Differentiable ℝ (charFunTaylorPoly μ n) := by rw [funext (charFunTaylorPoly_def μ n)]; fun_prop

/-- `[Nontrivial]` positive and distinctness witnesses for `charFunTaylorPoly` on `ℝ`. -/
theorem exists_charFunTaylorPoly_ne_zero_and_distinct :
    Nontrivial ℝ ∧
      (∃ (μ : Measure ℝ) (t : ℝ), IsProbabilityMeasure μ ∧ t ≠ 0 ∧ charFunTaylorPoly μ 2 t ≠ 0) ∧
      (∃ (μ ν : Measure ℝ) (t : ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        charFunTaylorPoly μ 2 t ≠ charFunTaylorPoly ν 2 t) := by
  refine ⟨inferInstance, ⟨Measure.dirac (0 : ℝ), 1, inferInstance, one_ne_zero, ?_⟩,
    ⟨Measure.dirac (0 : ℝ), TauCeti.Probability.rademacherMeasure, 1,
      inferInstance, inferInstance, ?_⟩⟩
  · rw [charFunTaylorPoly_succ, charFunTaylorPoly_succ, charFunTaylorPoly_zero_left]; simp
  · rw [charFunTaylorPoly_succ, charFunTaylorPoly_succ, charFunTaylorPoly_zero_left,
      charFunTaylorPoly_succ, charFunTaylorPoly_succ, charFunTaylorPoly_zero_left]
    intro h; have hre := congrArg Complex.re h; simp [Complex.I_sq] at hre

/-! ### 2. Moment Remainder Bounds and Billingsley's Characteristic Comparison Inequality -/

/-- **Pointwise imaginary-exponential Taylor bound**: for every `n : ℕ` and `u : ℝ`,
`‖exp(I * u) - ∑ k ∈ range (n + 1), (I * u) ^ k / k!‖ ≤ |u| ^ (n + 1) / (n + 1)!`. -/
theorem norm_exp_I_mul_sub_sum_range_le (n : ℕ) (u : ℝ) :
    ‖Complex.exp (Complex.I * u) -
        ∑ k ∈ Finset.range (n + 1), (Complex.I * u) ^ k / (k.factorial : ℂ)‖ ≤
      |u| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  induction n generalizing u with
  | zero => simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := u)
  | succ n ih =>
    wlog hu : 0 ≤ u generalizing u
    · have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (-u : ℝ)) -
          ∑ k ∈ Finset.range (n + 2), (Complex.I * (-u : ℝ)) ^ k / (k.factorial : ℂ)) =
        Complex.exp (Complex.I * u) -
          ∑ k ∈ Finset.range (n + 2), (Complex.I * u) ^ k / (k.factorial : ℂ) := by
        simp [← Complex.exp_conj]
      rw [← hconj, RCLike.norm_conj, ← abs_neg u]; exact this (-u) (by linarith)
    let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * x) -
      ∑ k ∈ Finset.range (n + 2), (Complex.I * x) ^ k / (k.factorial : ℂ)
    let f' : ℝ → ℂ := fun x ↦ Complex.I * (Complex.exp (Complex.I * x) -
      ∑ k ∈ Finset.range (n + 1), (Complex.I * x) ^ k / (k.factorial : ℂ))
    have hf (x : ℝ) : HasDerivAt f (f' x) x := by
      have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * y))
          (Complex.exp (Complex.I * x) * (Complex.I * 1)) x :=
        (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp
      have hsum : HasDerivAt
          (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 2), (Complex.I * y) ^ k / (k.factorial : ℂ))
          (∑ k ∈ Finset.range (n + 2),
            (((k : ℂ) * (Complex.I * x) ^ (k - 1) * (Complex.I * 1)) / (k.factorial : ℂ))) x :=
        HasDerivAt.fun_sum fun k _ ↦
          ((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).pow k).div_const _
      refine (hexp.sub hsum).congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel, mul_one]
      have hrew : ∑ k ∈ Finset.range (n + 1),
          ((↑(k + 1) : ℂ) * (Complex.I * x) ^ k * Complex.I) / ((k + 1).factorial : ℂ) =
          Complex.I * ∑ k ∈ Finset.range (n + 1), (Complex.I * x) ^ k / (k.factorial : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        push_cast at hk1 ⊢; field_simp [hk1, hkfac]
      rw [hrew]; dsimp only [f']; ring
    have hB (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ (n + 2) / ((n + 2).factorial : ℝ))
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)) x := by
      convert (hasDerivAt_pow (n + 2) x).div_const ((n + 2).factorial : ℝ) using 1
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1f : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast at hn2 ⊢; field_simp [hn2, hn1f]; ring
    rw [abs_of_nonneg hu]
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt) ?_ hB
      (fun x hx ↦ by
        simp only [f', norm_mul, Complex.norm_I, one_mul]
        exact (ih x).trans_eq (by rw [abs_of_nonneg hx.1])) ⟨hu, le_rfl⟩
    simp only [f, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [Finset.sum_eq_single 0] <;> [simp; (intro k _ hk; simp [zero_pow hk]); simp]

/-- If `x ↦ |x| ^ m` is integrable under a Borel measure `μ` on `ℝ`, then `id ∈ L^m(μ)`. -/
theorem memLp_id_of_integrable_abs_pow {μ : Measure ℝ} {m : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) : MemLp (id : ℝ → ℝ) m μ := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : IsFiniteMeasure μ :=
      (integrable_const_iff.mp (by simpa using hint)).resolve_left one_ne_zero
    simpa using memLp_zero_iff.mpr ⟨aestronglyMeasurable_id, measure_lt_top μ _⟩
  · have hm_coe : ((m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have htop : ((m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
    refine (memLp_norm_rpow_iff (q := (m : ℝ≥0∞)) aestronglyMeasurable_id hm_coe htop).mp ?_
    rw [ENNReal.div_self hm_coe htop, ENNReal.toReal_natCast, memLp_one_iff_integrable]
    simpa only [id_eq, Real.norm_eq_abs, Real.rpow_natCast] using hint

/-- On a finite Borel measure `μ` on `ℝ`, integrability of `x ↦ |x| ^ m` implies integrability of
all lower raw moments `x ↦ x ^ k` for `k ≤ m`. -/
theorem integrable_pow_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ] {k m : ℕ}
    (hk : k ≤ m) (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) :
    Integrable (fun x : ℝ ↦ x ^ k) μ := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |x| 1 with hle | hgt
  · linarith [pow_le_one₀ (abs_nonneg x) hle (n := k), pow_nonneg (abs_nonneg x) m]
  · linarith [pow_le_pow_right₀ hgt.le hk]

/-- For a finite Borel measure `μ` on `ℝ` with `Integrable (fun x ↦ |x| ^ m) μ` and `k ≤ m`, the
`k`-th derivative of `charFun μ` at `0` equals `I ^ k * ∫ x, x ^ k ∂μ`. -/
theorem iteratedDeriv_charFun_zero_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k m : ℕ} (hk : k ≤ m) (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) :
    iteratedDeriv k (charFun μ) 0 = Complex.I ^ k * ((∫ x : ℝ, x ^ k ∂μ : ℝ) : ℂ) :=
  iteratedDeriv_charFun_zero
    ((memLp_id_of_integrable_abs_pow hint).mono_exponent (by exact_mod_cast hk))

/-- When `x ↦ |x| ^ (n + 1)` is `μ`-integrable on a finite Borel measure `μ`, `charFunTaylorPoly`
equals the iterated-derivative Taylor polynomial of `charFun μ` at `0`. -/
theorem charFunTaylorPoly_eq_sum_iteratedDeriv {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (n + 1)) μ) (t : ℝ) :
    charFunTaylorPoly μ n t = ∑ k ∈ Finset.range (n + 1),
      ((t : ℂ) ^ k / (k.factorial : ℂ)) * iteratedDeriv k (charFun μ) 0 := by
  rw [charFunTaylorPoly_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDeriv_charFun_zero_of_integrable_abs_pow (Finset.mem_range.mp hk).le hint, mul_pow]
  ring

/-- When `x ↦ |x| ^ (n + 1)` is `μ`-integrable on a finite Borel measure `μ`, `charFunTaylorPoly`
coincides with Mathlib's `taylorWithinEval (charFun μ) n Set.univ 0`. -/
theorem charFunTaylorPoly_eq_taylorWithinEval {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (n + 1)) μ) (t : ℝ) :
    charFunTaylorPoly μ n t = taylorWithinEval (charFun μ) n Set.univ 0 t := by
  rw [taylorWithinEval_charFun_zero
    ((memLp_id_of_integrable_abs_pow hint).mono_exponent (by exact_mod_cast Nat.le_succ n)) t,
    charFunTaylorPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (t : ℂ) Complex.I]; ring

/-- **Characteristic Taylor remainder bound**: for a finite Borel measure `μ` on `ℝ` and `n : ℕ`,
if `x ↦ |x| ^ (n + 1)` is `μ`-integrable, then for every `t : ℝ`,
`‖charFun μ t - charFunTaylorPoly μ n t‖ ≤ |t| ^ (n + 1) / (n + 1)! * ∫ x, |x| ^ (n + 1) ∂μ`. -/
theorem norm_charFun_sub_charFunTaylorPoly_le {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (n + 1)) μ) (t : ℝ) :
    ‖charFun μ t - charFunTaylorPoly μ n t‖ ≤
      |t| ^ (n + 1) / ((n + 1).factorial : ℝ) * ∫ x : ℝ, |x| ^ (n + 1) ∂μ := by
  have hexp_int : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))) μ :=
    Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  have hterm_int : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun x : ℝ ↦ (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) μ :=
    fun k hk ↦ by
      have hxk : Integrable (fun x : ℝ ↦ ((x ^ k : ℝ) : ℂ)) μ :=
        (integrable_pow_of_integrable_abs_pow (Finset.mem_range.mp hk).le hint).ofReal
      exact (hxk.const_mul ((Complex.I * t) ^ k / (k.factorial : ℂ))).congr
        (ae_of_all _ fun _ ↦ by simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring)
  rw [show charFun μ t - charFunTaylorPoly μ n t =
      ∫ x : ℝ, (Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) -
        ∑ k ∈ Finset.range (n + 1), (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) ∂μ by
    rw [integral_sub hexp_int (integrable_finsetSum _ hterm_int), integral_finsetSum _ hterm_int,
      charFun_apply_real, charFunTaylorPoly_def]
    congr 1
    · exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by push_cast; ring))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (fun x : ℝ ↦ (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) =
        fun x : ℝ ↦ ((Complex.I * t) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) by
          ext x; simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring,
        integral_const_mul, integral_complex_ofReal]]
  refine (norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ fun x ↦ ?_)).trans_eq
    (integral_const_mul _ _)
  exact (norm_exp_I_mul_sub_sum_range_le n (t * x)).trans_eq (by rw [abs_mul, mul_pow]; ring)

/-- **Billingsley's two-measure characteristic comparison inequality**: for probability measures
`μ, ν` on `ℝ` and `m : ℕ`, if `x ↦ x ^ (2 * m)` is integrable under both `μ` and `ν`, then
`‖charFun μ t - charFun ν t‖` is bounded by the weighted lower-moment differences for
`1 ≤ k < 2 * m` plus `|t| ^ (2 * m) / (2 * m)! * (∫ x ^ (2 * m) ∂μ + ∫ x ^ (2 * m) ∂ν)`. -/
theorem norm_charFun_sub_charFun_le_of_integrable_pow_two_mul (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m : ℕ)
    (hμ : Integrable (fun x : ℝ ↦ x ^ (2 * m)) μ) (hν : Integrable (fun x : ℝ ↦ x ^ (2 * m)) ν)
    (t : ℝ) : ‖charFun μ t - charFun ν t‖ ≤
      (∑ k ∈ Finset.Ico 1 (2 * m),
        |t| ^ k / (k.factorial : ℝ) * |∫ x : ℝ, x ^ k ∂μ - ∫ x : ℝ, x ^ k ∂ν|) +
      |t| ^ (2 * m) / ((2 * m).factorial : ℝ) *
        ((∫ x : ℝ, x ^ (2 * m) ∂μ) + ∫ x : ℝ, x ^ (2 * m) ∂ν) := by
  rcases m with _ | r
  · simp only [mul_zero, Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, integral_const, probReal_univ,
      smul_eq_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t))
  · have hn : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    have habs (x : ℝ) : |x| ^ (2 * (r + 1)) = x ^ (2 * (r + 1)) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    have hpoly : ‖charFunTaylorPoly μ (2 * r + 1) t - charFunTaylorPoly ν (2 * r + 1) t‖ ≤
        ∑ k ∈ Finset.Ico 1 (2 * (r + 1)),
          |t| ^ k / (k.factorial : ℝ) * |∫ x : ℝ, x ^ k ∂μ - ∫ x : ℝ, x ^ k ∂ν| := by
      rw [charFunTaylorPoly_def, charFunTaylorPoly_def, ← hn, ← Finset.sum_sub_distrib,
        Finset.sum_range_eq_add_Ico _ (by omega : 0 < 2 * (r + 1))]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, integral_const,
        probReal_univ, smul_eq_mul, Complex.ofReal_one, sub_self, zero_add]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
    rw [show charFun μ t - charFun ν t =
      (charFunTaylorPoly μ (2 * r + 1) t - charFunTaylorPoly ν (2 * r + 1) t) +
      ((charFun μ t - charFunTaylorPoly μ (2 * r + 1) t) -
        (charFun ν t - charFunTaylorPoly ν (2 * r + 1) t)) by ring]
    refine (norm_add_le _ _).trans (add_le_add hpoly ((norm_sub_le _ _).trans ?_))
    have hb1 := norm_charFun_sub_charFunTaylorPoly_le (n := 2 * r + 1)
      (by simpa only [← hn, habs] using hμ) t
    have hb2 := norm_charFun_sub_charFunTaylorPoly_le (n := 2 * r + 1)
      (by simpa only [← hn, habs] using hν) t
    rw [← hn] at hb1 hb2
    have hb1' : ‖charFun μ t - charFunTaylorPoly μ (2 * r + 1) t‖ ≤
        |t| ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * (r + 1)) ∂μ := by
      simpa only [fun x ↦ habs x] using hb1
    have hb2' : ‖charFun ν t - charFunTaylorPoly ν (2 * r + 1) t‖ ≤
        |t| ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * (r + 1)) ∂ν := by
      simpa only [fun x ↦ habs x] using hb2
    linarith

end ProbabilityTheory

/-! ### 3. Fréchet–Shohat Unrestricted Method of Moments and Gaussian Specialization -/

namespace MeasureTheory

namespace ProbabilityMeasure

section FrechetShohat

variable {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}

/-- **Fréchet–Shohat characteristic-function convergence from moments**: if all moments exist under
`ν` and eventually along `l` under `μs`, every raw moment converges to that of `ν`, and the even
moment tail `(t ^ (2 * m) / (2 * m)!) * ∫ x ^ (2 * m) ∂ν` vanishes as `m → ∞`, then
`charFun (μs i) t → charFun ν t` along `l` for every `t : ℝ`. -/
theorem tendsto_charFun_of_moments
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ))
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))))
    (htail : ∀ t : ℝ, Tendsto
      (fun m : ℕ ↦ t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))
      atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun i ↦ charFun (μs i : Measure ℝ) t) l (𝓝 (charFun (ν : Measure ℝ) t)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have htail_abs : Tendsto (fun m : ℕ ↦
      2 * (|t| ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ)))
      atTop (𝓝 0) := by simpa only [mul_zero] using (htail |t|).const_mul 2
  obtain ⟨m, _, hm_lt⟩ := ((eventually_ge_atTop 1).and
    (htail_abs.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hsum_lim : Tendsto (fun i ↦ ∑ k ∈ Finset.Ico 1 (2 * m),
      |t| ^ k / (k.factorial : ℝ) *
        |∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)|) l (𝓝 0) := by
    have hterm : ∀ k ∈ Finset.Ico 1 (2 * m), Tendsto (fun i ↦ |t| ^ k / (k.factorial : ℝ) *
        |∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)|) l (𝓝 0) :=
      fun k _ ↦ by
        have hsub := (hmom k).sub_const (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))
        simpa only [sub_self, abs_zero, mul_zero] using hsub.abs.const_mul (|t| ^ k / k.factorial)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Ico 1 (2 * m)) hterm
  have hrem_lim : Tendsto (fun i ↦ |t| ^ (2 * m) / ((2 * m).factorial : ℝ) *
      ((∫ x : ℝ, x ^ (2 * m) ∂(μs i : Measure ℝ)) + ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))) l
      (𝓝 (2 * (|t| ^ (2 * m) / ((2 * m).factorial : ℝ) *
        ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ)))) := by
    convert ((hmom (2 * m)).add_const (∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))).const_mul
      (|t| ^ (2 * m) / ((2 * m).factorial : ℝ)) using 2; ring
  filter_upwards [hμ_int (2 * m), hsum_lim.eventually (gt_mem_nhds (half_pos hε)),
    hrem_lim.eventually (gt_mem_nhds hm_lt)] with i hi_int hi_sum hi_rem
  rw [dist_eq_norm]
  exact (ProbabilityTheory.norm_charFun_sub_charFun_le_of_integrable_pow_two_mul
    (μs i : Measure ℝ) (ν : Measure ℝ) m hi_int (hν_int (2 * m)) t).trans_lt
      (add_lt_add hi_sum hi_rem |>.trans_eq (add_halves ε))

/-- **Fréchet–Shohat unrestricted method of moments**: along a countably generated filter `l`,
moment convergence to a probability measure `ν` whose even moment tail
`(t ^ (2 * m) / (2 * m)!) * ∫ x ^ (2 * m) ∂ν` tends to `0` for every `t : ℝ` implies weak
convergence `μs → ν`. -/
theorem tendsto_of_moments [l.IsCountablyGenerated]
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ))
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))))
    (htail : ∀ t : ℝ, Tendsto
      (fun m : ℕ ↦ t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))
      atTop (𝓝 0)) : Tendsto μs l (𝓝 ν) := by
  have hcf := tendsto_charFun_of_moments hν_int hμ_int hmom htail
  exact tendsto_iff_seq_tendsto.mpr fun u hu ↦ tendsto_of_tendsto_charFun fun t ↦ (hcf t).comp hu

/-- Summable even-moment series corollary of `ProbabilityMeasure.tendsto_of_moments`. -/
theorem tendsto_of_moments_of_summable [l.IsCountablyGenerated]
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ))
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))))
    (hsum : ∀ t : ℝ, Summable
      (fun m : ℕ ↦ t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))) :
    Tendsto μs l (𝓝 ν) :=
  tendsto_of_moments hν_int hμ_int hmom fun t ↦ (hsum t).tendsto_atTop_zero

end FrechetShohat

end ProbabilityMeasure

/-- Random-variable (`TendstoInDistribution`) form of the Fréchet–Shohat method of moments across
varying probability spaces `(Ω i, P i)` along a countably generated filter `l`. -/
theorem tendstoInDistribution_of_moments
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P')
    (hZ_int : ∀ k : ℕ, Integrable (fun ω' ↦ Z ω' ^ k) P')
    (hX_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ k) (P i))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ ω, X i ω ^ k ∂(P i)) l (𝓝 (∫ ω', Z ω' ^ k ∂P')))
    (htail : ∀ t : ℝ, Tendsto
      (fun m : ℕ ↦ t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ ω', Z ω' ^ (2 * m) ∂P')
      atTop (𝓝 0)) : TendstoInDistribution X l Z P P' := by
  have hpX (i) := (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
  have hpZ := (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  refine ⟨hX, hZ, ProbabilityMeasure.tendsto_of_moments
    (μs := fun i ↦ ⟨(P i).map (X i), hpX i⟩) (ν := ⟨P'.map Z, hpZ⟩)
    (fun k ↦ (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable hZ).mpr
      (hZ_int k))
    (fun k ↦ (hX_int k).mono fun i hi ↦
      (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable (hX i)).mpr hi)
    (fun k ↦ ?_) (fun t ↦ (htail t).congr fun m ↦ ?_)⟩
  · change Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂((P i).map (X i))) l (𝓝 (∫ x : ℝ, x ^ k ∂(P'.map Z)))
    rw [integral_map hZ (f := fun x : ℝ ↦ x ^ k) (measurable_id.pow_const k).aestronglyMeasurable]
    exact (hmom k).congr fun i ↦ (integral_map (hX i) (f := fun x : ℝ ↦ x ^ k)
      (measurable_id.pow_const k).aestronglyMeasurable).symm
  · change _ = t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(P'.map Z)
    rw [integral_map hZ (f := fun x : ℝ ↦ x ^ (2 * m))
      (measurable_id.pow_const (2 * m)).aestronglyMeasurable]

end MeasureTheory

namespace ProbabilityTheory

private lemma integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal m v) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hLp := memLp_id_gaussianReal' (μ := m) (v := v) (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)
    exact ((hLp.norm_rpow (Nat.cast_ne_zero.mpr hk)
      (ENNReal.natCast_ne_top k)).integrable le_rfl).mono' (by fun_prop) (ae_of_all _ fun _ ↦ by
        simp [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast])

/-- For every mean `m : ℝ`, variance `v : ℝ≥0` (including `v = 0`), and `t : ℝ`, the Gaussian even
moment tail `(t ^ (2 * r) / (2 * r)!) * ∫ x ^ (2 * r) ∂gaussianReal m v` tends to `0`. -/
theorem tendsto_even_moment_div_factorial_gaussianReal (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    Tendsto (fun r : ℕ ↦
        t ^ (2 * r) / ((2 * r).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * r) ∂gaussianReal m v)
      atTop (𝓝 0) := by
  have hnonneg (r : ℕ) :
      0 ≤ t ^ (2 * r) / ((2 * r).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * r) ∂gaussianReal m v :=
    mul_nonneg (div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _))
      (integral_nonneg fun _ ↦ by rw [pow_mul]; positivity)
  have hdom (r : ℕ) :
      t ^ (2 * r) / ((2 * r).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * r) ∂gaussianReal m v ≤
        (2 * (v : ℝ) * t ^ 2) ^ r / (r.factorial : ℝ) +
          (4 * m ^ 2 * t ^ 2) ^ r / (r.factorial : ℝ) := by
    have hpt (x : ℝ) : x ^ (2 * r) ≤ (4 : ℝ) ^ r * ((x - m) ^ (2 * r) + m ^ (2 * r)) := by
      rcases eq_or_ne r 0 with rfl | _
      · norm_num
      · have hconv := (convexOn_pow (2 * r)).2 (Set.mem_Ici.mpr (abs_nonneg (x - m)))
          (Set.mem_Ici.mpr (abs_nonneg m)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconv
        have htri := pow_le_pow_left₀ (abs_nonneg x) (by simpa using abs_add_le (x - m) m) (2 * r)
        have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ 2 ^ (2 * r))
        rw [show (2 : ℝ) ^ (2 * r) * (1 / 2 * |x - m| + 1 / 2 * |m|) ^ (2 * r) =
          (|x - m| + |m|) ^ (2 * r) by rw [← mul_pow]; congr 1; ring] at hmul
        have hrhs : (2 : ℝ) ^ (2 * r) * (1 / 2 * |x - m| ^ (2 * r) + 1 / 2 * |m| ^ (2 * r)) ≤
            (2 : ℝ) ^ (2 * r) * (|x - m| ^ (2 * r) + |m| ^ (2 * r)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [pow_nonneg (abs_nonneg (x - m)) (2 * r),
              pow_nonneg (abs_nonneg m) (2 * r)]) (by positivity)
        have hcomb := htri.trans (hmul.trans hrhs)
        rwa [show |x| ^ (2 * r) = x ^ (2 * r) by rw [pow_mul, sq_abs, ← pow_mul],
          show |x - m| ^ (2 * r) = (x - m) ^ (2 * r) by rw [pow_mul, sq_abs, ← pow_mul],
          show |m| ^ (2 * r) = m ^ (2 * r) by rw [pow_mul, sq_abs, ← pow_mul],
          show (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r by rw [pow_mul]; norm_num] at hcomb
    have hint2 : Integrable (fun x : ℝ ↦ (x - m) ^ (2 * r)) (gaussianReal m v) := by
      have hmap : (gaussianReal m v).map (fun x ↦ x - m) = gaussianReal 0 v := by
        simpa using gaussianReal_map_sub_const (μ := m) (v := v) m
      exact (integrable_map_measure (measurable_id.pow_const (2 * r)).aestronglyMeasurable
        (measurable_sub_const m).aemeasurable).mp
          (hmap.symm ▸ integrable_pow_gaussianReal 0 v (2 * r))
    have hint_le : ∫ x : ℝ, x ^ (2 * r) ∂gaussianReal m v ≤
        (4 : ℝ) ^ r * ((v : ℝ) ^ r * ((2 * r - 1).doubleFactorial : ℝ) + m ^ (2 * r)) := by
      calc ∫ x : ℝ, x ^ (2 * r) ∂gaussianReal m v
          ≤ ∫ x : ℝ, (4 : ℝ) ^ r * ((x - m) ^ (2 * r) + m ^ (2 * r)) ∂gaussianReal m v :=
            integral_mono (integrable_pow_gaussianReal m v (2 * r))
              ((hint2.add (integrable_const _)).const_mul _) hpt
        _ = (4 : ℝ) ^ r * ((v : ℝ) ^ r * ((2 * r - 1).doubleFactorial : ℝ) + m ^ (2 * r)) := by
            rw [integral_const_mul, integral_add hint2 (integrable_const _),
              TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal, integral_const,
              probReal_univ, one_smul]
    refine (mul_le_mul_of_nonneg_left hint_le
      (div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _))).trans ?_
    have hdf_eq : ((2 * r).factorial : ℝ) =
        (2 : ℝ) ^ r * (r.factorial : ℝ) * ((2 * r - 1).doubleFactorial : ℝ) := by
      rcases r with _ | k
      · simp
      · exact_mod_cast (by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
            Nat.factorial_eq_mul_doubleFactorial (2 * k + 1),
            show (2 * k + 1) + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul (k + 1),
            show 2 * (k + 1) - 1 = 2 * k + 1 by omega] :
          (2 * (k + 1)).factorial =
            2 ^ (k + 1) * (k + 1).factorial * (2 * (k + 1) - 1).doubleFactorial)
    have h1 : t ^ (2 * r) / ((2 * r).factorial : ℝ) *
        ((4 : ℝ) ^ r * ((v : ℝ) ^ r * ((2 * r - 1).doubleFactorial : ℝ))) =
        (2 * (v : ℝ) * t ^ 2) ^ r / (r.factorial : ℝ) := by
      have hdf_ne : ((2 * r - 1).doubleFactorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      have hrf_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have h2_ne : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
      rw [hdf_eq, pow_mul t 2 r, show (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r by
        rw [← mul_pow]; norm_num, mul_pow, mul_pow]
      field_simp [hdf_ne, hrf_ne, h2_ne]
    have h2 : t ^ (2 * r) / ((2 * r).factorial : ℝ) * ((4 : ℝ) ^ r * m ^ (2 * r)) ≤
        (4 * m ^ 2 * t ^ 2) ^ r / (r.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, show t ^ (2 * r) * ((4 : ℝ) ^ r * m ^ (2 * r)) =
        (4 * m ^ 2 * t ^ 2) ^ r by rw [pow_mul t 2 r, pow_mul m 2 r, mul_pow, mul_pow]; ring]
      exact div_le_div_of_nonneg_left (pow_nonneg (by positivity) r)
        (Nat.cast_pos.mpr (Nat.factorial_pos r))
        (by exact_mod_cast Nat.factorial_le (by omega : r ≤ 2 * r))
    linarith
  exact squeeze_zero hnonneg hdom <| by
    simpa only [add_zero] using
      (Real.summable_pow_div_factorial (2 * (v : ℝ) * t ^ 2)).tendsto_atTop_zero.add
        (Real.summable_pow_div_factorial (4 * m ^ 2 * t ^ 2)).tendsto_atTop_zero

/-- **Univariate Gaussian method of moments (`ProbabilityMeasure` form)**: along a countably
generated filter `l`, if all moments of `μs` eventually exist and converge to those of
`gaussianReal m v` (`m : ℝ`, `v : ℝ≥0`, including `v = 0`), then `μs` converges weakly to
`⟨gaussianReal m v, inferInstance⟩`. -/
theorem tendsto_probabilityMeasure_gaussianReal_of_moments
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure ℝ}
    (m : ℝ) (v : ℝ≥0)
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂gaussianReal m v))) :
    Tendsto μs l (𝓝 ⟨gaussianReal m v, inferInstance⟩) :=
  ProbabilityMeasure.tendsto_of_moments (integrable_pow_gaussianReal m v) hμ_int hmom
    (tendsto_even_moment_div_factorial_gaussianReal m v)

/-- **Univariate Gaussian method of moments (`TendstoInDistribution` form)**: along a countably
generated filter `l`, if `HasLaw Z (gaussianReal m v) P'` (`v = 0` included) and all raw moments of
`X i` eventually exist and converge to those of `gaussianReal m v`, then `X i → Z` in distribution
along `l`. -/
theorem tendstoInDistribution_gaussianReal_of_moments
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (m : ℝ) (v : ℝ≥0) (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : HasLaw Z (gaussianReal m v) P')
    (hX_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ k) (P i))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ ω, X i ω ^ k ∂(P i)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂gaussianReal m v))) : TendstoInDistribution X l Z P P' := by
  refine ⟨hX, hZ.aemeasurable, ?_⟩
  have hlim_eq : (P'.map Z).toProbabilityMeasure = ⟨gaussianReal m v, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by simpa using hZ.map_eq)
  rw [hlim_eq]
  exact tendsto_probabilityMeasure_gaussianReal_of_moments m v
    (fun k ↦ (hX_int k).mono fun i hi ↦
      (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable (hX i)).mpr hi)
    (fun k ↦ (hmom k).congr fun i ↦ (integral_map (hX i) (f := fun x : ℝ ↦ x ^ k)
      (measurable_id.pow_const k).aestronglyMeasurable).symm)

end ProbabilityTheory
