module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.ComplexMGF

import PaperLib.Probability.CharacteristicFunction.CharacteristicMoments.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Strip Extension of Characteristic Functions and Marcinkiewicz's Theorem

This module develops two classical foundational results of analytic probability theory under
standard Lean axioms:

1. **Linnik--Ostrovskii Strip Extension and Ridge Theorem**: if the characteristic function
   `charFun μ` of a probability measure `μ` on `ℝ` admits an analytic extension `F` on the open
   disk `Metric.ball (0 : ℂ) r` (`0 < r`), then the symmetric interval `Set.Ioo (-r) r` lies in
   `ProbabilityTheory.integrableExpSet id μ`, the complex Laplace--Fourier transform
   `z ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z)` is holomorphic on the entire open
   horizontal strip `{z : ℂ | |z.im| < r}`, agrees with `charFun μ` on `ℝ` and with `F` on
   `Metric.ball (0 : ℂ) r`, and obeys the ridge inequality
   `‖ProbabilityTheory.complexMGF id μ (Complex.I * z)‖ ≤ ProbabilityTheory.mgf id μ (-z.im)`.
2. **Marcinkiewicz's Theorem (1939)**: if `charFun μ t = Complex.exp (P.eval (t : ℂ))` for all
   `t : ℝ` where `P : Polynomial ℂ` satisfies `P.eval 0 = 0`, then `P.natDegree ≤ 2` and
   `P.eval z = -((σ : ℂ) ^ 2) * z ^ 2 + Complex.I * (a : ℂ) * z` for some `σ ≥ 0` and `a : ℝ`.

## Main results

* `PaperLib.MeasureTheory.Ioo_subset_integrableExpSet_of_analyticOnNhd_charFun`: analyticity of
  `charFun μ` on `Metric.ball 0 r` implies
  `Set.Ioo (-r) r ⊆ ProbabilityTheory.integrableExpSet id μ`.
* `PaperLib.MeasureTheory.complexMGF_I_mul_ofReal`: identification of `complexMGF id μ (I * t)`
  with `charFun μ t` on the real line.
* `PaperLib.MeasureTheory.differentiableOn_complexMGF_I_mul_strip`,
  `PaperLib.MeasureTheory.analyticOnNhd_complexMGF_I_mul_strip`: holomorphicity of
  `z ↦ complexMGF id μ (I * z)` on the horizontal strip `{z : ℂ | |z.im| < r}`.
* `PaperLib.MeasureTheory.complexMGF_I_mul_eq_on_ball_of_analyticOnNhd_charFun`: identity of the
  strip extension with the local analytic continuation `F` on `Metric.ball 0 r`.
* `PaperLib.MeasureTheory.norm_complexMGF_I_mul_le_mgf`: the Linnik--Ostrovskii ridge inequality
  `‖complexMGF id μ (I * z)‖ ≤ mgf id μ (-z.im)`.
* `PaperLib.MeasureTheory.marcinkiewicz_of_charFun_eq_exp_polynomial`: Marcinkiewicz's theorem
  forcing any polynomial exponent `P` of a characteristic function with `P.eval 0 = 0` to be
  quadratic of Gaussian form.

## References

* Yu. V. Linnik and I. V. Ostrovskii, *Decomposition of Random Variables and Vectors*,
  American Mathematical Society (2008), DOI `10.1090/mmono/048`.
* Nikolai G. Ushakov, *Selected Topics in Characteristic Functions*,
  De Gruyter (1999), DOI `10.1515/9783110935981`.
* Olav Kallenberg, *Foundations of Modern Probability*,
  Springer (2021), DOI `10.1007/978-3-030-61871-1`.
* William Feller, *An Introduction to Probability Theory and Its Applications, Vol. 1*,
  John Wiley & Sons (1968).
* Ashot V. Kakosyan, Lev B. Klebanov, *On an arithmetical property of moments and cumulants*,
  arXiv:2403.11906 (2024) (source licensed under CC0 1.0).
-/

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Real

public section

namespace PaperLib.MeasureTheory

/-! ### Strip extension and ridge inequality -/

private lemma contDiffAt_top_charFun_zero_of_analyticOnNhd
    {μ : Measure ℝ} {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hagree : ∀ t : ℝ, |t| < r → F (t : ℂ) = charFun μ t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0 := by
  have hF0 : AnalyticAt ℂ F 0 := hF 0 (Metric.mem_ball_self hr)
  have hF_diff : ContDiffAt ℝ (⊤ : ℕ∞) F (Complex.ofRealCLM 0) := by
    simpa using (hF0.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (F ∘ Complex.ofRealCLM) 0 :=
    hF_diff.comp (0 : ℝ) (Complex.ofRealCLM.contDiff.contDiffAt (n := (⊤ : ℕ∞)))
  have hev : (F ∘ Complex.ofRealCLM) =ᶠ[𝓝 (0 : ℝ)] charFun μ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    exact hagree t (by simpa [Real.dist_eq] using ht)
  exact hcomp.congr_of_eventuallyEq hev.symm

private lemma iteratedDeriv_eq_iteratedDeriv_charFun_of_analyticOnNhd
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hagree : ∀ t : ℝ, |t| < r → F (t : ℂ) = charFun μ t) :
    ∀ m : ℕ, ∀ t : ℝ, |t| < r → iteratedDeriv m F (t : ℂ) = iteratedDeriv m (charFun μ) t := by
  have hcont0 : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0 :=
    contDiffAt_top_charFun_zero_of_analyticOnNhd hr hF hagree
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (charFun μ) :=
    contDiff_charFun_of_contDiffAt_top_zero hcont0
  intro m
  induction m with
  | zero =>
    intro t ht
    simpa [iteratedDeriv_zero] using hagree t ht
  | succ m ih =>
    intro t ht
    have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, Complex.dist_eq, Complex.norm_real] using ht
    have hdiffC : DifferentiableAt ℂ (iteratedDeriv m F) (t : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hF.iterated_deriv m (t : ℂ) htB).differentiableAt
    have hdiffR : DifferentiableAt ℝ (iteratedDeriv m (charFun μ)) t :=
      (hcont.differentiable_iteratedDeriv m
        (by norm_cast; exact WithTop.coe_lt_top m)).differentiableAt
    have hdC : HasDerivAt (fun s : ℝ ↦ iteratedDeriv m F (s : ℂ))
        (deriv (iteratedDeriv m F) (t : ℂ)) t :=
      hdiffC.hasDerivAt.comp_ofReal
    have hdR : HasDerivAt (iteratedDeriv m (charFun μ))
        (deriv (iteratedDeriv m (charFun μ)) t) t :=
      hdiffR.hasDerivAt
    have hev : (fun s : ℝ ↦ iteratedDeriv m F (s : ℂ)) =ᶠ[𝓝 t]
        iteratedDeriv m (charFun μ) := by
      filter_upwards [isOpen_Ioo.eventually_mem (abs_lt.mp ht)] with s hs
      exact ih s (abs_lt.mpr hs)
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact (hdC.congr_of_eventuallyEq hev.symm).unique hdR

/-- If the characteristic function of a probability measure `μ` on `ℝ` admits an analytic extension
to the open disk `Metric.ball 0 r` (`0 < r`), then every real parameter in `Set.Ioo (-r) r` lies
in `ProbabilityTheory.integrableExpSet id μ`. -/
theorem Ioo_subset_integrableExpSet_of_analyticOnNhd_charFun
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hagree : ∀ t : ℝ, |t| < r → F (t : ℂ) = charFun μ t) :
    Set.Ioo (-r) r ⊆ ProbabilityTheory.integrableExpSet id μ := by
  have hcont0 : ContDiffAt ℝ (⊤ : ℕ∞) (charFun μ) 0 :=
    contDiffAt_top_charFun_zero_of_analyticOnNhd hr hF hagree
  have hmom : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ :=
    integrable_pow_of_contDiffAt_top_charFun_zero hcont0
  have hderiv_cf : ∀ m : ℕ,
      iteratedDeriv m (charFun μ) 0 = Complex.I ^ m * ((∫ x : ℝ, x ^ m ∂μ : ℝ) : ℂ) :=
    iteratedDeriv_charFun_zero_of_contDiffAt_top hcont0
  have hderiv_eq : ∀ m : ℕ, iteratedDeriv m F 0 = iteratedDeriv m (charFun μ) 0 := by
    intro m
    have h0 := iteratedDeriv_eq_iteratedDeriv_charFun_of_analyticOnNhd hr hF hagree m 0
      (by simpa using hr)
    simpa using h0
  intro y hy
  have hy_abs : |y| < r := abs_lt.mpr hy
  set a : ℝ := |y|
  have ha_nonneg : 0 ≤ a := abs_nonneg y
  obtain ⟨s, has, hsr⟩ : ∃ s : ℝ, a < s ∧ s < r := ⟨(a + r) / 2, by linarith, by linarith⟩
  have hs_pos : 0 < s := lt_of_le_of_lt ha_nonneg has
  have hcb_sub : Metric.closedBall (0 : ℂ) s ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hsr
  have hF_cl : DiffContOnCl ℂ F (Metric.ball 0 s) := by
    refine ⟨hF.differentiableOn.mono (Metric.ball_subset_ball hsr.le), ?_⟩
    exact hF.continuousOn.mono ((Metric.closure_ball_subset_closedBall).trans hcb_sub)
  have hsp_sub : Metric.sphere (0 : ℂ) s ⊆ Metric.ball (0 : ℂ) r :=
    Metric.sphere_subset_closedBall.trans hcb_sub
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn
    (hF.continuousOn.mono hsp_sub)
  set M : ℝ := max M₀ 0
  have : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ z ∈ Metric.sphere (0 : ℂ) s, ‖F z‖ ≤ M := fun z hz ↦
    (hM₀ z hz).trans (le_max_left M₀ 0)
  have hmom_bd : ∀ k : ℕ,
      ∫ x : ℝ, x ^ (2 * k) ∂μ ≤ M * ((2 * k).factorial : ℝ) / s ^ (2 * k) := by
    intro k
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (2 * k) hs_pos hF_cl hM_bd
    have hnonneg : 0 ≤ ∫ x : ℝ, x ^ (2 * k) ∂μ :=
      integral_nonneg fun x ↦ (even_two.mul_right k).pow_nonneg x
    have hnorm_eq : ‖iteratedDeriv (2 * k) F 0‖ = ∫ x : ℝ, x ^ (2 * k) ∂μ := by
      rw [hderiv_eq (2 * k), hderiv_cf (2 * k), norm_mul, norm_pow, Complex.norm_I, one_pow,
        one_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [hnorm_eq] at hcauchy
    simpa [mul_comm] using hcauchy
  have hterm_bd : ∀ k : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ ≤
        ENNReal.ofReal (M * (a / s) ^ (2 * k)) := by
    intro k
    have hrew : ∀ x : ℝ, (a * x) ^ (2 * k) / ((2 * k).factorial : ℝ) =
        (a ^ (2 * k) / ((2 * k).factorial : ℝ)) * x ^ (2 * k) := fun x ↦ by
      rw [mul_pow, div_mul_eq_mul_div]
    simp_rw [hrew]
    have hint : Integrable
        (fun x : ℝ ↦ (a ^ (2 * k) / ((2 * k).factorial : ℝ)) * x ^ (2 * k)) μ :=
      (hmom (2 * k)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ mul_nonneg (by positivity) ((even_two.mul_right k).pow_nonneg x))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    calc
      a ^ (2 * k) / ((2 * k).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂μ
          ≤ a ^ (2 * k) / ((2 * k).factorial : ℝ) *
              (M * ((2 * k).factorial : ℝ) / s ^ (2 * k)) := by
            gcongr
            exact hmom_bd k
      _ = M * (a / s) ^ (2 * k) := by
            rw [div_pow]
            field_simp [hfac_pos.ne', hs_pos.ne']
  have hcosh_eq : ∀ x : ℝ,
      ENNReal.ofReal (Real.cosh (a * x)) =
        ∑' k : ℕ, ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    intro x
    have hsum := Real.hasSum_cosh (a * x)
    have hnonneg : ∀ k : ℕ, 0 ≤ (a * x) ^ (2 * k) / ((2 * k).factorial : ℝ) := fun k ↦
      div_nonneg ((even_two.mul_right k).pow_nonneg (a * x)) (by positivity)
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable]
  have hgeom_summable : Summable (fun k : ℕ ↦ M * (a / s) ^ (2 * k)) := by
    have hq_nonneg : 0 ≤ (a / s) ^ 2 := sq_nonneg (a / s)
    have hq_lt : (a / s) ^ 2 < 1 := by
      have hdiv_lt : a / s < 1 := (div_lt_one hs_pos).mpr has
      have hdiv_nonneg : 0 ≤ a / s := div_nonneg ha_nonneg hs_pos.le
      nlinarith
    have hpow : (fun k : ℕ ↦ M * (a / s) ^ (2 * k)) = fun k : ℕ ↦ M * ((a / s) ^ 2) ^ k := by
      ext k; rw [pow_mul]
    rw [hpow]
    exact (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left M
  have hcosh_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) ∂μ < ⊤ := by
    calc
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) ∂μ
          = ∫⁻ x : ℝ, ∑' k : ℕ,
              ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ := by
            simp_rw [hcosh_eq]
      _ = ∑' k : ℕ,
            ∫⁻ x : ℝ, ENNReal.ofReal ((a * x) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂μ := by
            refine lintegral_tsum fun k ↦ ?_
            exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (M * (a / s) ^ (2 * k)) :=
            tsum_le_tsum hterm_bd
      _ = ENNReal.ofReal (∑' k : ℕ, M * (a / s) ^ (2 * k)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom_summable).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  change Integrable (fun x : ℝ ↦ Real.exp (y * x)) μ
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  have hexp_le : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (y * x)) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (Real.cosh (a * x)) := by
    intro x
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.cosh_eq]
    have hmul_le : y * x ≤ a * |x| := by
      calc
        y * x ≤ |y * x| := le_abs_self (y * x)
        _ = a * |x| := abs_mul y x
    have h1 : Real.exp (y * x) ≤ Real.exp (a * |x|) := Real.exp_le_exp.mpr hmul_le
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h1
      linarith [Real.exp_pos (-(a * x))]
    · rw [abs_of_neg hx, mul_neg] at h1
      linarith [Real.exp_pos (a * x)]
  calc
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (y * x)) ∂μ
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal 2 * ENNReal.ofReal (Real.cosh (a * x)) ∂μ :=
          lintegral_mono hexp_le
    _ = ENNReal.ofReal 2 * ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (a * x)) ∂μ :=
          lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcosh_lt_top

/-- On the real line, `ProbabilityTheory.complexMGF id μ (Complex.I * t)` coincides with the
characteristic function `charFun μ t`. -/
theorem complexMGF_I_mul_ofReal (μ : Measure ℝ) (t : ℝ) :
    ProbabilityTheory.complexMGF id μ (Complex.I * (t : ℂ)) = charFun μ t := by
  rw [mul_comm, ProbabilityTheory.complexMGF_id_mul_I]

/-- If `Set.Ioo (-r) r ⊆ ProbabilityTheory.integrableExpSet id μ`, then the complex
Laplace--Fourier transform `z ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z)` is analytic on
neighborhoods of every point in the open horizontal strip `{z : ℂ | |z.im| < r}`. -/
theorem analyticOnNhd_complexMGF_I_mul_strip
    {μ : Measure ℝ} {r : ℝ}
    (hsub : Set.Ioo (-r) r ⊆ ProbabilityTheory.integrableExpSet id μ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z))
      {z : ℂ | |z.im| < r} := by
  have hsub_int : Set.Ioo (-r) r ⊆ interior (ProbabilityTheory.integrableExpSet id μ) :=
    interior_maximal hsub isOpen_Ioo
  intro z hz
  have hre : (Complex.I * z).re ∈ interior (ProbabilityTheory.integrableExpSet id μ) := by
    apply hsub_int
    have hz' : -r < z.im ∧ z.im < r := abs_lt.mp hz
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  exact (ProbabilityTheory.analyticAt_complexMGF hre).comp
    ((analyticAt_const (v := Complex.I)).mul analyticAt_id)

/-- If `Set.Ioo (-r) r ⊆ ProbabilityTheory.integrableExpSet id μ`, then
`z ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z)` is complex differentiable on the open
horizontal strip `{z : ℂ | |z.im| < r}`. -/
theorem differentiableOn_complexMGF_I_mul_strip
    {μ : Measure ℝ} {r : ℝ}
    (hsub : Set.Ioo (-r) r ⊆ ProbabilityTheory.integrableExpSet id μ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z))
      {z : ℂ | |z.im| < r} :=
  (analyticOnNhd_complexMGF_I_mul_strip hsub).differentiableOn

/-- If `charFun μ` admits an analytic extension `F` on `Metric.ball 0 r` (`0 < r`), then the
strip extension `z ↦ ProbabilityTheory.complexMGF id μ (Complex.I * z)` agrees with `F` throughout
`Metric.ball 0 r`. -/
theorem complexMGF_I_mul_eq_on_ball_of_analyticOnNhd_charFun
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hagree : ∀ t : ℝ, |t| < r → F (t : ℂ) = charFun μ t)
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    ProbabilityTheory.complexMGF id μ (Complex.I * z) = F z := by
  have hsub := Ioo_subset_integrableExpSet_of_analyticOnNhd_charFun hr hF hagree
  have hG_strip := analyticOnNhd_complexMGF_I_mul_strip hsub
  have hball_sub : Metric.ball (0 : ℂ) r ⊆ {w : ℂ | |w.im| < r} := by
    intro w hw
    have hnorm : ‖w‖ < r := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
    exact lt_of_le_of_lt (Complex.abs_im_le_norm w) hnorm
  have hG : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ProbabilityTheory.complexMGF id μ (Complex.I * w)) (Metric.ball 0 r) :=
    hG_strip.mono hball_sub
  let u : ℕ → ℂ := fun n ↦ ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := by
    intro n
    have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hu_tendsto : Tendsto u atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have h1 := (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 2)
      refine h1.congr fun n ↦ ?_
      simp [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    exact (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hu_tendsto_nhdsWithin : Tendsto u atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, Eventually.of_forall hu_ne⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
      ProbabilityTheory.complexMGF id μ (Complex.I * w) = F w := by
    refine hu_tendsto_nhdsWithin.frequently (Eventually.of_forall fun n ↦ ?_).frequently
    have hlt : |r / ((n : ℝ) + 2)| < r := by
      have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
      rw [abs_of_pos hpos, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
    dsimp only [u]
    rw [complexMGF_I_mul_ofReal, hagree (r / ((n : ℝ) + 2)) hlt]
  exact hG.eqOn_of_preconnected_of_frequently_eq hF (convex_ball (0 : ℂ) r).isPreconnected
    (Metric.mem_ball_self hr) hfreq hz

/-- **Linnik--Ostrovskii Ridge Inequality**: whenever
`-z.im ∈ ProbabilityTheory.integrableExpSet id μ`, the modulus of
`ProbabilityTheory.complexMGF id μ (Complex.I * z)` is bounded above by the real moment generating
function `ProbabilityTheory.mgf id μ (-z.im)`. -/
theorem norm_complexMGF_I_mul_le_mgf
    {μ : Measure ℝ} {z : ℂ}
    (hz : -z.im ∈ ProbabilityTheory.integrableExpSet id μ) :
    ‖ProbabilityTheory.complexMGF id μ (Complex.I * z)‖ ≤ ProbabilityTheory.mgf id μ (-z.im) := by
  rw [ProbabilityTheory.complexMGF, ProbabilityTheory.mgf]
  refine norm_integral_le_of_norm_le hz (ae_of_all _ fun x ↦ ?_)
  simp only [id_eq, Complex.norm_exp]
  have hre : (Complex.I * z * (x : ℂ)).re = -z.im * x := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]

/-! ### Marcinkiewicz's theorem -/

private lemma eq_zero_of_continuous_sin_eq_zero {g : ℝ → ℝ}
    (hcont : Continuous g) (h0 : g 0 = 0) (hsin : ∀ y : ℝ, Real.sin (g y) = 0) :
    ∀ y : ℝ, g y = 0 := by
  intro y
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hpi : -Real.pi < g y
    · have hpos : 0 < -g y := by linarith
      have hltpi : -g y < Real.pi := by linarith
      have hsin_pos : 0 < Real.sin (-g y) := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
      rw [Real.sin_neg, hsin y, neg_zero] at hsin_pos
      exact lt_irrefl 0 hsin_pos
    · push Not at hpi
      have hmem : -Real.pi / 2 ∈ Set.uIcc (g 0) (g y) := by
        rw [h0, Set.uIcc_of_ge hlt.le]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨y₀, _, hy₀⟩ := intermediate_value_uIcc hcont.continuousOn hmem
      have h1 := hsin y₀
      rw [hy₀, neg_div, Real.sin_neg, Real.sin_pi_div_two] at h1
      norm_num at h1
  · by_cases hpi : g y < Real.pi
    · have hsin_pos : 0 < Real.sin (g y) := Real.sin_pos_of_pos_of_lt_pi hgt hpi
      rw [hsin y] at hsin_pos
      exact lt_irrefl 0 hsin_pos
    · push Not at hpi
      have hmem : Real.pi / 2 ∈ Set.uIcc (g 0) (g y) := by
        rw [h0, Set.uIcc_of_le hgt.le]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨y₀, _, hy₀⟩ := intermediate_value_uIcc hcont.continuousOn hmem
      have h1 := hsin y₀
      rw [hy₀, Real.sin_pi_div_two] at h1
      norm_num at h1

private lemma im_I_pow_mul_coeff_eq_zero {P : Polynomial ℂ}
    (him : ∀ y : ℝ, (P.eval (Complex.I * (y : ℂ))).im = 0) :
    ∀ k : ℕ, (Complex.I ^ k * P.coeff k).im = 0 := by
  let R : Polynomial ℝ :=
    ∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (Complex.I ^ k * P.coeff k).im * Polynomial.X ^ k
  have hReval : ∀ y : ℝ, R.eval y = 0 := by
    intro y
    have hsum : P.eval (Complex.I * (y : ℂ)) =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          (Complex.I ^ k * P.coeff k) * ((y ^ k : ℝ) : ℂ) := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]
      push_cast
      ring
    have h1 := him y
    rw [hsum, Complex.im_sum] at h1
    have hterm : ∀ k : ℕ,
        ((Complex.I ^ k * P.coeff k) * ((y ^ k : ℝ) : ℂ)).im =
          (Complex.I ^ k * P.coeff k).im * y ^ k := fun k ↦ by
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
    simp_rw [hterm] at h1
    change (Polynomial.evalRingHom y) R = 0
    rw [map_sum]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using h1
  have hRzero : R = 0 := Polynomial.funext fun y ↦ by simpa using hReval y
  intro k
  by_cases hk : k < P.natDegree + 1
  · have hcoeff : R.coeff k = (Complex.I ^ k * P.coeff k).im := by
      change (Polynomial.lcoeff ℝ k) R = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]
    rw [← hcoeff, hRzero, Polynomial.coeff_zero]
  · have hpk : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hpk]

private lemma tendsto_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ} {l : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.range n, Tendsto (f k) atTop (𝓝 (l k))) :
    Tendsto (fun r : ℝ ↦ ∑ k ∈ Finset.range n, f k r) atTop
      (𝓝 (∑ k ∈ Finset.range n, l k)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    refine (ih fun k hk ↦ hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))))
      |>.add (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- **Marcinkiewicz's Theorem (1939)**: if the characteristic function of a probability measure `μ`
on `ℝ` has the form `charFun μ t = Complex.exp (P.eval (t : ℂ))` for a complex polynomial `P` with
`P.eval 0 = 0`, then `P.natDegree ≤ 2` and `P` is a Gaussian exponent
`P.eval z = -((σ : ℂ) ^ 2) * z ^ 2 + Complex.I * (a : ℂ) * z` for some `σ ≥ 0` and `a : ℝ`. -/
theorem marcinkiewicz_of_charFun_eq_exp_polynomial
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {P : Polynomial ℂ} (hP0 : P.eval 0 = 0)
    (hcf : ∀ t : ℝ, charFun μ t = Complex.exp (P.eval (t : ℂ))) :
    P.natDegree ≤ 2 ∧
      ∃ (σ a : ℝ), 0 ≤ σ ∧
        ∀ z : ℂ, P.eval z = -((σ : ℂ) ^ 2) * z ^ 2 + Complex.I * (a : ℂ) * z := by
  have hF_entire : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.exp (P.eval w)) Set.univ := by
    have hdiff : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (P.eval w)) :=
      Complex.differentiable_exp.comp P.differentiable
    exact hdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hexp_mem : ∀ y : ℝ, y ∈ ProbabilityTheory.integrableExpSet id μ := by
    intro y
    have hR : 0 < |y| + 1 := by positivity
    have hsub := Ioo_subset_integrableExpSet_of_analyticOnNhd_charFun hR
      (hF_entire.mono (Set.subset_univ _)) (fun t _ ↦ (hcf t).symm)
    exact hsub ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  have hmgf_eq : ∀ z : ℂ,
      ProbabilityTheory.complexMGF id μ (Complex.I * z) = Complex.exp (P.eval z) := by
    intro z
    have hR : 0 < ‖z‖ + 1 := by positivity
    have hzB : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
      simp [Metric.mem_ball]
    exact complexMGF_I_mul_eq_on_ball_of_analyticOnNhd_charFun hR
      (hF_entire.mono (Set.subset_univ _)) (fun t _ ↦ (hcf t).symm) hzB
  have hexp_imag : ∀ y : ℝ,
      Complex.exp (P.eval (Complex.I * (y : ℂ))) = (ProbabilityTheory.mgf id μ (-y) : ℂ) := by
    intro y
    have h1 := hmgf_eq (Complex.I * (y : ℂ))
    have hmul : Complex.I * (Complex.I * (y : ℂ)) = ((-y : ℝ) : ℂ) := by
      rw [← mul_assoc, Complex.I_mul_I]
      simp
    rw [hmul, ProbabilityTheory.complexMGF_ofReal] at h1
    exact h1.symm
  have hmgf_nonneg : ∀ y : ℝ, 0 ≤ ProbabilityTheory.mgf id μ (-y) := fun y ↦
    ProbabilityTheory.mgf_nonneg
  have hre_exp_eq : ∀ y : ℝ,
      Real.exp (P.eval (Complex.I * (y : ℂ))).re = ProbabilityTheory.mgf id μ (-y) := by
    intro y
    have h1 := congr_arg norm (hexp_imag y)
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hmgf_nonneg y)] at h1
    exact h1
  have him_zero : ∀ y : ℝ, (P.eval (Complex.I * (y : ℂ))).im = 0 := by
    refine eq_zero_of_continuous_sin_eq_zero ?_ ?_ ?_
    · exact Complex.continuous_im.comp
        (P.continuous.comp (continuous_const.mul Complex.continuous_ofReal))
    · simp [hP0]
    · intro y
      have h1 := congr_arg Complex.im (hexp_imag y)
      rw [Complex.exp_im, Complex.ofReal_im] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
  have hre_le : ∀ x y : ℝ,
      (P.eval ((x : ℂ) + Complex.I * (y : ℂ))).re ≤ (P.eval (Complex.I * (y : ℂ))).re := by
    intro x y
    have hridge := norm_complexMGF_I_mul_le_mgf (μ := μ)
      (z := (x : ℂ) + Complex.I * (y : ℂ)) (hexp_mem _)
    have himz : ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
    rw [hmgf_eq, Complex.norm_exp, himz, ← hre_exp_eq y] at hridge
    exact Real.exp_le_exp.mp hridge
  have him_coeff := im_I_pow_mul_coeff_eq_zero him_zero
  let b : ℕ → ℝ := fun k ↦ (Complex.I ^ k * P.coeff k).re
  have hb_eq : ∀ k : ℕ, Complex.I ^ k * P.coeff k = (b k : ℂ) := by
    intro k
    apply Complex.ext
    · rfl
    · simpa using him_coeff k
  let d : ℕ := P.natDegree
  have hd_le : d ≤ 2 := by
    by_contra hgt
    have hd3 : 3 ≤ d := by omega
    have hd_pos : 0 < d := by omega
    have hP_ne : P ≠ 0 := by
      intro h0
      have : d = 0 := by simp [d, h0]
      omega
    have hbd_ne : b d ≠ 0 := by
      intro hbd0
      have h1 : Complex.I ^ d * P.coeff d = 0 := by
        rw [hb_eq d, hbd0, Complex.ofReal_zero]
      have hcoeff0 : P.coeff d = 0 :=
        (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d Complex.I_ne_zero)
      exact (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) hcoeff0
    have hcos_le : ∀ φ : ℝ, b d * Real.cos ((d : ℝ) * φ) ≤ b d * (Real.cos φ) ^ d := by
      intro φ
      have h_ineq : ∀ r : ℝ, 0 < r →
          ∑ k ∈ Finset.range (d + 1), b k * (r ^ k / r ^ d) * Real.cos ((k : ℝ) * φ) ≤
            ∑ k ∈ Finset.range (d + 1), b k * (r ^ k / r ^ d) * (Real.cos φ) ^ k := by
        intro r hr
        have hpt := hre_le (-r * Real.sin φ) (r * Real.cos φ)
        have hz_eq : ((-r * Real.sin φ : ℝ) : ℂ) + Complex.I * ((r * Real.cos φ : ℝ) : ℂ) =
            Complex.I * (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
          rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
          push_cast
          ring_nf
          simp [Complex.I_sq]
        have hlhs : (P.eval (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re =
            ∑ k ∈ Finset.range (d + 1), b k * r ^ k * Real.cos ((k : ℝ) * φ) := by
          rw [Polynomial.eval_eq_sum_range, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hterm : P.coeff k * (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ k =
              ((b k * r ^ k : ℝ) : ℂ) *
                Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
            rw [mul_pow, mul_pow, ← Complex.exp_natCast_mul]
            have hexp : (k : ℂ) * (Complex.I * (φ : ℂ)) =
                (((k : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [hexp]
            calc
              P.coeff k * (Complex.I ^ k * (r : ℂ) ^ k *
                  Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I))
                  = (Complex.I ^ k * P.coeff k) * (r : ℂ) ^ k *
                      Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by ring
              _ = ((b k * r ^ k : ℝ) : ℂ) *
                    Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
                  rw [hb_eq k]; push_cast; ring
          rw [hterm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        have hrhs : (P.eval (Complex.I * ((r * Real.cos φ : ℝ) : ℂ))).re =
            ∑ k ∈ Finset.range (d + 1), b k * r ^ k * (Real.cos φ) ^ k := by
          rw [Polynomial.eval_eq_sum_range, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hterm : P.coeff k * (Complex.I * ((r * Real.cos φ : ℝ) : ℂ)) ^ k =
              ((b k * r ^ k * (Real.cos φ) ^ k : ℝ) : ℂ) := by
            rw [mul_pow]
            have h1 : P.coeff k * (Complex.I ^ k * ((r * Real.cos φ : ℝ) : ℂ) ^ k) =
                (Complex.I ^ k * P.coeff k) * ((r * Real.cos φ : ℝ) : ℂ) ^ k := by ring
            rw [h1, hb_eq k]
            push_cast
            ring
          rw [hterm, Complex.ofReal_re]
        rw [hz_eq, hlhs, hrhs] at hpt
        have hrd_pos : 0 < r ^ d := pow_pos hr d
        have hdiv := div_le_div_of_nonneg_right hpt hrd_pos.le
        rw [Finset.sum_div, Finset.sum_div] at hdiv
        refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_))
        · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have hterm_tendsto : ∀ k ∈ Finset.range (d + 1),
          Tendsto (fun r : ℝ ↦ r ^ k / r ^ d) atTop (𝓝 (if k = d then (1 : ℝ) else 0)) := by
        intro k hk
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hEq : k = d
        · rw [hEq]
          simp only [↓reduceIte]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          exact (div_self (pow_pos hr d).ne').symm
        · simp only [hEq, ↓reduceIte]
          have hlt : k < d := lt_of_le_of_ne hkd hEq
          have hsub_pos : 0 < d - k := Nat.sub_pos_of_lt hlt
          have hinv : Tendsto (fun r : ℝ ↦ (r ^ (d - k))⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hsub_pos.ne')
          refine hinv.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          have hpow : r ^ d = r ^ k * r ^ (d - k) := by
            rw [← pow_add, Nat.add_sub_of_le hkd]
          rw [hpow, div_mul_eq_div_div, div_self (pow_pos hr k).ne', one_div]
      have hlhs_lim : Tendsto
          (fun r : ℝ ↦ ∑ k ∈ Finset.range (d + 1),
            b k * (r ^ k / r ^ d) * Real.cos ((k : ℝ) * φ))
          atTop (𝓝 (b d * Real.cos ((d : ℝ) * φ))) := by
        have hsum_t : Tendsto
            (fun r : ℝ ↦ ∑ k ∈ Finset.range (d + 1),
              b k * (r ^ k / r ^ d) * Real.cos ((k : ℝ) * φ))
            atTop (𝓝 (∑ k ∈ Finset.range (d + 1),
              b k * (if k = d then (1 : ℝ) else 0) * Real.cos ((k : ℝ) * φ))) := by
          refine tendsto_sum_range fun k hk ↦ ?_
          exact ((hterm_tendsto k hk).const_mul (b k)).mul_const _
        have hsimp : (∑ k ∈ Finset.range (d + 1),
            b k * (if k = d then (1 : ℝ) else 0) * Real.cos ((k : ℝ) * φ)) =
            b d * Real.cos ((d : ℝ) * φ) := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro k _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
        rwa [hsimp] at hsum_t
      have hrhs_lim : Tendsto
          (fun r : ℝ ↦ ∑ k ∈ Finset.range (d + 1),
            b k * (r ^ k / r ^ d) * (Real.cos φ) ^ k)
          atTop (𝓝 (b d * (Real.cos φ) ^ d)) := by
        have hsum_t : Tendsto
            (fun r : ℝ ↦ ∑ k ∈ Finset.range (d + 1),
              b k * (r ^ k / r ^ d) * (Real.cos φ) ^ k)
            atTop (𝓝 (∑ k ∈ Finset.range (d + 1),
              b k * (if k = d then (1 : ℝ) else 0) * (Real.cos φ) ^ k)) := by
          refine tendsto_sum_range fun k hk ↦ ?_
          exact ((hterm_tendsto k hk).const_mul (b k)).mul_const _
        have hsimp : (∑ k ∈ Finset.range (d + 1),
            b k * (if k = d then (1 : ℝ) else 0) * (Real.cos φ) ^ k) =
            b d * (Real.cos φ) ^ d := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro k _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
        rwa [hsimp] at hsum_t
      refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using h_ineq r hr
    rcases lt_or_gt_of_ne hbd_ne with hbd_neg | hbd_pos
    · have h1 := hcos_le (Real.pi / (d : ℝ))
      have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hmul : (d : ℝ) * (Real.pi / (d : ℝ)) = Real.pi := mul_div_cancel₀ _ hdR_pos.ne'
      rw [hmul, Real.cos_pi] at h1
      have hpow_le : (Real.cos (Real.pi / (d : ℝ))) ^ d ≤ -1 := by nlinarith
      have hmem : Real.pi / (d : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hdR_pos], ?_⟩
        have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        rw [div_lt_div_iff₀ hdR_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]
      have hcos_pos : 0 < Real.cos (Real.pi / (d : ℝ)) := Real.cos_pos_of_mem_Ioo hmem
      have hpow_pos : 0 < (Real.cos (Real.pi / (d : ℝ))) ^ d := pow_pos hcos_pos d
      linarith
    · have h1 := hcos_le (2 * Real.pi / (d : ℝ))
      have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hmul : (d : ℝ) * (2 * Real.pi / (d : ℝ)) = 2 * Real.pi :=
        mul_div_cancel₀ _ hdR_pos.ne'
      rw [hmul, Real.cos_two_pi] at h1
      have hpow_ge : 1 ≤ (Real.cos (2 * Real.pi / (d : ℝ))) ^ d := by nlinarith
      have htheta_pos : 0 < 2 * Real.pi / (d : ℝ) := by positivity
      have htheta_lt : 2 * Real.pi / (d : ℝ) < Real.pi := by
        have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        rw [div_lt_iff₀ hdR_pos]
        nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos (2 * Real.pi / (d : ℝ)) < 1 := by
        have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
          ⟨htheta_pos.le, htheta_lt.le⟩ htheta_pos
        simpa [Real.cos_zero] using this
      have hcos_gt : -1 < Real.cos (2 * Real.pi / (d : ℝ)) := by
        have := Real.strictAntiOn_cos ⟨htheta_pos.le, htheta_lt.le⟩
          (Set.right_mem_Icc.mpr Real.pi_pos.le) htheta_lt
        simpa [Real.cos_pi] using this
      have habs_lt : |Real.cos (2 * Real.pi / (d : ℝ))| < 1 := abs_lt.mpr ⟨hcos_gt, hcos_lt⟩
      have hpow_abs_lt : |(Real.cos (2 * Real.pi / (d : ℝ))) ^ d| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) habs_lt hd_pos.ne'
      linarith [(abs_lt.mp hpow_abs_lt).2]
  refine ⟨hd_le, ?_⟩
  have hc0 : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hP0]
  have hc1 : P.coeff 1 = Complex.I * ((-b 1 : ℝ) : ℂ) := by
    have h1 := hb_eq 1
    simp only [pow_one] at h1
    have h2 := congr_arg (fun w : ℂ ↦ -Complex.I * w) h1
    simp only [neg_mul, ← mul_assoc, Complex.I_mul_I, neg_neg, one_mul] at h2
    simpa [mul_comm, Complex.ofReal_neg] using h2
  have hc2 : P.coeff 2 = -(b 2 : ℂ) := by
    have h2 := hb_eq 2
    rw [Complex.I_sq, neg_one_mul] at h2
    exact neg_eq_iff_eq_neg.mp h2
  have hP_form : ∀ z : ℂ,
      P.eval z = -(b 2 : ℂ) * z ^ 2 + Complex.I * ((-b 1 : ℝ) : ℂ) * z := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
    simp [Finset.sum_range_succ, hc0, hc1, hc2]
    ring
  have hb2_nonneg : 0 ≤ b 2 := by
    have hridge := norm_complexMGF_I_mul_le_mgf (μ := μ) (z := (1 : ℂ)) (hexp_mem _)
    have him1 : ((1 : ℂ)).im = 0 := by simp
    rw [hmgf_eq, him1, neg_zero, ProbabilityTheory.mgf_zero, Complex.norm_exp] at hridge
    have hP1 : (P.eval 1).re = -b 2 := by
      rw [hP_form 1]
      simp
    rw [hP1] at hridge
    have hle : -b 2 ≤ 0 := by
      have : Real.exp (-b 2) ≤ Real.exp 0 := by simpa using hridge
      exact Real.exp_le_exp.mp this
    linarith
  refine ⟨Real.sqrt (b 2), -b 1, Real.sqrt_nonneg _, fun z ↦ ?_⟩
  rw [hP_form z]
  have hsq : ((Real.sqrt (b 2) : ℂ) ^ 2) = (b 2 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt hb2_nonneg
  rw [hsq]

end PaperLib.MeasureTheory
