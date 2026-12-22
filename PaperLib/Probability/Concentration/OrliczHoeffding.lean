module

public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import PaperLib.Probability.Moments.OrliczCondExp
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Sub-Gaussian Orlicz Hoeffding Inequality and MGF Bridges

Sub-Gaussian concentration in terms of the canonical exponential Orlicz norm
`ProbabilityTheory.eOrliczPsiNorm 2` / `ProbabilityTheory.psiOrliczNorm 2` (connecting
`PaperLib.Probability.Moments.OrliczPsiNorm`, `PaperLib.Probability.Moments.OrliczCondExp`,
and `PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz`) and Mathlib's
`ProbabilityTheory.HasSubgaussianMGF`:

1. **Orlicz-norm identification and tail-to-$\psi_2$ conversion**: exact identification of
   `eOrliczPsiNorm α` with `MeasureTheory.eLuxemburgNorm (expPowerYoung α)` and of
   `psiOrliczNorm α` with `orliczPsiNorm α`, yielding `eOrliczPsiNorm_two_le_of_tail`,
   `memOrliczPsi_two_of_tail`, and `psiOrliczNorm_two_le_of_tail` with constant $\sqrt{1 + K}\,s$.
2. **Extended centering bound**: `eOrliczPsiNorm_sub_integral_le_two_mul`, giving
   `eOrliczPsiNorm α (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤ 2 * eOrliczPsiNorm α X μ` for all
   $\alpha \ge 1$ via `eOrliczPsiNorm_sub_condExp_le_two_mul` at $\bot$.
3. **$\psi_2$-norm to sub-Gaussian MGF bridge**: elementary proof of
   `hasSubgaussianMGF_of_eOrliczPsiNorm_two_le` with explicit variance-proxy constant `6`,
   together with `hasSubgaussianMGF_of_memOrliczPsi_two` and the centered version
   `hasSubgaussianMGF_sub_integral_of_eOrliczPsiNorm_two_le` (constant `24`).
4. **General sub-Gaussian Hoeffding inequality and $\psi_2$-norm sum stability**:
   `iIndepFun.hasSubgaussianMGF_sum_of_eOrliczPsiNorm_two_le`,
   `iIndepFun.measureReal_abs_sum_ge_le_of_eOrliczPsiNorm_two`,
   `iIndepFun.measureReal_abs_sum_ge_le_of_psiOrliczNorm`,
   `iIndepFun.measureReal_abs_sum_sub_integral_ge_le_of_psiOrliczNorm`,
   `iIndepFun.measureReal_abs_sum_sub_integral_ge_le_of_tail`,
   `iIndepFun.eOrliczPsiNorm_two_sum_le`, and `iIndepFun.psiOrliczNorm_two_sum_le`.
5. **Sharpness and non-vacuity witnesses**: necessity of the zero-mean hypothesis in the MGF
   bridge (`not_hasSubgaussianMGF_const_one`) and a concrete two-coordinate Rademacher witness on
   `Fin 2 → Bool` (`exists_nontrivial_orliczHoeffding_rademacher_witness`).

All results are proved under standard Lean axioms.

## References

* Samuel Baguley, Andreas Göbel, Nicolas Klodt, George Skretas, John Sylvester, et al.,
  *Temporal Exploration of Random Spanning Tree Models*, arXiv:2508.03361 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Identification with `expPowerYoung`, tail bounds, and centering -/

section TailAndCentering

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact identification of `eOrliczPsiNorm α` with
`MeasureTheory.eLuxemburgNorm (expPowerYoung α)` for every real exponent $\alpha$. -/
private theorem eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eOrliczPsiNorm α X μ = MeasureTheory.eLuxemburgNorm (expPowerYoung α) X μ := by
  rw [eOrliczPsiNorm_eq_eLuxemburgNorm_psiOrlicz]
  rfl

/-- Exact identification of the real-valued gauges `psiOrliczNorm α` and `orliczPsiNorm α` on
real-valued random variables. -/
private theorem psiOrliczNorm_eq_orliczPsiNorm (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiOrliczNorm α X μ = orliczPsiNorm α X μ := by
  rw [psiOrliczNorm_def, orliczPsiNorm_def, eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung]

/-- **Sub-Gaussian tail to extended $\psi_2$-Orlicz norm**: on a finite measure space, if $X$ is
a.e.\ strongly measurable and satisfies
$\mu(\{|X| \ge t\}) \le K \exp(-t^2 / s^2)$ for all $t \ge 0$ with $K, s > 0$, then
`eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal (s * Real.sqrt (1 + K))`. -/
theorem eOrliczPsiNorm_two_le_of_tail {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {K s : ℝ} (hK : 0 < K) (hs : 0 < s)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ K * Real.exp (-t ^ 2 / s ^ 2)) :
    eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal (s * Real.sqrt (1 + K)) := by
  rw [eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung, mul_comm s]
  refine eLuxemburgNorm_expPowerYoung_two_le_of_tail hX hK hs fun t ht ↦ ?_
  have hmeas : μ {ω | t ≤ ‖X ω‖} = ENNReal.ofReal (μ.real {ω | t ≤ |X ω|}) := by
    simp only [Real.norm_eq_abs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [hmeas]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [div_pow, neg_div] using htail t ht)

/-- **Sub-Gaussian tail implies $L^{\psi_2}(\mu)$ membership** on a finite measure space. -/
theorem memOrliczPsi_two_of_tail {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {K s : ℝ} (hK : 0 < K) (hs : 0 < s)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ K * Real.exp (-t ^ 2 / s ^ 2)) :
    MemOrliczPsi 2 X μ :=
  memOrliczPsi_iff_lt_top.mpr
    ((eOrliczPsiNorm_two_le_of_tail hX hK hs htail).trans_lt ENNReal.ofReal_lt_top)

/-- **Sub-Gaussian tail to real $\psi_2$-Orlicz norm**: on a finite measure space, a tail bound
$\mu(\{|X| \ge t\}) \le K \exp(-t^2 / s^2)$ ($K, s > 0$) yields
`psiOrliczNorm 2 X μ ≤ s * Real.sqrt (1 + K)`. -/
theorem psiOrliczNorm_two_le_of_tail {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {K s : ℝ} (hK : 0 < K) (hs : 0 < s)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ K * Real.exp (-t ^ 2 / s ^ 2)) :
    psiOrliczNorm 2 X μ ≤ s * Real.sqrt (1 + K) := by
  rw [psiOrliczNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eOrliczPsiNorm_two_le_of_tail hX hK hs htail)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

/-- **Extended centering bound in $L^{\psi_\alpha}(\mu)$** ($\alpha \ge 1$): on a probability
space, centering an a.e.\ strongly measurable random variable $X$ by $\int X\,d\mu$ increases
its extended $\psi_\alpha$-norm by at most a factor of $2$. -/
theorem eOrliczPsiNorm_sub_integral_le_two_mul {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 ≤ α) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    eOrliczPsiNorm α (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤ 2 * eOrliczPsiNorm α X μ := by
  by_cases hmem : MemOrliczPsi α X μ
  · have hXint : Integrable X μ := hmem.integrable (zero_lt_one.trans_le hα) hX
    have hce : (fun ω ↦ X ω - ∫ x, X x ∂μ) = X - μ[X | ⊥] := by
      rw [condExp_bot]
      rfl
    have hle := eOrliczPsiNorm_sub_condExp_le_two_mul bot_le hα hXint
      (aestronglyMeasurable_zero : AEStronglyMeasurable[⊥] (0 : Ω → ℝ) μ)
    simpa only [hce, sub_zero] using hle
  · rw [memOrliczPsi_iff, not_not] at hmem
    rw [hmem, ENNReal.mul_top two_ne_zero]
    exact le_top

end TailAndCentering

/-! ### 2. Elementary exponential inequalities and $\psi_2$-norm to MGF bridge -/

section Psi2ToMGF

private lemma exp_le_one_add_add_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    let f : ℝ → ℝ := fun x ↦ 1 + x + (x ^ 2 / 2 - 1) * Real.exp x
    let f' : ℝ → ℝ := fun x ↦ 1 + (x ^ 2 / 2 + x - 1) * Real.exp x
    have hf' : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - 1) x x := by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
          ((hasDerivAt_pow 2 x).div_const 2)
        simpa using (hp.sub_const 1).congr_deriv (by ring)
      exact (h1.add (h2.mul (Real.hasDerivAt_exp x))).congr_deriv (by
        dsimp only [f']
        ring)
    have hf'' : ∀ x : ℝ, HasDerivAt f' ((x ^ 2 / 2 + 2 * x) * Real.exp x) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + y - 1) (x + 1) x := by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
          ((hasDerivAt_pow 2 x).div_const 2)
        exact ((hp.add (hasDerivAt_id x)).sub_const 1).congr_deriv (by ring)
      exact ((hasDerivAt_const x (1 : ℝ)).add
        (h1.mul (Real.hasDerivAt_exp x))).congr_deriv (by ring)
    have hf'_mono : MonotoneOn f' (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hf'' x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf'' x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hf'' x).deriv]
          have hx0 : 0 ≤ x := interior_subset hx
          positivity)
    have hf_mono : MonotoneOn f (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hf' x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf' x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hf' x).deriv]
          have hx0 : 0 ≤ x := interior_subset hx
          have h0 := hf'_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx0) hx0
          simpa [f'] using h0)
    have h0 := hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
    dsimp only [f] at h0
    norm_num at h0
    linarith
  · let g : ℝ → ℝ := fun x ↦ 1 + x + x ^ 2 / 2 - Real.exp x
    have hg : ∀ x : ℝ, HasDerivAt g (1 + x - Real.exp x) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      exact ((h1.add h2).sub (Real.hasDerivAt_exp x)).congr_deriv (by ring)
    have hg_anti : Antitone g :=
      antitone_of_deriv_nonpos (fun x ↦ (hg x).differentiableAt) fun x ↦ by
        rw [(hg x).deriv]
        linarith [Real.add_one_le_exp x]
    have h0 : g 0 ≤ g u := hg_anti hu
    dsimp only [g] at h0
    norm_num at h0
    have hexp1 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    have hsq : u ^ 2 / 2 ≤ u ^ 2 / 2 * Real.exp |u| := by nlinarith [sq_nonneg u]
    linarith

private lemma exp_one_div_eight_le : Real.exp (1 / 8 : ℝ) ≤ 3 / 2 := by
  by_contra! hlt
  have hpow : (3 / 2 : ℝ) ^ 8 < Real.exp (1 / 8 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  have hexp8 : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by
    rw [← exp_natCast_mul]
    norm_num
  rw [hexp8] at hpow
  linarith [Real.exp_one_lt_three, show (3 : ℝ) < (3 / 2 : ℝ) ^ 8 by norm_num]

private lemma half_sq_mul_exp_half_abs_le (x : ℝ) :
    x ^ 2 / 2 * Real.exp (|x| / 2) ≤ 3 / 2 * Real.exp (x ^ 2) := by
  have h1 : x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (x ^ 2 / 2)]
  have h2 : |x| / 2 ≤ x ^ 2 / 2 + 1 / 8 := by
    have hsq : 0 ≤ (|x| - 1 / 2) ^ 2 := sq_nonneg _
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  have h3 : Real.exp (|x| / 2) ≤ Real.exp (x ^ 2 / 2 + 1 / 8) := Real.exp_le_exp.mpr h2
  calc x ^ 2 / 2 * Real.exp (|x| / 2)
      ≤ Real.exp (x ^ 2 / 2) * Real.exp (x ^ 2 / 2 + 1 / 8) :=
        mul_le_mul h1 h3 (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (1 / 8 : ℝ) * Real.exp (x ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ 3 / 2 * Real.exp (x ^ 2) :=
        mul_le_mul_of_nonneg_right exp_one_div_eight_le (Real.exp_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma hasSubgaussianMGF_of_eOrliczPsiNorm_two_le_one {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hnorm : eOrliczPsiNorm 2 X μ ≤ 1) :
    HasSubgaussianMGF X 6 μ := by
  have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / (1 : ℝ))) ∂μ ≤ 1 := by
    simpa only [NNReal.coe_one] using
      (eOrliczPsiNorm_le_coe_iff zero_lt_two hX (zero_lt_one : (0 : ℝ≥0) < 1)).mp
        (by simpa only [ENNReal.coe_one] using hnorm)
  have hpsi_eq : ∀ ω, psiOrlicz 2 (|X ω| / (1 : ℝ)) = Real.exp (X ω ^ 2) - 1 := fun ω ↦ by
    rw [div_one, psiOrlicz_def, Real.rpow_two, sq_abs]
  have hpsi_nn : ∀ ω, 0 ≤ Real.exp (X ω ^ 2) - 1 := fun ω ↦
    sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))
  have hpsi_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (X ω ^ 2) - 1) μ :=
    (Real.continuous_exp.comp (continuous_pow 2) |>.sub continuous_const).comp_aestronglyMeasurable
      hX
  have hmod' : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2) - 1) ∂μ ≤ 1 := by
    simpa only [hpsi_eq] using hmod
  have hpsi_int : Integrable (fun ω ↦ Real.exp (X ω ^ 2) - 1) μ :=
    ⟨hpsi_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hpsi_nn)).mpr
      (hmod'.trans_lt ENNReal.one_lt_top)⟩
  have hexp_sq_int : Integrable (fun ω ↦ Real.exp (X ω ^ 2)) μ := by
    convert hpsi_int.add (integrable_const (1 : ℝ)) using 1
    ext ω
    simp
  have hexp_sq_le : ∫ ω, Real.exp (X ω ^ 2) ∂μ ≤ 2 := by
    have h1 : ∫ ω, (Real.exp (X ω ^ 2) - 1) ∂μ ≤ 1 := by
      have hof := ofReal_integral_eq_lintegral_ofReal hpsi_int (ae_of_all _ hpsi_nn)
      have hle : ENNReal.ofReal (∫ ω, (Real.exp (X ω ^ 2) - 1) ∂μ) ≤ ENNReal.ofReal 1 := by
        rw [hof, ENNReal.ofReal_one]
        exact hmod'
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
    have hsplit : ∫ ω, Real.exp (X ω ^ 2) ∂μ =
        (∫ ω, (Real.exp (X ω ^ 2) - 1) ∂μ) + 1 := by
      have hadd := integral_add hpsi_int (integrable_const (1 : ℝ))
      simp only [sub_add_cancel, integral_const, probReal_univ, one_smul] at hadd
      exact hadd
    linarith
  have hmem : MemOrliczPsi 2 X μ :=
    memOrliczPsi_iff_lt_top.mpr (hnorm.trans_lt ENNReal.one_lt_top)
  have hX_int : Integrable X μ := hmem.integrable zero_lt_two hX
  have hint_exp : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ := fun t ↦ by
    refine (hexp_sq_int.const_mul (Real.exp (t ^ 2 / 4))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t / 2 - X ω)])
  refine ⟨hint_exp, fun t ↦ ?_⟩
  rw [mgf]
  have hcoeff : ((6 : ℝ≥0) : ℝ) * t ^ 2 / 2 = 3 * t ^ 2 := by norm_num; ring
  rw [hcoeff]
  rcases le_total |t| (1 / 2) with ht | ht
  · have hpt : ∀ ω, Real.exp (t * X ω) ≤
        1 + t * X ω + 3 / 2 * t ^ 2 * Real.exp (X ω ^ 2) := fun ω ↦ by
      have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (t * X ω)
      have h2 : |t * X ω| ≤ |X ω| / 2 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (X ω)]
      have h3 : (t * X ω) ^ 2 / 2 * Real.exp |t * X ω| ≤
          t ^ 2 * (X ω ^ 2 / 2 * Real.exp (|X ω| / 2)) := by
        rw [mul_pow, show t ^ 2 * X ω ^ 2 / 2 * Real.exp |t * X ω| =
            t ^ 2 * (X ω ^ 2 / 2 * Real.exp |t * X ω|) by ring]
        gcongr
      have h4 := mul_le_mul_of_nonneg_left (half_sq_mul_exp_half_abs_le (X ω)) (sq_nonneg t)
      linarith
    have hdom_int : Integrable (fun ω ↦ 1 + t * X ω + 3 / 2 * t ^ 2 * Real.exp (X ω ^ 2)) μ :=
      ((integrable_const (1 : ℝ)).add (hX_int.const_mul t)).add
        (hexp_sq_int.const_mul (3 / 2 * t ^ 2))
    have hint_le : ∫ ω, Real.exp (t * X ω) ∂μ ≤
        ∫ ω, (1 + t * X ω + 3 / 2 * t ^ 2 * Real.exp (X ω ^ 2)) ∂μ :=
      integral_mono (hint_exp t) hdom_int hpt
    have hrhs : ∫ ω, (1 + t * X ω + 3 / 2 * t ^ 2 * Real.exp (X ω ^ 2)) ∂μ =
        1 + 3 / 2 * t ^ 2 * ∫ ω, Real.exp (X ω ^ 2) ∂μ := by
      have hadd1 := integral_add ((integrable_const (1 : ℝ)).add (hX_int.const_mul t))
        (hexp_sq_int.const_mul (3 / 2 * t ^ 2))
      have hadd2 := integral_add (integrable_const (1 : ℝ)) (hX_int.const_mul t)
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [hadd1, hadd2]
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero,
        add_zero]
    rw [hrhs] at hint_le
    have h13 : 1 + 3 / 2 * t ^ 2 * ∫ ω, Real.exp (X ω ^ 2) ∂μ ≤ 1 + 3 * t ^ 2 := by
      nlinarith [sq_nonneg t]
    exact hint_le.trans (h13.trans (by linarith [Real.add_one_le_exp (3 * t ^ 2)]))
  · have hpt : ∀ ω, Real.exp (t * X ω) ≤
        Real.exp (t ^ 2 / 2) * (1 / 3 * Real.exp (X ω ^ 2) + 3 / 4) := fun ω ↦ by
      have hsq : Real.exp (t * X ω) ≤ Real.exp (t ^ 2 / 2) * Real.exp (X ω ^ 2 / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - X ω)])
      have ham : Real.exp (X ω ^ 2 / 2) ≤ 1 / 3 * Real.exp (X ω ^ 2) + 3 / 4 := by
        have hsq2 : Real.exp (X ω ^ 2 / 2) ^ 2 = Real.exp (X ω ^ 2) := by
          rw [← exp_natCast_mul]
          congr 1
          ring
        nlinarith [sq_nonneg (Real.exp (X ω ^ 2 / 2) - 3 / 2)]
      exact hsq.trans (mul_le_mul_of_nonneg_left ham (Real.exp_nonneg _))
    have hdom_int : Integrable
        (fun ω ↦ Real.exp (t ^ 2 / 2) * (1 / 3 * Real.exp (X ω ^ 2) + 3 / 4)) μ :=
      ((hexp_sq_int.const_mul (1 / 3)).add (integrable_const (3 / 4 : ℝ))).const_mul _
    have hint_le := integral_mono (hint_exp t) hdom_int hpt
    rw [integral_const_mul, integral_add (hexp_sq_int.const_mul (1 / 3)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hint_le
    have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht 2
      rw [sq_abs] at hsq
      linarith
    have hbound : 1 / 3 * (∫ ω, Real.exp (X ω ^ 2) ∂μ) + 3 / 4 ≤ Real.exp (5 / 2 * t ^ 2) := by
      have hexp52 : 1 + 5 / 2 * t ^ 2 ≤ Real.exp (5 / 2 * t ^ 2) := by
        linarith [Real.add_one_le_exp (5 / 2 * t ^ 2)]
      linarith
    calc ∫ ω, Real.exp (t * X ω) ∂μ
        ≤ Real.exp (t ^ 2 / 2) * (1 / 3 * (∫ ω, Real.exp (X ω ^ 2) ∂μ) + 3 / 4) := hint_le
      _ ≤ Real.exp (t ^ 2 / 2) * Real.exp (5 / 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
      _ = Real.exp (3 * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring

/-- **$\psi_2$-Orlicz norm to sub-Gaussian MGF bridge**: if $X$ is a.e.\ strongly measurable on a
probability space with $\int X\,d\mu = 0$ and `eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal K` for
$K \ge 0$, then $X$ has a sub-Gaussian MGF with variance proxy $6 K^2$. -/
theorem hasSubgaussianMGF_of_eOrliczPsiNorm_two_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hmean : ∫ ω, X ω ∂μ = 0)
    {K : ℝ} (hK : 0 ≤ K) (hnorm : eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal K) :
    HasSubgaussianMGF X (6 * NNReal.mk (K ^ 2) (sq_nonneg K)) μ := by
  rcases hK.eq_or_lt with rfl | hKpos
  · have hzero : X =ᵐ[μ] 0 := by
      rw [← eOrliczPsiNorm_eq_zero_iff zero_lt_two hX]
      exact le_antisymm (by simpa only [ENNReal.ofReal_zero] using hnorm) bot_le
    have h0 : (6 : ℝ≥0) * NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by
      ext
      simp
    rw [h0]
    exact (HasSubgaussianMGF.zero (μ := μ)).congr hzero.symm
  · let Y : Ω → ℝ := fun ω ↦ K⁻¹ * X ω
    have hY_meas : AEStronglyMeasurable Y μ := hX.const_mul K⁻¹
    have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
      change ∫ ω, K⁻¹ * X ω ∂μ = 0
      rw [integral_const_mul, hmean, mul_zero]
    have hY_norm : eOrliczPsiNorm 2 Y μ ≤ 1 := by
      change eOrliczPsiNorm 2 (fun ω ↦ K⁻¹ * X ω) μ ≤ 1
      rw [eOrliczPsiNorm_const_mul zero_lt_two, abs_of_pos (inv_pos.mpr hKpos)]
      calc ENNReal.ofReal K⁻¹ * eOrliczPsiNorm 2 X μ
          ≤ ENNReal.ofReal K⁻¹ * ENNReal.ofReal K :=
            mul_le_mul_of_nonneg_left hnorm zero_le
        _ = ENNReal.ofReal (K⁻¹ * K) := (ENNReal.ofReal_mul (inv_nonneg.mpr hKpos.le)).symm
        _ = 1 := by rw [inv_mul_cancel₀ hKpos.ne', ENNReal.ofReal_one]
    have hY_sg := hasSubgaussianMGF_of_eOrliczPsiNorm_two_le_one hY_meas hY_mean hY_norm
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hexp : (fun ω ↦ Real.exp (t * X ω)) = fun ω ↦ Real.exp ((t * K) * Y ω) := by
        ext ω
        dsimp only [Y]
        rw [mul_assoc, mul_inv_cancel_left₀ hKpos.ne']
      rw [hexp]
      exact hY_sg.integrable_exp_mul (t * K)
    · have hmgf := hY_sg.mgf_le (t * K)
      have hexp : (fun ω ↦ Real.exp (t * X ω)) = fun ω ↦ Real.exp ((t * K) * Y ω) := by
        ext ω
        dsimp only [Y]
        rw [mul_assoc, mul_inv_cancel_left₀ hKpos.ne']
      rw [mgf, hexp]
      refine hmgf.trans_eq ?_
      congr 1
      norm_num
      ring

/-- **Real $\psi_2$-norm to sub-Gaussian MGF bridge**: every mean-zero a.e.\ strongly measurable
$X \in L^{\psi_2}(\mu)$ has `HasSubgaussianMGF X (6 * NNReal.mk (psiOrliczNorm 2 X μ ^ 2) _) μ`. -/
private theorem hasSubgaussianMGF_of_memOrliczPsi_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hmem : MemOrliczPsi 2 X μ) :
    HasSubgaussianMGF X (6 * NNReal.mk (psiOrliczNorm 2 X μ ^ 2) (sq_nonneg _)) μ :=
  hasSubgaussianMGF_of_eOrliczPsiNorm_two_le hX hmean (psiOrliczNorm_nonneg 2 X μ)
    (by rw [psiOrliczNorm_def, ENNReal.ofReal_toReal hmem])

/-- **Centered $\psi_2$-norm to sub-Gaussian MGF bridge**: if $X$ is a.e.\ strongly measurable on
a probability space with `eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal K` ($K \ge 0$), then the centered
variable $X - \int X\,d\mu$ has a sub-Gaussian MGF with variance proxy $24 K^2$. -/
theorem hasSubgaussianMGF_sub_integral_of_eOrliczPsiNorm_two_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    {K : ℝ} (hK : 0 ≤ K) (hnorm : eOrliczPsiNorm 2 X μ ≤ ENNReal.ofReal K) :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ x, X x ∂μ) (24 * NNReal.mk (K ^ 2) (sq_nonneg K)) μ := by
  have hmem : MemOrliczPsi 2 X μ :=
    memOrliczPsi_iff_lt_top.mpr (hnorm.trans_lt ENNReal.ofReal_lt_top)
  have hXint : Integrable X μ := hmem.integrable zero_lt_two hX
  have hmean : ∫ ω, (X ω - ∫ x, X x ∂μ) ∂μ = 0 := by
    rw [integral_sub hXint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hnorm_c : eOrliczPsiNorm 2 (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤ ENNReal.ofReal (2 * K) := by
    calc eOrliczPsiNorm 2 (fun ω ↦ X ω - ∫ x, X x ∂μ) μ
        ≤ 2 * eOrliczPsiNorm 2 X μ :=
          eOrliczPsiNorm_sub_integral_le_two_mul (by norm_num : (1 : ℝ) ≤ 2) hX
      _ ≤ 2 * ENNReal.ofReal K := mul_le_mul_of_nonneg_left hnorm zero_le
      _ = ENNReal.ofReal (2 * K) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hsg := hasSubgaussianMGF_of_eOrliczPsiNorm_two_le
    (hX.sub aestronglyMeasurable_const) hmean (by positivity) hnorm_c
  convert hsg using 1
  ext
  change 24 * K ^ 2 = (6 : ℝ) * (2 * K) ^ 2
  ring

end Psi2ToMGF

/-! ### 3. General sub-Gaussian Hoeffding inequality and $\psi_2$-norm sum stability -/

section OrliczHoeffding

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measureReal_abs_ge_le_of_hasSubgaussianMGF {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := fun ω hω ↦
    le_abs.mp (Set.mem_ofPred_eq.mp hω)
  calc μ.real {ω | t ≤ |X ω|}
      ≤ μ.real ({ω | t ≤ X ω} ∪ {ω | t ≤ -X ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ X ω} + μ.real {ω | t ≤ -X ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) + Real.exp (-t ^ 2 / (2 * (c : ℝ))) :=
        add_le_add (h.measure_ge_le ht) (h.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := (two_mul _).symm

/-- **Sub-Gaussian MGF of independent mean-zero $\psi_2$ sums**: for an independent family
$X_i$ with mean zero and `eOrliczPsiNorm 2 (X i) μ ≤ ENNReal.ofReal (K i)` on a finite set $s$,
the sum $\sum_{i \in s} X_i$ has a sub-Gaussian MGF with variance proxy
$6 \sum_{i \in s} K_i^2$. -/
theorem iIndepFun.hasSubgaussianMGF_sum_of_eOrliczPsiNorm_two_le {ι : Type*}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {K : ι → ℝ} (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (hK : ∀ i ∈ s, 0 ≤ K i)
    (hnorm : ∀ i ∈ s, eOrliczPsiNorm 2 (X i) μ ≤ ENNReal.ofReal (K i)) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, X i ω)
      (6 * ∑ i ∈ s, NNReal.mk (K i ^ 2) (sq_nonneg (K i))) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun h_indep (s := s)
    (c := fun i ↦ (6 : ℝ≥0) * NNReal.mk (K i ^ 2) (sq_nonneg (K i))) fun i hi ↦
      hasSubgaussianMGF_of_eOrliczPsiNorm_two_le (hX i hi) (hmean i hi) (hK i hi) (hnorm i hi)
  rwa [← Finset.mul_sum] at hsum

/-- **General sub-Gaussian Hoeffding inequality (extended $\psi_2$ form)**: for independent
mean-zero a.e.\ strongly measurable variables $X_i$ with
`eOrliczPsiNorm 2 (X i) μ ≤ ENNReal.ofReal (K i)` ($K_i \ge 0$) on a finite set $s$, and every
$t \ge 0$,
$\mu(\{|\sum_{i \in s} X_i| \ge t\}) \le 2 \exp(-t^2 / (12 \sum_{i \in s} K_i^2))$. -/
theorem iIndepFun.measureReal_abs_sum_ge_le_of_eOrliczPsiNorm_two {ι : Type*}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {K : ι → ℝ} (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (hK : ∀ i ∈ s, 0 ≤ K i)
    (hnorm : ∀ i ∈ s, eOrliczPsiNorm 2 (X i) μ ≤ ENNReal.ofReal (K i))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (12 * ∑ i ∈ s, K i ^ 2)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hsg := h_indep.hasSubgaussianMGF_sum_of_eOrliczPsiNorm_two_le hX hmean hK hnorm
  have htail := measureReal_abs_ge_le_of_hasSubgaussianMGF hsg ht
  convert htail using 3
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_sum, NNReal.coe_mk]
  ring

/-- **General sub-Gaussian Hoeffding inequality (real $\psi_2$-norm form)**: for independent
mean-zero a.e.\ strongly measurable variables $X_i \in L^{\psi_2}(\mu)$ on a finite set $s$, and
every $t \ge 0$,
$\mu(\{|\sum_{i \in s} X_i| \ge t\}) \le 2 \exp(-t^2 / (12 \sum_{i \in s} \|X_i\|_{\psi_2}^2))$. -/
theorem iIndepFun.measureReal_abs_sum_ge_le_of_psiOrliczNorm {ι : Type*}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (hmem : ∀ i ∈ s, MemOrliczPsi 2 (X i) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (12 * ∑ i ∈ s, psiOrliczNorm 2 (X i) μ ^ 2)) :=
  h_indep.measureReal_abs_sum_ge_le_of_eOrliczPsiNorm_two hX hmean
    (fun i _ ↦ psiOrliczNorm_nonneg 2 (X i) μ)
    (fun i hi ↦ by rw [psiOrliczNorm_def, ENNReal.ofReal_toReal (hmem i hi)]) ht

/-- **Centered sub-Gaussian Hoeffding inequality ($\psi_2$-norm form)**: for independent a.e.\
strongly measurable variables $X_i \in L^{\psi_2}(\mu)$ on a finite set $s$ (without a zero-mean
assumption), and every $t \ge 0$,
$\mu(\{|\sum_{i \in s} (X_i - \int X_i\,d\mu)| \ge t\}) \le
2 \exp(-t^2 / (48 \sum_{i \in s} \|X_i\|_{\psi_2}^2))$. -/
theorem iIndepFun.measureReal_abs_sum_sub_integral_ge_le_of_psiOrliczNorm {ι : Type*}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i ∈ s, MemOrliczPsi 2 (X i) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-t ^ 2 / (48 * ∑ i ∈ s, psiOrliczNorm 2 (X i) μ ^ 2)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - ∫ x, X i x ∂μ
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun i x ↦ x - ∫ ω, X i ω ∂μ) (fun _ ↦ measurable_id.sub_const _)
  have hY_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) μ := fun i hi ↦
    (hX i hi).sub aestronglyMeasurable_const
  have hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0 := fun i hi ↦ by
    have hint : Integrable (X i) μ := (hmem i hi).integrable zero_lt_two (hX i hi)
    change ∫ ω, (X i ω - ∫ x, X i x ∂μ) ∂μ = 0
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hY_norm : ∀ i ∈ s, eOrliczPsiNorm 2 (Y i) μ ≤
      ENNReal.ofReal (2 * psiOrliczNorm 2 (X i) μ) := fun i hi ↦ by
    calc eOrliczPsiNorm 2 (Y i) μ
        ≤ 2 * eOrliczPsiNorm 2 (X i) μ :=
          eOrliczPsiNorm_sub_integral_le_two_mul (by norm_num : (1 : ℝ) ≤ 2) (hX i hi)
      _ = 2 * ENNReal.ofReal (psiOrliczNorm 2 (X i) μ) := by
          rw [psiOrliczNorm_def, ENNReal.ofReal_toReal (hmem i hi)]
      _ = ENNReal.ofReal (2 * psiOrliczNorm 2 (X i) μ) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have htail := hY_indep.measureReal_abs_sum_ge_le_of_eOrliczPsiNorm_two hY_meas hY_mean
    (fun i _ ↦ mul_nonneg zero_le_two (psiOrliczNorm_nonneg 2 (X i) μ)) hY_norm ht
  convert htail using 3
  have hsq : ∑ i ∈ s, (2 * psiOrliczNorm 2 (X i) μ) ^ 2 =
      4 * ∑ i ∈ s, psiOrliczNorm 2 (X i) μ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsq]
  ring

/-- **Direct tail-to-sum centered Hoeffding inequality**: if independent a.e.\ strongly
measurable variables $X_i$ satisfy uniform sub-Gaussian tail bounds
$\mu(\{|X_i| \ge u\}) \le K \exp(-u^2 / \sigma_i^2)$ for all $u \ge 0$ ($K > 0$, $\sigma_i > 0$),
then for every $t \ge 0$,
$\mu(\{|\sum_{i \in s} (X_i - \int X_i\,d\mu)| \ge t\}) \le
2 \exp(-t^2 / (48 (1 + K) \sum_{i \in s} \sigma_i^2))$. -/
theorem iIndepFun.measureReal_abs_sum_sub_integral_ge_le_of_tail {ι : Type*}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {K : ℝ} {σ : ι → ℝ} (hK : 0 < K) (hσ : ∀ i ∈ s, 0 < σ i)
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (htail : ∀ i ∈ s, ∀ u : ℝ, 0 ≤ u →
      μ.real {ω | u ≤ |X i ω|} ≤ K * Real.exp (-u ^ 2 / σ i ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-t ^ 2 / (48 * (1 + K) * ∑ i ∈ s, σ i ^ 2)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - ∫ x, X i x ∂μ
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun i x ↦ x - ∫ ω, X i ω ∂μ) (fun _ ↦ measurable_id.sub_const _)
  have hY_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) μ := fun i hi ↦
    (hX i hi).sub aestronglyMeasurable_const
  have hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0 := fun i hi ↦ by
    have hmem := memOrliczPsi_two_of_tail (hX i hi) hK (hσ i hi) (htail i hi)
    have hint : Integrable (X i) μ := hmem.integrable zero_lt_two (hX i hi)
    change ∫ ω, (X i ω - ∫ x, X i x ∂μ) ∂μ = 0
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hY_norm : ∀ i ∈ s, eOrliczPsiNorm 2 (Y i) μ ≤
      ENNReal.ofReal (2 * σ i * Real.sqrt (1 + K)) := fun i hi ↦ by
    calc eOrliczPsiNorm 2 (Y i) μ
        ≤ 2 * eOrliczPsiNorm 2 (X i) μ :=
          eOrliczPsiNorm_sub_integral_le_two_mul (by norm_num : (1 : ℝ) ≤ 2) (hX i hi)
      _ ≤ 2 * ENNReal.ofReal (σ i * Real.sqrt (1 + K)) :=
          mul_le_mul_of_nonneg_left
            (eOrliczPsiNorm_two_le_of_tail (hX i hi) hK (hσ i hi) (htail i hi)) zero_le
      _ = ENNReal.ofReal (2 * σ i * Real.sqrt (1 + K)) := by
          rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hconc := hY_indep.measureReal_abs_sum_ge_le_of_eOrliczPsiNorm_two hY_meas hY_mean
    (fun i hi ↦ by have := hσ i hi; positivity) hY_norm ht
  convert hconc using 3
  have hsq : ∑ i ∈ s, (2 * σ i * Real.sqrt (1 + K)) ^ 2 =
      4 * (1 + K) * ∑ i ∈ s, σ i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [hsq]
  ring

/-- **Extended $\psi_2$-norm stability of independent mean-zero sums**: for an independent family
$X_i$ with mean zero and `eOrliczPsiNorm 2 (X i) μ ≤ ENNReal.ofReal (K i)` ($K_i \ge 0$) on a
finite set $s$,
`eOrliczPsiNorm 2 (fun ω ↦ ∑ i ∈ s, X i ω) μ ≤ ENNReal.ofReal (6 * Real.sqrt (∑ i ∈ s, K i ^ 2))`.
-/
theorem iIndepFun.eOrliczPsiNorm_two_sum_le {ι : Type*}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {K : ι → ℝ} (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (hK : ∀ i ∈ s, 0 ≤ K i)
    (hnorm : ∀ i ∈ s, eOrliczPsiNorm 2 (X i) μ ≤ ENNReal.ofReal (K i)) :
    eOrliczPsiNorm 2 (fun ω ↦ ∑ i ∈ s, X i ω) μ ≤
      ENNReal.ofReal (6 * Real.sqrt (∑ i ∈ s, K i ^ 2)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set S : ℝ := ∑ i ∈ s, K i ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (K i)
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · have hKi0 : ∀ i ∈ s, K i = 0 := fun i hi ↦ by
      have hsq : K i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (K j)).mp hS0.symm i hi
      exact sq_eq_zero_iff.mp hsq
    have hXi0 : ∀ i ∈ s, X i =ᵐ[μ] 0 := fun i hi ↦ by
      rw [← eOrliczPsiNorm_eq_zero_iff zero_lt_two (hX i hi)]
      exact le_antisymm (by simpa only [hKi0 i hi, ENNReal.ofReal_zero] using hnorm i hi) bot_le
    have hsum0 : (fun ω ↦ ∑ i ∈ s, X i ω) =ᵐ[μ] 0 := by
      have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 0 :=
        (ae_ball_iff s.countable_toSet).mpr hXi0
      filter_upwards [hall] with ω hω
      simp only [Pi.zero_apply]
      exact Finset.sum_eq_zero hω
    rw [eOrliczPsiNorm_congr_ae hsum0, eOrliczPsiNorm_zero zero_lt_two]
    exact bot_le
  · have hsum_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ :=
      Finset.aestronglyMeasurable_fun_sum s hX
    have htail : ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
          2 * Real.exp (-t ^ 2 / Real.sqrt (12 * S) ^ 2) := fun t ht ↦ by
      rw [Real.sq_sqrt (by positivity)]
      exact h_indep.measureReal_abs_sum_ge_le_of_eOrliczPsiNorm_two hX hmean hK hnorm ht
    have hle := eOrliczPsiNorm_two_le_of_tail hsum_meas zero_lt_two
      (Real.sqrt_pos.mpr (by positivity)) htail
    refine hle.trans_eq ?_
    congr 1
    rw [← Real.sqrt_mul (by positivity)]
    have h36 : 12 * S * (1 + 2) = 6 ^ 2 * S := by ring
    rw [h36, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **Real $\psi_2$-norm stability of independent mean-zero sums**: for independent mean-zero
a.e.\ strongly measurable variables $X_i \in L^{\psi_2}(\mu)$ on a finite set $s$, the sum
$\sum_{i \in s} X_i$ belongs to $L^{\psi_2}(\mu)$ with
`psiOrliczNorm 2 (fun ω ↦ ∑ i ∈ s, X i ω) μ ≤ 6 * Real.sqrt (∑ i ∈ s, psiOrliczNorm 2 (X i) μ ^ 2)`.
-/
theorem iIndepFun.psiOrliczNorm_two_sum_le {ι : Type*}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (hmem : ∀ i ∈ s, MemOrliczPsi 2 (X i) μ) :
    MemOrliczPsi 2 (fun ω ↦ ∑ i ∈ s, X i ω) μ ∧
      psiOrliczNorm 2 (fun ω ↦ ∑ i ∈ s, X i ω) μ ≤
        6 * Real.sqrt (∑ i ∈ s, psiOrliczNorm 2 (X i) μ ^ 2) := by
  have hle := h_indep.eOrliczPsiNorm_two_sum_le hX hmean
    (fun i _ ↦ psiOrliczNorm_nonneg 2 (X i) μ)
    (fun i hi ↦ by rw [psiOrliczNorm_def, ENNReal.ofReal_toReal (hmem i hi)])
  refine ⟨memOrliczPsi_iff_lt_top.mpr (hle.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [psiOrliczNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end OrliczHoeffding

/-! ### 4. Sharpness and non-vacuity witnesses -/

section Witnesses

/-- **Sharpness of the zero-mean hypothesis in the $\psi_2$-to-MGF bridge**: on every probability
space, the constant random variable $1$ has finite $\psi_2$-norm $(\log 2)^{-1/2}$, yet does not
satisfy `HasSubgaussianMGF (fun _ ↦ 1) c μ` for any variance proxy $c \ge 0$. -/
theorem not_hasSubgaussianMGF_const_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : ℝ≥0) :
    ¬ HasSubgaussianMGF (fun _ ↦ (1 : ℝ)) c μ := by
  intro h
  set t : ℝ := 1 / ((c : ℝ) + 1)
  have ht_pos : 0 < t := div_pos zero_lt_one (by positivity)
  have hmgf : mgf (fun _ ↦ (1 : ℝ)) μ t = Real.exp t := by
    rw [mgf]
    simp only [mul_one, integral_const, probReal_univ, one_smul]
  have hle := h.mgf_le t
  rw [hmgf, Real.exp_le_exp] at hle
  have hdiv : 1 ≤ (c : ℝ) * t / 2 := by
    have : t * 1 ≤ t * ((c : ℝ) * t / 2) := by linarith
    exact le_of_mul_le_mul_left this ht_pos
  have hct : (c : ℝ) * t < 1 := by
    dsimp only [t]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

/-- **Nontrivial two-coordinate Rademacher witness on `Fin 2 → Bool`**: under the uniform product
probability measure $P$ on `Fin 2 → Bool`, the independent Rademacher signs
$X_i(\omega) = \pm 1$ are measurable, mean zero, and belong to $L^{\psi_2}(P)$ with exact norm
$(\log 2)^{-1/2}$; they simultaneously instantiate the $\psi_2$-to-MGF bridge and the general
sub-Gaussian Hoeffding inequality on a non-degenerate tail event of exact probability $1 / 2$. -/
theorem exists_nontrivial_orliczHoeffding_rademacher_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → (Fin 2 → Bool) → ℝ),
      iIndepFun X P ∧
      (∀ i, Measurable (X i) ∧ ∫ ω, X i ω ∂P = 0 ∧ MemOrliczPsi 2 (X i) P ∧
        psiOrliczNorm 2 (X i) P = 1 / Real.sqrt (Real.log 2)) ∧
      (∀ i, HasSubgaussianMGF (X i) (6 * NNReal.mk ((1 / Real.sqrt (Real.log 2)) ^ 2)
        (sq_nonneg _)) P) ∧
      (∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |∑ i : Fin 2, X i ω|} ≤
          2 * Real.exp (-t ^ 2 / (12 * ∑ i : Fin 2, psiOrliczNorm 2 (X i) P ^ 2))) ∧
      P.real {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} = 1 / 2 := by
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [h12, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ ν)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ r (ω i)
  have hr_meas : Measurable r := measurable_of_countable r
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hr_meas.comp (measurable_pi_apply i)
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ ν) (X := fun _ ↦ r) fun _ ↦ hr_meas.aemeasurable
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    change ∫ ω, r (ω i) ∂P = 0
    have hint_eq : ∫ ω, r (ω i) ∂P = ∫ y, r y ∂ν :=
      integral_comp_eval (μ := fun _ : Fin 2 ↦ ν) hr_meas.aestronglyMeasurable
    rw [hint_eq]
    have hft : Integrable r (Measure.dirac true) := integrable_dirac (by simp)
    have hff : Integrable r (Measure.dirac false) := integrable_dirac (by simp)
    dsimp only [ν]
    rw [integral_add_measure (hft.smul_measure (h12 ▸ ENNReal.ofReal_ne_top))
        (hff.smul_measure (h12 ▸ ENNReal.ofReal_ne_top)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, h12,
      ENNReal.toReal_ofReal (by norm_num)]
    simp [r]
  have habs_one : ∀ i ω, |X i ω| = 1 := fun i ω ↦ by
    cases h : ω i <;> simp [X, r, h]
  have henorm : ∀ i, eOrliczPsiNorm 2 (X i) P = ENNReal.ofReal (1 / Real.sqrt (Real.log 2)) :=
    fun i ↦ by
      rw [← eOrliczPsiNorm_abs, show (fun ω ↦ |X i ω|) = fun _ ↦ (1 : ℝ) from funext (habs_one i),
        eOrliczPsiNorm_const zero_lt_two, abs_one, Real.sqrt_eq_rpow]
  have hmem : ∀ i, MemOrliczPsi 2 (X i) P := fun i ↦ by
    rw [memOrliczPsi_iff, henorm i]
    exact ENNReal.ofReal_ne_top
  have hnorm : ∀ i, psiOrliczNorm 2 (X i) P = 1 / Real.sqrt (Real.log 2) := fun i ↦ by
    rw [psiOrliczNorm_def, henorm i, ENNReal.toReal_ofReal (by positivity)]
  have hsg : ∀ i,
      HasSubgaussianMGF (X i) (6 * NNReal.mk ((1 / Real.sqrt (Real.log 2)) ^ 2) (sq_nonneg _))
        P :=
    fun i ↦ by
      have h := hasSubgaussianMGF_of_memOrliczPsi_two (hX_meas i).aestronglyMeasurable
        (hmean i) (hmem i)
      simpa only [hnorm i] using h
  have hhoeff : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |∑ i : Fin 2, X i ω|} ≤
        2 * Real.exp (-t ^ 2 / (12 * ∑ i : Fin 2, psiOrliczNorm 2 (X i) P ^ 2)) := fun t ht ↦
    h_indep.measureReal_abs_sum_ge_le_of_psiOrliczNorm (s := Finset.univ)
      (fun i _ ↦ (hX_meas i).aestronglyMeasurable) (fun i _ ↦ hmean i) (fun i _ ↦ hmem i) ht
  have htail_half : P.real {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} = 1 / 2 := by
    have hset : {ω : Fin 2 → Bool | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} =
        Set.pi Set.univ (fun _ : Fin 2 ↦ ({true} : Set Bool)) ∪
          Set.pi Set.univ (fun _ : Fin 2 ↦ ({false} : Set Bool)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Set.mem_union, Set.mem_univ_pi,
        Set.mem_singleton_iff, X, r]
      cases h0 : ω 0 <;> cases h1 : ω 1
      · refine ⟨fun _ ↦ Or.inr fun i ↦ ?_, fun _ ↦ by norm_num⟩
        fin_cases i <;> assumption
      · constructor
        · intro h; norm_num at h
        · rintro (h | h)
          · exact absurd (h 0) (by simp [h0])
          · exact absurd (h 1) (by simp [h1])
      · constructor
        · intro h; norm_num at h
        · rintro (h | h)
          · exact absurd (h 1) (by simp [h1])
          · exact absurd (h 0) (by simp [h0])
      · refine ⟨fun _ ↦ Or.inl fun i ↦ ?_, fun _ ↦ by norm_num⟩
        fin_cases i <;> assumption
    have hdisj : Disjoint (Set.pi Set.univ (fun _ : Fin 2 ↦ ({true} : Set Bool)))
        (Set.pi Set.univ (fun _ : Fin 2 ↦ ({false} : Set Bool))) := by
      rw [Set.disjoint_left]
      intro ω ht hf
      have h0t := ht 0 (Set.mem_univ 0)
      have h0f := hf 0 (Set.mem_univ 0)
      simp only [Set.mem_singleton_iff] at h0t h0f
      exact absurd (h0t.symm.trans h0f) (by decide)
    have hm1 : MeasurableSet (Set.pi Set.univ (fun _ : Fin 2 ↦ ({false} : Set Bool))) :=
      MeasurableSet.univ_pi fun _ ↦ MeasurableSet.singleton _
    have hνt : ν {true} = 1 / 2 := by
      simp [ν, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    have hνf : ν {false} = 1 / 2 := by
      simp [ν, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
    rw [hset, measureReal_def, measure_union hdisj hm1]
    simp only [P, Measure.pi_pi, Fin.prod_univ_two, hνt, hνf, h12]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  exact ⟨P, hP_prob, X, h_indep, fun i ↦ ⟨hX_meas i, hmean i, hmem i, hnorm i⟩,
    hsg, hhoeff, htail_half⟩

end Witnesses

end ProbabilityTheory

end
