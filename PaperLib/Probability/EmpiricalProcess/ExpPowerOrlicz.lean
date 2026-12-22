module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Exponential-Power Orlicz Norms and $L^q$ Rademacher Symmetrization--Contraction

Reusable empirical process infrastructure connecting exponential-power Orlicz norms
($\psi_p(t) = \exp(t^p) - 1$) with sub-Gaussian tail and Gamma-moment bridges, $L^q$ ($q \ge 1$)
Giné--Zinn symmetrization, convex Ledoux--Talagrand contraction, continuous probability-mixture
invariance, and shifted bounded-below logarithm reduction.

## Main declarations

- `ProbabilityTheory.expPowerYoung`, `ProbabilityTheory.orliczPsiNorm`,
  `ProbabilityTheory.isYoungFunction_expPowerYoung`,
  `ProbabilityTheory.orliczPsiNorm_eq_sInf`,
  `ProbabilityTheory.eLuxemburgNorm_expPowerYoung_two_le_of_tail`,
  `ProbabilityTheory.orliczPsiNorm_two_le_of_tail`,
  `ProbabilityTheory.eLpNorm_le_mul_eLuxemburgNorm_expPowerYoung_two`,
  `ProbabilityTheory.rpow_integral_norm_rpow_le_mul_orliczPsiNorm_two`.
- `ProbabilityTheory.absEmpiricalRademacherMoment`,
  `ProbabilityTheory.probabilityMixtureClass`, `ProbabilityTheory.shiftedLogProfile`,
  `ProbabilityTheory.integral_empiricalSupDiscrepancy_rpow_le`,
  `ProbabilityTheory.rpow_integral_empiricalSupDiscrepancy_rpow_le`,
  `ProbabilityTheory.expect_convex_sup'_sum_rademacher_lipschitz_le`,
  `ProbabilityTheory.absEmpiricalRademacherMoment_comp_lipschitz_le`,
  `ProbabilityTheory.absEmpiricalRademacherMoment_convexHull`,
  `ProbabilityTheory.absEmpiricalRademacherMoment_probabilityMixtureClass`,
  `ProbabilityTheory.empiricalSupDiscrepancy_log_eq_shiftedLogProfile`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Exponential-Power Young Functions and $\psi_p$-Orlicz Norms -/

section ExpPowerOrlicz

/-- Exponential-power Orlicz profile $\psi_p(t) = \exp(t^p) - 1$ on $\mathbb{R}_{\ge 0}$. -/
def expPowerYoung (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((t : ℝ) ^ p) - 1)

/-- Definitional expansion of `expPowerYoung`. -/
lemma expPowerYoung_def (p : ℝ) :
    expPowerYoung p = fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp ((t : ℝ) ^ p) - 1) := rfl

/-- Pointwise evaluation of `expPowerYoung`. -/
@[simp, grind =] theorem expPowerYoung_apply (p : ℝ) (t : ℝ≥0) :
    expPowerYoung p t = ENNReal.ofReal (Real.exp ((t : ℝ) ^ p) - 1) := rfl

/-- At $p = 1$, `expPowerYoung 1` coincides with `MeasureTheory.expYoung`. -/
@[simp] theorem expPowerYoung_one : expPowerYoung 1 = MeasureTheory.expYoung := by
  ext t; simp [expPowerYoung_apply, MeasureTheory.expYoung_apply]

/-- At $t = 0$, `expPowerYoung p 0 = 0` for every $p > 0$. -/
theorem expPowerYoung_zero {p : ℝ} (hp : 0 < p) : expPowerYoung p 0 = 0 := by
  simp [expPowerYoung_apply, Real.zero_rpow hp.ne']

/-- For every $p \ge 1$, `expPowerYoung p` is a Young function on $\mathbb{R}_{\ge 0}$. -/
theorem isYoungFunction_expPowerYoung {p : ℝ} (hp : 1 ≤ p) :
    MeasureTheory.IsYoungFunction (expPowerYoung p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [MeasureTheory.isYoungFunction_iff]
  refine ⟨expPowerYoung_zero hp0, ?_, fun x ↦ ?_,
    ⟨⟨1, zero_lt_one, by simp [expPowerYoung_apply, ENNReal.ofReal_lt_top]⟩,
      ⟨1, by simp [expPowerYoung_apply, Real.one_lt_exp_iff.2 zero_lt_one]⟩⟩⟩
  · intro a b t₁ t₂ ht
    have ht' : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
    have hrpow := (convexOn_rpow hp).2 (mem_Ici.2 a.coe_nonneg) (mem_Ici.2 b.coe_nonneg)
      t₁.coe_nonneg t₂.coe_nonneg ht'
    have hexp := convexOn_exp.2 (mem_univ ((a : ℝ) ^ p)) (mem_univ ((b : ℝ) ^ p))
      t₁.coe_nonneg t₂.coe_nonneg ht'
    simp only [smul_eq_mul] at hrpow hexp
    have hmono : Real.exp (((t₁ * a + t₂ * b : ℝ≥0) : ℝ) ^ p) ≤
        Real.exp ((t₁ : ℝ) * (a : ℝ) ^ p + (t₂ : ℝ) * (b : ℝ) ^ p) :=
      Real.exp_le_exp.2 (by simpa [NNReal.coe_add, NNReal.coe_mul] using hrpow)
    have hsub : Real.exp (((t₁ * a + t₂ * b : ℝ≥0) : ℝ) ^ p) - 1 ≤
        (t₁ : ℝ) * (Real.exp ((a : ℝ) ^ p) - 1) + (t₂ : ℝ) * (Real.exp ((b : ℝ) ^ p) - 1) := by
      linarith
    have ha0 : 0 ≤ Real.exp ((a : ℝ) ^ p) - 1 :=
      sub_nonneg.2 (Real.one_le_exp (Real.rpow_nonneg a.coe_nonneg p))
    have hb0 : 0 ≤ Real.exp ((b : ℝ) ^ p) - 1 :=
      sub_nonneg.2 (Real.one_le_exp (Real.rpow_nonneg b.coe_nonneg p))
    simp only [expPowerYoung_apply]
    exact (ENNReal.ofReal_le_ofReal hsub).trans_eq (by
      rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg ha0) (mul_nonneg t₂.coe_nonneg hb0),
        ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal])
  · exact (ENNReal.continuous_ofReal.comp
      ((Real.continuous_exp.comp
        ((NNReal.continuous_coe.rpow_const fun _ ↦ Or.inr hp0.le))).sub
          continuous_const)).continuousWithinAt

variable {Ω E E₁ E₂ : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- Real-valued $\psi_p$-Orlicz norm $\|X\|_{\psi_p, \mu}$ defined via `eLuxemburgNorm`. -/
def orliczPsiNorm (p : ℝ) (X : Ω → E) (μ : Measure Ω) : ℝ :=
  (MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ).toReal

/-- Definitional expansion of `orliczPsiNorm`. -/
lemma orliczPsiNorm_def (p : ℝ) (X : Ω → E) (μ : Measure Ω) :
    orliczPsiNorm p X μ = (MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ).toReal := rfl

/-- `orliczPsiNorm p X μ` is unconditionally nonnegative. -/
theorem orliczPsiNorm_nonneg (p : ℝ) (X : Ω → E) (μ : Measure Ω) :
    0 ≤ orliczPsiNorm p X μ := ENNReal.toReal_nonneg

/-- For $p > 0$, `orliczPsiNorm p 0 μ = 0`. -/
@[simp] theorem orliczPsiNorm_zero {p : ℝ} (hp : 0 < p) (μ : Measure Ω) :
    orliczPsiNorm p (0 : Ω → E) μ = 0 := by
  simp [orliczPsiNorm_def, MeasureTheory.eLuxemburgNorm_zero_of_map_zero (expPowerYoung_zero hp)]

/-- Scalar homogeneity of `orliczPsiNorm` for $p > 0$. -/
theorem orliczPsiNorm_const_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    orliczPsiNorm p (c • X) μ = |c| * orliczPsiNorm p X μ := by
  rw [orliczPsiNorm_def, orliczPsiNorm_def,
    MeasureTheory.eLuxemburgNorm_const_smul_of_map_zero (expPowerYoung_zero hp) c X μ,
    ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Almost-everywhere monotonicity of `orliczPsiNorm` for $p \ge 1$ under finite dominating norm. -/
theorem orliczPsiNorm_mono_ae {p : ℝ} (hp : 1 ≤ p) {X : Ω → E₁} {Y : Ω → E₂} {μ : Measure Ω}
    (hXY : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ ‖Y ω‖)
    (hY : MeasureTheory.eLuxemburgNorm (expPowerYoung p) Y μ ≠ ∞) :
    orliczPsiNorm p X μ ≤ orliczPsiNorm p Y μ :=
  ENNReal.toReal_mono hY <|
    MeasureTheory.eLuxemburgNorm_mono_ae (isYoungFunction_expPowerYoung hp).monotone
      (hXY.mono fun _ h ↦ h)

/-- Exact bridge between `orliczPsiNorm` and the classical real infimum over admissible scales. -/
theorem orliczPsiNorm_eq_sInf (p : ℝ) (X : Ω → E) (μ : Measure Ω) :
    orliczPsiNorm p X μ =
      sInf {c : ℝ | 0 < c ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp ((‖X ω‖ / c) ^ p) - 1) ∂μ ≤ 1} := by
  let S : Set ℝ :=
    {c : ℝ | 0 < c ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp ((‖X ω‖ / c) ^ p) - 1) ∂μ ≤ 1}
  change orliczPsiNorm p X μ = sInf S
  have hmem_iff : ∀ c : ℝ≥0, (c : ℝ) ∈ S ↔ 0 < c ∧ ∫⁻ ω, expPowerYoung p (‖X ω‖₊ / c) ∂μ ≤ 1 := by
    intro c
    simp only [S, mem_ofPred_eq, NNReal.coe_pos, expPowerYoung_apply, NNReal.coe_div, coe_nnNorm]
  rcases S.eq_empty_or_nonempty with hS | ⟨c₀, hc₀⟩
  · rw [hS, Real.sInf_empty, orliczPsiNorm_def, MeasureTheory.eLuxemburgNorm_def]
    have htop : (⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ ω, expPowerYoung p (‖X ω‖₊ / c) ∂μ ≤ 1),
        (c : ℝ≥0∞)) = ∞ := by
      rw [iInf_eq_top]; intro c; rw [iInf_eq_top]; intro hc; rw [iInf_eq_top]; intro hint
      have : (c : ℝ) ∈ S := (hmem_iff c).2 ⟨hc, hint⟩
      rw [hS] at this; exact this.elim
    rw [htop, ENNReal.toReal_top]
  · have hbdd : BddBelow S := ⟨0, fun c hc ↦ hc.1.le⟩
    have hle_c : ∀ {c : ℝ}, c ∈ S →
        MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≤ (Real.toNNReal c : ℝ≥0∞) := by
      intro c hc
      have hmem : (Real.toNNReal c : ℝ) ∈ S := by rwa [Real.coe_toNNReal c hc.1.le]
      rw [MeasureTheory.eLuxemburgNorm_def]
      exact iInf₂_le_of_le (Real.toNNReal c) (Real.toNNReal_pos.2 hc.1)
        (iInf_le _ ((hmem_iff _).1 hmem).2)
    have hlt_top : MeasureTheory.eLuxemburgNorm (expPowerYoung p) X μ ≠ ∞ :=
      ((hle_c hc₀).trans_lt ENNReal.coe_lt_top).ne
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨c₀, hc₀⟩ fun c hc ↦ ?_
      rw [orliczPsiNorm_def]
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top (hle_c hc)).trans_eq
        (by rw [ENNReal.coe_toReal, Real.coe_toNNReal c hc.1.le])
    · rw [orliczPsiNorm_def, ← ENNReal.ofReal_le_iff_le_toReal hlt_top,
        MeasureTheory.eLuxemburgNorm_def]
      refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
      exact (ENNReal.ofReal_le_ofReal (csInf_le hbdd ((hmem_iff c).2 ⟨hc, hint⟩))).trans_eq
        ENNReal.ofReal_coe_nnreal

private lemma integrableOn_Ioi_two_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (2 * a * t) * Real.exp (-(a * t ^ 2))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (2 * a * t) * Real.exp (-(a * t ^ 2)) = 1 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -Real.exp (-(a * x ^ 2)))
      ((2 * a * t) * Real.exp (-(a * t ^ 2))) t := fun t ↦
    (((hasDerivAt_pow 2 t).const_mul a).neg.exp.neg).congr_deriv (by norm_num; ring)
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (2 * a * t) * Real.exp (-(a * t ^ 2)) :=
    fun t ht ↦ mul_nonneg (by positivity [mem_Ioi.1 ht]) (Real.exp_nonneg _)
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-(a * x ^ 2))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop ha (tendsto_pow_atTop (by decide)))).neg
  have hint : IntegrableOn (fun t : ℝ ↦ (2 * a * t) * Real.exp (-(a * t ^ 2))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg
      (((Real.continuous_exp.comp
        ((continuous_const.mul (continuous_pow 2)).neg)).neg).continuousWithinAt)
      (fun t _ ↦ hderiv t) hnn htend
  exact ⟨hint, by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint htend⟩

/-- **Sub-Gaussian tail to extended $\psi_2$-Orlicz norm**: a tail bound
$\mu(\|X\| \ge t) \le K \exp(-(t/s)^2)$ ($K, s > 0$) implies
$\|X\|_{\psi_2, \mu}^{\mathrm{ext}} \le \sqrt{1 + K}\, s$. -/
theorem eLuxemburgNorm_expPowerYoung_two_le_of_tail {X : Ω → E} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) {K s : ℝ} (hK : 0 < K) (hs : 0 < s)
    (htail : ∀ t : ℝ, 0 ≤ t →
      μ {ω | t ≤ ‖X ω‖} ≤ ENNReal.ofReal (K * Real.exp (-((t / s) ^ 2)))) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≤
      ENNReal.ofReal (√(1 + K) * s) := by
  have hc_pos : 0 < √(1 + K) * s := mul_pos (Real.sqrt_pos.2 (by linarith)) hs
  set c : ℝ≥0 := Real.toNNReal (√(1 + K) * s)
  have hc_coe : (c : ℝ) = √(1 + K) * s := Real.coe_toNNReal _ hc_pos.le
  have hc_nn_pos : 0 < c := Real.toNNReal_pos.2 hc_pos
  have hc_sq : (c : ℝ) ^ 2 = (1 + K) * s ^ 2 := by
    rw [hc_coe, mul_pow, Real.sq_sqrt (by linarith)]
  rw [← hc_coe, ENNReal.ofReal_coe_nnreal]
  rw [MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung (by norm_num)) hX
    hc_nn_pos]
  let g : ℝ → ℝ := fun t ↦ (2 * t / (c : ℝ) ^ 2) * Real.exp ((t / (c : ℝ)) ^ 2)
  have hg_cont : Continuous g :=
    ((continuous_const.mul continuous_id |>.div_const _).mul
      (Real.continuous_exp.comp ((continuous_id.div_const _).pow 2)))
  have hg_int : ∀ u > 0, IntervalIntegrable g volume 0 u := fun u _ ↦
    hg_cont.intervalIntegrable 0 u
  have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have : 0 < t := mem_Ioi.1 ht
      dsimp only [g]; positivity
  have hftc : ∀ u : ℝ, ∫ t in (0 : ℝ)..u, g t = Real.exp ((u / (c : ℝ)) ^ 2) - 1 := fun u ↦ by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun y : ℝ ↦ Real.exp ((y / (c : ℝ)) ^ 2)) (g x) x := fun x _ ↦
      ((((hasDerivAt_id x).div_const (c : ℝ)).pow 2).exp).congr_deriv (by
        dsimp only [g]; norm_num; ring)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable 0 u)
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul μ (f := fun ω ↦ ‖X ω‖)
    (ae_of_all _ fun ω ↦ norm_nonneg (X ω)) hX.norm.aemeasurable hg_int hg_nn
  have hlhs : ∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..‖X ω‖, g t) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [hftc, expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.rpow_two]
  rw [hlhs, hlc]
  set a : ℝ := K / (c : ℝ) ^ 2
  have ha_pos : 0 < a := div_pos hK (sq_pos_of_pos (NNReal.coe_pos.2 hc_nn_pos))
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      μ {ω | t ≤ ‖X ω‖} * ENNReal.ofReal (g t) ≤
        ENNReal.ofReal ((2 * a * t) * Real.exp (-(a * t ^ 2))) := fun t ht ↦ by
    have ht0 : 0 ≤ t := (mem_Ioi.1 ht).le
    have hmul : μ {ω | t ≤ ‖X ω‖} * ENNReal.ofReal (g t) ≤
        ENNReal.ofReal (K * Real.exp (-((t / s) ^ 2))) * ENNReal.ofReal (g t) :=
      mul_le_mul_of_nonneg_right (htail t ht0) zero_le
    refine hmul.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [g, a]
    have hcs : (t / (c : ℝ)) ^ 2 - (t / s) ^ 2 = -(K / (c : ℝ) ^ 2 * t ^ 2) := by
      have hc0 : (c : ℝ) ≠ 0 := (NNReal.coe_pos.2 hc_nn_pos).ne'
      have hs0 : s ≠ 0 := hs.ne'
      rw [div_pow, div_pow, hc_sq]
      have h1K : (1 + K) ≠ 0 := by linarith
      field_simp [hc0, hs0, h1K]; ring
    calc K * Real.exp (-((t / s) ^ 2)) * ((2 * t / (c : ℝ) ^ 2) * Real.exp ((t / (c : ℝ)) ^ 2))
        = (2 * (K / (c : ℝ) ^ 2) * t) *
            (Real.exp (-((t / s) ^ 2)) * Real.exp ((t / (c : ℝ)) ^ 2)) := by ring
      _ = (2 * (K / (c : ℝ) ^ 2) * t) * Real.exp ((t / (c : ℝ)) ^ 2 - (t / s) ^ 2) := by
            rw [← Real.exp_add]; congr 2; ring
      _ = (2 * (K / (c : ℝ) ^ 2) * t) * Real.exp (-(K / (c : ℝ) ^ 2 * t ^ 2)) := by rw [hcs]
  refine (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)).trans ?_
  obtain ⟨hint_pos, hval_pos⟩ := integrableOn_Ioi_two_mul_exp_neg_sq ha_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pos
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (by positivity [mem_Ioi.1 ht]) (Real.exp_nonneg _)),
    hval_pos, ENNReal.ofReal_one]

/-- Real-valued sub-Gaussian tail to $\psi_2$-Orlicz norm bound. -/
theorem orliczPsiNorm_two_le_of_tail {X : Ω → E} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) {K s : ℝ} (hK : 0 < K) (hs : 0 < s)
    (htail : ∀ t : ℝ, 0 ≤ t →
      μ {ω | t ≤ ‖X ω‖} ≤ ENNReal.ofReal (K * Real.exp (-((t / s) ^ 2)))) :
    orliczPsiNorm 2 X μ ≤ √(1 + K) * s := by
  rw [orliczPsiNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLuxemburgNorm_expPowerYoung_two_le_of_tail hX hK hs htail)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

private lemma exp_neg_div_sq_integrand_eq {c q t : ℝ} (hc : 0 < c) (ht0 : 0 < t) :
    c⁻¹ * ((2 * (c⁻¹ * t)) * (Real.exp (-((c⁻¹ * t) ^ 2)) * ((c⁻¹ * t) ^ 2) ^ (q / 2 - 1))) =
      (2 / c ^ q) * (Real.exp (-((t / c) ^ 2)) * t ^ (q - 1)) := by
  have htc : 0 < t / c := div_pos ht0 hc
  have hpow : ((c⁻¹ * t) ^ 2) ^ (q / 2 - 1) = (t / c) ^ (q - 2) := by
    rw [inv_mul_eq_div, ← Real.rpow_two, ← Real.rpow_mul htc.le]; congr 1; ring
  rw [hpow, Real.div_rpow ht0.le hc.le]
  have ht_eq : t * t ^ (q - 2) = t ^ (q - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]; congr 1; ring
  have hc_eq : c ^ (q - 2) * c ^ (2 : ℝ) = c ^ q := by
    rw [← Real.rpow_add hc]; congr 1; ring
  have hc_pow : c ^ (q - 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  simp only [inv_mul_eq_div]
  calc (2 * (t / c) * (Real.exp (-((t / c) ^ 2)) * (t ^ (q - 2) / c ^ (q - 2)))) / c
      = 2 / (c ^ (q - 2) * c ^ (2 : ℝ)) *
          (Real.exp (-((t / c) ^ 2)) * (t * t ^ (q - 2))) := by
            rw [Real.rpow_two]; field_simp [hc.ne', hc_pow]
    _ = 2 / c ^ q * (Real.exp (-((t / c) ^ 2)) * t ^ (q - 1)) := by rw [ht_eq, hc_eq]

private lemma lintegral_Ioi_exp_neg_div_sq_mul_rpow {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((t / c) ^ 2)) * t ^ (q - 1)) =
      ENNReal.ofReal (c ^ q / 2 * Real.Gamma (q / 2)) := by
  have hgam : Real.Gamma (q / 2) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (q / 2 - 1) := Real.Gamma_eq_integral (by positivity)
  have hint_gam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (q / 2 - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity)
  have hsub1 : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (q / 2 - 1) =
      ∫ y in Ioi (0 : ℝ), (2 * y) * (Real.exp (-(y ^ 2)) * (y ^ 2) ^ (q / 2 - 1)) := by
    rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [Real.rpow_two, smul_eq_mul]
    have h2 : (2 : ℝ) * y ^ ((2 : ℝ) - 1) = 2 * y := by norm_num
    rw [h2]
  have hcomp := integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ (2 * y) * (Real.exp (-(y ^ 2)) * (y ^ 2) ^ (q / 2 - 1))) 0 (inv_pos.2 hc)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
  have hsub2 : ∫ y in Ioi (0 : ℝ), (2 * y) * (Real.exp (-(y ^ 2)) * (y ^ 2) ^ (q / 2 - 1)) =
      (2 / c ^ q) * ∫ t in Ioi (0 : ℝ), Real.exp (-((t / c) ^ 2)) * t ^ (q - 1) := by
    have h1 : ∫ y in Ioi (0 : ℝ), (2 * y) * (Real.exp (-(y ^ 2)) * (y ^ 2) ^ (q / 2 - 1)) =
        c⁻¹ * ∫ t in Ioi (0 : ℝ),
          (2 * (c⁻¹ * t)) * (Real.exp (-((c⁻¹ * t) ^ 2)) * ((c⁻¹ * t) ^ 2) ^ (q / 2 - 1)) := by
      rw [hcomp, inv_mul_cancel_left₀ hc.ne']
    rw [h1, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      exp_neg_div_sq_integrand_eq hc (mem_Ioi.1 ht)
  have hint_val : ∫ t in Ioi (0 : ℝ), Real.exp (-((t / c) ^ 2)) * t ^ (q - 1) =
      c ^ q / 2 * Real.Gamma (q / 2) := by
    have hpos : 0 < c ^ q := Real.rpow_pos_of_pos hc q
    rw [hgam, hsub1, hsub2]
    field_simp [hpos.ne']
  have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-((t / c) ^ 2)) * t ^ (q - 1)) (Ioi 0) := by
    have h1 : IntegrableOn
        (fun y : ℝ ↦ (2 * y) * (Real.exp (-(y ^ 2)) * (y ^ 2) ^ (q / 2 - 1))) (Ioi 0) := by
      have hsq := (integrableOn_Ioi_comp_rpow_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ (q / 2 - 1)) two_ne_zero).2 hint_gam
      refine hsq.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      dsimp only
      have h2 : (2 : ℝ) * y ^ ((2 : ℝ) - 1) = 2 * y := by norm_num
      rw [abs_of_pos zero_lt_two, smul_eq_mul, h2, Real.rpow_two]
    have h2 : IntegrableOn
        (fun t : ℝ ↦ (2 * (c⁻¹ * t)) *
          (Real.exp (-((c⁻¹ * t) ^ 2)) * ((c⁻¹ * t) ^ 2) ^ (q / 2 - 1))) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun y : ℝ ↦ (2 * y) * (Real.exp (-(y ^ 2)) * (y ^ 2) ^ (q / 2 - 1)))
        0 (inv_pos.2 hc)).2 (by simpa [mul_zero] using h1)
    have h3 : IntegrableOn (fun t : ℝ ↦ (2 / c ^ q) *
        (Real.exp (-((t / c) ^ 2)) * t ^ (q - 1))) (Ioi 0) :=
      IntegrableOn.congr_fun (h2.const_mul c⁻¹)
        (fun t ht ↦ exp_neg_div_sq_integrand_eq hc (mem_Ioi.1 ht)) measurableSet_Ioi
    have hfac : (2 / c ^ q) ≠ 0 := div_ne_zero two_ne_zero (Real.rpow_pos_of_pos hc q).ne'
    exact IntegrableOn.congr_fun (h3.const_mul (2 / c ^ q)⁻¹)
      (fun t _ ↦ inv_mul_cancel_left₀ hfac _) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (mem_Ioi.1 ht).le _)), hint_val]

/-- **Extended $\psi_2$-Orlicz to $L^q$ Gamma-moment bound**: on a probability space, for every
$q > 0$, $\|X\|_{L^q(\mu)}^{\mathrm{ext}} \le 2^{1/q} \Gamma(q/2 + 1)^{1/q}
\|X\|_{\psi_2, \mu}^{\mathrm{ext}}$. -/
theorem eLpNorm_le_mul_eLuxemburgNorm_expPowerYoung_two {X : Ω → E} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) {q : ℝ} (hq : 0 < q) :
    eLpNorm X (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (2 ^ (1 / q) * Real.Gamma (q / 2 + 1) ^ (1 / q)) *
        MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ := by
  have hY2 : MeasureTheory.IsYoungFunction (expPowerYoung 2) :=
    isYoungFunction_expPowerYoung (by norm_num)
  have hC_pos : 0 < 2 ^ (1 / q) * Real.Gamma (q / 2 + 1) ^ (1 / q) :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _)
  rcases eq_or_ne (MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']; exact le_top
  rcases eq_or_ne (MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ) 0 with h0 | hpos
  · have hae : ∀ᵐ ω ∂μ, ‖X ω‖ = 0 := (MeasureTheory.eLuxemburgNorm_eq_zero_iff hY2 hX).1 h0
    rw [h0, mul_zero, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hX,
      ENNReal.toReal_ofReal hq.le, eLpNorm']
    have hae0 : (fun ω ↦ ‖X ω‖ₑ ^ q) =ᵐ[μ] fun _ ↦ 0 := hae.mono fun ω hω ↦ by
      dsimp only
      rw [eNorm_eq_nnNorm, show ‖X ω‖₊ = 0 from NNReal.eq (by simpa using hω), ENNReal.coe_zero,
        ENNReal.zero_rpow_of_pos hq]
    rw [lintegral_congr_ae hae0, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
  lift MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ to ℝ≥0 using hfin with c hc
  have hc_pos : 0 < c := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hpos)
  have hc_r : (0 : ℝ) < c := NNReal.coe_pos.2 hc_pos
  have hint1 : ∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂μ ≤ 1 :=
    (MeasureTheory.eLuxemburgNorm_le_coe_iff hY2 hX hc_pos).1 hc.symm.le
  have hint_exp : ∫⁻ ω, ENNReal.ofReal (Real.exp ((‖X ω‖ / (c : ℝ)) ^ 2)) ∂μ ≤ 2 := by
    have hadd : (∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂μ) + ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ =
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((‖X ω‖ / (c : ℝ)) ^ 2)) ∂μ := by
      rw [← lintegral_add_right _ measurable_const]
      refine lintegral_congr fun ω ↦ ?_
      have hge1 : 1 ≤ Real.exp ((‖X ω‖ / (c : ℝ)) ^ 2) := Real.one_le_exp (sq_nonneg _)
      rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.rpow_two, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (sub_nonneg.2 hge1) zero_le_one, sub_add_cancel]
    have h1 : (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) = 1 := by simp
    rw [← hadd, h1]
    exact (add_le_add_left hint1 1).trans_eq one_add_one_eq_two
  have htail : ∀ t : ℝ, 0 ≤ t →
      μ {ω | t ≤ ‖X ω‖} ≤ ENNReal.ofReal (2 * Real.exp (-((t / (c : ℝ)) ^ 2))) := fun t ht ↦ by
    have hmeas : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp ((‖X ω‖ / (c : ℝ)) ^ 2))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (Real.measurable_exp.comp_aemeasurable ((hX.norm.aemeasurable.div_const _).pow_const 2))
    have hsub : {ω | t ≤ ‖X ω‖} ⊆
        {ω | ENNReal.ofReal (Real.exp ((t / (c : ℝ)) ^ 2)) ≤
          ENNReal.ofReal (Real.exp ((‖X ω‖ / (c : ℝ)) ^ 2))} := fun ω hω ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (pow_le_pow_left₀ (div_nonneg ht hc_r.le)
        (div_le_div_of_nonneg_right hω hc_r.le) 2))
    have hmk := (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      ((mul_meas_ge_le_lintegral₀ hmeas _).trans hint_exp)
    have hexp_pos : 0 < Real.exp ((t / (c : ℝ)) ^ 2) := Real.exp_pos _
    rw [mul_comm] at hmk
    rw [ENNReal.ofReal_mul zero_le_two, Real.exp_neg, ENNReal.ofReal_inv_of_pos hexp_pos,
      mul_comm (ENNReal.ofReal 2), ENNReal.ofReal_ofNat]
    rw [← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hexp_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)] at hmk
    exact hmk.trans_eq (by rw [ENNReal.div_eq_inv_mul])
  have hmom : ∫⁻ ω, ‖X ω‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal (2 * Real.Gamma (q / 2 + 1) * (c : ℝ) ^ q) := by
    have heq : ∫⁻ ω, ‖X ω‖ₑ ^ q ∂μ = ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ q) ∂μ := by
      refine lintegral_congr fun ω ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
    rw [heq, lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ fun ω ↦ norm_nonneg (X ω))
      hX.norm.aemeasurable hq]
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        μ {ω | t ≤ ‖X ω‖} * ENNReal.ofReal (t ^ (q - 1)) ≤
          ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (-((t / (c : ℝ)) ^ 2)) * t ^ (q - 1)) := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.1 ht
      refine (mul_le_mul_of_nonneg_right (htail t ht0.le) zero_le).trans_eq ?_
      rw [ENNReal.ofReal_mul zero_le_two, mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left
      ((setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)).trans_eq
        (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioi_exp_neg_div_sq_mul_rpow hc_r hq])) zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hgam1 : Real.Gamma (q / 2 + 1) = (q / 2) * Real.Gamma (q / 2) :=
      Real.Gamma_add_one (by positivity)
    rw [hgam1]; ring
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hX,
    ENNReal.toReal_ofReal hq.le, eLpNorm']
  have hgam_pos : 0 < Real.Gamma (q / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  refine (ENNReal.rpow_le_rpow hmom (by positivity : (0 : ℝ) ≤ 1 / q)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hc_r.le q),
    Real.mul_rpow zero_le_two hgam_pos.le,
    ← Real.rpow_mul hc_r.le, mul_one_div_cancel hq.ne', Real.rpow_one,
    ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_coe_nnreal]

/-- Real-valued $\psi_2$-Orlicz to $L^q$ Gamma-moment bound on a probability space:
whenever $\|X\|_{\psi_2, \mu}^{\mathrm{ext}} < \infty$, $X \in L^q(\mu)$ and
$(\int \|X\|^q\,d\mu)^{1/q} \le 2^{1/q} \Gamma(q/2 + 1)^{1/q} \|X\|_{\psi_2, \mu}$ for $q > 0$. -/
theorem rpow_integral_norm_rpow_le_mul_orliczPsiNorm_two {X : Ω → E} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) {q : ℝ} (hq : 0 < q)
    (hfin : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) X μ ≠ ∞) :
    MemLp X (ENNReal.ofReal q) μ ∧
      (∫ ω, ‖X ω‖ ^ q ∂μ) ^ (1 / q) ≤
        2 ^ (1 / q) * Real.Gamma (q / 2 + 1) ^ (1 / q) * orliczPsiNorm 2 X μ := by
  have hbound := eLpNorm_le_mul_eLuxemburgNorm_expPowerYoung_two hX hq
  have hlt : eLpNorm X (ENNReal.ofReal q) μ < ∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hfin))
  have hmem : MemLp X (ENNReal.ofReal q) μ := memLp_iff_eLpNorm_of_isFiniteMeasure.2 hlt
  refine ⟨hmem, ?_⟩
  have heq_lint : ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ q) ∂μ = ∫⁻ ω, ‖X ω‖ₑ ^ q ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  have hlint_lt : ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ q) ∂μ < ∞ := by
    rw [heq_lint]
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hX,
      ENNReal.toReal_ofReal hq.le, eLpNorm'] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / q)).1 hlt
  have hint : Integrable (fun ω ↦ ‖X ω‖ ^ q) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hX.norm.aemeasurable.pow_const q).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (norm_nonneg _) q)).1 hlint_lt.ne
  have hreal : (∫ ω, ‖X ω‖ ^ q ∂μ) ^ (1 / q) = (eLpNorm X (ENNReal.ofReal q) μ).toReal := by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hX,
      ENNReal.toReal_ofReal hq.le, eLpNorm', ← ENNReal.toReal_rpow]
    congr 1
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) q),
      ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (norm_nonneg _) q), heq_lint]
  rw [hreal, orliczPsiNorm_def]
  have hC_nn : 0 ≤ 2 ^ (1 / q) * Real.Gamma (q / 2 + 1) ^ (1 / q) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_nonneg (Real.Gamma_pos_of_pos (by positivity)).le _)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbound).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn])

end ExpPowerOrlicz

/-! ### 2. $L^q$ Symmetrization, Contraction, Mixture Invariance, and Shifted-Log Reduction -/

section LqSymmetrizationContraction

private abbrev rPair {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) (v : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i

private lemma abs_rPair_le_of_bdd {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) {v : κ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) : |rPair ε v| ≤ C := by
  rcases isEmpty_or_nonempty κ with _ | _
  · simpa [rPair, Fintype.card_eq_zero] using hC
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  rw [rPair, abs_mul, abs_of_pos (inv_pos.2 hp)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_congr rfl fun i _ ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]).trans_le
      (Finset.sum_le_sum fun i _ ↦ hv i))) (inv_nonneg.2 hp.le)).trans_eq (by simp [hp.ne'])

private lemma bddAbove_abs_rPair {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) (ε : κ → ℤˣ) :
    BddAbove ((fun f : α → ℝ ↦ |rPair ε (f ∘ x)|) '' ℱ) := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact abs_rPair_le_of_bdd ε (le_max_right C 0) fun i ↦ (hC f hf i).trans (le_max_left C 0)

private lemma univ_pi_units_eq {κ : Type*} [Fintype κ] (d₁ d₂ : DecidableEq κ) :
    @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₂ _ _) := by
  ext; simp

/-- $q$-th absolute empirical Rademacher moment
$\widehat{\mathfrak{M}}_{q, x}^{\mathrm{abs}}(\mathcal{F})$. -/
def absEmpiricalRademacherMoment {α κ : Type*} [Fintype κ] (q : ℝ) (ℱ : Set (α → ℝ))
    (x : κ → α) : ℝ :=
  let _ := Classical.decEq κ
  𝔼 ε : κ → ℤˣ,
    (sSup ((fun f : α → ℝ ↦
      |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ)) ^ q

/-- Definitional expansion of `absEmpiricalRademacherMoment`. -/
lemma absEmpiricalRademacherMoment_def {α κ : Type*} [Fintype κ] (q : ℝ) (ℱ : Set (α → ℝ))
    (x : κ → α) :
    let _ := Classical.decEq κ
    absEmpiricalRademacherMoment q ℱ x =
      𝔼 ε : κ → ℤˣ,
        (sSup ((fun f : α → ℝ ↦
          |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ)) ^ q := rfl

private lemma absEmpRadMom_eq {α κ : Type*} [Fintype κ] [DecidableEq κ] (q : ℝ)
    (ℱ : Set (α → ℝ)) (x : κ → α) :
    absEmpiricalRademacherMoment q ℱ x =
      𝔼 ε : κ → ℤˣ, (sSup ((fun f : α → ℝ ↦ |rPair ε (f ∘ x)|) '' ℱ)) ^ q := by
  rw [absEmpiricalRademacherMoment_def, univ_pi_units_eq (Classical.decEq κ) ‹DecidableEq κ›]; rfl

/-- At $q = 1$, `absEmpiricalRademacherMoment 1` equals `absEmpiricalRademacherComplexity`. -/
@[simp] theorem absEmpiricalRademacherMoment_one {α κ : Type*} [Fintype κ]
    (ℱ : Set (α → ℝ)) (x : κ → α) :
    absEmpiricalRademacherMoment 1 ℱ x = absEmpiricalRademacherComplexity ℱ x := by
  simp only [absEmpiricalRademacherMoment_def, absEmpiricalRademacherComplexity_def, Real.rpow_one]

/-- For $q > 0$, `absEmpiricalRademacherMoment q ∅ x = 0`. -/
@[simp] theorem absEmpiricalRademacherMoment_empty {α κ : Type*} [Fintype κ]
    {q : ℝ} (hq : 0 < q) (x : κ → α) :
    absEmpiricalRademacherMoment q (∅ : Set (α → ℝ)) x = 0 := by
  let _ := Classical.decEq κ
  simp [absEmpRadMom_eq, Real.zero_rpow hq.ne']

/-- `absEmpiricalRademacherMoment q ℱ x` is unconditionally nonnegative. -/
theorem absEmpiricalRademacherMoment_nonneg {α κ : Type*} [Fintype κ] (q : ℝ)
    (ℱ : Set (α → ℝ)) (x : κ → α) : 0 ≤ absEmpiricalRademacherMoment q ℱ x := by
  let _ := Classical.decEq κ
  rw [absEmpRadMom_eq]
  exact Finset.expect_nonneg fun _ _ ↦
    Real.rpow_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) q

/-- Monotonicity of `absEmpiricalRademacherMoment` in $\mathcal{F} \subseteq \mathcal{G}$
for $q \ge 0$. -/
theorem absEmpiricalRademacherMoment_mono {α κ : Type*} [Fintype κ] {q : ℝ} (hq : 0 ≤ q)
    {ℱ 𝒢 : Set (α → ℝ)} {x : κ → α} (hsub : ℱ ⊆ 𝒢)
    (hbdd : ∃ C, ∀ g ∈ 𝒢, ∀ i : κ, |g (x i)| ≤ C) :
    absEmpiricalRademacherMoment q ℱ x ≤ absEmpiricalRademacherMoment q 𝒢 x := by
  let _ := Classical.decEq κ
  rw [absEmpRadMom_eq, absEmpRadMom_eq]
  refine Finset.expect_le_expect fun ε _ ↦ Real.rpow_le_rpow
    (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) ?_ hq
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp only [image_empty, Real.sSup_empty]
    exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  · exact csSup_le_csSup (bddAbove_abs_rPair hbdd ε) (hℱ.image _) (image_mono hsub)

/-- Upper bound on `absEmpiricalRademacherMoment` for pointwise bounded classes ($q \ge 0$). -/
theorem absEmpiricalRademacherMoment_le_of_bdd {α κ : Type*} [Fintype κ] {q M : ℝ}
    (hq : 0 ≤ q) (hM : 0 ≤ M) {ℱ : Set (α → ℝ)} {x : κ → α}
    (hbdd : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ M) :
    absEmpiricalRademacherMoment q ℱ x ≤ M ^ q := by
  let _ := Classical.decEq κ
  rw [absEmpRadMom_eq]
  refine Finset.expect_le (s := Finset.univ) Finset.univ_nonempty fun ε _ ↦
    Real.rpow_le_rpow (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) ?_ hq
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simpa using hM
  · exact csSup_le (hℱ.image _) (by
      rintro _ ⟨f, hf, rfl⟩; exact abs_rPair_le_of_bdd ε hM (fun i ↦ hbdd f hf i))

/-- Borel measurability of `absEmpiricalRademacherMoment q ℱ` for countable measurable classes. -/
theorem measurable_absEmpiricalRademacherMoment {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (q : ℝ) {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f) :
    Measurable (absEmpiricalRademacherMoment q ℱ : (κ → α) → ℝ) := by
  let _ := Classical.decEq κ
  have hfn : (absEmpiricalRademacherMoment q ℱ : (κ → α) → ℝ) = fun x ↦
      (∑ ε : κ → ℤˣ, (sSup ((fun f : α → ℝ ↦ |rPair ε (f ∘ x)|) '' ℱ)) ^ q) /
        (Fintype.card (κ → ℤˣ) : ℝ) :=
    funext fun x ↦ by rw [absEmpRadMom_eq, Fintype.expect_eq_sum_div_card]
  rw [hfn]
  refine (Finset.measurable_sum _ fun ε _ ↦ ?_).div_const _
  exact (Measurable.sSup hcount fun f hf ↦ continuous_abs.measurable.comp (measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul ((hm f hf).comp (measurable_pi_apply i))))).pow_const q

/-- Product integrability of `absEmpiricalRademacherMoment q ℱ` for countable bounded classes. -/
theorem integrable_absEmpiricalRademacherMoment_of_bdd {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] {q M : ℝ} (hq : 0 ≤ q) (hM : 0 ≤ M)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    Integrable (absEmpiricalRademacherMoment q ℱ) (Measure.pi fun _ : κ ↦ P) :=
  (integrable_const (M ^ q)).mono'
    (measurable_absEmpiricalRademacherMoment q hcount hm).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (absEmpiricalRademacherMoment_nonneg q ℱ x)).trans_le
      (absEmpiricalRademacherMoment_le_of_bdd hq hM fun f hf i ↦ hbdd f hf (x i)))

private def swapCoord {α κ : Type*} (ε : κ → ℤˣ) (p : (κ → α) × (κ → α)) :
    (κ → α) × (κ → α) :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private lemma mp_swapCoord {α κ : Type*} [MeasurableSpace α] [Fintype κ] (P : Measure α)
    [IsProbabilityMeasure P] (ε : κ → ℤˣ) : MeasurePreserving (swapCoord (α := α) ε)
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P))
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α κ
  let f (i : κ) : α × α → α × α := if ε i = 1 then id else Prod.swap
  have mp_f : ∀ i : κ, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : ε i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α κ (fun _ ↦ P) (fun _ ↦ P)
  rw [← show (e1 ∘ (fun (z : κ → α × α) i ↦ f i (z i)) ∘ e1.symm) = swapCoord ε by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, f, swapCoord, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma add_rpow_le_two_rpow_mul {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have hmid := (convexOn_rpow hq).2 (mem_Ici.2 ha) (mem_Ici.2 hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hmul := mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg zero_le_two q)
  have hl : 2 ^ q * (1 / 2 * a + 1 / 2 * b) ^ q = (a + b) ^ q := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring
  have hr : 2 ^ q * (1 / 2 * a ^ q + 1 / 2 * b ^ q) = 2 ^ (q - 1) * (a ^ q + b ^ q) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  linarith

private lemma measurable_sup'_finset {β ι : Type*} [MeasurableSpace β] (S : Finset ι)
    (hS : S.Nonempty) (g : ι → β → ℝ) (hg : ∀ j ∈ S, Measurable (g j)) :
    Measurable (fun x ↦ S.sup' hS fun j ↦ g j x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma abs_empExp_le {α κ : Type*} [Fintype κ] (x : κ → α) (f : α → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ i : κ, |f (x i)| ≤ M) : |empiricalExpectation x f| ≤ M := by
  have heq : empiricalExpectation x f = rPair (fun _ ↦ 1) (f ∘ x) := by
    simp [empiricalExpectation_def, rPair]
  rw [heq]; exact abs_rPair_le_of_bdd _ hM hf

private lemma integral_empiricalSupDiscrepancy_finset_rpow_le {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {q M : ℝ} (hq : 1 ≤ q)
    (hM : 0 ≤ M) {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty) (hm : ∀ f ∈ ℱ, Measurable f)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    ∫ x : κ → α, (empiricalSupDiscrepancy P (ℱ : Set (α → ℝ)) x) ^ q ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 ^ q * ∫ x : κ → α,
        absEmpiricalRademacherMoment q (ℱ : Set (α → ℝ)) x ∂Measure.pi (fun _ : κ ↦ P) := by
  let _ := Classical.decEq κ
  let μ : Measure (κ → α) := Measure.pi (fun _ : κ ↦ P)
  have hq0 : 0 ≤ q := by linarith
  have hi : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦ Integrable.of_bound
    (hm f hf).aestronglyMeasurable M
    (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbdd f hf a))
  let diffSup (p : (κ → α) × (κ → α)) : ℝ :=
    ℱ.sup' hℱ fun f ↦ |empiricalExpectation p.1 f - empiricalExpectation p.2 f|
  have hdiff_nn : ∀ p, 0 ≤ diffSup p := fun p ↦ by
    obtain ⟨f₀, hf₀⟩ := hℱ
    exact (abs_nonneg _).trans (Finset.le_sup' (fun f ↦ |empiricalExpectation p.1 f -
      empiricalExpectation p.2 f|) hf₀)
  have hdiff_le : ∀ p, diffSup p ≤ 2 * M := fun p ↦ Finset.sup'_le hℱ _ fun f hf ↦ by
    have h1 := abs_empExp_le p.1 f hM (fun i ↦ hbdd f hf _)
    have h2 := abs_empExp_le p.2 f hM (fun i ↦ hbdd f hf _)
    linarith [abs_sub (empiricalExpectation p.1 f) (empiricalExpectation p.2 f)]
  have hdiff_meas : Measurable diffSup := measurable_sup'_finset ℱ hℱ _ fun f hf ↦
    continuous_abs.measurable.comp
      (((measurable_empiricalExpectation (hm f hf)).comp measurable_fst).sub
        ((measurable_empiricalExpectation (hm f hf)).comp measurable_snd))
  have hdiff_int : Integrable diffSup (μ.prod μ) :=
    Integrable.of_bound hdiff_meas.aestronglyMeasurable (2 * M)
      (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (hdiff_nn p)).trans_le (hdiff_le p))
  have hdiffq_int : Integrable (fun p ↦ diffSup p ^ q) (μ.prod μ) :=
    Integrable.of_bound (hdiff_meas.pow_const q).aestronglyMeasurable ((2 * M) ^ q)
      (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (Real.rpow_nonneg (hdiff_nn p) q)).trans_le
        (Real.rpow_le_rpow (hdiff_nn p) (hdiff_le p) hq0))
  have hedisc_int : Integrable (fun x ↦ (empiricalSupDiscrepancy P (ℱ : Set (α → ℝ)) x) ^ q) μ := by
    have hmeas : Measurable (fun x : κ → α ↦ empiricalSupDiscrepancy P (ℱ : Set (α → ℝ)) x) :=
      measurable_empiricalSupDiscrepancy P ℱ.finite_toSet.countable hm
    refine Integrable.of_bound (hmeas.pow_const q).aestronglyMeasurable ((2 * M) ^ q)
      (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ empiricalSupDiscrepancy P (ℱ : Set (α → ℝ)) x :=
      empiricalSupDiscrepancy_nonneg P (ℱ : Set (α → ℝ)) x
    have hle : empiricalSupDiscrepancy P (ℱ : Set (α → ℝ)) x ≤ 2 * M :=
      empiricalSupDiscrepancy_le_of_osc P hi (B := 2 * M) (by positivity)
        (fun f hf a b ↦ by linarith [abs_sub (f a) (f b), hbdd f hf a, hbdd f hf b]) x
    exact (Real.norm_of_nonneg (Real.rpow_nonneg hnn q)).trans_le (Real.rpow_le_rpow hnn hle hq0)
  have hdesym : ∫ x, (empiricalSupDiscrepancy P (ℱ : Set (α → ℝ)) x) ^ q ∂μ ≤
      ∫ p, diffSup p ^ q ∂(μ.prod μ) := by
    refine (integral_mono_ae hedisc_int hdiffq_int.integral_prod_left ?_).trans_eq
      (integral_prod (fun p ↦ diffSup p ^ q) hdiffq_int).symm
    filter_upwards [hdiff_int.prod_right_ae, hdiffq_int.prod_right_ae] with x hx1 hxq
    have hpt_le : empiricalSupDiscrepancy P (ℱ : Set (α → ℝ)) x ≤ ∫ x', diffSup (x, x') ∂μ := by
      rw [empiricalSupDiscrepancy_coe_finset_eq_sup' P hℱ]
      refine Finset.sup'_le hℱ _ fun f hf ↦ ?_
      have hemp_f : Integrable (fun x' : κ → α ↦ empiricalExpectation x' f) μ :=
        integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
          (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) (hi f hf)
      have heq : empiricalExpectation x f - ∫ a, f a ∂P =
          ∫ x', (empiricalExpectation x f - empiricalExpectation x' f) ∂μ := by
        have hconst : empiricalExpectation x f = ∫ _ : κ → α, empiricalExpectation x f ∂μ := by simp
        rw [integral_sub (integrable_const _) hemp_f, ← hconst,
          integral_empiricalExpectation_pi (κ := κ) (hi f hf)]
      rw [heq]
      exact abs_integral_le_integral_abs.trans
        (integral_mono ((integrable_const _).sub hemp_f).abs hx1 fun x' ↦
          Finset.le_sup' (fun g ↦ |empiricalExpectation x g - empiricalExpectation x' g|) hf)
    have hjen := (convexOn_rpow hq).map_integral_le
      (continuous_rpow_const hq0).continuousOn isClosed_Ici
      (ae_of_all _ fun x' ↦ mem_Ici.2 (hdiff_nn (x, x'))) hx1 hxq
    exact (Real.rpow_le_rpow (empiricalSupDiscrepancy_nonneg P _ x) hpt_le hq0).trans hjen
  let radTerm (ε : κ → ℤˣ) (x : κ → α) : ℝ := ℱ.sup' hℱ fun f ↦ |rPair ε (f ∘ x)|
  have hrad_nn : ∀ ε x, 0 ≤ radTerm ε x := fun ε x ↦ by
    obtain ⟨f₀, hf₀⟩ := hℱ
    exact (abs_nonneg _).trans (Finset.le_sup' (fun f ↦ |rPair ε (f ∘ x)|) hf₀)
  have hradq_int : ∀ ε, Integrable (fun x ↦ radTerm ε x ^ q) μ := fun ε ↦ by
    have hmeas : Measurable (radTerm ε) := measurable_sup'_finset ℱ hℱ _ fun f hf ↦
      continuous_abs.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul ((hm f hf).comp (measurable_pi_apply i))))
    exact Integrable.of_bound (hmeas.pow_const q).aestronglyMeasurable (M ^ q)
      (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (Real.rpow_nonneg (hrad_nn ε x) q)).trans_le
        (Real.rpow_le_rpow (hrad_nn ε x) (Finset.sup'_le hℱ _ fun f hf ↦
          abs_rPair_le_of_bdd ε hM (fun i ↦ hbdd f hf _)) hq0))
  have hswap : ∀ ε : κ → ℤˣ, ∫ p, diffSup p ^ q ∂(μ.prod μ) ≤
      2 ^ q * ∫ x, radTerm ε x ^ q ∂μ := fun ε ↦ by
    have hmp := mp_swapCoord P ε
    have hi1 := (hradq_int ε).comp_fst μ
    have hi2 := (hradq_int ε).comp_snd μ
    have heq_mp :
        ∫ p, diffSup p ^ q ∂(μ.prod μ) = ∫ p, diffSup (swapCoord ε p) ^ q ∂(μ.prod μ) := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable (hdiff_meas.pow_const q).aestronglyMeasurable
    rw [heq_mp]
    have hpt : ∀ p : (κ → α) × (κ → α),
        diffSup (swapCoord ε p) ^ q ≤ 2 ^ (q - 1) * (radTerm ε p.1 ^ q + radTerm ε p.2 ^ q) := by
      intro p
      have h1 : diffSup (swapCoord ε p) ≤ radTerm ε p.1 + radTerm ε p.2 := by
        refine Finset.sup'_le hℱ _ fun f hf ↦ ?_
        have hdiff_eq : empiricalExpectation (swapCoord ε p).1 f -
            empiricalExpectation (swapCoord ε p).2 f = rPair ε (f ∘ p.1) - rPair ε (f ∘ p.2) := by
          rw [empiricalExpectation_def, empiricalExpectation_def]
          simp only [rPair, Function.comp_apply, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [swapCoord, h]
        rw [hdiff_eq]
        exact (abs_sub _ _).trans (add_le_add (Finset.le_sup' (fun g ↦ |rPair ε (g ∘ p.1)|) hf)
          (Finset.le_sup' (fun g ↦ |rPair ε (g ∘ p.2)|) hf))
      exact (Real.rpow_le_rpow (hdiff_nn _) h1 hq0).trans
        (add_rpow_le_two_rpow_mul hq (hrad_nn ε p.1) (hrad_nn ε p.2))
    have hint_lhs : Integrable (fun p ↦ diffSup (swapCoord ε p) ^ q) (μ.prod μ) :=
      (integrable_map_measure (hdiff_meas.pow_const q).aestronglyMeasurable
        hmp.measurable.aemeasurable).1 (by rwa [hmp.map_eq])
    refine (integral_mono hint_lhs ((hi1.add hi2).const_mul (2 ^ (q - 1))) hpt).trans_eq ?_
    rw [integral_const_mul, integral_add' hi1 hi2, integral_prod _ hi1, integral_prod_symm _ hi2]
    simp only [integral_const, probReal_univ, one_smul, Real.rpow_sub zero_lt_two, Real.rpow_one]
    ring
  have havg := Finset.le_expect Finset.univ_nonempty fun ε (_ : ε ∈ Finset.univ) ↦ hswap ε
  rw [← Finset.mul_expect] at havg
  have hexp_int : (𝔼 ε : κ → ℤˣ, ∫ x, radTerm ε x ^ q ∂μ) =
      ∫ x, absEmpiricalRademacherMoment q (ℱ : Set (α → ℝ)) x ∂μ := by
    rw [Fintype.expect_eq_sum_div_card, ← integral_finsetSum _ fun ε _ ↦ hradq_int ε,
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [absEmpRadMom_eq, Fintype.expect_eq_sum_div_card]
    congr 1; refine Finset.sum_congr rfl fun ε _ ↦ ?_
    dsimp only [radTerm]; rw [Finset.sup'_eq_csSup_image]
  exact hdesym.trans (havg.trans_eq (by rw [hexp_int]))

/-- **$L^q$ Giné--Zinn symmetrization** ($q$-th moment form) for countable bounded classes
($q \ge 1$). -/
theorem integral_empiricalSupDiscrepancy_rpow_le {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {q M : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    ∫ x : κ → α, (empiricalSupDiscrepancy P ℱ x) ^ q ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 ^ q * ∫ x : κ → α,
        absEmpiricalRademacherMoment q ℱ x ∂Measure.pi (fun _ : κ ↦ P) := by
  have hq0 : 0 < q := by linarith
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow hq0.ne', absEmpiricalRademacherMoment_empty hq0]
  let _ := Classical.propDecidable
  obtain ⟨g, rfl⟩ := hcount.exists_eq_range hne
  let μ : Measure (κ → α) := Measure.pi (fun _ : κ ↦ P)
  have hint_rad := integrable_absEmpiricalRademacherMoment_of_bdd (κ := κ) P hq0.le hM
    (countable_range g) hm hbdd
  have hint_f : ∀ f ∈ range g, Integrable f P := fun f hf ↦ Integrable.of_bound
    (hm f hf).aestronglyMeasurable M
    (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbdd f hf a))
  let S (n : ℕ) : Finset (α → ℝ) := (Finset.range (n + 1)).image g
  have hS_ne : ∀ n, (S n).Nonempty := fun _ ↦ Finset.Nonempty.image Finset.nonempty_range_add_one g
  have hS_sub : ∀ n, (S n : Set (α → ℝ)) ⊆ range g := fun _ _ hf ↦
    let ⟨k, _, hk⟩ := Finset.mem_image.1 hf; hk ▸ mem_range_self k
  have hstep : ∀ n : ℕ, ∫ x, (empiricalSupDiscrepancy P (S n : Set (α → ℝ)) x) ^ q ∂μ ≤
      2 ^ q * ∫ x, absEmpiricalRademacherMoment q (range g) x ∂μ := fun n ↦ by
    have h1 := integral_empiricalSupDiscrepancy_finset_rpow_le (κ := κ) P hq hM (hS_ne n)
      (fun f hf ↦ hm f (hS_sub n hf)) (fun f hf ↦ hbdd f (hS_sub n hf))
    have h2 : ∫ x, absEmpiricalRademacherMoment q (S n : Set (α → ℝ)) x ∂μ ≤
        ∫ x, absEmpiricalRademacherMoment q (range g) x ∂μ :=
      integral_mono (integrable_absEmpiricalRademacherMoment_of_bdd (κ := κ) P hq0.le hM
          (S n).finite_toSet.countable (fun f hf ↦ hm f (hS_sub n hf))
          (fun f hf ↦ hbdd f (hS_sub n hf))) hint_rad
        fun x ↦ absEmpiricalRademacherMoment_mono hq0.le (hS_sub n)
          ⟨M, fun f hf i ↦ hbdd f hf (x i)⟩
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two q))
  have htend : Tendsto (fun n : ℕ ↦ ∫ x, (empiricalSupDiscrepancy P (S n : Set (α → ℝ)) x) ^ q ∂μ)
      atTop (𝓝 (∫ x, (empiricalSupDiscrepancy P (range g) x) ^ q ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ q)
      (fun n ↦ ((measurable_empiricalSupDiscrepancy P (S n).finite_toSet.countable
        (fun f hf ↦ hm f (hS_sub n hf))).pow_const q).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · have hnn := empiricalSupDiscrepancy_nonneg P (S n : Set (α → ℝ)) x
      have hle := empiricalSupDiscrepancy_le_of_osc P (fun f hf ↦ hint_f f (hS_sub n hf))
        (B := 2 * M) (by positivity) (fun f hf a b ↦ by
          linarith [abs_sub (f a) (f b), hbdd f (hS_sub n hf) a, hbdd f (hS_sub n hf) b]) x
      exact (Real.norm_of_nonneg (Real.rpow_nonneg hnn q)).trans_le
        (Real.rpow_le_rpow hnn hle hq0.le)
    · have hbase : Tendsto (fun n : ℕ ↦ empiricalSupDiscrepancy P (S n : Set (α → ℝ)) x) atTop
          (𝓝 (empiricalSupDiscrepancy P (range g) x)) := by
        have heq_fn : (fun n : ℕ ↦ empiricalSupDiscrepancy P (S n : Set (α → ℝ)) x) = fun n ↦
            (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
              |empiricalExpectation x (g k) - ∫ a, g k a ∂P| := funext fun n ↦ by
          rw [empiricalSupDiscrepancy_coe_finset_eq_sup' P (hS_ne n), Finset.sup'_image]; rfl
        rw [heq_fn, empiricalSupDiscrepancy_def, ← range_comp]
        refine tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono _
          (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
          ⟨by rintro _ ⟨n, rfl⟩
              exact Finset.sup'_le _ _ fun k _ ↦ le_csSup ⟨2 * M, fun _ ⟨m, hm'⟩ ↦ hm' ▸
                abs_empiricalExpectation_sub_integral_le_of_osc P (hint_f (g m) (mem_range_self m))
                  (fun a b ↦ by
                    linarith [abs_sub (g m a) (g m b), hbdd (g m) (mem_range_self m) a,
                      hbdd (g m) (mem_range_self m) b]) x⟩ ⟨k, rfl⟩,
           fun _ hb ↦ csSup_le (range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸
             (Finset.le_sup' (fun m ↦ |empiricalExpectation x (g m) - ∫ a, g m a ∂P|)
               (Finset.mem_range.2 (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩
      exact ((continuous_rpow_const hq0.le).tendsto _).comp hbase
  exact le_of_tendsto htend (Eventually.of_forall hstep)

/-- **$L^q$ Giné--Zinn symmetrization** ($L^q$-norm form) for countable bounded classes
($q \ge 1$). -/
theorem rpow_integral_empiricalSupDiscrepancy_rpow_le {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P] {q M : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hm : ∀ f ∈ ℱ, Measurable f)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ M) :
    (∫ x : κ → α, (empiricalSupDiscrepancy P ℱ x) ^ q ∂Measure.pi (fun _ : κ ↦ P)) ^ (1 / q) ≤
      2 * (∫ x : κ → α,
        absEmpiricalRademacherMoment q ℱ x ∂Measure.pi (fun _ : κ ↦ P)) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have h1 := integral_empiricalSupDiscrepancy_rpow_le (κ := κ) P hq hM hcount hm hbdd
  have hnn1 : 0 ≤ ∫ x : κ → α, (empiricalSupDiscrepancy P ℱ x) ^ q ∂Measure.pi (fun _ : κ ↦ P) :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (empiricalSupDiscrepancy_nonneg P ℱ x) q
  have hnn2 : 0 ≤ ∫ x : κ → α, absEmpiricalRademacherMoment q ℱ x ∂Measure.pi (fun _ : κ ↦ P) :=
    integral_nonneg fun x ↦ absEmpiricalRademacherMoment_nonneg q ℱ x
  refine (Real.rpow_le_rpow hnn1 h1 (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two q) hnn2, ← Real.rpow_mul zero_le_two,
    mul_one_div_cancel hq0.ne', Real.rpow_one]

private lemma convex_mono_add_le {Ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ Ψ) (hmono : Monotone Ψ)
    {u₁ u₂ v₁ v₂ : ℝ} (hu1 : u₁ ≤ max v₁ v₂) (hu2 : u₂ ≤ max v₁ v₂) (hsum : u₁ + u₂ ≤ v₁ + v₂) :
    Ψ u₁ + Ψ u₂ ≤ Ψ v₁ + Ψ v₂ := by
  have haux : ∀ {a₁ a₂ b₁ b₂ : ℝ}, b₂ ≤ b₁ → a₁ ≤ b₁ → a₂ ≤ b₁ → a₁ + a₂ ≤ b₁ + b₂ →
      Ψ a₁ + Ψ a₂ ≤ Ψ b₁ + Ψ b₂ := by
    intro a₁ a₂ b₁ b₂ hle ha1 ha2 hs
    by_cases h1 : a₁ ≤ b₂
    · linarith [hmono h1, hmono ha2]
    by_cases h2 : a₂ ≤ b₂
    · linarith [hmono ha1, hmono h2]
    push Not at h1 h2
    have hpos : 0 < b₁ - b₂ := by linarith
    set t : ℝ := (a₁ - b₂) / (b₁ - b₂)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hpos).2 (by linarith))
    have hc1 := hconv.2 (mem_univ b₁) (mem_univ b₂) ht0 ht1 (by ring)
    have hc2 := hconv.2 (mem_univ b₁) (mem_univ b₂) ht1 ht0 (by ring)
    simp only [smul_eq_mul] at hc1 hc2
    have ha1_eq : t * b₁ + (1 - t) * b₂ = a₁ := by dsimp only [t]; field_simp [hpos.ne']; ring
    have ha2_le : a₂ ≤ (1 - t) * b₁ + t * b₂ := by
      have : (1 - t) * b₁ + t * b₂ = b₁ + b₂ - a₁ := by dsimp only [t]; field_simp [hpos.ne']; ring
      linarith
    rw [ha1_eq] at hc1
    linarith [hmono ha2_le]
  rcases le_total v₂ v₁ with hle | hle
  · rw [max_eq_left hle] at hu1 hu2
    exact haux hle hu1 hu2 hsum
  · rw [max_eq_right hle] at hu1 hu2
    linarith [haux hle hu1 hu2 (by linarith)]

private lemma coord_convex_sup' {ι : Type*} {Ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ Ψ)
    (hmono : Monotone Ψ) {S : Finset ι} (hS : S.Nonempty) (a c d : ι → ℝ) (ψ : ℝ → ℝ)
    (hψ : ∀ x y, |ψ x - ψ y| ≤ |x - y|) (hψ0 : ψ 0 = 0) :
    Ψ (S.sup' hS fun u ↦ c u + ψ (a u) + d u) + Ψ (S.sup' hS fun v ↦ c v - ψ (a v) + d v) ≤
      Ψ (S.sup' hS fun u ↦ c u + a u + d u) + Ψ (S.sup' hS fun v ↦ c v - a v + d v) := by
  obtain ⟨u₀, hu₀, hmax1⟩ := S.exists_mem_eq_sup' hS fun u ↦ c u + ψ (a u) + d u
  obtain ⟨v₀, hv₀, hmax2⟩ := S.exists_mem_eq_sup' hS fun v ↦ c v - ψ (a v) + d v
  rw [hmax1, hmax2]
  set A : ℝ := c u₀ + d u₀; set B : ℝ := c v₀ + d v₀; set x : ℝ := a u₀; set y : ℝ := a v₀
  set V₁ : ℝ := S.sup' hS fun u ↦ c u + a u + d u
  set V₂ : ℝ := S.sup' hS fun v ↦ c v - a v + d v
  have hAx : A + x ≤ V₁ := by
    simpa [A, x, add_right_comm] using Finset.le_sup' (fun u ↦ c u + a u + d u) hu₀
  have hBy : B + y ≤ V₁ := by
    simpa [B, y, add_right_comm] using Finset.le_sup' (fun u ↦ c u + a u + d u) hv₀
  have hAmx : A - x ≤ V₂ := by
    have := Finset.le_sup' (fun v ↦ c v - a v + d v) hu₀; dsimp only [A, x, V₂]; linarith
  have hBmy : B - y ≤ V₂ := by
    have := Finset.le_sup' (fun v ↦ c v - a v + d v) hv₀; dsimp only [B, y, V₂]; linarith
  have hψx : |ψ x| ≤ |x| := by simpa [hψ0] using hψ x 0
  have hψy : |ψ y| ≤ |y| := by simpa [hψ0] using hψ y 0
  have hψxy : |ψ x - ψ y| ≤ |x - y| := hψ x y
  have h1 : c u₀ + ψ x + d u₀ ≤ max V₁ V₂ := by
    have hx : ψ x ≤ max x (-x) := (le_abs_self _).trans (hψx.trans_eq abs_eq_max_neg)
    rcases le_max_iff.1 hx with h | h
    · exact (by dsimp only [A] at hAx; linarith : c u₀ + ψ x + d u₀ ≤ V₁).trans (le_max_left _ _)
    · exact (by dsimp only [A] at hAmx; linarith : c u₀ + ψ x + d u₀ ≤ V₂).trans (le_max_right _ _)
  have h2 : c v₀ - ψ y + d v₀ ≤ max V₁ V₂ := by
    have hy : -ψ y ≤ max y (-y) := (neg_le_abs _).trans (hψy.trans_eq abs_eq_max_neg)
    rcases le_max_iff.1 hy with h | h
    · exact (by dsimp only [B] at hBy; linarith : c v₀ - ψ y + d v₀ ≤ V₁).trans (le_max_left _ _)
    · exact (by dsimp only [B] at hBmy; linarith : c v₀ - ψ y + d v₀ ≤ V₂).trans (le_max_right _ _)
  have h3 : (c u₀ + ψ x + d u₀) + (c v₀ - ψ y + d v₀) ≤ V₁ + V₂ := by
    have hxy : ψ x - ψ y ≤ max (x - y) (-(x - y)) :=
      (le_abs_self _).trans (hψxy.trans_eq abs_eq_max_neg)
    rcases le_max_iff.1 hxy with h | h <;> dsimp only [A, B] at hAx hBy hAmx hBmy <;> linarith
  exact convex_mono_add_le hconv hmono h1 h2 h3

private lemma fin_convex_offset_sup' {ι : Type*} (n : ℕ) {Ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ Ψ) (hmono : Monotone Ψ) {S : Finset ι} (hS : S.Nonempty)
    (v : ι → Fin n → ℝ) (c : ι → ℝ) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ j a b, |φ j a - φ j b| ≤ |a - b|) (hφ0 : ∀ j, φ j 0 = 0) :
    (𝔼 ε : Fin n → ℤˣ, Ψ (S.sup' hS fun u ↦ c u + ∑ j, ((ε j : ℤ) : ℝ) * φ j (v u j))) ≤
      𝔼 ε : Fin n → ℤˣ, Ψ (S.sup' hS fun u ↦ c u + ∑ j, ((ε j : ℤ) : ℝ) * v u j) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    let cs (s : ℤˣ) (δ : Fin n → ℤˣ) : Fin (n + 1) → ℤˣ := Fin.cons (α := fun _ ↦ ℤˣ) s δ
    have hsplit : ∀ F : (Fin (n + 1) → ℤˣ) → ℝ,
        (𝔼 ε : Fin (n + 1) → ℤˣ, F ε) =
          (2 : ℝ)⁻¹ * ((𝔼 δ : Fin n → ℤˣ, F (cs 1 δ)) + 𝔼 δ : Fin n → ℤˣ, F (cs (-1) δ)) := by
      intro F
      let e : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) := Fin.consEquiv (fun _ ↦ ℤˣ)
      rw [← Fintype.expect_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl), ← Finset.univ_product_univ,
        Finset.expect_product, Finset.expect_eq_sum_div_card (s := (Finset.univ : Finset ℤˣ)),
        show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide),
        show ({1, -1} : Finset ℤˣ).card = 2 by decide]
      push_cast; simp only [e, Fin.consEquiv_apply, cs]; ring
    have hsum : ∀ (g : ι → Fin (n + 1) → ℝ) s δ u,
        c u + ∑ i : Fin (n + 1), ((cs s δ i : ℤ) : ℝ) * g u i =
          (c u + ((s : ℤ) : ℝ) * g u 0) + ∑ j : Fin n, ((δ j : ℤ) : ℝ) * g u j.succ :=
      fun g s δ u ↦ by rw [Fin.sum_univ_succ]; simp [cs]; ring
    rw [hsplit, hsplit]
    simp_rw [hsum (fun u i ↦ φ i (v u i)), hsum v, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg]
    have hstep := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin n → ℤˣ))) fun δ _ ↦
      coord_convex_sup' hconv hmono hS (fun u ↦ v u 0) c
        (fun u ↦ ∑ j : Fin n, ((δ j : ℤ) : ℝ) * φ j.succ (v u j.succ)) (φ 0) (hφ 0) (hφ0 0)
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib] at hstep
    have ih1 := ih (fun u j ↦ v u j.succ) (fun u ↦ c u + v u 0) (fun j ↦ φ j.succ)
      (fun j ↦ hφ j.succ) (fun j ↦ hφ0 j.succ)
    have ih2 := ih (fun u j ↦ v u j.succ) (fun u ↦ c u - v u 0) (fun j ↦ φ j.succ)
      (fun j ↦ hφ j.succ) (fun j ↦ hφ0 j.succ)
    linarith

/-- **Convex Ledoux--Talagrand contraction**: for any convex nondecreasing $\Psi$ and centered
$1$-Lipschitz maps $(\varphi_i)_{i \in \kappa}$,
$\mathbb{E}_\varepsilon[\Psi(\max_{t \in T} \sum_i \varepsilon_i \varphi_i(t_i))] \le
\mathbb{E}_\varepsilon[\Psi(\max_{t \in T} \sum_i \varepsilon_i t_i)]$. -/
theorem expect_convex_sup'_sum_rademacher_lipschitz_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ Ψ) (hmono : Monotone Ψ)
    {T : Finset (κ → ℝ)} (hT : T.Nonempty) (φ : κ → ℝ → ℝ)
    (hφ : ∀ i a b, |φ i a - φ i b| ≤ |a - b|) (hφ0 : ∀ i, φ i 0 = 0) :
    (𝔼 ε : κ → ℤˣ, Ψ (T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (t i))) ≤
      𝔼 ε : κ → ℤˣ, Ψ (T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i) := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hre : ∀ g : (κ → ℝ) → κ → ℝ,
      (𝔼 ε : κ → ℤˣ, Ψ (T.sup' hT fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * g t i)) =
        𝔼 δ : Fin (Fintype.card κ) → ℤˣ,
          Ψ (T.sup' hT fun t ↦ 0 + ∑ j, ((δ j : ℤ) : ℝ) * g t (e j)) := fun g ↦
    Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun ε ↦ by
      congr 1; refine Finset.sup'_congr hT rfl fun t _ ↦ ?_
      rw [zero_add, ← e.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hre (fun t i ↦ φ i (t i)), hre (fun t ↦ t)]
  exact fin_convex_offset_sup' (Fintype.card κ) hconv hmono hT (fun t j ↦ t (e j)) (fun _ ↦ 0)
    (fun j ↦ φ (e j)) (fun j ↦ hφ (e j)) (fun j ↦ hφ0 (e j))

private lemma convexOn_max_zero_rpow {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ (max z 0) ^ q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
      (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
  exact (Real.rpow_le_rpow (le_max_right _ 0) hmax (by linarith)).trans
    ((convexOn_rpow hq).2 (le_max_right x 0) (le_max_right y 0) ha hb hab)

private lemma expect_sup'_abs_sum_rpow_lipschitz_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Finset (κ → ℝ)} (hT : T.Nonempty) {q L : ℝ} (hq : 1 ≤ q) (hL : 0 ≤ L) (φ : ℝ → ℝ)
    (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (hφ0 : φ 0 = 0) :
    (𝔼 ε : κ → ℤˣ, (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ (t i)|) ^ q) ≤
      2 * L ^ q * 𝔼 ε : κ → ℤˣ, (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|) ^ q := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · have hzero : ∀ x, φ x = 0 := fun x ↦ by
      have := hφ x 0; simp only [hφ0, sub_zero, zero_mul] at this; exact abs_nonpos_iff.1 this
    simp [hzero, Real.zero_rpow hq0.ne']
  let ψ (x : ℝ) : ℝ := L⁻¹ * φ x
  have hψ : ∀ a b, |ψ a - ψ b| ≤ |a - b| := fun a b ↦ by
    dsimp only [ψ]; rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hLpos)]
    exact (inv_mul_le_iff₀ hLpos).2 (hφ a b)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
  have hscale : (𝔼 ε : κ → ℤˣ, (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ (t i)|) ^ q) =
      L ^ q * 𝔼 ε : κ → ℤˣ, (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)|) ^ q := by
    rw [Finset.mul_expect]; refine Finset.expect_congr rfl fun ε _ ↦ ?_
    have hsup : (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ (t i)|) =
        L * T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)| := by
      rw [Finset.mul₀_sup' hLpos.le _ T hT]; refine Finset.sup'_congr hT rfl fun t _ ↦ ?_
      rw [← abs_of_pos hLpos, ← abs_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [ψ]; field_simp [hLpos.ne']
    have hnn_ψ : 0 ≤ T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)| := by
      obtain ⟨t₀, ht₀⟩ := hT
      exact le_trans (abs_nonneg (∑ i, ((ε i : ℤ) : ℝ) * ψ (t₀ i)))
        (Finset.le_sup' (fun t : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)|) ht₀)
    rw [hsup, Real.mul_rpow hLpos.le hnn_ψ]
  have hswap : (𝔼 ε : κ → ℤˣ, (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)|) ^ q) ≤
      2 * 𝔼 ε : κ → ℤˣ, (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|) ^ q := by
    let _ := Classical.decEq (κ → ℝ)
    let T₀ : Finset (κ → ℝ) := insert 0 T
    have hT₀ : T₀.Nonempty := Finset.insert_nonempty 0 T
    let Ψ (z : ℝ) : ℝ := (max z 0) ^ q
    have hΨ_conv : ConvexOn ℝ Set.univ Ψ := convexOn_max_zero_rpow hq
    have hΨ_mono : Monotone Ψ := fun x y hxy ↦
      Real.rpow_le_rpow (le_max_right x 0) (max_le_max_right 0 hxy) hq0.le
    let U (ε : κ → ℤˣ) : ℝ := T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)
    have hU_nn : ∀ ε, 0 ≤ U ε := fun ε ↦
      (show ∑ i, ((ε i : ℤ) : ℝ) * ψ ((0 : κ → ℝ) i) = 0 by simp [hψ0]).symm.trans_le
        (Finset.le_sup' (fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)) (Finset.mem_insert_self 0 T))
    have hlhs : (𝔼 ε : κ → ℤˣ, (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)|) ^ q) ≤
        2 * 𝔼 ε : κ → ℤˣ, Ψ (U ε) := by
      have hpt : ∀ ε, (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)|) ^ q ≤
          Ψ (U ε) + Ψ (U (-ε)) := fun ε ↦ by
        have hle_max : (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)|) ≤
            max (U ε) (U (-ε)) := Finset.sup'_le hT _ fun t ht ↦ abs_le'.2
          ⟨(Finset.le_sup' (fun w ↦ ∑ i, ((ε i : ℤ) : ℝ) * ψ (w i))
              (Finset.mem_insert_of_mem ht)).trans (le_max_left _ _),
           (show -(∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)) = ∑ i, (((-ε) i : ℤ) : ℝ) * ψ (t i) by
             simp [Finset.sum_neg_distrib]).trans_le ((Finset.le_sup'
               (fun w ↦ ∑ i, (((-ε) i : ℤ) : ℝ) * ψ (w i)) (Finset.mem_insert_of_mem ht)).trans
                 (le_max_right _ _))⟩
        have hnn : 0 ≤ T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)| := by
          obtain ⟨t₀, ht₀⟩ := hT
          exact le_trans (abs_nonneg (∑ i, ((ε i : ℤ) : ℝ) * ψ (t₀ i)))
            (Finset.le_sup' (fun t : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * ψ (t i)|) ht₀)
        refine (Real.rpow_le_rpow hnn hle_max hq0.le).trans ?_
        rcases le_total (U ε) (U (-ε)) with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_of_le (Real.rpow_nonneg (le_max_right _ 0) q)
            (by rw [show Ψ (U (-ε)) = (U (-ε)) ^ q by simp [Ψ, max_eq_left (hU_nn (-ε))]])
        · rw [max_eq_left h]
          exact le_add_of_le_of_nonneg
            (by rw [show Ψ (U ε) = (U ε) ^ q by simp [Ψ, max_eq_left (hU_nn ε)]])
            (Real.rpow_nonneg (le_max_right _ 0) q)
      have hneg : (𝔼 ε : κ → ℤˣ, Ψ (U (-ε))) = 𝔼 ε : κ → ℤˣ, Ψ (U ε) :=
        Fintype.expect_equiv (Equiv.neg (κ → ℤˣ)) _ _ fun _ ↦ rfl
      linarith [Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε,
        Finset.univ.expect_add_distrib (fun ε ↦ Ψ (U ε)) (fun ε ↦ Ψ (U (-ε)))]
    have hcontr := expect_convex_sup'_sum_rademacher_lipschitz_le hΨ_conv hΨ_mono hT₀
      (fun _ ↦ ψ) (fun _ ↦ hψ) (fun _ ↦ hψ0)
    have hrhs : (𝔼 ε : κ → ℤˣ, Ψ (T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i)) ≤
        𝔼 ε : κ → ℤˣ, (T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|) ^ q := by
      refine Finset.expect_le_expect fun ε _ ↦ ?_
      have hle : max (T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i) 0 ≤
          T.sup' hT fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i| :=
        max_le (Finset.sup'_le hT₀ _ fun t ht ↦ by
          rcases Finset.mem_insert.1 ht with rfl | htT
          · obtain ⟨t₁, ht₁⟩ := hT
            rw [show (∑ i : κ, ((ε i : ℤ) : ℝ) * (0 : κ → ℝ) i) = 0 by simp]
            exact le_trans (abs_nonneg (∑ i, ((ε i : ℤ) : ℝ) * t₁ i))
              (Finset.le_sup' (fun w : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * w i|) ht₁)
          · exact (le_abs_self _).trans
              (Finset.le_sup' (fun w : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * w i|) htT))
          (by obtain ⟨t₁, ht₁⟩ := hT
              exact le_trans (abs_nonneg (∑ i, ((ε i : ℤ) : ℝ) * t₁ i))
                (Finset.le_sup' (fun w : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * w i|) ht₁))
      exact Real.rpow_le_rpow (le_max_right _ 0) hle hq0.le
    exact hlhs.trans (mul_le_mul_of_nonneg_left (hcontr.trans hrhs) zero_le_two)
  rw [hscale]
  exact (mul_le_mul_of_nonneg_left hswap (Real.rpow_nonneg hLpos.le q)).trans_eq (by ring)

/-- **$L^q$ Ledoux--Talagrand contraction** for `absEmpiricalRademacherMoment` ($q \ge 1$). -/
theorem absEmpiricalRademacherMoment_comp_lipschitz_le {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C)
    {q L : ℝ} (hq : 1 ≤ q) (hL : 0 ≤ L) (φ : ℝ → ℝ)
    (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (hφ0 : φ 0 = 0) :
    absEmpiricalRademacherMoment q ((fun f a ↦ φ (f a)) '' ℱ) x ≤
      2 * L ^ q * absEmpiricalRademacherMoment q ℱ x := by
  have hq0 : 0 < q := by linarith
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp [absEmpiricalRademacherMoment_empty hq0]
  let _ := Classical.decEq κ
  let _ := Classical.decEq (κ → ℝ)
  rw [absEmpRadMom_eq, absEmpRadMom_eq]
  let Φ (f : α → ℝ) (a : α) : ℝ := φ (f a)
  have hnn : 0 ≤ (Fintype.card κ : ℝ)⁻¹ := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : κ → ℤˣ, ∃ f ∈ ℱ,
      (sSup ((fun h : α → ℝ ↦ |rPair ε (h ∘ x)|) '' (Φ '' ℱ))) ^ q - η <
        |rPair ε (Φ f ∘ x)| ^ q := fun ε ↦ by
    set Sε : ℝ := sSup ((fun h : α → ℝ ↦ |rPair ε (h ∘ x)|) '' (Φ '' ℱ))
    have hSε_nn : 0 ≤ Sε := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
    by_cases h0 : Sε = 0
    · obtain ⟨f₀, hf₀⟩ := hℱ
      refine ⟨f₀, hf₀, ?_⟩
      rw [h0, Real.zero_rpow hq0.ne', zero_sub]
      linarith [Real.rpow_nonneg (abs_nonneg (rPair ε (Φ f₀ ∘ x))) q]
    · have hSε_pos : 0 < Sε := lt_of_le_of_ne hSε_nn (Ne.symm h0)
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ q) Sε :=
        (continuous_rpow_const hq0.le).continuousAt
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hcont η hη
      have hlt_base : max (Sε - δ / 2) 0 < Sε := max_lt (by linarith) hSε_pos
      obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hgt⟩ :=
        exists_lt_of_lt_csSup ((hℱ.image Φ).image _) hlt_base
      refine ⟨f, hf, ?_⟩
      have hbdΦ : ∃ C', ∀ h ∈ Φ '' ℱ, ∀ i : κ, |h (x i)| ≤ C' := by
        obtain ⟨C, hC⟩ := hbdd
        refine ⟨L * C, ?_⟩
        rintro _ ⟨g, hg, rfl⟩ i
        have hgi := hφ (g (x i)) 0
        simp only [hφ0, sub_zero] at hgi
        exact hgi.trans (mul_le_mul_of_nonneg_left (hC g hg i) hL)
      have hle : |rPair ε (Φ f ∘ x)| ≤ Sε :=
        le_csSup (bddAbove_abs_rPair hbdΦ ε) (mem_image_of_mem _ (mem_image_of_mem _ hf))
      have hdist : dist (|rPair ε (Φ f ∘ x)|) Sε < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hle)]
        linarith [le_max_left (Sε - δ / 2) 0]
      have hdp := hclose hdist
      rw [Real.dist_eq] at hdp
      linarith [(abs_lt.1 hdp).1]
  choose f hf_mem hf_lt using hex
  let T₀ : Finset (κ → ℝ) := Finset.univ.image fun δ ↦ f δ ∘ x
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
  have hscale_q : ∀ (t : κ → ℝ) (ε : κ → ℤˣ),
      |rPair ε t| ^ q = ((Fintype.card κ : ℝ)⁻¹) ^ q * |∑ i, ((ε i : ℤ) : ℝ) * t i| ^ q :=
    fun t ε ↦ by rw [rPair, abs_mul, abs_of_nonneg hnn, Real.mul_rpow hnn (abs_nonneg _)]
  have hlhs : (𝔼 ε : κ → ℤˣ, (sSup ((fun h : α → ℝ ↦ |rPair ε (h ∘ x)|) '' (Φ '' ℱ))) ^ q) - η ≤
      ((Fintype.card κ : ℝ)⁻¹) ^ q *
        𝔼 ε : κ → ℤˣ, (T₀.sup' hT₀ fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ (t i)|) ^ q := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ (hf_lt ε).le.trans ?_
    rw [hscale_q]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (Finset.le_sup' (fun t : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * φ (t i)|)
        (Finset.mem_image_of_mem (fun δ ↦ f δ ∘ x) (Finset.mem_univ ε))) hq0.le)
      (Real.rpow_nonneg hnn q)
  have hrhs : ((Fintype.card κ : ℝ)⁻¹) ^ q *
      (𝔼 ε : κ → ℤˣ, (T₀.sup' hT₀ fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|) ^ q) ≤
      𝔼 ε : κ → ℤˣ, (sSup ((fun u : α → ℝ ↦ |rPair ε (u ∘ x)|) '' ℱ)) ^ q := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    have hnn_sup : 0 ≤ T₀.sup' hT₀ fun t ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i| := by
      obtain ⟨t₁, ht₁⟩ := hT₀
      exact le_trans (abs_nonneg (∑ i, ((ε i : ℤ) : ℝ) * t₁ i))
        (Finset.le_sup' (fun t : κ → ℝ ↦ |∑ i, ((ε i : ℤ) : ℝ) * t i|) ht₁)
    rw [← Real.mul_rpow hnn hnn_sup]
    refine Real.rpow_le_rpow (mul_nonneg hnn hnn_sup) ?_ hq0.le
    rw [Finset.mul₀_sup' hnn _ T₀ hT₀]
    refine Finset.sup'_le hT₀ _ fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.1 ht
    rw [← abs_of_nonneg hnn, ← abs_mul]
    exact le_csSup (bddAbove_abs_rPair hbdd ε) (mem_image_of_mem _ (hf_mem δ))
  have hcontr := expect_sup'_abs_sum_rpow_lipschitz_le hT₀ hq hL φ hφ hφ0
  have hmid := (mul_le_mul_of_nonneg_left hcontr (Real.rpow_nonneg hnn q)).trans_eq
    (mul_left_comm _ (2 * L ^ q) _)
  linarith [hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs (by positivity)))]

/-- Convex-hull invariance of `absEmpiricalRademacherMoment` for pointwise bounded classes. -/
theorem absEmpiricalRademacherMoment_convexHull {α κ : Type*} [Fintype κ] {q : ℝ} (hq : 0 ≤ q)
    {ℱ : Set (α → ℝ)} {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) :
    absEmpiricalRademacherMoment q (convexHull ℝ ℱ) x = absEmpiricalRademacherMoment q ℱ x := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp
  let _ := Classical.decEq κ
  have hbdd_cvx : ∃ C, ∀ g ∈ convexHull ℝ ℱ, ∀ i : κ, |g (x i)| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨max C 0, fun g hg i ↦ mem_convexHull_iff.1 hg {h : α → ℝ | |h (x i)| ≤ max C 0}
      (fun f hf ↦ (hC f hf i).trans (le_max_left C 0)) fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    exact (abs_add_le _ _).trans ((by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] :
      |a * u (x i)| + |b * v (x i)| = a * |u (x i)| + b * |v (x i)|).trans_le
        ((add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans_eq
          (by rw [← add_mul, hab, one_mul])))
  refine le_antisymm ?_ (absEmpiricalRademacherMoment_mono hq (subset_convexHull ℝ ℱ) hbdd_cvx)
  rw [absEmpRadMom_eq, absEmpRadMom_eq]
  refine Finset.expect_le_expect fun ε _ ↦ Real.rpow_le_rpow
    (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) ?_ hq
  refine csSup_le (hℱ.convexHull.image _) fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸
    mem_convexHull_iff.1 hg
      {f : α → ℝ | |rPair ε (f ∘ x)| ≤ sSup ((fun u ↦ |rPair ε (u ∘ x)|) '' ℱ)}
      (fun f hf ↦ le_csSup (bddAbove_abs_rPair hbdd ε) (mem_image_of_mem _ hf))
      fun u hu v hv a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq] at hu hv ⊢
  have hlin : rPair ε ((a • u + b • v) ∘ x) = a * rPair ε (u ∘ x) + b * rPair ε (v ∘ x) := by
    simp only [rPair, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum]
  rw [hlin]
  exact (abs_add_le _ _).trans ((by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] :
    |a * rPair ε (u ∘ x)| + |b * rPair ε (v ∘ x)| =
      a * |rPair ε (u ∘ x)| + b * |rPair ε (v ∘ x)|).trans_le
        ((add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans_eq
          (by rw [← add_mul, hab, one_mul])))

/-- Continuous probability-mixture class $\mathcal{M}(\phi)$ generated by a parametrized family
$\phi : \Theta \to \alpha \to \mathbb{R}$. -/
def probabilityMixtureClass {Θ α : Type*} [MeasurableSpace Θ] (ϕ : Θ → α → ℝ) : Set (α → ℝ) :=
  {g | ∃ Q : Measure Θ, IsProbabilityMeasure Q ∧
    (∀ y, Integrable (fun θ ↦ ϕ θ y) Q) ∧ ∀ y, g y = ∫ θ, ϕ θ y ∂Q}

/-- Definitional expansion of `probabilityMixtureClass`. -/
lemma probabilityMixtureClass_def {Θ α : Type*} [MeasurableSpace Θ] (ϕ : Θ → α → ℝ) :
    probabilityMixtureClass ϕ = {g | ∃ Q : Measure Θ, IsProbabilityMeasure Q ∧
      (∀ y, Integrable (fun θ ↦ ϕ θ y) Q) ∧ ∀ y, g y = ∫ θ, ϕ θ y ∂Q} := rfl

/-- Every base function $\phi(\theta_0)$ belongs to `probabilityMixtureClass ϕ` via
$\delta_{\theta_0}$. -/
theorem mem_probabilityMixtureClass_of_mem {Θ α : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (ϕ : Θ → α → ℝ) (θ₀ : Θ) :
    ϕ θ₀ ∈ probabilityMixtureClass ϕ :=
  ⟨Measure.dirac θ₀, inferInstance, fun y ↦ integrable_dirac (by simp [eNorm_lt_top]),
    fun y ↦ (integral_dirac (fun θ ↦ ϕ θ y) θ₀).symm⟩

/-- Pointwise bounds on $\phi$ transfer unchanged to every mixture $g \in \mathcal{M}(\phi)$. -/
theorem bounds_of_mem_probabilityMixtureClass {Θ α : Type*} [MeasurableSpace Θ]
    {ϕ : Θ → α → ℝ} {a b : ℝ} (hlo : ∀ θ y, a ≤ ϕ θ y) (hhi : ∀ θ y, ϕ θ y ≤ b)
    {g : α → ℝ} (hg : g ∈ probabilityMixtureClass ϕ) (y : α) : a ≤ g y ∧ g y ≤ b := by
  obtain ⟨Q, hQ, hint, hrep⟩ := hg
  rw [hrep y]
  exact ⟨(by simp : a = ∫ _ : Θ, a ∂Q).trans_le (integral_mono (integrable_const a) (hint y)
      fun θ ↦ hlo θ y),
    (integral_mono (hint y) (integrable_const b) fun θ ↦ hhi θ y).trans_eq (by simp)⟩

/-- Continuous probability-mixture upper bound on `absEmpiricalRademacherMoment` ($q \ge 0$). -/
theorem absEmpiricalRademacherMoment_probabilityMixtureClass_le {Θ α κ : Type*}
    [MeasurableSpace Θ] [Fintype κ] {q : ℝ} (hq : 0 ≤ q) (ϕ : Θ → α → ℝ) (x : κ → α)
    (hbdd : ∃ C, ∀ θ : Θ, ∀ i : κ, |ϕ θ (x i)| ≤ C) :
    absEmpiricalRademacherMoment q (probabilityMixtureClass ϕ) x ≤
      absEmpiricalRademacherMoment q (range ϕ) x := by
  let _ := Classical.decEq κ
  rcases (probabilityMixtureClass ϕ).eq_empty_or_nonempty with hemp | hne
  · rw [absEmpRadMom_eq, absEmpRadMom_eq, hemp]
    simp only [image_empty, Real.sSup_empty]
    exact Finset.expect_le_expect fun ε _ ↦ Real.rpow_le_rpow le_rfl
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) hq
  have hbdd_range : ∃ C, ∀ f ∈ range ϕ, ∀ i : κ, |f (x i)| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd; exact ⟨C, fun _ ⟨θ, h⟩ i ↦ h ▸ hC θ i⟩
  rw [absEmpRadMom_eq, absEmpRadMom_eq]
  refine Finset.expect_le_expect fun ε _ ↦ Real.rpow_le_rpow
    (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)) ?_ hq
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨g, ⟨Q, _, hint, hrep⟩, rfl⟩
  have hlin : rPair ε (g ∘ x) = ∫ θ, rPair ε (ϕ θ ∘ x) ∂Q := by
    simp only [rPair, Function.comp_apply, hrep]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hint (x i)).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
  have hint_r : Integrable (fun θ ↦ rPair ε (ϕ θ ∘ x)) Q :=
    (integrable_finsetSum _ fun i _ ↦ (hint (x i)).const_mul _).const_mul _
  dsimp only
  rw [hlin]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono hint_r.abs (integrable_const _) fun θ ↦
      le_csSup (bddAbove_abs_rPair hbdd_range ε) (mem_image_of_mem _ (mem_range_self θ))).trans_eq
        (by simp))

/-- Continuous probability-mixture invariance of `absEmpiricalRademacherMoment` ($q \ge 0$). -/
theorem absEmpiricalRademacherMoment_probabilityMixtureClass {Θ α κ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Fintype κ] {q : ℝ} (hq : 0 ≤ q) (ϕ : Θ → α → ℝ) (x : κ → α)
    (hbdd : ∃ C, ∀ θ : Θ, ∀ i : κ, |ϕ θ (x i)| ≤ C) :
    absEmpiricalRademacherMoment q (probabilityMixtureClass ϕ) x =
      absEmpiricalRademacherMoment q (range ϕ) x := by
  have hsub : range ϕ ⊆ probabilityMixtureClass ϕ := by
    rintro _ ⟨θ, rfl⟩; exact mem_probabilityMixtureClass_of_mem ϕ θ
  have hbdd_mix : ∃ C, ∀ g ∈ probabilityMixtureClass ϕ, ∀ i : κ, |g (x i)| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, fun g ⟨Q, _, hint, hrep⟩ i ↦ ?_⟩
    rw [hrep (x i)]
    exact abs_integral_le_integral_abs.trans ((integral_mono (hint (x i)).abs (integrable_const C)
      fun θ ↦ hC θ i).trans_eq (by simp))
  exact le_antisymm (absEmpiricalRademacherMoment_probabilityMixtureClass_le hq ϕ x hbdd)
    (absEmpiricalRademacherMoment_mono hq hsub hbdd_mix)

/-- Shifted-logarithm $1$-Lipschitz contraction profile $\varphi_a(u) = a \log(1 + u / a)$ for
$u > 0$ and $0$ for $u \le 0$. -/
def shiftedLogProfile (a u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else a * Real.log (1 + u / a)

/-- Definitional expansion of `shiftedLogProfile`. -/
lemma shiftedLogProfile_def (a u : ℝ) :
    shiftedLogProfile a u = if u ≤ 0 then 0 else a * Real.log (1 + u / a) := rfl

/-- `shiftedLogProfile a` vanishes at `0`. -/
@[simp, grind =] theorem shiftedLogProfile_zero (a : ℝ) : shiftedLogProfile a 0 = 0 := by
  simp [shiftedLogProfile_def]

/-- `shiftedLogProfile a` is $1$-Lipschitz on $\mathbb{R}$ for every $a > 0$. -/
theorem abs_shiftedLogProfile_sub_le {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    |shiftedLogProfile a u - shiftedLogProfile a v| ≤ |u - v| := by
  have hstep : ∀ x y : ℝ, x ≤ y →
      0 ≤ shiftedLogProfile a y - shiftedLogProfile a x ∧
        shiftedLogProfile a y - shiftedLogProfile a x ≤ y - x := fun x y hxy ↦ by
    by_cases hy : y ≤ 0
    · exact by simp [shiftedLogProfile_def, hxy.trans hy, hy, sub_nonneg.2 hxy]
    · push Not at hy
      have h1y : 0 < 1 + y / a := by positivity
      by_cases hx : x ≤ 0
      · simp only [shiftedLogProfile_def, hx, not_le.2 hy, ↓reduceIte, sub_zero]
        refine ⟨mul_nonneg ha.le (Real.log_nonneg (by linarith [div_pos hy ha])), ?_⟩
        have hmul : a * Real.log (1 + y / a) ≤ y := by
          have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1y) ha.le
          have hr : a * (1 + y / a - 1) = y := by field_simp [ha.ne']; ring
          linarith
        linarith
      · push Not at hx
        have h1x : 0 < 1 + x / a := by positivity
        simp only [shiftedLogProfile_def, not_le.2 hx, not_le.2 hy, ↓reduceIte]
        have hle1 : 1 + x / a ≤ 1 + y / a := by gcongr
        refine ⟨by rw [← mul_sub]; exact mul_nonneg ha.le (sub_nonneg.2 (Real.log_le_log h1x hle1)),
          ?_⟩
        rw [← mul_sub, ← Real.log_div h1y.ne' h1x.ne']
        have hlog := Real.log_le_sub_one_of_pos (div_pos h1y h1x)
        have hax : 0 < a + x := by linarith
        have hratio : (1 + y / a) / (1 + x / a) - 1 = (y - x) / (a + x) := by
          field_simp [ha.ne', h1x.ne', hax.ne']; ring
        rw [hratio] at hlog
        exact (mul_le_mul_of_nonneg_left hlog ha.le).trans
          (by rw [mul_div_assoc', div_le_iff₀ hax]; nlinarith)
  rcases le_total u v with h | h
  · obtain ⟨h0, h1⟩ := hstep u v h
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact h1
  · obtain ⟨h0, h1⟩ := hstep v u h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h)]; exact h1

/-- Evaluation of `shiftedLogProfile a` on $y - a$ for $y \ge a > 0$. -/
theorem shiftedLogProfile_sub_eq_mul_log_div {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) :
    shiftedLogProfile a (y - a) = a * Real.log (y / a) := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp [shiftedLogProfile_def, div_self ha.ne']
  · simp only [shiftedLogProfile_def, not_le.2 (sub_pos.2 hlt), ↓reduceIte]
    congr 2; field_simp [ha.ne']; ring

/-- **Shifted bounded-below logarithm reduction** for `empiricalSupDiscrepancy`. -/
theorem empiricalSupDiscrepancy_log_eq_shiftedLogProfile {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (F : Measure α) [IsProbabilityMeasure F] {a : ℝ} (ha : 0 < a)
    {𝒢 : Set (α → ℝ)} (hlo : ∀ g ∈ 𝒢, ∀ y : α, a ≤ g y)
    (hint : ∀ g ∈ 𝒢, Integrable (fun y ↦ Real.log (g y)) F) (x : κ → α) :
    empiricalSupDiscrepancy F ((fun g y ↦ Real.log (g y)) '' 𝒢) x =
      a⁻¹ * empiricalSupDiscrepancy F
        ((fun g y ↦ shiftedLogProfile a (g y - a)) '' 𝒢) x := by
  have hdev : ∀ g ∈ 𝒢,
      |empiricalExpectation x (fun y ↦ shiftedLogProfile a (g y - a)) -
        ∫ y, shiftedLogProfile a (g y - a) ∂F| =
      a * |empiricalExpectation x (fun y ↦ Real.log (g y)) - ∫ y, Real.log (g y) ∂F| := by
    intro g hg
    have hfun : (fun y ↦ shiftedLogProfile a (g y - a)) =
        fun y ↦ a * (Real.log (g y) - Real.log a) := funext fun y ↦ by
      rw [shiftedLogProfile_sub_eq_mul_log_div ha (hlo g hg y),
        Real.log_div (lt_of_lt_of_le ha (hlo g hg y)).ne' ha.ne']
    rw [hfun, empiricalExpectation_const_mul, integral_const_mul,
      empiricalExpectation_sub, empiricalExpectation_const,
      integral_sub (hint g hg) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [← mul_sub, abs_mul, abs_of_pos ha]; congr 2; ring
  rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
  have himg : ((fun f ↦ |empiricalExpectation x f - ∫ y, f y ∂F|) ''
      ((fun g y ↦ shiftedLogProfile a (g y - a)) '' 𝒢)) =
      a • ((fun f ↦ |empiricalExpectation x f - ∫ y, f y ∂F|) ''
        ((fun g y ↦ Real.log (g y)) '' 𝒢)) := by
    ext r
    simp only [mem_image, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨|empiricalExpectation x (fun y ↦ Real.log (g y)) - ∫ y, Real.log (g y) ∂F|,
        ⟨fun y ↦ Real.log (g y), ⟨g, hg, rfl⟩, rfl⟩, (hdev g hg).symm⟩
    · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact ⟨fun y ↦ shiftedLogProfile a (g y - a), ⟨g, hg, rfl⟩, hdev g hg⟩
  rw [himg, Real.sSup_smul_of_nonneg ha.le, smul_eq_mul, inv_mul_cancel_left₀ ha.ne']

end LqSymmetrizationContraction

end ProbabilityTheory
