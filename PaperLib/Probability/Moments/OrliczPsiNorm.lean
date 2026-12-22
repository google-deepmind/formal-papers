module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Growth
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Moments.SubExponential

/-!
# Exponential Orlicz Quasi-Norms, Pisier's Maximal Bound, and Sub-Exponential Bernstein

Domain-agnostic $\psi_\alpha$ exponential Orlicz quasi-norm theory ($\alpha > 0$) on measure and
probability spaces: `psiOrlicz`, `eOrliczPsiNorm`/`psiOrliczNorm`/`MemOrliczPsi`, exponential
Chebyshev tails and sub-Weibull tail converse, $L^1$/$L^p$ moments and $\alpha = 1$
exponential-moment characterization, quasi-triangle inequality and convexified Young function
`psiOrliczConvex`, Pisier's maximal inequality with $n = 1$ sharpness counterexample,
sub-exponential Bernstein tail and $L^p$ moment bounds for independent centered $\psi_1$ sums, and
Rademacher/Pareto separation witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Exponential Orlicz profile `psiOrlicz` -/

section PsiOrliczProfile

/-- The exponential Orlicz function $\psi_\alpha(x) = \exp(x^\alpha) - 1$. -/
def psiOrlicz (α x : ℝ) : ℝ := Real.exp (x ^ α) - 1

/-- Definitional expansion of `ProbabilityTheory.psiOrlicz`. -/
lemma psiOrlicz_def (α x : ℝ) : psiOrlicz α x = Real.exp (x ^ α) - 1 := rfl

/-- For $\alpha > 0$, $\psi_\alpha(0) = 0$. -/
@[simp, grind =] theorem psiOrlicz_zero {α : ℝ} (hα : 0 < α) : psiOrlicz α 0 = 0 := by
  simp [psiOrlicz_def, Real.zero_rpow hα.ne']

/-- For any $\alpha \in \mathbb{R}$ and $x \ge 0$, $\psi_\alpha(x) \ge 0$. -/
theorem psiOrlicz_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psiOrlicz α x :=
  sub_nonneg.mpr (Real.one_le_exp (Real.rpow_nonneg hx α))

/-- For any $\alpha \in \mathbb{R}$ and $x > 0$, $\psi_\alpha(x) > 0$. -/
theorem psiOrlicz_pos (α : ℝ) {x : ℝ} (hx : 0 < x) : 0 < psiOrlicz α x :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hx α))

/-- For $\alpha > 0$, $\psi_\alpha$ is strictly increasing on $[0, \infty)$. -/
theorem psiOrlicz_strictMonoOn {α : ℝ} (hα : 0 < α) : StrictMonoOn (psiOrlicz α) (Set.Ici 0) :=
  fun _ hx _ _ hxy ↦ sub_lt_sub_right (Real.exp_lt_exp.mpr (Real.rpow_lt_rpow hx hxy hα)) 1

/-- For $\alpha > 0$, $\psi_\alpha$ is monotone on $[0, \infty)$. -/
theorem psiOrlicz_mono {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    psiOrlicz α x ≤ psiOrlicz α y := (psiOrlicz_strictMonoOn hα).monotoneOn hx (hx.trans hxy) hxy

/-- Continuity of $\psi_\alpha$ on $[0, \infty)$ for $\alpha > 0$. -/
theorem continuousOn_psiOrlicz {α : ℝ} (hα : 0 < α) : ContinuousOn (psiOrlicz α) (Set.Ici 0) :=
  (Real.continuous_exp.comp_continuousOn (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le)).sub
    continuousOn_const

/-- Exact bridge between `psiOrlicz 1` and `MeasureTheory.expYoung` on `ℝ≥0`. -/
theorem ofReal_psiOrlicz_one_eq_expYoung (x : ℝ≥0) :
    ENNReal.ofReal (psiOrlicz 1 (x : ℝ)) = MeasureTheory.expYoung x := by
  simp [psiOrlicz_def, MeasureTheory.expYoung_apply]

/-- Exact real-valued bridge between `psiOrlicz 1` and `MeasureTheory.expYoung` on $[0, \infty)$. -/
theorem psiOrlicz_one_eq_toReal_expYoung {x : ℝ} (hx : 0 ≤ x) :
    psiOrlicz 1 x = (MeasureTheory.expYoung (⟨x, hx⟩ : ℝ≥0)).toReal := by
  rw [← ofReal_psiOrlicz_one_eq_expYoung (⟨x, hx⟩ : ℝ≥0)]
  exact (ENNReal.toReal_ofReal (psiOrlicz_nonneg 1 hx)).symm

end PsiOrliczProfile

/-! ### Extended and real $\psi_\alpha$ Orlicz quasi-norms -/

section OrliczPsiNormAPI

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extended $\psi_\alpha$ Orlicz quasi-norm of $X$ under $\mu$. -/
def eOrliczPsiNorm (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / c)) ∂μ ≤ 1), (c : ℝ≥0∞)

/-- Definitional expansion of `ProbabilityTheory.eOrliczPsiNorm`. -/
lemma eOrliczPsiNorm_def (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : eOrliczPsiNorm α X μ =
    ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / c)) ∂μ ≤ 1),
      (c : ℝ≥0∞) := rfl

/-- The real-valued $\psi_\alpha$ Orlicz quasi-norm of $X$ under $\mu$. -/
def psiOrliczNorm (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ := (eOrliczPsiNorm α X μ).toReal

/-- Definitional expansion of `ProbabilityTheory.psiOrliczNorm`. -/
lemma psiOrliczNorm_def (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiOrliczNorm α X μ = (eOrliczPsiNorm α X μ).toReal := rfl

/-- Membership in the exponential Orlicz space $L^{\psi_\alpha}(\mu)$. -/
def MemOrliczPsi (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop := eOrliczPsiNorm α X μ ≠ ⊤

/-- Definitional expansion of `ProbabilityTheory.MemOrliczPsi`. -/
lemma memOrliczPsi_def (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    MemOrliczPsi α X μ = (eOrliczPsiNorm α X μ ≠ ⊤) := rfl

/-- Simp/grind characterization of `ProbabilityTheory.MemOrliczPsi`. -/
@[simp, grind =] theorem memOrliczPsi_iff {α : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    MemOrliczPsi α X μ ↔ eOrliczPsiNorm α X μ ≠ ⊤ := Iff.rfl

/-- `MemOrliczPsi` is equivalent to `eOrliczPsiNorm α X μ < ⊤`. -/
theorem memOrliczPsi_iff_lt_top {α : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    MemOrliczPsi α X μ ↔ eOrliczPsiNorm α X μ < ⊤ := lt_top_iff_ne_top.symm

/-- Nonnegativity of `psiOrliczNorm`. -/
theorem psiOrliczNorm_nonneg (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ psiOrliczNorm α X μ := ENNReal.toReal_nonneg

/-- Exact identification of `eOrliczPsiNorm 1` with `MeasureTheory.eLuxemburgNorm expYoung`. -/
theorem eOrliczPsiNorm_one_eq_eLuxemburgNorm (X : Ω → ℝ) (μ : Measure Ω) :
    eOrliczPsiNorm 1 X μ = MeasureTheory.eLuxemburgNorm MeasureTheory.expYoung X μ := by
  simp only [eOrliczPsiNorm_def, MeasureTheory.eLuxemburgNorm_def]
  congr 1; funext c; congr 1; funext _
  simp_rw [show ∀ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω| / (c : ℝ))) =
    MeasureTheory.expYoung (‖X ω‖₊ / c) from fun ω ↦ by
      rw [← ofReal_psiOrlicz_one_eq_expYoung]; simp [NNReal.coe_div]]

private lemma lintegral_psiOrlicz_eq_expYoung (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (c : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / (c : ℝ))) ∂μ =
      ∫⁻ ω, MeasureTheory.expYoung (‖|X ω| ^ α‖₊ / (c ^ α)) ∂μ := lintegral_congr fun ω ↦ by
  rw [← ofReal_psiOrlicz_one_eq_expYoung]
  congr 1; simp only [psiOrlicz_def, Real.rpow_one, NNReal.coe_div, NNReal.coe_rpow]
  rw [Real.div_rpow (abs_nonneg _) c.coe_nonneg, coe_nnNorm,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]

private lemma eOrliczPsiNorm_eq_eLuxemburgNorm_rpow {α : ℝ} (hα : 0 < α) (X : Ω → ℝ)
    (μ : Measure Ω) : eOrliczPsiNorm α X μ =
      (MeasureTheory.eLuxemburgNorm MeasureTheory.expYoung (fun ω ↦ |X ω| ^ α) μ) ^ (1 / α) := by
  refine le_antisymm ?_ ?_
  · rw [one_div, ENNReal.le_rpow_inv_iff hα, MeasureTheory.eLuxemburgNorm_def]
    refine le_iInf₂ fun d hd ↦ le_iInf fun hint ↦ ?_
    have hcα : (d ^ (1 / α)) ^ α = d := by
      rw [← NNReal.rpow_mul, one_div_mul_cancel hα.ne', NNReal.rpow_one]
    calc (eOrliczPsiNorm α X μ) ^ α ≤ ((d ^ (1 / α) : ℝ≥0) : ℝ≥0∞) ^ α :=
          ENNReal.rpow_le_rpow (iInf₂_le_of_le (d ^ (1 / α)) (NNReal.rpow_pos hd)
            (iInf_le _ (by rwa [lintegral_psiOrlicz_eq_expYoung, hcα]))) hα.le
      _ = (d : ℝ≥0∞) := by rw [← ENNReal.coe_rpow_of_nonneg _ hα.le, hcα]
  · rw [eOrliczPsiNorm_def]; refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
    rw [one_div, ENNReal.rpow_inv_le_iff hα]
    calc MeasureTheory.eLuxemburgNorm MeasureTheory.expYoung (fun ω ↦ |X ω| ^ α) μ
        ≤ ((c ^ α : ℝ≥0) : ℝ≥0∞) := by
          rw [MeasureTheory.eLuxemburgNorm_def]
          exact iInf₂_le_of_le (c ^ α) (NNReal.rpow_pos hc)
            (iInf_le _ (by rwa [← lintegral_psiOrlicz_eq_expYoung]))
      _ = (c : ℝ≥0∞) ^ α := ENNReal.coe_rpow_of_nonneg _ hα.le

/-- For $\alpha > 0$, the zero variable has extended $\psi_\alpha$ quasi-norm $0$. -/
@[simp, grind =] theorem eOrliczPsiNorm_zero {α : ℝ} (hα : 0 < α) (μ : Measure Ω) :
    eOrliczPsiNorm α (0 : Ω → ℝ) μ = 0 := by
  rw [eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα, show (fun ω : Ω ↦ |(0 : Ω → ℝ) ω| ^ α) = 0 from
      funext fun _ ↦ by simp [Real.zero_rpow hα.ne'],
    MeasureTheory.eLuxemburgNorm_zero_of_map_zero MeasureTheory.isYoungFunction_expYoung.map_zero,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hα)]

/-- For $\alpha > 0$, the zero variable has real $\psi_\alpha$ quasi-norm $0$. -/
@[simp, grind =] theorem psiOrliczNorm_zero {α : ℝ} (hα : 0 < α) (μ : Measure Ω) :
    psiOrliczNorm α (0 : Ω → ℝ) μ = 0 := by simp [psiOrliczNorm_def, eOrliczPsiNorm_zero hα]

/-- Negation invariance of `eOrliczPsiNorm`. -/
@[simp, grind =] theorem eOrliczPsiNorm_neg (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eOrliczPsiNorm α (-X) μ = eOrliczPsiNorm α X μ := by simp [eOrliczPsiNorm_def]

/-- Negation invariance of `psiOrliczNorm`. -/
@[simp, grind =] theorem psiOrliczNorm_neg (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiOrliczNorm α (-X) μ = psiOrliczNorm α X μ := by simp [psiOrliczNorm_def]

/-- Absolute-value invariance of `eOrliczPsiNorm`. -/
@[simp] theorem eOrliczPsiNorm_abs (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eOrliczPsiNorm α (fun ω ↦ |X ω|) μ = eOrliczPsiNorm α X μ := by simp [eOrliczPsiNorm_def]

/-- Absolute-value invariance of `psiOrliczNorm`. -/
@[simp] theorem psiOrliczNorm_abs (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiOrliczNorm α (fun ω ↦ |X ω|) μ = psiOrliczNorm α X μ := by simp [psiOrliczNorm_def]

/-- Almost-everywhere congruence invariance of `eOrliczPsiNorm`. -/
theorem eOrliczPsiNorm_congr_ae {α : ℝ} {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    eOrliczPsiNorm α X μ = eOrliczPsiNorm α Y μ := by
  simp_rw [eOrliczPsiNorm_def, show ∀ c : ℝ≥0,
    ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / c)) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|Y ω| / c)) ∂μ from fun c ↦
    lintegral_congr_ae (hXY.mono fun _ hω ↦ by dsimp only; rw [hω])]

/-- Almost-everywhere congruence invariance of `psiOrliczNorm`. -/
theorem psiOrliczNorm_congr_ae {α : ℝ} {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    psiOrliczNorm α X μ = psiOrliczNorm α Y μ := by
  rw [psiOrliczNorm_def, psiOrliczNorm_def, eOrliczPsiNorm_congr_ae hXY]

/-- Almost-everywhere monotonicity of `eOrliczPsiNorm` for $\alpha > 0$. -/
theorem eOrliczPsiNorm_mono_ae {α : ℝ} (hα : 0 < α) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hXY : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) : eOrliczPsiNorm α X μ ≤ eOrliczPsiNorm α Y μ := by
  rw [eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα, eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα]
  refine ENNReal.rpow_le_rpow
    (MeasureTheory.eLuxemburgNorm_mono_ae MeasureTheory.isYoungFunction_expYoung.monotone
      (hXY.mono fun _ hω ↦ ?_)) (one_div_nonneg.mpr hα.le)
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
  exact Real.rpow_le_rpow (abs_nonneg _) hω hα.le

/-- Almost-everywhere monotonicity of `psiOrliczNorm` for $Y \in L^{\psi_\alpha}(\mu)$. -/
theorem psiOrliczNorm_mono_ae {α : ℝ} (hα : 0 < α) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hY : MemOrliczPsi α Y μ) (hXY : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) :
    psiOrliczNorm α X μ ≤ psiOrliczNorm α Y μ :=
  ENNReal.toReal_mono hY (eOrliczPsiNorm_mono_ae hα hXY)

/-- Positive homogeneity of `eOrliczPsiNorm` for $\alpha > 0$. -/
theorem eOrliczPsiNorm_const_mul {α : ℝ} (hα : 0 < α) (a : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eOrliczPsiNorm α (fun ω ↦ a * X ω) μ = ENNReal.ofReal |a| * eOrliczPsiNorm α X μ := by
  rw [eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα, eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα,
    show (fun ω ↦ |a * X ω| ^ α) = (|a| ^ α) • (fun ω ↦ |X ω| ^ α) from funext fun ω ↦ by
      simp [abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg (X ω))],
    MeasureTheory.eLuxemburgNorm_const_smul MeasureTheory.isYoungFunction_expYoung,
    Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg a) α),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα.le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg a) α) (one_div_nonneg.mpr hα.le),
    ← Real.rpow_mul (abs_nonneg a), mul_one_div_cancel hα.ne', Real.rpow_one]

/-- Positive homogeneity of `psiOrliczNorm` for $\alpha > 0$. -/
theorem psiOrliczNorm_const_mul {α : ℝ} (hα : 0 < α) (a : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiOrliczNorm α (fun ω ↦ a * X ω) μ = |a| * psiOrliczNorm α X μ := by
  rw [psiOrliczNorm_def, psiOrliczNorm_def, eOrliczPsiNorm_const_mul hα, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg a)]

/-- Exact formula for `eOrliczPsiNorm` of a constant function on a probability space. -/
theorem eOrliczPsiNorm_const {α : ℝ} (hα : 0 < α) (c : ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    eOrliczPsiNorm α (fun _ ↦ c) μ = ENNReal.ofReal (|c| / (Real.log 2) ^ (1 / α)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < (Real.log 2) ^ (1 / α) := Real.rpow_pos_of_pos hlog2 _
  have h1 : eOrliczPsiNorm α (fun _ : Ω ↦ (1 : ℝ)) μ =
      ENNReal.ofReal (1 / (Real.log 2) ^ (1 / α)) := by
    have hiff : ∀ d : ℝ≥0, 0 < d →
        (∫⁻ _ : Ω, ENNReal.ofReal (psiOrlicz α (|(1 : ℝ)| / (d : ℝ))) ∂μ ≤ 1 ↔
          1 / (Real.log 2) ^ (1 / α) ≤ (d : ℝ)) := fun d hd ↦ by
      have hd' : 0 < (d : ℝ) := hd
      rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff zero_le_one, psiOrlicz_def, abs_one, sub_le_iff_le_add,
        one_add_one_eq_two, ← Real.le_log_iff_exp_le zero_lt_two,
        ← Real.rpow_le_rpow_iff (Real.rpow_nonneg (div_nonneg zero_le_one hd'.le) α) hlog2.le
          (one_div_pos.mpr hα), ← Real.rpow_mul (div_nonneg zero_le_one hd'.le),
        mul_one_div_cancel hα.ne', Real.rpow_one, div_le_iff₀ hd', div_le_iff₀ hden, mul_comm]
    set r : ℝ≥0 := ⟨1 / (Real.log 2) ^ (1 / α), by positivity⟩
    have hr_pos : 0 < r := NNReal.coe_pos.mp (div_pos zero_lt_one hden)
    refine le_antisymm ((iInf₂_le_of_le r hr_pos
      (iInf_le _ ((hiff r hr_pos).mpr le_rfl))).trans_eq
      ENNReal.ofReal_coe_nnreal.symm) (le_iInf₂ fun d hd ↦ le_iInf fun hint ↦ by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal ((hiff d hd).mp hint))
  rw [show (fun _ : Ω ↦ c) = fun _ ↦ c * (1 : ℝ) by ext; ring,
    eOrliczPsiNorm_const_mul hα c (fun _ ↦ 1) μ, h1, ← ENNReal.ofReal_mul (abs_nonneg c),
    mul_one_div]

/-- Exact formula for `psiOrliczNorm` of a constant function on a probability space. -/
theorem psiOrliczNorm_const {α : ℝ} (hα : 0 < α) (c : ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : psiOrliczNorm α (fun _ ↦ c) μ = |c| / (Real.log 2) ^ (1 / α) := by
  rw [psiOrliczNorm_def, eOrliczPsiNorm_const hα, ENNReal.toReal_ofReal
    (div_nonneg (abs_nonneg c) (Real.rpow_nonneg (Real.log_pos one_lt_two).le _))]

/-- On a probability space, `‖1‖_{ψ_1} = (log 2)⁻¹ > 1`. -/
theorem psiOrliczNorm_one_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    psiOrliczNorm 1 (fun _ ↦ (1 : ℝ)) μ = (Real.log 2)⁻¹ ∧
      1 < psiOrliczNorm 1 (fun _ ↦ (1 : ℝ)) μ := by
  have heq : psiOrliczNorm 1 (fun _ ↦ (1 : ℝ)) μ = (Real.log 2)⁻¹ := by
    rw [psiOrliczNorm_const zero_lt_one, abs_one, div_one, Real.rpow_one, one_div]
  exact ⟨heq, heq ▸ one_lt_inv_iff₀.mpr ⟨Real.log_pos one_lt_two,
    by linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)]⟩⟩

/-- **Threshold attainment for `eOrliczPsiNorm`**: for $\alpha > 0$, a.e.-strongly-measurable $X$,
and $c > 0$, `eOrliczPsiNorm α X μ ≤ c ↔ ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / c)) ∂μ ≤ 1`. -/
theorem eOrliczPsiNorm_le_coe_iff {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) {c : ℝ≥0} (hc : 0 < c) :
    eOrliczPsiNorm α X μ ≤ (c : ℝ≥0∞) ↔
      ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / (c : ℝ))) ∂μ ≤ 1 := by
  have hXa : AEStronglyMeasurable (fun ω ↦ |X ω| ^ α) μ := by
    simpa only [Real.norm_eq_abs] using (hX.norm.aemeasurable.pow_const α).aestronglyMeasurable
  rw [eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα, one_div, ENNReal.rpow_inv_le_iff hα,
    ← ENNReal.coe_rpow_of_nonneg _ hα.le, MeasureTheory.eLuxemburgNorm_le_coe_iff
      MeasureTheory.isYoungFunction_expYoung hXa (NNReal.rpow_pos hc),
    lintegral_psiOrlicz_eq_expYoung]

/-- **Infimum attainment**: for $\alpha > 0$, a.e.-strongly-measurable $X \in L^{\psi_\alpha}(\mu)$
with $\|X\|_{\psi_\alpha} > 0$, the modular bound $\le 1$ holds at $\|X\|_{\psi_\alpha}$. -/
theorem lintegral_psiOrlicz_div_psiOrliczNorm_le_one {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    {μ : Measure Ω} (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hpos : 0 < psiOrliczNorm α X μ) :
    ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / psiOrliczNorm α X μ)) ∂μ ≤ 1 := by
  have hne0 : eOrliczPsiNorm α X μ ≠ 0 := fun h0 ↦ by
    rw [psiOrliczNorm_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  exact (eOrliczPsiNorm_le_coe_iff hα hX (ENNReal.toNNReal_pos hne0 hmem)).mp
    (ENNReal.coe_toNNReal hmem).symm.le

/-- **Nullity characterization**: for $\alpha > 0$ and a.e.-strongly-measurable $X$,
`eOrliczPsiNorm α X μ = 0 ↔ X =ᵐ[μ] 0`. -/
theorem eOrliczPsiNorm_eq_zero_iff {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) : eOrliczPsiNorm α X μ = 0 ↔ X =ᵐ[μ] 0 := by
  have hXa : AEStronglyMeasurable (fun ω ↦ |X ω| ^ α) μ := by
    simpa only [Real.norm_eq_abs] using (hX.norm.aemeasurable.pow_const α).aestronglyMeasurable
  rw [eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα,
    ENNReal.rpow_eq_zero_iff_of_pos (one_div_pos.mpr hα),
    MeasureTheory.eLuxemburgNorm_eq_zero_iff MeasureTheory.isYoungFunction_expYoung hXa]
  refine ⟨fun h ↦ h.mono fun ω hω ↦ ?_,
    fun h ↦ h.mono fun ω hω ↦ by simp [hω, Real.zero_rpow hα.ne']⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α),
    Real.rpow_eq_zero (abs_nonneg _) hα.ne'] at hω; exact abs_eq_zero.mp hω

end OrliczPsiNormAPI

/-! ### Exponential Chebyshev tail bound, moments, and exponential-moment equivalence -/

section TailAndMoments

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_zero_of_psiOrliczNorm_eq_zero {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hzero : psiOrliczNorm α X μ = 0) : X =ᵐ[μ] 0 :=
  (eOrliczPsiNorm_eq_zero_iff hα hX).mp
    ((ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hmem)

private lemma lintegral_exp_div_le_two {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    {s : ℝ} (hs : 0 < s) (hle : psiOrliczNorm α X μ ≤ s) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / s) ^ α)) ∂μ ≤ 2 := by
  set sNN : ℝ≥0 := ⟨s, hs.le⟩
  have h1 := (eOrliczPsiNorm_le_coe_iff hα hX (c := sNN) (NNReal.coe_pos.mp hs)).mp (by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hmem]
    exact ENNReal.ofReal_le_ofReal hle)
  simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp ((|X ω| / s) ^ α)) =
    ENNReal.ofReal (psiOrlicz α (|X ω| / s)) + 1 from fun ω ↦ by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (psiOrlicz_nonneg α (by positivity))
        zero_le_one, psiOrlicz_def, sub_add_cancel]]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact (add_le_add_left h1 1).trans_eq one_add_one_eq_two

/-- **Chebyshev exponential tail bound**: for $\alpha > 0$, a.e.-strongly-measurable
$X \in L^{\psi_\alpha}(\mu)$ with $\|X\|_{\psi_\alpha} > 0$, and $t \ge 0$,
`μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-((t / psiOrliczNorm α X μ) ^ α))`. -/
theorem measureReal_abs_ge_le_of_memOrliczPsi {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hpos : 0 < psiOrliczNorm α X μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-((t / psiOrliczNorm α X μ) ^ α)) := by
  set s : ℝ := psiOrliczNorm α X μ
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | ENNReal.ofReal (Real.exp ((t / s) ^ α)) ≤
      ENNReal.ofReal (Real.exp ((|X ω| / s) ^ α))} := fun ω (hω : t ≤ |X ω|) ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow (div_nonneg ht hpos.le) (div_le_div_of_nonneg_right hω hpos.le) hα.le))
  have hto := ENNReal.toReal_mono ENNReal.ofNat_ne_top
    (((mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      (mul_meas_ge_le_lintegral₀
        (((hX.norm.aemeasurable.div_const s).pow_const α).exp).ennreal_ofReal
        (ENNReal.ofReal (Real.exp ((t / s) ^ α))))).trans
      (lintegral_exp_div_le_two hα hX hmem hpos le_rfl))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofNat] at hto
  exact ((le_div_iff₀' (Real.exp_pos _)).mpr hto).trans_eq (by rw [div_eq_mul_inv, ← Real.exp_neg])

/-- When $X \in L^{\psi_\alpha}(\mu)$ has $\|X\|_{\psi_\alpha} = 0$,
$\mu_{\mathbb{R}}(\{|X| \ge t\}) = 0$ for all $t > 0$. -/
theorem measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    {μ : Measure Ω} (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hzero : psiOrliczNorm α X μ = 0) {t : ℝ} (ht : 0 < t) : μ.real {ω | t ≤ |X ω|} = 0 := by
  have hnull : μ {ω | t ≤ |X ω|} = 0 := measure_mono_null (t := {ω | X ω ≠ 0})
    (fun ω (hω : t ≤ |X ω|) hX0 ↦ by rw [hX0, abs_zero] at hω; linarith)
    (ae_iff.mp (ae_zero_of_psiOrliczNorm_eq_zero hα hX hmem hzero))
  simp [measureReal_def, hnull]

private lemma lintegral_rpow_div_le_of_memOrliczPsi {α p : ℝ} (hα : 0 < α) (hp : 0 < p)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi α X μ) (hpos : 0 < psiOrliczNorm α X μ) :
    ∫⁻ ω, ENNReal.ofReal ((|X ω| / psiOrliczNorm α X μ) ^ p) ∂μ ≤
      ENNReal.ofReal (1 + 2 * (Nat.factorial ⌈p / α⌉₊ : ℝ)) := by
  set s : ℝ := psiOrliczNorm α X μ; set k : ℕ := ⌈p / α⌉₊
  have hpt : ∀ ω, ENNReal.ofReal ((|X ω| / s) ^ p) ≤
      1 + ENNReal.ofReal (Nat.factorial k : ℝ) * ENNReal.ofReal (Real.exp ((|X ω| / s) ^ α)) :=
    fun ω ↦ by
      set u : ℝ := |X ω| / s; have hu : 0 ≤ u := div_nonneg (abs_nonneg _) hpos.le
      have hbound : u ^ p ≤ 1 + (Nat.factorial k : ℝ) * Real.exp (u ^ α) := by
        by_cases hu1 : u ≤ 1
        · linarith [Real.rpow_le_one hu hu1 hp.le,
            mul_nonneg (Nat.cast_nonneg (Nat.factorial k) : (0 : ℝ) ≤ _) (Real.exp_nonneg (u ^ α))]
        · push Not at hu1
          have hpow : u ^ p ≤ (u ^ α) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu, mul_comm α]
            exact Real.rpow_le_rpow_of_exponent_le hu1.le
              ((div_le_iff₀ hα).mp (Nat.le_ceil (p / α)))
          have := ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
            (Real.pow_div_factorial_le_exp (u ^ α) (Real.rpow_nonneg hu α) k)).trans_eq
            (mul_comm _ _)
          linarith
      refine (ENNReal.ofReal_le_ofReal hbound).trans_eq ?_
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (lintegral_exp_div_le_two hα hX hmem hpos le_rfl) zero_le) 1).trans_eq ?_
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm (2 : ℝ≥0∞)]

private lemma integral_abs_le_of_lintegral_div {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) {X : Ω → ℝ}
    {μ : Measure Ω} (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hdiv : 0 < psiOrliczNorm α X μ →
      ∫⁻ ω, ENNReal.ofReal (|X ω| / psiOrliczNorm α X μ) ∂μ ≤ ENNReal.ofReal C) :
    ∫ ω, |X ω| ∂μ ≤ C * psiOrliczNorm α X μ := by
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg α X μ) with hzero | hpos
  · have hcongr : (fun ω ↦ |X ω|) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (ae_zero_of_psiOrliczNorm_eq_zero hα hX hmem hzero.symm).mono fun _ hω ↦ by
        dsimp only; rw [hω, Pi.zero_apply, abs_zero]
    rw [integral_congr_ae hcongr, integral_zero, ← hzero, mul_zero]
  · set s : ℝ := psiOrliczNorm α X μ
    have hscale : ∫⁻ ω, ENNReal.ofReal |X ω| ∂μ ≤ ENNReal.ofReal (C * s) := by
      simp_rw [show ∀ ω, ENNReal.ofReal |X ω| = ENNReal.ofReal s * ENNReal.ofReal (|X ω| / s) from
        fun ω ↦ by rw [← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul_of_nonneg_left (hdiv hpos) zero_le).trans_eq
        (by rw [← ENNReal.ofReal_mul hpos.le, mul_comm s])
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hX.norm]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC hpos.le) hscale

/-- For $\alpha = 1$, $\int |X|\,d\mu \le \|X\|_{\psi_1}$ whenever $X \in L^{\psi_1}(\mu)$ is
a.e.-strongly-measurable. -/
theorem integral_abs_le_psiOrliczNorm_one {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ) :
    ∫ ω, |X ω| ∂μ ≤ psiOrliczNorm 1 X μ := by
  simpa only [one_mul] using integral_abs_le_of_lintegral_div zero_lt_one zero_le_one hX hmem
    fun hpos ↦ by
      rw [ENNReal.ofReal_one]
      exact (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (by
        rw [psiOrlicz_def, Real.rpow_one]
        linarith [Real.add_one_le_exp (|X ω| / psiOrliczNorm 1 X μ)])).trans
        (lintegral_psiOrlicz_div_psiOrliczNorm_le_one zero_lt_one hX hmem hpos)

/-- For every $\alpha > 0$, there exists $C_\alpha > 0$ such that on any probability space,
$\int |X|\,d\mu \le C_\alpha \|X\|_{\psi_\alpha}$ for all a.e.-strongly-measurable
$X \in L^{\psi_\alpha}(\mu)$. -/
theorem exists_integral_abs_le_mul_psiOrliczNorm {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : Ω → ℝ}, AEStronglyMeasurable X μ → MemOrliczPsi α X μ →
        ∫ ω, |X ω| ∂μ ≤ C * psiOrliczNorm α X μ :=
  ⟨1 + 2 * (Nat.factorial ⌈1 / α⌉₊ : ℝ), by positivity, fun hX hmem ↦
    integral_abs_le_of_lintegral_div hα (by positivity) hX hmem fun hpos ↦ by
      simpa only [Real.rpow_one] using
        lintegral_rpow_div_le_of_memOrliczPsi hα zero_lt_one hX hmem hpos⟩

/-- On a probability space, every a.e.-strongly-measurable $X \in L^{\psi_\alpha}(\mu)$
($\alpha > 0$) belongs to $L^p(\mu)$ for every finite $p \in \mathbb{R}_{\ge 0}$. -/
theorem MemOrliczPsi.memLp {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (p : ℝ≥0) : MemLp X (p : ℝ≥0∞) μ := by
  rcases eq_or_lt_of_le (zero_le (a := p)) with hp0 | hp0
  · subst hp0; exact memLp_zero_iff.mpr ⟨hX, measure_lt_top μ _⟩
  · rcases eq_or_lt_of_le (psiOrliczNorm_nonneg α X μ) with hzero | hpos
    · exact (MemLp.zero (p := (p : ℝ≥0∞)) (μ := μ)).ae_eq
        (ae_zero_of_psiOrliczNorm_eq_zero hα hX hmem hzero.symm).symm
    · set s : ℝ := psiOrliczNorm α X μ; have hp_pos : 0 < (p : ℝ) := hp0
      have hnorm_fin : ∫⁻ ω, ‖X ω‖ₑ ^ (p : ℝ) ∂μ < ⊤ := by
        simp_rw [show ∀ ω, ‖X ω‖ₑ ^ (p : ℝ) =
            ENNReal.ofReal (s ^ (p : ℝ)) * ENNReal.ofReal ((|X ω| / s) ^ (p : ℝ)) from fun ω ↦ by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
            ← Real.mul_rpow hpos.le (div_nonneg (abs_nonneg _) hpos.le),
            mul_div_cancel₀ _ hpos.ne', Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((lintegral_rpow_div_le_of_memOrliczPsi hα hp_pos hX hmem hpos).trans_lt
            ENNReal.ofReal_lt_top)
      exact (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.coe_ne_zero.2 hp0.ne')
        ENNReal.coe_ne_top hX).mpr (by rwa [ENNReal.coe_toReal])

/-- On a probability space, every a.e.-strongly-measurable $X \in L^{\psi_\alpha}(\mu)$
($\alpha > 0$) is Bochner integrable. -/
theorem MemOrliczPsi.integrable {α : ℝ} (hα : 0 < α) {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ) :
    Integrable X μ := by simpa using memLp_one_iff_integrable.mp (hmem.memLp hα hX 1)

/-- **Exponential-moment characterization of $L^{\psi_1}(\mu)$**: on a probability space,
`MemOrliczPsi 1 X μ ↔ ∃ κ > 1, Integrable (fun ω ↦ κ ^ |X ω|) μ`. -/
theorem memOrliczPsi_one_iff_exists_integrable_rpow_abs {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) :
    MemOrliczPsi 1 X μ ↔ ∃ κ : ℝ, 1 < κ ∧ Integrable (fun ω ↦ κ ^ |X ω|) μ := by
  refine ⟨fun hmem ↦ ?_, fun ⟨κ, hκ, hint⟩ ↦ ?_⟩
  · set s : ℝ := max (psiOrliczNorm 1 X μ) 1
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨Real.exp s⁻¹, Real.one_lt_exp_iff.mpr (inv_pos.mpr hs),
      (Real.continuous_const_rpow (Real.exp_pos _).ne').comp_aestronglyMeasurable hX.norm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) _)]
    simp_rw [show ∀ ω, (Real.exp s⁻¹) ^ |X ω| = Real.exp ((|X ω| / s) ^ (1 : ℝ)) from fun ω ↦ by
      rw [← Real.exp_mul, inv_mul_eq_div, Real.rpow_one]]
    exact (lintegral_exp_div_le_two zero_lt_one hX hmem hs (le_max_left _ _)).trans_lt
      ENNReal.ofNat_lt_top
  · have hκ0 : 0 < κ := zero_lt_one.trans hκ; have hlog : 0 < Real.log κ := Real.log_pos hκ
    have hmod : MeasureTheory.orliczModular MeasureTheory.expYoung
        (fun ω ↦ Real.log κ * X ω) μ < ⊤ := by
      rw [MeasureTheory.orliczModular_def]
      refine (lintegral_mono
        (g := fun ω ↦ ENNReal.ofReal (Real.exp (Real.log κ * |X ω|))) fun ω ↦ ?_).trans_lt ?_
      · rw [MeasureTheory.expYoung_apply]; refine ENNReal.ofReal_le_ofReal ?_
        rw [show (‖Real.log κ * X ω‖₊ : ℝ) = Real.log κ * |X ω| by simp [abs_of_pos hlog]]; linarith
      · simp_rw [← Real.rpow_def_of_pos hκ0]
        exact (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg hκ0.le _)).mp hint.2
    have hlt := MeasureTheory.eLuxemburgNorm_lt_top_of_orliczModular_lt_top
      MeasureTheory.isYoungFunction_expYoung hmod
    rw [← eOrliczPsiNorm_one_eq_eLuxemburgNorm, eOrliczPsiNorm_const_mul zero_lt_one,
      abs_of_pos hlog] at hlt
    rw [memOrliczPsi_iff_lt_top]; by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop), ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlog).ne'] at hlt
    exact lt_irrefl _ hlt

private lemma eOrliczPsiNorm_le_of_subWeibull_tail_core {α C A B : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hB : 0 < B) {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | A + t ≤ |X ω|} ≤ C * Real.exp (-((t / B) ^ α))) :
    eOrliczPsiNorm α X μ ≤ ENNReal.ofReal
      (2 * max ((Real.log (3 / 2)) ^ (-(1 / α))) ((2 * C + 2) ^ (1 / α)) * (A + B)) := by
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set K : ℝ := 2 * max ((Real.log (3 / 2)) ^ (-(1 / α))) ((2 * C + 2) ^ (1 / α))
  have hK : 0 < K :=
    mul_pos two_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hlog32 _) (le_max_left _ _))
  set lam : ℝ := K * (A + B); have hlam : 0 < lam := mul_pos hK (by linarith)
  set Z : Ω → ℝ := fun ω ↦ psiOrlicz α (|X ω| / lam)
  have hZ_m : AEMeasurable Z μ := by
    have h1 : AEMeasurable (fun ω ↦ (|X ω| / lam) ^ α) μ := by
      simpa only [Real.norm_eq_abs] using (hX.norm.aemeasurable.div_const lam).pow_const α
    exact h1.exp.sub_const 1
  have hK1 : 2 * (Real.log (3 / 2)) ^ (-(1 / α)) ≤ K :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
  have hK2 : 2 * (2 * C + 2) ^ (1 / α) ≤ K :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ), μ {ω | s ≤ Z ω} ≤
      (Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) s +
        ENNReal.ofReal (C * (1 + s) ^ (-(2 * C + 2))) := fun s (hs : 0 < s) ↦ by
    by_cases hs12 : s ≤ 1 / 2
    · rw [Set.indicator_of_mem (⟨hs, hs12⟩ : s ∈ Set.Ioc (0 : ℝ) (1 / 2))]
      exact ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans le_self_add
    · push Not at hs12; refine le_trans ?_ (le_add_of_nonneg_left zero_le)
      have hlog_ge : Real.log (3 / 2) ≤ Real.log (1 + s) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hlog_pos : 0 < Real.log (1 + s) := hlog32.trans_le hlog_ge
      set ts : ℝ := lam / 2 * (Real.log (1 + s)) ^ (1 / α)
      have hts : 0 < ts := mul_pos (half_pos hlam) (Real.rpow_pos_of_pos hlog_pos _)
      have hA_le : A ≤ ts := by
        have h1 : (Real.log (3 / 2)) ^ (-(1 / α)) * (Real.log (3 / 2)) ^ (1 / α) = 1 := by
          rw [← Real.rpow_add hlog32, neg_add_cancel, Real.rpow_zero]
        have hm := mul_le_mul_of_nonneg_right
          (show (Real.log (3 / 2)) ^ (-(1 / α)) * (A + B) ≤ lam / 2 by dsimp [lam]; nlinarith)
          (Real.rpow_nonneg hlog32.le (1 / α))
        have : A + B ≤ lam / 2 * (Real.log (3 / 2)) ^ (1 / α) := by
          linarith [show (Real.log (3 / 2)) ^ (-(1 / α)) * (A + B) * (Real.log (3 / 2)) ^ (1 / α) =
            A + B by linear_combination (A + B) * h1]
        dsimp only [ts]; nlinarith [mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hlog32.le hlog_ge (one_div_nonneg.mpr hα.le)) (half_pos hlam).le]
      have hsub : {ω | s ≤ Z ω} ⊆ {ω | A + ts ≤ |X ω|} := fun ω (hω : s ≤ Z ω) ↦ by
        have hlog_le := (Real.log_le_iff_le_exp (by linarith)).mpr
          (show 1 + s ≤ Real.exp ((|X ω| / lam) ^ α) by dsimp only [Z, psiOrlicz] at hω; linarith)
        have hrpow := Real.rpow_le_rpow hlog_pos.le hlog_le (one_div_nonneg.mpr hα.le)
        rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hlam.le),
          mul_one_div_cancel hα.ne', Real.rpow_one] at hrpow
        exact (add_le_add hA_le le_rfl).trans <|
          (show ts + ts = Real.log (1 + s) ^ (1 / α) * lam by dsimp only [ts]; ring).trans_le
            ((le_div_iff₀ hlam).mp hrpow)
      have hrate : (2 * C + 2) * Real.log (1 + s) ≤ (ts / B) ^ α := by
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _)
          (show (2 * C + 2) ^ (1 / α) ≤ lam / (2 * B) by
            rw [le_div_iff₀ (mul_pos two_pos hB)]; dsimp only [lam]; nlinarith) hα.le
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hα.ne', Real.rpow_one] at hr
        rw [show ts / B = lam / (2 * B) * (Real.log (1 + s)) ^ (1 / α) by dsimp only [ts]; ring,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_pos.le _),
          ← Real.rpow_mul hlog_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hr hlog_pos.le
      refine (measure_mono hsub).trans (ENNReal.ofReal_toReal (measure_ne_top μ _) ▸
        ENNReal.ofReal_le_ofReal ((htail ts hts.le).trans ?_))
      rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + s)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
  have hint_le1 : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ ≤ 1 := by
    have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul μ
      (ae_of_all _ fun ω ↦ psiOrlicz_nonneg α (div_nonneg (abs_nonneg _) hlam.le)) hZ_m zero_lt_one
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      mul_one] at hlayer
    rw [hlayer]; refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc)]
    have hpart1 : ∫⁻ s in Set.Ioi (0 : ℝ),
        (Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) s = ENNReal.ofReal (1 / 2) := by
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self, setLIntegral_const, one_mul,
        Real.volume_Ioc, sub_zero]
    have hshift : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + s) ^ (-(2 * C + 2))) =
        ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-(2 * C + 2))) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_left_eq_self (fun u : ℝ ↦ (Set.Ioi (1 : ℝ)).indicator
          (fun x ↦ ENNReal.ofReal (x ^ (-(2 * C + 2)))) u) 1]
      exact lintegral_congr fun s ↦ by
        have h1s : (1 : ℝ) < 1 + s ↔ 0 < s := by constructor <;> intro h <;> linarith
        by_cases hs : 0 < s <;> simp [Set.indicator, hs, h1s]
    have hpart2 : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (C * (1 + s) ^ (-(2 * C + 2))) =
        ENNReal.ofReal (C / (2 * C + 1)) := by
      simp_rw [ENNReal.ofReal_mul hC]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
          ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 1 < x) ↦ by positivity),
        integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow, ← ENNReal.ofReal_mul hC,
        show -(2 * C + 2) + 1 = -(2 * C + 1) by ring]
      congr 1; field_simp [show (2 * C + 1 : ℝ) ≠ 0 by linarith]
    rw [hpart1, hpart2, ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * C + 1)).mpr (show C ≤ 1 / 2 * (2 * C + 1)
        by linarith); linarith)
  set lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  rw [eOrliczPsiNorm_def,
    show ENNReal.ofReal lam = (lamNN : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := lamNN)]
  exact iInf₂_le_of_le lamNN (NNReal.coe_pos.2 hlam) (iInf_le _ hint_le1)

/-- **Sub-Weibull tail implies $L^{\psi_\alpha}$ membership**: if
$\mu_{\mathbb{R}}(\{|X| \ge A + t\}) \le C \exp(-(t / B)^\alpha)$ for all $t \ge 0$, then
$X \in L^{\psi_\alpha}(\mu)$. -/
theorem memOrliczPsi_of_subWeibull_tail {α C A B : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hα : 0 < α) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 < B)
    (hX : AEStronglyMeasurable X μ)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | A + t ≤ |X ω|} ≤ C * Real.exp (-((t / B) ^ α))) :
    MemOrliczPsi α X μ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (eOrliczPsiNorm_le_of_subWeibull_tail_core hα hC hA hB hX htail)

/-- **Explicit sub-Weibull tail bound on `psiOrliczNorm`**: if
$\mu_{\mathbb{R}}(\{|X| \ge A + t\}) \le C \exp(-(t / B)^\alpha)$ for all $t \ge 0$, then
`psiOrliczNorm α X μ ≤ 2 * max ((log (3 / 2)) ^ (-(1 / α))) ((2 * C + 2) ^ (1 / α)) * (A + B)`. -/
theorem psiOrliczNorm_le_of_subWeibull_tail {α C A B : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hα : 0 < α) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 < B)
    (hX : AEStronglyMeasurable X μ)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | A + t ≤ |X ω|} ≤ C * Real.exp (-((t / B) ^ α))) :
    psiOrliczNorm α X μ ≤
      2 * max ((Real.log (3 / 2)) ^ (-(1 / α))) ((2 * C + 2) ^ (1 / α)) * (A + B) :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg zero_le_two
    ((Real.rpow_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).le _).trans
      (le_max_left _ _))) (by linarith))
    (eOrliczPsiNorm_le_of_subWeibull_tail_core hα hC hA hB hX htail)

/-- **Uniform sub-Weibull tail converse**: for every $\alpha > 0$ and $C \ge 0$, there exists
$K > 0$ depending only on $\alpha$ and $C$ such that any a.e.-strongly-measurable $X$ with
$\mu_{\mathbb{R}}(\{|X| \ge A + t\}) \le C \exp(-(t / B)^\alpha)$ ($t \ge 0$, $A \ge 0$, $B > 0$)
satisfies `MemOrliczPsi α X μ` and `psiOrliczNorm α X μ ≤ K * (A + B)`. -/
theorem exists_psiOrliczNorm_le_of_subWeibull_tail {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {A B : ℝ} {X : Ω → ℝ}, 0 ≤ A → 0 < B → AEStronglyMeasurable X μ →
      (∀ t : ℝ, 0 ≤ t → μ.real {ω | A + t ≤ |X ω|} ≤ C * Real.exp (-((t / B) ^ α))) →
      MemOrliczPsi α X μ ∧ psiOrliczNorm α X μ ≤ K * (A + B) :=
  ⟨2 * max ((Real.log (3 / 2)) ^ (-(1 / α))) ((2 * C + 2) ^ (1 / α)),
    mul_pos two_pos (lt_of_lt_of_le
      (Real.rpow_pos_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)) _) (le_max_left _ _)),
    fun hA hB hX htail ↦ ⟨memOrliczPsi_of_subWeibull_tail hα hC hA hB hX htail,
      psiOrliczNorm_le_of_subWeibull_tail hα hC hA hB hX htail⟩⟩

end TailAndMoments

/-! ### Quasi-triangle inequality and convexification -/

section QuasiTriangleAndConvexification

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Quasi-triangle inequality for `eOrliczPsiNorm`** ($0 < \alpha \le 1$; exact triangle
inequality at $\alpha = 1$). -/
theorem eOrliczPsiNorm_add_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    eOrliczPsiNorm α (X + Y) μ ≤
      ENNReal.ofReal (2 ^ (1 / α - 1)) * (eOrliczPsiNorm α X μ + eOrliczPsiNorm α Y μ) := by
  rw [eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα0, eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα0,
    eOrliczPsiNorm_eq_eLuxemburgNorm_rpow hα0]
  have h1 : MeasureTheory.eLuxemburgNorm MeasureTheory.expYoung (fun ω ↦ |(X + Y) ω| ^ α) μ ≤
      MeasureTheory.eLuxemburgNorm MeasureTheory.expYoung (fun ω ↦ |X ω| ^ α) μ +
      MeasureTheory.eLuxemburgNorm MeasureTheory.expYoung (fun ω ↦ |Y ω| ^ α) μ :=
    (MeasureTheory.eLuxemburgNorm_mono_ae MeasureTheory.isYoungFunction_expYoung.monotone
      (ae_of_all _ fun ω ↦ by
        change (‖|(X + Y) ω| ^ α‖₊ : ℝ≥0) ≤ ‖|X ω| ^ α + |Y ω| ^ α‖₊
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α),
          Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) α)
            (Real.rpow_nonneg (abs_nonneg _) α))]
        exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (X ω) (Y ω)) hα0.le).trans
          (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hα0.le hα1))).trans
      (MeasureTheory.eLuxemburgNorm_add_le MeasureTheory.isYoungFunction_expYoung
        (by simpa only [Real.norm_eq_abs] using
          (hX.norm.aemeasurable.pow_const α).aestronglyMeasurable)
        (by simpa only [Real.norm_eq_abs] using
          (hY.norm.aemeasurable.pow_const α).aestronglyMeasurable))
  refine (ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hα0.le)).trans ?_
  rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (one_le_one_div hα0 hα1)

/-- Real-valued quasi-triangle inequality for `psiOrliczNorm` ($0 < \alpha \le 1$). -/
theorem psiOrliczNorm_add_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXm : MemOrliczPsi α X μ) (hYm : MemOrliczPsi α Y μ) :
    psiOrliczNorm α (X + Y) μ ≤
      2 ^ (1 / α - 1) * (psiOrliczNorm α X μ + psiOrliczNorm α Y μ) := by
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hXm, hYm⟩))
    (eOrliczPsiNorm_add_le hα0 hα1 hX hY)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_add hXm hYm] at hto

/-- The convexified exponential Young function $\widetilde{\psi}_\alpha(x) =
\exp((x + x_\alpha)^\alpha) - \exp(x_\alpha^\alpha)$ with
$x_\alpha = ((1 - \alpha)/\alpha)^{1/\alpha}$. -/
def psiOrliczConvex (α : ℝ) (x : ℝ≥0) : ℝ≥0∞ :=
  let x₀ : ℝ := ((1 - α) / α) ^ (1 / α)
  ENNReal.ofReal (Real.exp (((x : ℝ) + x₀) ^ α) - Real.exp (x₀ ^ α))

/-- Definitional expansion of `ProbabilityTheory.psiOrliczConvex`. -/
lemma psiOrliczConvex_def (α : ℝ) (x : ℝ≥0) : psiOrliczConvex α x =
    ENNReal.ofReal (Real.exp (((x : ℝ) + ((1 - α) / α) ^ (1 / α)) ^ α) -
      Real.exp ((((1 - α) / α) ^ (1 / α)) ^ α)) := rfl

/-- For $0 < \alpha < 1$, `psiOrliczConvex α` is a Young function
(`MeasureTheory.IsYoungFunction`). -/
theorem isYoungFunction_psiOrliczConvex {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MeasureTheory.IsYoungFunction (psiOrliczConvex α) := by
  set x₀ : ℝ := ((1 - α) / α) ^ (1 / α); have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hx₀ : 0 < x₀ := Real.rpow_pos_of_pos (div_pos h1α hα0) _
  have hx₀α : x₀ ^ α = (1 - α) / α := by
    dsimp [x₀]; rw [← Real.rpow_mul (div_pos h1α hα0).le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  set f : ℝ → ℝ := fun u ↦ Real.exp (u ^ α)
  have hf_conv : ConvexOn ℝ (Set.Ici x₀) f := by
    have hd1 : ∀ u ∈ Set.Ioi x₀, HasDerivAt f (α * u ^ (α - 1) * Real.exp (u ^ α)) u :=
      fun u hu ↦ by
        convert (Real.hasDerivAt_rpow_const (p := α) (Or.inl (hx₀.trans hu).ne')).exp using 1; ring
    have hd2 : ∀ u ∈ Set.Ioi x₀, HasDerivAt (fun v ↦ α * v ^ (α - 1) * Real.exp (v ^ α))
        (α * u ^ (α - 2) * (α * u ^ α - (1 - α)) * Real.exp (u ^ α)) u := fun u hu ↦ by
      have hu0 : 0 < u := hx₀.trans hu
      convert ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hu0.ne')).const_mul α).mul
        (Real.hasDerivAt_rpow_const (p := α) (Or.inl hu0.ne')).exp using 1
      have hpow2 : u ^ (α - 1) * u ^ (α - 1) = u ^ (α - 2) * u ^ α := by
        rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
      rw [show u ^ (α - 1 - 1) = u ^ (α - 2) by congr 1; ring]
      linear_combination -α ^ 2 * Real.exp (u ^ α) * hpow2
    have hdeq : ∀ u ∈ Set.Ioi x₀, deriv f =ᶠ[𝓝 u] fun v ↦ α * v ^ (α - 1) * Real.exp (v ^ α) :=
      fun u hu ↦ by filter_upwards [Ioi_mem_nhds hu] with v hv using (hd1 v hv).deriv
    refine convexOn_of_deriv2_nonneg (convex_Ici x₀)
      (Real.continuous_exp.comp_continuousOn (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le))
      (by rw [interior_Ici]; exact fun u hu ↦ (hd1 u hu).differentiableAt.differentiableWithinAt)
      (by rw [interior_Ici]; exact fun u hu ↦
        ((hd2 u hu).congr_of_eventuallyEq (hdeq u hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [show deriv^[2] f u = deriv (deriv f) u from rfl, (hdeq u hu).deriv_eq, (hd2 u hu).deriv]
    have hbr : 0 ≤ α * u ^ α - (1 - α) := by
      have := (div_le_iff₀ hα0).mp (hx₀α ▸ Real.rpow_le_rpow hx₀.le hu.le hα0.le); linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (hx₀.trans hu).le _)) hbr)
      (Real.exp_nonneg _)
  rw [MeasureTheory.isYoungFunction_iff]
  refine ⟨by simp [psiOrliczConvex_def], fun a b t₁ t₂ ht ↦ ?_, fun x ↦ ?_,
    ⟨⟨1, zero_lt_one, by simp [psiOrliczConvex_def]⟩, ⟨1, ?_⟩⟩⟩
  · have ht' : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
    have hc := hf_conv.2 (by simp : (a : ℝ) + x₀ ∈ Set.Ici x₀) (by simp : (b : ℝ) + x₀ ∈ Set.Ici x₀)
      t₁.coe_nonneg t₂.coe_nonneg ht'
    simp only [smul_eq_mul, f] at hc
    rw [show (t₁ : ℝ) * ((a : ℝ) + x₀) + (t₂ : ℝ) * ((b : ℝ) + x₀) =
        ((t₁ * a + t₂ * b : ℝ≥0) : ℝ) + x₀ by push_cast; linear_combination x₀ * ht'] at hc
    have hnn : ∀ r : ℝ≥0, 0 ≤ Real.exp (((r : ℝ) + x₀) ^ α) - Real.exp (x₀ ^ α) := fun r ↦
      sub_nonneg.mpr (Real.exp_le_exp.mpr
        (Real.rpow_le_rpow hx₀.le (by linarith [r.coe_nonneg]) hα0.le))
    have hstep : Real.exp ((((t₁ * a + t₂ * b : ℝ≥0) : ℝ) + x₀) ^ α) - Real.exp (x₀ ^ α) ≤
        (t₁ : ℝ) * (Real.exp (((a : ℝ) + x₀) ^ α) - Real.exp (x₀ ^ α)) +
        (t₂ : ℝ) * (Real.exp (((b : ℝ) + x₀) ^ α) - Real.exp (x₀ ^ α)) := by
      linear_combination hc + Real.exp (x₀ ^ α) * ht'
    simp only [psiOrliczConvex_def]
    refine (ENNReal.ofReal_le_ofReal hstep).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg (hnn a)) (mul_nonneg t₂.coe_nonneg (hnn b)),
      ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · exact (ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp
      ((NNReal.continuous_coe.add continuous_const).rpow_const fun y ↦
        Or.inl (show (y : ℝ) + x₀ ≠ 0 by linarith [y.coe_nonneg, hx₀]))).sub
      continuous_const)).continuousAt.continuousWithinAt
  · simp only [psiOrliczConvex_def, NNReal.coe_one, ENNReal.ofReal_pos, sub_pos, Real.exp_lt_exp]
    exact Real.rpow_lt_rpow hx₀.le (by linarith) hα0

/-- **Convexification norm equivalence**: for $0 < \alpha < 1$, on every probability space the
Luxemburg norm of `psiOrliczConvex α` is equivalent to `eOrliczPsiNorm α`. -/
theorem eOrliczPsiNorm_equiv_eLuxemburgNorm_psiOrliczConvex {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c C : ℝ≥0, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
      [IsProbabilityMeasure μ],
      (c : ℝ≥0∞) * eOrliczPsiNorm α X μ ≤ MeasureTheory.eLuxemburgNorm (psiOrliczConvex α) X μ ∧
      MeasureTheory.eLuxemburgNorm (psiOrliczConvex α) X μ ≤ (C : ℝ≥0∞) * eOrliczPsiNorm α X μ := by
  set x₀ : ℝ := ((1 - α) / α) ^ (1 / α)
  have hx₀ : 0 < x₀ := Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hα1) hα0) _
  set M : ℝ := Real.exp (x₀ ^ α); have hM1 : 1 < M := Real.one_lt_exp_iff.mpr (by positivity)
  set C₀ : ℝ := (M + 1) ^ (1 / α); have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (by linarith) _
  have hC₀α : C₀ ^ α = M + 1 := by
    dsimp [C₀]; rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hupper : ∀ u : ℝ, 0 ≤ u →
      Real.exp ((u / C₀ + x₀) ^ α) - Real.exp (x₀ ^ α) ≤ psiOrlicz α u := fun u hu ↦ by
    have h2 : Real.exp ((u / C₀ + x₀) ^ α) - Real.exp (x₀ ^ α) ≤
        M * (Real.exp ((M + 1)⁻¹ * u ^ α) - 1) := by
      have := Real.exp_le_exp.mpr
        (Real.rpow_add_le_add_rpow (div_nonneg hu hC₀_pos.le) hx₀.le hα0.le hα1.le)
      rw [Real.exp_add, Real.div_rpow hu hC₀_pos.le, hC₀α,
        show u ^ α / (M + 1) = (M + 1)⁻¹ * u ^ α by ring] at this
      dsimp only [M] at this ⊢; linarith
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (u ^ α))
      (div_nonneg (by linarith : (0 : ℝ) ≤ M) (by linarith : (0 : ℝ) ≤ M + 1))
      (div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ M + 1)) (by field_simp)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, one_div] at hconv
    have hlin : (M + 1) * (Real.exp ((M + 1)⁻¹ * u ^ α) - 1) ≤ Real.exp (u ^ α) - 1 := by
      have := mul_le_mul_of_nonneg_left hconv (by linarith : (0 : ℝ) ≤ M + 1)
      have : (M + 1) * (M / (M + 1) + (M + 1)⁻¹ * Real.exp (u ^ α)) =
          M + Real.exp (u ^ α) := by field_simp
      linarith
    have hnn : 0 ≤ Real.exp ((M + 1)⁻¹ * u ^ α) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    dsimp [psiOrlicz]; nlinarith
  set A : ℝ := (2 * Real.log (2 * M + 16) / Real.log (3 / 2)) ^ (1 / α)
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hA_pos : 0 < A :=
    Real.rpow_pos_of_pos (div_pos (mul_pos two_pos (Real.log_pos (by linarith))) hlog32) _
  have hAα : A ^ α = 2 * Real.log (2 * M + 16) / Real.log (3 / 2) := by
    dsimp [A]; rw [← Real.rpow_mul (div_nonneg (mul_nonneg zero_le_two
      (Real.log_pos (by linarith)).le) hlog32.le), one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hlower : ∀ u : ℝ, 0 ≤ u →
      psiOrlicz α (u / A) ≤ (1 / 2 : ℝ) * (Real.exp ((u + x₀) ^ α) - M) + 1 / 2 := fun u hu ↦ by
    have h1' : u ^ α ≤ (u + x₀) ^ α := Real.rpow_le_rpow hu (by linarith) hα0.le
    by_cases hbig : Real.exp ((u + x₀) ^ α) ≤ 2 * M + 16
    · have hdiv : (u / A) ^ α ≤ Real.log (3 / 2) := by
        rw [Real.div_rpow hu hA_pos.le, hAα,
          div_le_iff₀ (div_pos (mul_pos two_pos (Real.log_pos (by linarith))) hlog32)]
        have : Real.log (3 / 2) * (2 * Real.log (2 * M + 16) / Real.log (3 / 2)) =
            2 * Real.log (2 * M + 16) := by field_simp [hlog32.ne']
        linarith [(Real.le_log_iff_exp_le (by linarith)).mpr hbig,
          Real.log_pos (by linarith : (1 : ℝ) < 2 * M + 16)]
      have := (Real.exp_le_exp.mpr hdiv).trans_eq (Real.exp_log (by norm_num))
      have : 0 ≤ Real.exp ((u + x₀) ^ α) - M :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (Real.rpow_le_rpow hx₀.le (by linarith) hα0.le))
      dsimp [psiOrlicz]; linarith
    · push Not at hbig
      have hA2 : 2 ≤ A ^ α := by
        rw [hAα, le_div_iff₀ hlog32]
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2)
          (by linarith : (3 / 2 : ℝ) ≤ 2 * M + 16)]
      have hhalf : (u / A) ^ α ≤ (u + x₀) ^ α / 2 := by
        rw [Real.div_rpow hu hA_pos.le]
        exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hu α) two_pos hA2).trans
          (div_le_div_of_nonneg_right h1' zero_le_two)
      have hlog4 : 2 * Real.log 4 ≤ Real.log (2 * M + 16) := by
        rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 4), show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hexp_qtr : Real.exp ((u / A) ^ α) ≤ Real.exp ((u + x₀) ^ α) / 4 :=
        (Real.exp_le_exp.mpr (by linarith [(Real.log_lt_iff_lt_exp (by linarith)).mpr hbig] :
          (u / A) ^ α ≤ (u + x₀) ^ α - Real.log 4)).trans_eq
          (by rw [Real.exp_sub, Real.exp_log (by norm_num)])
      dsimp [psiOrlicz]; linarith
  set Ann : ℝ≥0 := ⟨A, hA_pos.le⟩; set Cnn : ℝ≥0 := ⟨C₀, hC₀_pos.le⟩
  have hAnn_pos : 0 < Ann := NNReal.coe_pos.mp hA_pos
  have hCnn_pos : 0 < Cnn := NNReal.coe_pos.mp hC₀_pos
  refine ⟨Ann⁻¹, Cnn, inv_pos.mpr hAnn_pos, hCnn_pos, fun {Ω} _ X μ _ ↦ ⟨?_, ?_⟩⟩
  · have hA0 : (Ann : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hAnn_pos.ne'
    rw [ENNReal.coe_inv hAnn_pos.ne', MeasureTheory.eLuxemburgNorm_def, eOrliczPsiNorm_def]
    refine le_iInf₂ fun (d : ℝ≥0) (hd : 0 < d) ↦ le_iInf fun hint ↦ ?_
    rw [ENNReal.inv_mul_le_iff hA0 ENNReal.coe_ne_top]
    have hint' : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / ((Ann * d : ℝ≥0) : ℝ))) ∂μ ≤ 1 := by
      have hpt : ∀ ω, ENNReal.ofReal (psiOrlicz α (|X ω| / ((Ann * d : ℝ≥0) : ℝ))) ≤
          ENNReal.ofReal (1 / 2 : ℝ) * psiOrliczConvex α (‖X ω‖₊ / d) +
            ENNReal.ofReal (1 / 2 : ℝ) := fun ω ↦ by
        rw [show |X ω| / ((Ann * d : ℝ≥0) : ℝ) = (|X ω| / (d : ℝ)) / A by
          change |X ω| / (A * (d : ℝ)) = _; rw [mul_comm A, div_div], psiOrliczConvex_def]
        have hcoe : ((‖X ω‖₊ / d : ℝ≥0) : ℝ) = |X ω| / (d : ℝ) := by simp [NNReal.coe_div]
        have hnn : 0 ≤ Real.exp ((((‖X ω‖₊ / d : ℝ≥0) : ℝ) + x₀) ^ α) - Real.exp (x₀ ^ α) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr
            (Real.rpow_le_rpow hx₀.le (by linarith [(‖X ω‖₊ / d).coe_nonneg]) hα0.le))
        rw [← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hnn) (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hcoe]; exact hlower (|X ω| / (d : ℝ)) (by positivity)
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const, measure_univ, mul_one]
      exact (add_le_add (mul_le_mul_of_nonneg_left hint zero_le) le_rfl).trans_eq (by
        rw [mul_one, ← ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (0 : ℝ) ≤ 1 / 2 by norm_num)]; norm_num)
    exact (iInf₂_le_of_le (Ann * d) (mul_pos hAnn_pos hd) (iInf_le _ hint')).trans_eq
      (ENNReal.coe_mul Ann d)
  · have hC0 : (Cnn : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hCnn_pos.ne'
    rw [← ENNReal.inv_mul_le_iff hC0 ENNReal.coe_ne_top, MeasureTheory.eLuxemburgNorm_def,
      eOrliczPsiNorm_def]
    refine le_iInf₂ fun (d : ℝ≥0) (hd : 0 < d) ↦ le_iInf fun hint ↦ ?_
    have hint' : ∫⁻ ω, psiOrliczConvex α (‖X ω‖₊ / (Cnn * d)) ∂μ ≤ 1 :=
      (lintegral_mono fun ω ↦ by
        rw [psiOrliczConvex_def]; refine ENNReal.ofReal_le_ofReal ?_
        rw [show ((‖X ω‖₊ / (Cnn * d) : ℝ≥0) : ℝ) = (|X ω| / (d : ℝ)) / C₀ by
          rw [NNReal.coe_div]; change |X ω| / (C₀ * (d : ℝ)) = _; rw [mul_comm C₀, div_div]]
        exact hupper (|X ω| / (d : ℝ)) (by positivity)).trans hint
    refine (mul_le_mul_of_nonneg_left
      (iInf₂_le_of_le (Cnn * d) (mul_pos hCnn_pos hd) (iInf_le _ hint')) zero_le).trans_eq ?_
    rw [ENNReal.coe_mul, ← mul_assoc, ENNReal.inv_mul_cancel hC0 ENNReal.coe_ne_top, one_mul]

end QuasiTriangleAndConvexification

/-! ### Pisier's maximal inequality and `n = 1` sharpness counterexample -/

section PisierMaximal

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma pisier_max_bound_core {α : ℝ} (hα0 : 0 < α) {n : ℕ} (hn : 2 ≤ n)
    {Y : Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hYm : ∀ i, AEStronglyMeasurable (Y i) μ) (hmem : ∀ i, MemOrliczPsi α (Y i) μ) :
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    psiOrliczNorm α (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y i ω|)) μ ≤
      (8 / Real.log 2) ^ (1 / α) *
        (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psiOrliczNorm α (Y i) μ)) *
        (Real.log (n : ℝ)) ^ (1 / α) := by
  dsimp only; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set Z : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y i ω|)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psiOrliczNorm α (Y i) μ)
  have hM_nn : 0 ≤ M := (psiOrliczNorm_nonneg α (Y ⟨0, by omega⟩) μ).trans
    (Finset.le_sup' (fun i ↦ psiOrliczNorm α (Y i) μ) (Finset.mem_univ _))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlogn
  set K : ℝ := (8 / Real.log 2) ^ (1 / α)
  have hKpos : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hZ0 : Z =ᵐ[μ] 0 := by
      have hall : ∀ i : Fin n, Y i =ᵐ[μ] 0 := fun i ↦
        ae_zero_of_psiOrliczNorm_eq_zero hα0 (hYm i) (hmem i) <|
          le_antisymm (hM0 ▸ Finset.le_sup' (fun j ↦ psiOrliczNorm α (Y j) μ) (Finset.mem_univ i))
            (psiOrliczNorm_nonneg _ _ _)
      filter_upwards [ae_all_iff.mpr hall] with ω hω
      exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [hω i])
        ((abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |Y i ω|) (Finset.mem_univ ⟨0, by omega⟩)))
    change psiOrliczNorm α Z μ ≤ K * M * (Real.log (n : ℝ)) ^ (1 / α)
    rw [psiOrliczNorm_congr_ae hZ0, psiOrliczNorm_zero hα0, ← hM0, mul_zero, zero_mul]
  · set lam : ℝ := K * M * (Real.log (n : ℝ)) ^ (1 / α); have hlam_pos : 0 < lam := by positivity
    set B : ℝ := (lam / M) ^ α
    have hBeq : B = (8 / Real.log 2) * Real.log (n : ℝ) := by
      have hKα : K ^ α = 8 / Real.log 2 := by
        dsimp [K]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
      dsimp [B]; rw [show lam / M = K * (Real.log (n : ℝ)) ^ (1 / α) by
          dsimp [lam]; field_simp [hM_pos.ne'],
        Real.mul_rpow hKpos.le (Real.rpow_nonneg hlogn_pos.le _), hKα,
        ← Real.rpow_mul hlogn_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hB_ge4 : 4 ≤ B := by rw [hBeq, div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    have hB_pos : 0 < B := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog2_le : Real.log 2 ≤ 2 * Real.log (3 / 2) := by
      have := Real.log_le_log two_pos (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ (2 : ℕ))
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hpt : ∀ ω, ENNReal.ofReal (psiOrlicz α (|Z ω| / lam)) ≤
        ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / (4 * (n : ℝ))) *
          ∑ i : Fin n, ENNReal.ofReal (Real.exp ((|Y i ω| / M) ^ α)) := fun ω ↦ by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |Y j ω|)
      have hpow : (|Z ω| / lam) ^ α = (|Y i ω| / M) ^ α / B := by
        rw [show |Z ω| = |Y i ω| by dsimp only [Z]; rw [hi, abs_abs]]
        dsimp [B]; rw [← Real.div_rpow (div_nonneg (abs_nonneg _) hM_pos.le)
          (div_nonneg hlam_pos.le hM_pos.le), div_div_div_cancel_right₀ hM_pos.ne']
      by_cases hsmall : (|Y i ω| / M) ^ α ≤ B * Real.log (3 / 2)
      · refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
        dsimp [psiOrlicz]; rw [hpow]
        have := (Real.exp_le_exp.mpr ((div_le_iff₀ hB_pos).mpr (by linarith))).trans_eq
          (Real.exp_log (by norm_num)); linarith
      · push Not at hsmall
        have hstep : psiOrlicz α (|Z ω| / lam) ≤
            (1 / (4 * (n : ℝ))) * Real.exp ((|Y i ω| / M) ^ α) := by
          have h4n : Real.log (4 * (n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
            rw [Real.log_mul (by norm_num) hn_pos.ne', show Real.log 4 = 2 * Real.log 2 by
              rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring]; linarith
          have h3n : 3 * Real.log (n : ℝ) ≤ (3 / 4) * (B * Real.log (3 / 2)) := by
            have : 3 * Real.log (n : ℝ) = (3 / 8) * B * Real.log 2 := by
              rw [hBeq]; field_simp [hlog2.ne']
            nlinarith
          have hinv : (3 / 4 : ℝ) ≤ 1 - B⁻¹ := by
            have : B⁻¹ ≤ 1 / 4 := (inv_le_comm₀ hB_pos (by norm_num)).mpr (by norm_num; linarith)
            linarith
          have hlog4n : Real.log (4 * (n : ℝ)) ≤ (1 - B⁻¹) * (|Y i ω| / M) ^ α :=
            (h4n.trans h3n).trans (mul_le_mul hinv hsmall.le (by positivity) (by linarith))
          have hsub : (|Z ω| / lam) ^ α ≤ (|Y i ω| / M) ^ α - Real.log (4 * (n : ℝ)) := by
            rw [hpow, show (|Y i ω| / M) ^ α / B = B⁻¹ * (|Y i ω| / M) ^ α by ring]; linarith
          have := (Real.exp_le_exp.mpr hsub).trans_eq
            (by rw [Real.exp_sub, Real.exp_log (by positivity), div_eq_inv_mul, ← one_div])
          dsimp [psiOrlicz]; linarith
        refine (ENNReal.ofReal_le_ofReal hstep).trans (le_add_of_nonneg_of_le zero_le ?_)
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j : Fin n ↦ ENNReal.ofReal (Real.exp ((|Y j ω| / M) ^ α)))
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)) zero_le
    have hint_le1 : ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|Z ω| / lam)) ∂μ ≤ 1 := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i _ ↦ by
          simpa only [Real.norm_eq_abs] using
            (((hYm i).norm.aemeasurable.div_const M).pow_const α).exp.ennreal_ofReal]
      have hsum : ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal (Real.exp ((|Y i ω| / M) ^ α)) ∂μ ≤
          ENNReal.ofReal (2 * (n : ℝ)) :=
        (Finset.sum_le_sum fun i _ ↦ lintegral_exp_div_le_two hα0 (hYm i) (hmem i) hM_pos
          (Finset.le_sup' (fun j ↦ psiOrliczNorm α (Y j) μ) (Finset.mem_univ i))).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
              mul_comm])
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum zero_le)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_one]; congr 1; field_simp [hn_pos.ne']; ring
    set lamNN : ℝ≥0 := ⟨lam, hlam_pos.le⟩
    exact ENNReal.toReal_le_of_le_ofReal hlam_pos.le (by
      rw [show ENNReal.ofReal lam = (lamNN : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := lamNN)]
      exact iInf₂_le_of_le lamNN (NNReal.coe_pos.2 hlam_pos) (iInf_le _ hint_le1))

/-- **Pisier's maximal inequality**: for every $\alpha > 0$, there exists $K > 0$ depending only on
$\alpha$ such that for $n \ge 2$ and any finite family $Y : \mathrm{Fin}\,n \to \Omega \to
\mathbb{R}$ in $L^{\psi_\alpha}(\mu)$ (no independence needed),
`‖max_i |Y i|‖_{ψ_α} ≤ K * (max_i ‖Y i‖_{ψ_α}) * (log n)^(1/α)`. -/
theorem exists_pisier_max_psiOrliczNorm_le {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} (hn : 2 ≤ n) (Y : Fin n → Ω → ℝ),
      (∀ i, AEStronglyMeasurable (Y i) μ) → (∀ i, MemOrliczPsi α (Y i) μ) →
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      psiOrliczNorm α (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y i ω|)) μ ≤
        K * (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psiOrliczNorm α (Y i) μ)) *
          (Real.log (n : ℝ)) ^ (1 / α) :=
  ⟨(8 / Real.log 2) ^ (1 / α),
    Real.rpow_pos_of_pos (by have := Real.log_pos one_lt_two; positivity) _,
    fun hn _ hYm hmem ↦ pisier_max_bound_core hα hn hYm hmem⟩

/-- **Pisier's maximal inequality for all $n \ge 1$** using $\log(\max(n, 2))$. -/
theorem exists_pisier_max_psiOrliczNorm_le_max_two {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → Ω → ℝ),
      (∀ i, AEStronglyMeasurable (Y i) μ) → (∀ i, MemOrliczPsi α (Y i) μ) →
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      psiOrliczNorm α (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y i ω|)) μ ≤
        K * (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psiOrliczNorm α (Y i) μ)) *
          (Real.log ((max n 2 : ℕ) : ℝ)) ^ (1 / α) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := max ((8 / Real.log 2) ^ (1 / α)) ((Real.log 2) ^ (-(1 / α)))
  refine ⟨K, lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _),
    fun {Ω} _ {μ} _ {n} hn Y hYm hmem ↦ ?_⟩
  dsimp only; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_cases hn2 : 2 ≤ n
  · rw [Nat.max_eq_left hn2]
    have hM_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psiOrliczNorm α (Y i) μ) :=
      (psiOrliczNorm_nonneg α (Y ⟨0, by omega⟩) μ).trans
        (Finset.le_sup' (fun i ↦ psiOrliczNorm α (Y i) μ) (Finset.mem_univ _))
    exact (pisier_max_bound_core hα hn2 hYm hmem).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn)
        (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) _))
  · have hn1 : n = 1 := by omega
    subst hn1; rw [show ((max 1 2 : ℕ) : ℝ) = 2 by norm_num,
      show (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 1 ↦ |Y i ω|)) =
        fun ω ↦ |Y 0 ω| from funext fun ω ↦ le_antisymm
          (Finset.sup'_le _ _ fun i _ ↦ by rw [Subsingleton.elim i 0])
          (Finset.le_sup' (fun i : Fin 1 ↦ |Y i ω|) (Finset.mem_univ 0)),
      show Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 1 ↦ psiOrliczNorm α (Y i) μ) =
        psiOrliczNorm α (Y 0) μ from le_antisymm
          (Finset.sup'_le _ _ fun i _ ↦ by rw [Subsingleton.elim i 0])
          (Finset.le_sup' (fun i : Fin 1 ↦ psiOrliczNorm α (Y i) μ) (Finset.mem_univ 0)),
      psiOrliczNorm_abs]
    have h1 : 1 ≤ K * (Real.log 2) ^ (1 / α) := by
      have hmul := mul_le_mul_of_nonneg_right (le_max_right _ _ : (Real.log 2) ^ (-(1 / α)) ≤ K)
        (Real.rpow_nonneg hlog2.le (1 / α))
      rwa [← Real.rpow_add hlog2, neg_add_cancel, Real.rpow_zero] at hmul
    exact (le_mul_of_one_le_left (psiOrliczNorm_nonneg _ _ _) h1).trans_eq (by ring)

/-- **Sharpness counterexample at $n = 1$**: for `Y : Fin 1 → Ω → ℝ` constantly equal to $1$,
the Pisier bound with $(\log 1)^{1/\alpha} = 0$ fails for every $K \in \mathbb{R}$. -/
theorem not_pisier_max_psiOrliczNorm_le_fin_one {α : ℝ} (hα : 0 < α)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (K : ℝ) :
    let Y : Fin 1 → Ω → ℝ := fun _ _ ↦ 1
    ¬ (psiOrliczNorm α (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y i ω|)) μ ≤
        K * (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psiOrliczNorm α (Y i) μ)) *
          (Real.log (1 : ℝ)) ^ (1 / α)) := by
  intro Y hle
  rw [show (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 1 ↦ |Y i ω|)) =
      fun _ ↦ (1 : ℝ) from funext fun _ ↦
        le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp [Y]) (by simp [Y]),
    psiOrliczNorm_const hα, abs_one, Real.log_one,
    Real.zero_rpow (one_div_pos.mpr hα).ne', mul_zero] at hle
  linarith [div_pos zero_lt_one (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) (1 / α))]

end PisierMaximal

/-! ### Sub-exponential Bernstein tail and $L^p$ moment inequalities for $\psi_1$ sums -/

section BernsteinPsiOne

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exp_sub_one_sub_le_sq_exp_abs (u : ℝ) :
    Real.exp u - 1 - u ≤ u ^ 2 * Real.exp |u| := by
  by_cases h1 : |u| ≤ 1
  · have h := abs_le.mp (Real.exp_bound (x := u) h1 (n := 2) (by norm_num))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial_succ], sq_abs] at h
    nlinarith [Real.one_le_exp (abs_nonneg u), sq_nonneg u]
  · push Not at h1; rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at h1 ⊢
      linarith [le_mul_of_one_le_left (Real.exp_nonneg u) (by nlinarith : 1 ≤ u ^ 2)]
    · rw [abs_of_nonpos hu] at h1 ⊢
      nlinarith [Real.exp_le_one_iff.mpr hu, Real.one_le_exp (neg_nonneg.mpr hu)]

private lemma hasSubexponentialMGF_of_memOrliczPsi_one {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ)
    (hmean : μ[X] = 0) {τ : ℝ} (hτ : 0 < τ) (hle : psiOrliczNorm 1 X μ ≤ τ) :
    TauCeti.Probability.HasSubexponentialMGF X (4 * τ) μ := by
  have hintX : Integrable X μ := hmem.integrable zero_lt_one hX
  have hexp_le2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / τ)) ∂μ ≤ 2 := by
    simpa [Real.rpow_one] using lintegral_exp_div_le_two zero_lt_one hX hmem hτ hle
  have hint_exp_abs : Integrable (fun ω ↦ Real.exp (|X ω| / τ)) μ :=
    ⟨Real.continuous_exp.comp_aestronglyMeasurable
      ((continuous_id.div_const τ).comp_aestronglyMeasurable hX.norm),
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
        (hexp_le2.trans_lt ENNReal.ofNat_lt_top)⟩
  have hint_bound : ∫ ω, Real.exp (|X ω| / τ) ∂μ ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hint_exp_abs.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hexp_le2)
  have hint_exp_t : ∀ t : ℝ, |t| ≤ (4 * τ)⁻¹ → Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
    fun t ht ↦ hint_exp_abs.mono' (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
          rw [abs_mul, ← inv_mul_eq_div]
          exact mul_le_mul_of_nonneg_right (ht.trans (inv_anti₀ hτ (by linarith))) (abs_nonneg _)))
  refine ⟨by positivity, hintX, fun t ht ↦ by simpa [hmean] using hint_exp_t t ht, fun t ht ↦ ?_⟩
  simp only [hmean, sub_zero]; rw [mgf]
  have hhalf : |t| * τ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right ht hτ.le
    rwa [show (4 * τ)⁻¹ * τ = 1 / 4 by field_simp [hτ.ne']] at this
  have hpt_bound : ∀ ω, Real.exp (t * X ω) ≤
      1 + t * X ω + (4 * τ) ^ 2 * t ^ 2 / 2 * Real.exp (|X ω| / τ) := fun ω ↦ by
    set y : ℝ := |X ω| / τ
    have hsq_exp : y ^ 2 ≤ 8 * Real.exp (y / 2) := by
      have h3 := Real.pow_div_factorial_le_exp (y / 2) (by positivity) 2
      rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial_succ]] at h3; linarith
    have habs : |t * X ω| ≤ y / 2 := by
      rw [abs_mul, show |t| * |X ω| = (|t| * τ) * y by dsimp [y]; field_simp [hτ.ne']]
      nlinarith [div_nonneg (abs_nonneg (X ω)) hτ.le]
    have h2 : (t * X ω) ^ 2 * Real.exp |t * X ω| ≤ (4 * τ) ^ 2 * t ^ 2 / 2 * Real.exp y := by
      rw [show (t * X ω) ^ 2 = t ^ 2 * τ ^ 2 * y ^ 2 by
        dsimp [y]; rw [div_pow, sq_abs]; field_simp [hτ.ne']]
      calc t ^ 2 * τ ^ 2 * y ^ 2 * Real.exp |t * X ω|
          ≤ t ^ 2 * τ ^ 2 * (8 * Real.exp (y / 2)) * Real.exp |t * X ω| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_exp (by positivity)) (Real.exp_nonneg _)
        _ = (4 * τ) ^ 2 * t ^ 2 / 2 * Real.exp (y / 2 + |t * X ω|) := by rw [Real.exp_add]; ring
        _ ≤ (4 * τ) ^ 2 * t ^ 2 / 2 * Real.exp y :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    linarith [exp_sub_one_sub_le_sq_exp_abs (t * X ω)]
  have hint_1t : Integrable (fun ω ↦ 1 + t * X ω) μ :=
    (integrable_const (1 : ℝ)).add (hintX.const_mul t)
  have hrhs_eval : ∫ ω, ((1 + t * X ω) + (4 * τ) ^ 2 * t ^ 2 / 2 * Real.exp (|X ω| / τ)) ∂μ ≤
      1 + (4 * τ) ^ 2 * t ^ 2 := by
    rw [integral_add hint_1t (hint_exp_abs.const_mul _),
      integral_add (integrable_const (1 : ℝ)) (hintX.const_mul t), integral_const, probReal_univ,
      one_smul, integral_const_mul, hmean, mul_zero, add_zero, integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hint_bound (by positivity : 0 ≤ (4 * τ) ^ 2 * t ^ 2 / 2)]
  exact ((integral_mono (hint_exp_t t ht) (hint_1t.add (hint_exp_abs.const_mul _)) hpt_bound).trans
    hrhs_eval).trans (by linarith [Real.add_one_le_exp ((4 * τ) ^ 2 * t ^ 2)])

/-- **Sub-exponential Bernstein tail inequality for $\psi_1$ sums**: there exists an absolute
constant $K > 0$ such that for any $n \ge 1$ and independent centered $X_1, \dots, X_n$ with
$\|X_i\|_{\psi_1} \le \tau$ ($\tau > 0$),
`μ.real {ω | t ≤ |∑ i, X i ω|} ≤ 2 * exp (-(1 / K) * min (t ^ 2 / (n * τ ^ 2)) (t / τ))`. -/
theorem exists_bernstein_tail_of_memOrliczPsi_one :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 0 < n → ∀ {X : Fin n → Ω → ℝ} {τ : ℝ}, 0 < τ → iIndepFun X μ →
      (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, MemOrliczPsi 1 (X i) μ) →
      (∀ i, μ[X i] = 0) → (∀ i, psiOrliczNorm 1 (X i) μ ≤ τ) → ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |∑ i, X i ω|} ≤
          2 * Real.exp (-(1 / K) * min (t ^ 2 / ((n : ℝ) * τ ^ 2)) (t / τ)) := by
  refine ⟨128, by norm_num, fun {Ω} _ {μ} _ {n} hn {X} {τ} hτ hindep hXm hmem hmean hle t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, min_self,
      mul_zero, Real.exp_zero, mul_one]
    exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)).trans one_le_two
  · have hbern := ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF
      (s := Finset.univ) hindep (by positivity : 0 < 4 * τ)
      (fun i _ ↦ hasSubexponentialMGF_of_memOrliczPsi_one (hXm i) (hmem i) (hmean i) hτ (hle i))
      (fun i _ ↦ hmean i) ht_pos
    refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden_pos : 0 < 4 * ((n : ℝ) * (4 * τ) ^ 2 + (4 * τ) * t) := by positivity
    rw [Finset.card_univ, Fintype.card_fin,
      show -t ^ 2 / (4 * ((n : ℝ) * (4 * τ) ^ 2 + (4 * τ) * t)) =
        -(t ^ 2 / (4 * ((n : ℝ) * (4 * τ) ^ 2 + (4 * τ) * t))) by ring]
    rcases le_total ((n : ℝ) * (4 * τ) ^ 2) ((4 * τ) * t) with h | h
    · have : (1 / 128 : ℝ) * (t / τ) ≤ t ^ 2 / (4 * ((n : ℝ) * (4 * τ) ^ 2 + (4 * τ) * t)) := by
        rw [show (1 / 128 : ℝ) * (t / τ) = t / (128 * τ) by ring,
          div_le_div_iff₀ (by positivity) hden_pos]; nlinarith [mul_pos hτ ht_pos, sq_nonneg t]
      nlinarith [min_le_right (t ^ 2 / ((n : ℝ) * τ ^ 2)) (t / τ)]
    · have : (1 / 128 : ℝ) * (t ^ 2 / ((n : ℝ) * τ ^ 2)) ≤
          t ^ 2 / (4 * ((n : ℝ) * (4 * τ) ^ 2 + (4 * τ) * t)) := by
        rw [show (1 / 128 : ℝ) * (t ^ 2 / ((n : ℝ) * τ ^ 2)) =
          t ^ 2 / (128 * ((n : ℝ) * τ ^ 2)) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by nlinarith)
      nlinarith [min_le_left (t ^ 2 / ((n : ℝ) * τ ^ 2)) (t / τ)]

private lemma gamma_add_one_le_mul_rpow {q : ℝ} (hq : 1 / 2 ≤ q) :
    Real.Gamma (q + 1) ≤ (7 * 343 ^ 2 * Real.exp 3 * q) ^ q := by
  have hq0 : 0 < q := by linarith
  have hrec : Real.Gamma (q + 1) ≤ Real.Gamma (q + 2) := by
    rw [show q + 2 = (q + 1) + 1 by ring, Real.Gamma_add_one (show q + 1 ≠ 0 by linarith)]
    nlinarith [Real.Gamma_pos_of_pos (show 0 < q + 1 by linarith)]
  have hG2 : Real.Gamma (q + 2) ≤ (q + 3) ^ (q + 3) := by
    convert Real.Gamma_le_add_one_rpow (x := q + 2) (by linarith) using 2 <;> ring
  have h343 : (343 : ℝ) ≤ (343 ^ 2 : ℝ) ^ q :=
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num :
      (343 : ℝ) = (343 ^ 2 : ℝ) ^ (1 / 2 : ℝ)).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq)
  have hq3 : q ^ (3 : ℝ) ≤ (Real.exp 3) ^ q :=
    (Real.rpow_le_rpow hq0.le (by linarith [Real.add_one_le_exp q] : q ≤ Real.exp q)
      (by norm_num)).trans_eq (by rw [← Real.exp_mul, ← Real.exp_mul, mul_comm])
  have hcube : (q + 3) ^ (3 : ℝ) ≤ (343 ^ 2 : ℝ) ^ q * (Real.exp 3) ^ q :=
    (Real.rpow_le_rpow (by linarith) (by linarith : q + 3 ≤ 7 * q) (by norm_num)).trans <| by
      rw [Real.mul_rpow (by norm_num) hq0.le, show (7 : ℝ) ^ (3 : ℝ) = 343 by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
      exact mul_le_mul h343 hq3 (by positivity) (by positivity)
  calc Real.Gamma (q + 1) ≤ (q + 3) ^ q * (q + 3) ^ (3 : ℝ) :=
        (hrec.trans hG2).trans_eq (Real.rpow_add (by linarith) q 3)
    _ ≤ (7 * q) ^ q * ((343 ^ 2 : ℝ) ^ q * (Real.exp 3) ^ q) :=
        mul_le_mul (Real.rpow_le_rpow (by linarith) (by linarith) hq0.le) hcube
          (by positivity) (by positivity)
    _ = (7 * 343 ^ 2 * Real.exp 3 * q) ^ q := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring

/-- **Sub-exponential Bernstein $L^p$ moment inequality for $\psi_1$ sums**: there exists an
absolute constant $K > 0$ such that for any $n \in \mathbb{N}$, independent centered
$X_1, \dots, X_n$ with $\|X_i\|_{\psi_1} \le \tau$ ($\tau > 0$), and $p \ge 1$,
`(∫ ω, |∑ i, X i ω| ^ p ∂μ) ^ (1 / p) ≤ K * (Real.sqrt (p * n) * τ + p * τ)`. -/
theorem exists_bernstein_lp_moment_of_memOrliczPsi_one :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} {X : Fin n → Ω → ℝ} {τ : ℝ}, 0 < τ → iIndepFun X μ →
      (∀ i, AEStronglyMeasurable (X i) μ) → (∀ i, MemOrliczPsi 1 (X i) μ) →
      (∀ i, μ[X i] = 0) → (∀ i, psiOrliczNorm 1 (X i) μ ≤ τ) → ∀ p : ℝ, 1 ≤ p →
        (∫ ω, |∑ i, X i ω| ^ p ∂μ) ^ (1 / p) ≤
          K * (Real.sqrt (p * (n : ℝ)) * τ + p * τ) := by
  obtain ⟨K₀, hK₀, hbern⟩ := exists_bernstein_tail_of_memOrliczPsi_one
  set CG : ℝ := 7 * 343 ^ 2 * Real.exp 3; have hCG : 0 < CG := by positivity
  set M₀ : ℝ := max (2 * Real.sqrt (CG * K₀)) (2 * CG * K₀)
  have hM₀ : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨2 * M₀, by positivity, fun {Ω} _ {μ} _ {n} {X} {τ} hτ hindep hXm hmem hmean hle p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero, Real.zero_rpow hp_pos.ne',
      integral_zero, Real.zero_rpow (one_div_pos.mpr hp_pos).ne']; positivity
  · set S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    have hSm : AEStronglyMeasurable S μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hXm i
    set b₁ : ℝ := 1 / (K₀ * (n : ℝ) * τ ^ 2); set b₂ : ℝ := 1 / (K₀ * τ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hb₁ : 0 < b₁ := by positivity
    have hb₂ : 0 < b₂ := by positivity
    have htail : ∀ t : ℝ, 0 ≤ t → μ {ω | t ≤ |S ω|} ≤
        ENNReal.ofReal (2 * Real.exp (-b₁ * t ^ (2 : ℝ))) +
        ENNReal.ofReal (2 * Real.exp (-b₂ * t ^ (1 : ℝ))) := fun t ht ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      have h1 : (μ {ω | t ≤ |S ω|}).toReal ≤
          2 * Real.exp (-(1 / K₀) * min (t ^ 2 / ((n : ℝ) * τ ^ 2)) (t / τ)) := by
        simpa only [measureReal_def] using hbern hn hτ hindep hXm hmem hmean hle t ht
      have hmin : Real.exp (-(1 / K₀) * min (t ^ 2 / ((n : ℝ) * τ ^ 2)) (t / τ)) ≤
          Real.exp (-b₁ * t ^ (2 : ℝ)) + Real.exp (-b₂ * t ^ (1 : ℝ)) := by
        rw [Real.rpow_two, Real.rpow_one]
        rcases le_total (t ^ 2 / ((n : ℝ) * τ ^ 2)) (t / τ) with h | h
        · rw [min_eq_left h, show -(1 / K₀) * (t ^ 2 / ((n : ℝ) * τ ^ 2)) = -b₁ * t ^ 2 by
            dsimp [b₁]; ring]; linarith [Real.exp_pos (-b₂ * t)]
        · rw [min_eq_right h, show -(1 / K₀) * (t / τ) = -b₂ * t by dsimp [b₂]; ring]
          linarith [Real.exp_pos (-b₁ * t ^ 2)]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq
        (ENNReal.ofReal_add (by positivity) (by positivity))
    have hI : ∀ (r b : ℝ), 0 < r → 0 < b →
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-b * t ^ r)) *
          ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (2 * (b ^ (-p / r) * (1 / r) * Real.Gamma (p / r))) := fun r b hr hb ↦ by
      have hint := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := r) (s := p - 1) (by linarith)
        hr hb).const_mul 2
      have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-b * t ^ r)) *
          ENNReal.ofReal (t ^ (p - 1)) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * (t ^ (p - 1) * Real.exp (-b * t ^ r))) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity),
        integral_const_mul,
        integral_rpow_mul_exp_neg_mul_rpow (p := r) (q := p - 1) (b := b) hr (by linarith) hb,
        show p - 1 + 1 = p by ring]
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (|S ω| ^ p) ∂μ ≤
        ENNReal.ofReal (p * b₁ ^ (-p / 2) * Real.Gamma (p / 2) +
          2 * p * b₂ ^ (-p) * Real.Gamma p) := by
      rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ fun _ ↦ abs_nonneg _)
        hSm.norm.aemeasurable hp_pos]
      have hmono : ∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t ≤ |S a|} * ENNReal.ofReal (t ^ (p - 1)) ≤
          ENNReal.ofReal (2 * (b₁ ^ (-p / 2) * (1 / 2) * Real.Gamma (p / 2))) +
          ENNReal.ofReal (2 * (b₂ ^ (-p / 1) * (1 / 1) * Real.Gamma (p / 1))) := by
        rw [← hI 2 b₁ two_pos hb₁, ← hI 1 b₂ zero_lt_one hb₂, ← lintegral_add_left (by fun_prop)]
        exact setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (htail t ht.le) zero_le
      refine (mul_le_mul_of_nonneg_left hmono zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_add
          (by have := Real.Gamma_pos_of_pos (show 0 < p / 2 by linarith); positivity)
          (by have := Real.Gamma_pos_of_pos (show 0 < p / 1 by linarith); positivity),
        ← ENNReal.ofReal_mul hp_pos.le]
      congr 1; simp only [div_one, mul_one]; ring
    have hint_le : ∫ ω, |S ω| ^ p ∂μ ≤
        p * b₁ ^ (-p / 2) * Real.Gamma (p / 2) + 2 * p * b₂ ^ (-p) * Real.Gamma p := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (hSm.norm.aemeasurable.pow_const p).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal
        (add_nonneg (by have := Real.Gamma_pos_of_pos (show 0 < p / 2 by linarith); positivity)
          (by have := Real.Gamma_pos_of_pos hp_pos; positivity)) hlint_le
    have h2p : (2 : ℝ) ≤ 2 ^ p :=
      (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hp)
    set R : ℝ := M₀ * (Real.sqrt (p * (n : ℝ)) * τ + p * τ); have hR : 0 ≤ R := by positivity
    have hT1 : p * b₁ ^ (-p / 2) * Real.Gamma (p / 2) ≤ R ^ p := by
      have hG : p * Real.Gamma (p / 2) ≤ 2 * (CG * p) ^ (p / 2) := by
        rw [show p * Real.Gamma (p / 2) = 2 * ((p / 2) * Real.Gamma (p / 2)) by ring,
          ← Real.Gamma_add_one (by linarith)]
        exact mul_le_mul_of_nonneg_left ((gamma_add_one_le_mul_rpow (by linarith)).trans
          (Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith))) zero_le_two
      have hb1_eq : b₁ ^ (-p / 2) = (K₀ * (n : ℝ) * τ ^ 2) ^ (p / 2) := by
        rw [show -p / 2 = -(p / 2) by ring, Real.rpow_neg hb₁.le, ← Real.inv_rpow hb₁.le,
          show b₁⁻¹ = K₀ * (n : ℝ) * τ ^ 2 by dsimp [b₁]; rw [one_div, inv_inv]]
      have hmul : b₁ ^ (-p / 2) * (CG * p) ^ (p / 2) =
          (Real.sqrt (CG * K₀) * Real.sqrt (p * (n : ℝ)) * τ) ^ p := by
        rw [hb1_eq, ← Real.mul_rpow (by positivity) (by positivity),
          show K₀ * (n : ℝ) * τ ^ 2 * (CG * p) =
            (Real.sqrt (CG * K₀) * Real.sqrt (p * (n : ℝ)) * τ) ^ (2 : ℝ) by
              rw [Real.rpow_two, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
                Real.sq_sqrt (by positivity)]; ring,
          ← Real.rpow_mul (by positivity), show (2 : ℝ) * (p / 2) = p by ring]
      calc p * b₁ ^ (-p / 2) * Real.Gamma (p / 2)
          ≤ b₁ ^ (-p / 2) * (2 * (CG * p) ^ (p / 2)) := by
            rw [mul_right_comm, mul_comm _ (b₁ ^ _)]
            exact mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hb₁.le _)
        _ ≤ (2 * Real.sqrt (CG * K₀) * Real.sqrt (p * (n : ℝ)) * τ) ^ p := by
            rw [show b₁ ^ (-p / 2) * (2 * (CG * p) ^ (p / 2)) =
              2 * (Real.sqrt (CG * K₀) * Real.sqrt (p * (n : ℝ)) * τ) ^ p by rw [← hmul]; ring,
              show (2 * Real.sqrt (CG * K₀) * Real.sqrt (p * (n : ℝ)) * τ) ^ p =
                2 ^ p * (Real.sqrt (CG * K₀) * Real.sqrt (p * (n : ℝ)) * τ) ^ p by
                rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring]
            exact mul_le_mul_of_nonneg_right h2p (by positivity)
        _ ≤ R ^ p := Real.rpow_le_rpow (by positivity) (by
            dsimp only [R]; have : 2 * Real.sqrt (CG * K₀) ≤ M₀ := le_max_left _ _
            nlinarith [mul_nonneg (Real.sqrt_nonneg (p * (n : ℝ))) hτ.le,
              mul_nonneg hp_pos.le hτ.le]) hp_pos.le
    have hT2 : 2 * p * b₂ ^ (-p) * Real.Gamma p ≤ R ^ p := by
      have hG : p * Real.Gamma p ≤ (CG * p) ^ p := by
        rw [← Real.Gamma_add_one hp_pos.ne']; exact gamma_add_one_le_mul_rpow (by linarith)
      have hb2_eq : b₂ ^ (-p) = (K₀ * τ) ^ p := by
        rw [Real.rpow_neg hb₂.le, ← Real.inv_rpow hb₂.le,
          show b₂⁻¹ = K₀ * τ by dsimp [b₂]; rw [one_div, inv_inv]]
      calc 2 * p * b₂ ^ (-p) * Real.Gamma p
          ≤ 2 * (K₀ * τ) ^ p * (CG * p) ^ p := by
            rw [show 2 * p * b₂ ^ (-p) * Real.Gamma p = 2 * b₂ ^ (-p) * (p * Real.Gamma p) by ring,
              ← hb2_eq]; exact mul_le_mul_of_nonneg_left hG (by positivity)
        _ ≤ (2 * CG * K₀ * p * τ) ^ p := by
            rw [mul_assoc, show (2 * CG * K₀ * p * τ) ^ p = 2 ^ p * ((K₀ * τ) ^ p * (CG * p) ^ p)
              by rw [← Real.mul_rpow (by positivity) (by positivity),
                ← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring]
            exact mul_le_mul_of_nonneg_right h2p (by positivity)
        _ ≤ R ^ p := Real.rpow_le_rpow (by positivity) (by
            dsimp only [R]; have : 2 * CG * K₀ ≤ M₀ := le_max_right _ _
            nlinarith [mul_nonneg (Real.sqrt_nonneg (p * (n : ℝ))) hτ.le,
              mul_nonneg hp_pos.le hτ.le]) hp_pos.le
    have hsum : ∫ ω, |S ω| ^ p ∂μ ≤ (2 * R) ^ p :=
      (hint_le.trans (add_le_add hT1 hT2)).trans <| by
        rw [← two_mul, Real.mul_rpow zero_le_two hR]
        exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hR p)
    exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hsum
      (by positivity)).trans_eq (by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        dsimp [R]; ring)

end BernsteinPsiOne

/-! ### Nontrivial separation witnesses: Rademacher and Pareto -/

section Witnesses

/-- Positive witness: `id` under `TauCeti.Probability.rademacherMeasure` satisfies
`MemOrliczPsi α` with exact norm `1 / (Real.log 2) ^ (1 / α)` for every $\alpha > 0$. -/
theorem memOrliczPsi_id_rademacherMeasure {α : ℝ} (hα : 0 < α) :
    MemOrliczPsi α (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
      psiOrliczNorm α (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure =
        1 / (Real.log 2) ^ (1 / α) := by
  have hae : (fun x : ℝ ↦ |x|) =ᵐ[TauCeti.Probability.rademacherMeasure] fun _ ↦ (1 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff, TauCeti.Probability.rademacherMeasure_eq, add_apply,
      smul_apply, smul_apply, Measure.dirac_apply' _ (by measurability),
      Measure.dirac_apply' _ (by measurability)]; simp
  have heq : eOrliczPsiNorm α (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure =
      eOrliczPsiNorm α (fun _ ↦ (1 : ℝ)) TauCeti.Probability.rademacherMeasure := by
    rw [← eOrliczPsiNorm_abs α (id : ℝ → ℝ)]; exact eOrliczPsiNorm_congr_ae hae
  exact ⟨by rw [memOrliczPsi_iff, heq, eOrliczPsiNorm_const hα]; exact ENNReal.ofReal_ne_top,
    by rw [psiOrliczNorm_def, heq, ← psiOrliczNorm_def, psiOrliczNorm_const hα, abs_one]⟩

/-- Negative witness: for any scale $t > 0$, shape $r > 0$, and exponent $\alpha > 0$, `id` under
`ProbabilityTheory.paretoMeasure t r` fails `MemOrliczPsi α`. -/
theorem not_memOrliczPsi_id_paretoMeasure {t r α : ℝ} (ht : 0 < t) (hr : 0 < r) (hα : 0 < α) :
    ¬ MemOrliczPsi α (id : ℝ → ℝ) (paretoMeasure t r) := by
  have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  intro hmem; let rNN : ℝ≥0 := ⟨r, hr.le⟩; have hrNN : 0 < rNN := NNReal.coe_pos.mp hr
  have h1 := (hmem.memLp hα aestronglyMeasurable_id rNN).integrable_norm_rpow
    (ENNReal.coe_ne_zero.2 hrNN.ne') ENNReal.coe_ne_top
  exact lt_irrefl r ((TauCeti.Probability.integrable_rpow_paretoMeasure_iff ht hr r).mp
    (h1.congr ((TauCeti.Probability.ae_paretoMeasure_mem_Ici t r).mono fun x hx ↦ by
      dsimp only [id_eq]
      rw [Real.norm_eq_abs, abs_of_nonneg (ht.le.trans hx), ENNReal.coe_toReal]; rfl)))

private lemma id_ne_const_real :
    (id : ℝ → ℝ) ≠ Function.const ℝ ((id : ℝ → ℝ) (Classical.arbitrary ℝ)) := fun h ↦ by
  have h0 := congrFun h 0; have h1 := congrFun h 1; dsimp [Function.const] at h0 h1; linarith

/-- Positive nontrivial witness for `MemOrliczPsi`: `(ℝ, rademacherMeasure, id)`. -/
theorem exists_nontrivial_memOrliczPsi_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ),
      Measurable X ∧ X ≠ Function.const Ω (X (Classical.arbitrary Ω)) ∧
        ∀ α : ℝ, 0 < α → MemOrliczPsi α X μ :=
  ⟨ℝ, inferInstance, inferInstance, TauCeti.Probability.rademacherMeasure, inferInstance,
    id, measurable_id, id_ne_const_real, fun _ hα ↦ (memOrliczPsi_id_rademacherMeasure hα).1⟩

/-- Negative nontrivial witness for `MemOrliczPsi`: `(ℝ, paretoMeasure 1 2, id)`. -/
theorem exists_nontrivial_not_memOrliczPsi_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → ℝ),
      Measurable X ∧ X ≠ Function.const Ω (X (Classical.arbitrary Ω)) ∧
        ∀ α : ℝ, 0 < α → ¬ MemOrliczPsi α X μ :=
  ⟨ℝ, inferInstance, inferInstance, paretoMeasure 1 2,
    isProbabilityMeasure_paretoMeasure zero_lt_one two_pos, id, measurable_id, id_ne_const_real,
    fun _ hα ↦ not_memOrliczPsi_id_paretoMeasure zero_lt_one two_pos hα⟩

end Witnesses

end ProbabilityTheory

end
