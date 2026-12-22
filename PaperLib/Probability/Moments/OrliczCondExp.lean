module

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Conditional Expectation Contraction and Sub-Gaussian Bridges in Exponential Orlicz Spaces

Convex-analytic theory of the exponential Orlicz spaces $L^{\psi_\alpha}(\mu)$ for $\alpha \ge 1$
(including the sub-Gaussian space $\psi_2$), extending
`PaperLib.Probability.Moments.OrliczPsiNorm`:

1. **Convexity and Young-function identification ($\alpha \ge 1$)**: convexity of $\psi_\alpha$ on
   $[0, \infty)$ and of $u \mapsto \psi_\alpha(|u| / c)$ on $\mathbb{R}$,
   `MeasureTheory.IsYoungFunction` for $x \mapsto \mathrm{ENNReal.ofReal}(\psi_\alpha(x))$, and
   exact identification of `eOrliczPsiNorm α` with `MeasureTheory.eLuxemburgNorm`.
2. **Exact triangle inequality ($\alpha \ge 1$)**: `eOrliczPsiNorm_add_le_of_one_le`,
   `psiOrliczNorm_add_le_of_one_le`, `MemOrliczPsi.add_of_one_le`, `MemOrliczPsi.sub_of_one_le`, and
   `MemOrliczPsi.const_mul`.
3. **Conditional expectation contraction and approximate projection**:
   `eOrliczPsiNorm_condExp_le`, `psiOrliczNorm_condExp_le`, `MemOrliczPsi.condExp` via conditional
   Jensen's inequality, `psiOrliczNorm_sub_condExp_le_two_mul`, and centering
   `psiOrliczNorm_sub_integral_le_two_mul`.
4. **Sub-Gaussian MGF, Hoeffding sum, and sparse bounded-indicator $\psi_2$ bridges**:
   `exists_psiOrliczNorm_two_le_of_hasSubgaussianMGF`,
   `exists_psiOrliczNorm_two_sum_le_of_iIndepFun_mem_Icc`,
   `exists_psiOrliczNorm_two_sum_le_of_iIndepFun_abs_le`,
   `psiOrliczNorm_two_le_of_abs_le_one_measure_ne_zero_le`, and its $p \le 1 / 2$ form.
5. **Witnesses and sharpness**: exact $\psi_2$ Rademacher norm, failure of convexity at
   $\alpha = 1 / 2$, Pareto necessity of `MemOrliczPsi` in `psiOrliczNorm_condExp_le`, and a
   two-point $(1/8, 7/8)$ witness realizing sparse $\psi_2$ equality while exceeding unit
   constant in centering at $\alpha = 1$.

## References

* March Boedihardjo, Thomas Strohmer, Roman Vershynin, *Covariance loss, Szemeredi regularity,
  and differential privacy*, arXiv:2301.02705 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Convexity, Young function, and triangle inequality for $\alpha \ge 1$ -/

section ConvexAndTriangle

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For $\alpha \ge 1$, `psiOrlicz α` is convex on $[0, \infty)$. -/
theorem convexOn_psiOrlicz {α : ℝ} (hα : 1 ≤ α) : ConvexOn ℝ (Set.Ici 0) (psiOrlicz α) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hpow := (convexOn_rpow hα).2 hx hy ha hb hab
  have hexp := convexOn_exp.2 (mem_univ (x ^ α)) (mem_univ (y ^ α)) ha hb hab
  simp only [smul_eq_mul, psiOrlicz_def] at hpow hexp ⊢
  linarith [(Real.exp_le_exp.mpr hpow).trans hexp]

/-- For $\alpha \ge 1$ and $c > 0$, $u \mapsto \psi_\alpha(|u| / c)$ is convex on $\mathbb{R}$. -/
theorem convexOn_psiOrlicz_abs {α c : ℝ} (hα : 1 ≤ α) (hc : 0 < c) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ psiOrlicz α (|u| / c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiv : |a * x + b * y| / c ≤ a * (|x| / c) + b * (|y| / c) := by
    calc |a * x + b * y| / c
        ≤ (|a * x| + |b * y|) / c := div_le_div_of_nonneg_right (abs_add_le _ _) hc.le
      _ = a * (|x| / c) + b * (|y| / c) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
  have hmono := psiOrlicz_mono (zero_lt_one.trans_le hα) (div_nonneg (abs_nonneg _) hc.le) hdiv
  have hconv := (convexOn_psiOrlicz hα).2 (mem_Ici.mpr (div_nonneg (abs_nonneg x) hc.le))
    (mem_Ici.mpr (div_nonneg (abs_nonneg y) hc.le)) ha hb hab
  simpa only [smul_eq_mul] using hmono.trans hconv

/-- Continuity of $u \mapsto \psi_\alpha(|u| / c)$ on $\mathbb{R}$ for $\alpha > 0$ and
$0 \le c$. -/
theorem continuous_psiOrlicz_abs {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    Continuous (fun u : ℝ ↦ psiOrlicz α (|u| / c)) :=
  (continuousOn_psiOrlicz hα).comp_continuous (continuous_abs.div_const c)
    fun _ ↦ div_nonneg (abs_nonneg _) hc

/-- For $\alpha \ge 1$, the profile $x \mapsto \mathrm{ENNReal.ofReal}(\psi_\alpha(x))$ is a
Young function (`MeasureTheory.IsYoungFunction`). -/
theorem isYoungFunction_psiOrlicz {α : ℝ} (hα : 1 ≤ α) :
    MeasureTheory.IsYoungFunction (fun x : ℝ≥0 ↦ ENNReal.ofReal (psiOrlicz α (x : ℝ))) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  rw [MeasureTheory.isYoungFunction_iff]
  refine ⟨by simp [psiOrlicz_zero hα0], fun a b t₁ t₂ ht ↦ ?_, fun x ↦ ?_,
    ⟨⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩,
      ⟨1, ENNReal.ofReal_pos.mpr (psiOrlicz_pos α zero_lt_one)⟩⟩⟩
  · have ht' : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
    have hconv := (convexOn_psiOrlicz hα).2 (mem_Ici.mpr a.coe_nonneg)
      (mem_Ici.mpr b.coe_nonneg) t₁.coe_nonneg t₂.coe_nonneg ht'
    simp only [smul_eq_mul] at hconv
    have ha0 : 0 ≤ psiOrlicz α (a : ℝ) := psiOrlicz_nonneg α a.coe_nonneg
    have hb0 : 0 ≤ psiOrlicz α (b : ℝ) := psiOrlicz_nonneg α b.coe_nonneg
    refine (ENNReal.ofReal_le_ofReal hconv).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg ha0) (mul_nonneg t₂.coe_nonneg hb0),
      ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg]
    simp only [ENNReal.ofReal_coe_nnreal]
  · have hcont : Continuous (fun y : ℝ≥0 ↦ ENNReal.ofReal (psiOrlicz α (y : ℝ))) :=
      ENNReal.continuous_ofReal.comp
        ((continuousOn_psiOrlicz hα0).comp_continuous NNReal.continuous_coe
          fun y ↦ y.coe_nonneg)
    exact hcont.continuousAt.continuousWithinAt

/-- Exact identification of `eOrliczPsiNorm α` with
`MeasureTheory.eLuxemburgNorm (fun x : ℝ≥0 ↦ ENNReal.ofReal (psiOrlicz α (x : ℝ)))`. -/
theorem eOrliczPsiNorm_eq_eLuxemburgNorm_psiOrlicz (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eOrliczPsiNorm α X μ =
      MeasureTheory.eLuxemburgNorm (fun x : ℝ≥0 ↦ ENNReal.ofReal (psiOrlicz α (x : ℝ))) X μ := by
  simp only [eOrliczPsiNorm_def, MeasureTheory.eLuxemburgNorm_def]
  simp_rw [show ∀ (c : ℝ≥0) (ω : Ω), ENNReal.ofReal (psiOrlicz α (|X ω| / (c : ℝ))) =
    ENNReal.ofReal (psiOrlicz α ((‖X ω‖₊ / c : ℝ≥0) : ℝ)) from fun c ω ↦ by
      simp [NNReal.coe_div]]

/-- **Exact triangle inequality** for `eOrliczPsiNorm` when $\alpha \ge 1$. -/
theorem eOrliczPsiNorm_add_le_of_one_le {α : ℝ} (hα : 1 ≤ α) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    eOrliczPsiNorm α (X + Y) μ ≤ eOrliczPsiNorm α X μ + eOrliczPsiNorm α Y μ := by
  rw [eOrliczPsiNorm_eq_eLuxemburgNorm_psiOrlicz, eOrliczPsiNorm_eq_eLuxemburgNorm_psiOrlicz,
    eOrliczPsiNorm_eq_eLuxemburgNorm_psiOrlicz]
  exact MeasureTheory.eLuxemburgNorm_add_le (isYoungFunction_psiOrlicz hα) hX hY

/-- **Exact triangle inequality** for `psiOrliczNorm` when $\alpha \ge 1$. -/
theorem psiOrliczNorm_add_le_of_one_le {α : ℝ} (hα : 1 ≤ α) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXm : MemOrliczPsi α X μ) (hYm : MemOrliczPsi α Y μ) :
    psiOrliczNorm α (X + Y) μ ≤ psiOrliczNorm α X μ + psiOrliczNorm α Y μ := by
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXm, hYm⟩)
    (eOrliczPsiNorm_add_le_of_one_le hα hX hY)
  rw [psiOrliczNorm_def, psiOrliczNorm_def, psiOrliczNorm_def]
  rw [ENNReal.toReal_add hXm hYm] at hto
  exact hto

/-- Closure of `MemOrliczPsi α · μ` under negation for $\alpha > 0$. -/
theorem MemOrliczPsi.neg {α : ℝ} {X : Ω → ℝ} {μ : Measure Ω} (hX : MemOrliczPsi α X μ) :
    MemOrliczPsi α (-X) μ := by
  rwa [memOrliczPsi_iff, eOrliczPsiNorm_neg]

/-- Closure of `MemOrliczPsi α · μ` under scalar multiplication for $\alpha > 0$. -/
theorem MemOrliczPsi.const_mul {α : ℝ} (hα : 0 < α) (a : ℝ) {X : Ω → ℝ} {μ : Measure Ω}
    (hX : MemOrliczPsi α X μ) : MemOrliczPsi α (fun ω ↦ a * X ω) μ := by
  rw [memOrliczPsi_iff, eOrliczPsiNorm_const_mul hα]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX

/-- Closure of `MemOrliczPsi α · μ` under addition when $\alpha \ge 1$. -/
theorem MemOrliczPsi.add_of_one_le {α : ℝ} (hα : 1 ≤ α) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXm : MemOrliczPsi α X μ) (hYm : MemOrliczPsi α Y μ) :
    MemOrliczPsi α (X + Y) μ := by
  rw [memOrliczPsi_iff, ← lt_top_iff_ne_top]
  exact (eOrliczPsiNorm_add_le_of_one_le hα hX hY).trans_lt
    (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hXm, lt_top_iff_ne_top.mpr hYm⟩)

/-- Closure of `MemOrliczPsi α · μ` under subtraction when $\alpha \ge 1$. -/
theorem MemOrliczPsi.sub_of_one_le {α : ℝ} (hα : 1 ≤ α) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXm : MemOrliczPsi α X μ) (hYm : MemOrliczPsi α Y μ) :
    MemOrliczPsi α (X - Y) μ := by
  rw [sub_eq_add_neg]
  exact hXm.add_of_one_le hα hX hY.neg hYm.neg

/-- **Exact difference triangle inequality** for `psiOrliczNorm` when $\alpha \ge 1$. -/
theorem psiOrliczNorm_sub_le_of_one_le {α : ℝ} (hα : 1 ≤ α) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXm : MemOrliczPsi α X μ) (hYm : MemOrliczPsi α Y μ) :
    psiOrliczNorm α (X - Y) μ ≤ psiOrliczNorm α X μ + psiOrliczNorm α Y μ := by
  rw [sub_eq_add_neg, ← psiOrliczNorm_neg α Y μ]
  exact psiOrliczNorm_add_le_of_one_le hα hX hY.neg hXm hYm.neg

end ConvexAndTriangle

/-! ### Conditional expectation contraction and approximate projection -/

section CondExpContraction

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **Conditional expectation contraction in $L^{\psi_\alpha}(\mu)$** for $\alpha \ge 1$:
on a probability space with $m \le m_0$, `eOrliczPsiNorm α (μ[X | m]) μ ≤ eOrliczPsiNorm α X μ`. -/
theorem eOrliczPsiNorm_condExp_le [IsProbabilityMeasure μ] (hm : m ≤ m₀) {α : ℝ} (hα : 1 ≤ α)
    (X : Ω → ℝ) : eOrliczPsiNorm α (μ[X | m]) μ ≤ eOrliczPsiNorm α X μ := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  by_cases hX : Integrable X μ
  · rw [eOrliczPsiNorm_def, eOrliczPsiNorm_def]
    refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
    have hc_pos : (0 : ℝ) < (c : ℝ) := hc
    set φ : ℝ → ℝ := fun u ↦ psiOrlicz α (|u| / (c : ℝ))
    have hφ_cont : Continuous φ := continuous_psiOrlicz_abs hα0 hc_pos.le
    have hφ_nonneg : ∀ u, 0 ≤ φ u := fun u ↦ psiOrlicz_nonneg α (by positivity)
    have hφ_int : Integrable (φ ∘ X) μ :=
      ⟨hφ_cont.comp_aestronglyMeasurable hX.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ hφ_nonneg (X ω))).mpr
          (hint.trans_lt ENNReal.one_lt_top)⟩
    have h_jensen := _root_.ConvexOn.map_condExp_le_univ (m := m) (μ := μ) hm
      (convexOn_psiOrlicz_abs hα hc_pos) hφ_cont.lowerSemicontinuous hX hφ_int
    have h_ce_nonneg : 0 ≤ᵐ[μ] μ[φ ∘ X | m] :=
      condExp_nonneg (ae_of_all _ fun ω ↦ hφ_nonneg (X ω))
    have hmod_ce : ∫⁻ ω, ENNReal.ofReal (φ (μ[X | m] ω)) ∂μ ≤ 1 := by
      calc ∫⁻ ω, ENNReal.ofReal (φ (μ[X | m] ω)) ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal (μ[φ ∘ X | m] ω) ∂μ :=
            lintegral_mono_ae (h_jensen.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω)
        _ = ENNReal.ofReal (∫ ω, μ[φ ∘ X | m] ω ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal integrable_condExp h_ce_nonneg).symm
        _ = ENNReal.ofReal (∫ ω, φ (X ω) ∂μ) := by rw [integral_condExp hm]; rfl
        _ = ∫⁻ ω, ENNReal.ofReal (φ (X ω)) ∂μ :=
            ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun ω ↦ hφ_nonneg (X ω))
        _ ≤ 1 := hint
    exact iInf₂_le_of_le c hc (iInf_le _ hmod_ce)
  · rw [condExp_of_not_integrable hX, eOrliczPsiNorm_zero hα0]
    exact bot_le

/-- Membership in $L^{\psi_\alpha}(\mu)$ ($\alpha \ge 1$) is preserved by conditional
expectation. -/
theorem MemOrliczPsi.condExp [IsProbabilityMeasure μ] (hm : m ≤ m₀) {α : ℝ} (hα : 1 ≤ α)
    {X : Ω → ℝ} (hX : MemOrliczPsi α X μ) : MemOrliczPsi α (μ[X | m]) μ := by
  rw [memOrliczPsi_iff, ← lt_top_iff_ne_top]
  exact (eOrliczPsiNorm_condExp_le hm hα X).trans_lt (lt_top_iff_ne_top.mpr hX)

/-- Real-valued conditional expectation contraction for `psiOrliczNorm` when $\alpha \ge 1$ and
$X \in L^{\psi_\alpha}(\mu)$. -/
theorem psiOrliczNorm_condExp_le [IsProbabilityMeasure μ] (hm : m ≤ m₀) {α : ℝ} (hα : 1 ≤ α)
    {X : Ω → ℝ} (hX : MemOrliczPsi α X μ) :
    psiOrliczNorm α (μ[X | m]) μ ≤ psiOrliczNorm α X μ :=
  ENNReal.toReal_mono hX (eOrliczPsiNorm_condExp_le hm hα X)

/-- Extended approximate-projection inequality for conditional expectation when $\alpha \ge 1$:
`eOrliczPsiNorm α (X - μ[X | m]) μ ≤ 2 * eOrliczPsiNorm α (X - Z) μ` whenever $X$ is integrable
and $Z$ is $m$-a.e.-strongly-measurable. -/
theorem eOrliczPsiNorm_sub_condExp_le_two_mul [IsProbabilityMeasure μ] (hm : m ≤ m₀) {α : ℝ}
    (hα : 1 ≤ α) {X Z : Ω → ℝ} (hX : Integrable X μ) (hZ : AEStronglyMeasurable[m] Z μ) :
    eOrliczPsiNorm α (X - μ[X | m]) μ ≤ 2 * eOrliczPsiNorm α (X - Z) μ := by
  by_cases hXZ : MemOrliczPsi α (X - Z) μ
  · have hα0 : 0 < α := zero_lt_one.trans_le hα
    have hZ_meas : AEStronglyMeasurable Z μ := hZ.mono hm
    have hXZ_meas : AEStronglyMeasurable (X - Z) μ := hX.aestronglyMeasurable.sub hZ_meas
    have hXZ_int : Integrable (X - Z) μ := hXZ.integrable hα0 hXZ_meas
    have hZ_int : Integrable Z μ := by
      simpa only [sub_sub_cancel] using hX.sub hXZ_int
    have hae : X - μ[X | m] =ᵐ[μ] (X - Z) - μ[X - Z | m] := by
      have hceZ : μ[Z | m] =ᵐ[μ] Z := condExp_of_aestronglyMeasurable' hm hZ hZ_int
      filter_upwards [condExp_sub hX hZ_int m, hceZ] with ω hsub hZω
      simp only [Pi.sub_apply] at hsub hZω ⊢
      linarith
    have hce_meas : AEStronglyMeasurable (μ[X - Z | m]) μ :=
      stronglyMeasurable_condExp.aestronglyMeasurable.mono hm
    have hce_le : eOrliczPsiNorm α (μ[X - Z | m]) μ ≤ eOrliczPsiNorm α (X - Z) μ :=
      eOrliczPsiNorm_condExp_le hm hα (X - Z)
    calc eOrliczPsiNorm α (X - μ[X | m]) μ
        = eOrliczPsiNorm α ((X - Z) - μ[X - Z | m]) μ := eOrliczPsiNorm_congr_ae hae
      _ = eOrliczPsiNorm α ((X - Z) + (-μ[X - Z | m])) μ := by rw [sub_eq_add_neg]
      _ ≤ eOrliczPsiNorm α (X - Z) μ + eOrliczPsiNorm α (-μ[X - Z | m]) μ :=
          eOrliczPsiNorm_add_le_of_one_le hα hXZ_meas hce_meas.neg
      _ = eOrliczPsiNorm α (X - Z) μ + eOrliczPsiNorm α (μ[X - Z | m]) μ := by
          rw [eOrliczPsiNorm_neg]
      _ ≤ eOrliczPsiNorm α (X - Z) μ + eOrliczPsiNorm α (X - Z) μ :=
          add_le_add le_rfl hce_le
      _ = 2 * eOrliczPsiNorm α (X - Z) μ := (two_mul _).symm
  · rw [memOrliczPsi_iff, not_not] at hXZ
    rw [hXZ, ENNReal.mul_top two_ne_zero]
    exact le_top

/-- **Approximate projection of conditional expectation**: for $\alpha \ge 1$, integrable $X$,
$m$-a.e.-strongly-measurable $Z$, and $X - Z \in L^{\psi_\alpha}(\mu)$,
`psiOrliczNorm α (X - μ[X | m]) μ ≤ 2 * psiOrliczNorm α (X - Z) μ`. -/
theorem psiOrliczNorm_sub_condExp_le_two_mul [IsProbabilityMeasure μ] (hm : m ≤ m₀) {α : ℝ}
    (hα : 1 ≤ α) {X Z : Ω → ℝ} (hX : Integrable X μ) (hZ : AEStronglyMeasurable[m] Z μ)
    (hXZ : MemOrliczPsi α (X - Z) μ) :
    psiOrliczNorm α (X - μ[X | m]) μ ≤ 2 * psiOrliczNorm α (X - Z) μ := by
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hXZ)
    (eOrliczPsiNorm_sub_condExp_le_two_mul hm hα hX hZ)
  rw [psiOrliczNorm_def, psiOrliczNorm_def]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hto
  exact hto

/-- **Centering contraction in $L^{\psi_\alpha}(\mu)$** ($\alpha \ge 1$):
on a probability space, centering $X$ by $\int X\,d\mu$ increases its $\psi_\alpha$ norm by at
most a factor of $2$. -/
theorem psiOrliczNorm_sub_integral_le_two_mul [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 ≤ α)
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ) :
    MemOrliczPsi α (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ∧
      psiOrliczNorm α (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤ 2 * psiOrliczNorm α X μ := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hXint : Integrable X μ := hmem.integrable hα0 hXm
  have hce : (fun ω ↦ X ω - ∫ x, X x ∂μ) = X - μ[X | ⊥] := by
    rw [condExp_bot]; rfl
  have hmem_ce : MemOrliczPsi α (X - μ[X | ⊥]) μ :=
    hmem.sub_of_one_le hα hXm (stronglyMeasurable_condExp.aestronglyMeasurable.mono bot_le)
      (hmem.condExp bot_le hα)
  have hle := psiOrliczNorm_sub_condExp_le_two_mul bot_le hα hXint
    (aestronglyMeasurable_zero : AEStronglyMeasurable[⊥] (0 : Ω → ℝ) μ)
    (by simpa only [sub_zero] using hmem)
  rw [sub_zero] at hle
  exact ⟨hce ▸ hmem_ce, hce ▸ hle⟩

end CondExpContraction

/-! ### Sub-Gaussian MGF, Hoeffding sum, and sparse bounded-indicator $\psi_2$ bridges -/

section SubgaussianBridges

/-- **Sub-Gaussian MGF to $\psi_2$ Orlicz norm bridge**: there exists an absolute constant
$K > 0$ such that on every probability space, `HasSubgaussianMGF X c μ` implies
`MemOrliczPsi 2 X μ` and `psiOrliczNorm 2 X μ ≤ K * Real.sqrt (c : ℝ)`. -/
theorem exists_psiOrliczNorm_two_le_of_hasSubgaussianMGF :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : Ω → ℝ} {c : ℝ≥0}, HasSubgaussianMGF X c μ →
        MemOrliczPsi 2 X μ ∧ psiOrliczNorm 2 X μ ≤ K * Real.sqrt (c : ℝ) := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_psiOrliczNorm_le_of_subWeibull_tail zero_lt_two zero_le_two
  refine ⟨K₀ * Real.sqrt 2, mul_pos hK₀_pos (Real.sqrt_pos.mpr zero_lt_two),
    fun {Ω} _ {μ} _ {X} {c} hsg ↦ ?_⟩
  rcases eq_zero_or_pos c with rfl | hc
  · have hzero : X =ᵐ[μ] 0 := hsg.ae_eq_zero_of_hasSubgaussianMGF_zero
    rw [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hzero, eOrliczPsiNorm_zero zero_lt_two,
      psiOrliczNorm_congr_ae hzero, psiOrliczNorm_zero zero_lt_two]
    exact ⟨ENNReal.zero_ne_top, by simp⟩
  · have hc_pos : (0 : ℝ) < (c : ℝ) := hc
    have h2c : 0 < 2 * (c : ℝ) := by positivity
    have htail : ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | 0 + t ≤ |X ω|} ≤ 2 * Real.exp (-((t / Real.sqrt (2 * (c : ℝ))) ^ (2 : ℝ))) :=
      fun t ht ↦ by
        have hsub : {ω | 0 + t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := fun ω hω ↦ by
          simp only [Set.mem_union, Set.mem_ofPred_eq, zero_add] at hω ⊢
          exact le_abs.mp hω
        have h1 := (measureReal_mono hsub (measure_ne_top μ _)).trans
          (measureReal_union_le _ _)
        have h2 := add_le_add (hsg.measure_ge_le ht) (hsg.neg.measure_ge_le ht)
        refine (h1.trans h2).trans_eq ?_
        rw [Real.rpow_two, div_pow, Real.sq_sqrt h2c.le, neg_div]
        ring
    obtain ⟨hmem, hle⟩ := hK₀ le_rfl (Real.sqrt_pos.mpr h2c) hsg.aestronglyMeasurable htail
    refine ⟨hmem, hle.trans_eq ?_⟩
    rw [zero_add, Real.sqrt_mul zero_le_two]
    ring

/-- **Hoeffding sum $\psi_2$ Orlicz norm bound (`Set.Icc a b` version)**: there exists an absolute
constant $K > 0$ such that for any finite independent family $X : \iota \to \Omega \to \mathbb{R}$
of a.e.-measurable centered random variables almost surely in $[a, b]$ ($a \le b$),
`MemOrliczPsi 2 (∑ i, X i) μ` and
`psiOrliczNorm 2 (∑ i, X i) μ ≤ K * (b - a) * Real.sqrt (Fintype.card ι : ℝ)`. -/
theorem exists_psiOrliczNorm_two_sum_le_of_iIndepFun_mem_Icc :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ℝ},
      a ≤ b → iIndepFun X μ → (∀ i, AEMeasurable (X i) μ) →
      (∀ i, ∫ ω, X i ω ∂μ = 0) → (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) →
      MemOrliczPsi 2 (∑ i, X i) μ ∧
        psiOrliczNorm 2 (∑ i, X i) μ ≤ K * (b - a) * Real.sqrt (Fintype.card ι : ℝ) := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_psiOrliczNorm_two_le_of_hasSubgaussianMGF
  refine ⟨K₀ / 2, half_pos hK₀_pos,
    fun {Ω ι} _ _ {μ} _ {X} {a b} hab hindep hmeas hmean hbdd ↦ ?_⟩
  let c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hsum_sg : HasSubgaussianMGF (∑ i : ι, X i) (∑ _i : ι, c₀) μ := by
    have hfun : (fun ω ↦ ∑ i ∈ (Finset.univ : Finset ι), X i ω) = ∑ i : ι, X i :=
      funext fun ω ↦ (Finset.sum_apply ω Finset.univ X).symm
    rw [← hfun]
    exact HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ) fun i _ ↦
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas i) (hbdd i) (hmean i)
  obtain ⟨hmem, hle⟩ := hK₀ hsum_sg
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hcoe_c : ((∑ _i : ι, c₀ : ℝ≥0) : ℝ) = (Fintype.card ι : ℝ) * ((b - a) / 2) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    have hc₀ : (c₀ : ℝ) = ((b - a) / 2) ^ 2 := by
      simp [c₀, coe_nnNorm, Real.norm_of_nonneg hba]
    rw [hc₀]
  refine ⟨hmem, hle.trans_eq ?_⟩
  rw [hcoe_c, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- **Hoeffding sum $\psi_2$ Orlicz norm bound (symmetric `|X i ω| ≤ M` version)**: there exists an
absolute constant $K > 0$ such that for any finite independent family
$X : \iota \to \Omega \to \mathbb{R}$ of a.e.-measurable centered random variables with
$|X_i(\omega)| \le M$ $\mu$-a.e., `MemOrliczPsi 2 (∑ i, X i) μ` and
`psiOrliczNorm 2 (∑ i, X i) μ ≤ K * M * Real.sqrt (Fintype.card ι : ℝ)`. -/
theorem exists_psiOrliczNorm_two_sum_le_of_iIndepFun_abs_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {M : ℝ},
      iIndepFun X μ → (∀ i, AEMeasurable (X i) μ) →
      (∀ i, ∫ ω, X i ω ∂μ = 0) → (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M) →
      MemOrliczPsi 2 (∑ i, X i) μ ∧
        psiOrliczNorm 2 (∑ i, X i) μ ≤ K * M * Real.sqrt (Fintype.card ι : ℝ) := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_psiOrliczNorm_two_sum_le_of_iIndepFun_mem_Icc
  refine ⟨2 * K₀, mul_pos two_pos hK₀_pos,
    fun {Ω ι} _ _ {μ} _ {X} {M} hindep hmeas hmean hbdd ↦ ?_⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hM : 0 ≤ M := by
      obtain ⟨ω, hω⟩ := (hbdd i₀).exists
      exact (abs_nonneg _).trans hω
    obtain ⟨hmem, hle⟩ := hK₀ (neg_le_self hM) hindep hmeas hmean
      (fun i ↦ (hbdd i).mono fun _ hω ↦ abs_le.mp hω)
    refine ⟨hmem, hle.trans_eq ?_⟩
    ring
  · have hsum0 : (∑ i : ι, X i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hι ⟨i⟩).elim
    have hcard : Fintype.card ι = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun i ↦ (hι ⟨i⟩).elim⟩
    rw [hsum0, memOrliczPsi_iff, eOrliczPsiNorm_zero zero_lt_two,
      psiOrliczNorm_zero zero_lt_two, hcard]
    exact ⟨ENNReal.zero_ne_top, by simp⟩

/-- **Sparse bounded-indicator $\psi_2$ bound**: on a probability space, if $B$ is
a.e.-measurable, $|B| \le 1$ $\mu$-a.e., and $\mu(\{B \ne 0\}) \le p$ with $p > 0$, then
`MemOrliczPsi 2 B μ` and `psiOrliczNorm 2 B μ ≤ 1 / Real.sqrt (Real.log (1 + 1 / p))`. -/
theorem psiOrliczNorm_two_le_of_abs_le_one_measure_ne_zero_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → ℝ} (hB : AEMeasurable B μ)
    (hB_le : ∀ᵐ ω ∂μ, |B ω| ≤ 1) {p : ℝ} (hp : 0 < p)
    (hp_meas : (μ {ω | B ω ≠ 0}).toReal ≤ p) :
    MemOrliczPsi 2 B μ ∧ psiOrliczNorm 2 B μ ≤ 1 / Real.sqrt (Real.log (1 + 1 / p)) := by
  have hlog_pos : 0 < Real.log (1 + 1 / p) :=
    Real.log_pos (lt_add_of_pos_right 1 (one_div_pos.mpr hp))
  set c : ℝ := 1 / Real.sqrt (Real.log (1 + 1 / p))
  have hc_pos : 0 < c := div_pos zero_lt_one (Real.sqrt_pos.mpr hlog_pos)
  set cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hcNN_pos : 0 < cNN := NNReal.coe_pos.mp hc_pos
  have hc_sq : (1 / c) ^ (2 : ℝ) = Real.log (1 + 1 / p) := by
    rw [Real.rpow_two]
    simp only [c, one_div, inv_inv]
    simpa only [one_div] using Real.sq_sqrt hlog_pos.le
  set B' : Ω → ℝ := hB.mk B
  have hB_ae : B =ᵐ[μ] B' := hB.ae_eq_mk
  have hS_meas : MeasurableSet {ω | B' ω ≠ 0} :=
    (measurableSet_eq_fun hB.measurable_mk measurable_const).compl
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (psiOrlicz 2 (|B ω| / (cNN : ℝ))) ≤
      {ω | B' ω ≠ 0}.indicator (fun _ ↦ ENNReal.ofReal (1 / p)) ω := by
    filter_upwards [hB_ae, hB_le] with ω hω hle
    by_cases h0 : B' ω = 0
    · have hB0 : B ω = 0 := hω.trans h0
      simp [h0, hB0, psiOrlicz_zero zero_lt_two]
    · rw [Set.indicator_of_mem h0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv_le : |B ω| / (cNN : ℝ) ≤ 1 / c :=
        div_le_div_of_nonneg_right hle hc_pos.le
      have hpsi_le : psiOrlicz 2 (|B ω| / (cNN : ℝ)) ≤ psiOrlicz 2 (1 / c) :=
        psiOrlicz_mono zero_lt_two (div_nonneg (abs_nonneg _) hc_pos.le) hdiv_le
      refine hpsi_le.trans_eq ?_
      rw [psiOrlicz_def, hc_sq, Real.exp_log (by positivity), add_sub_cancel_left]
  have hmeas_eq : μ {ω | B' ω ≠ 0} = μ {ω | B ω ≠ 0} := by
    refine measure_congr ?_
    filter_upwards [hB_ae] with ω hω
    simp [hω]
  have hlint : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|B ω| / (cNN : ℝ))) ∂μ ≤ 1 := by
    calc ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|B ω| / (cNN : ℝ))) ∂μ
        ≤ ∫⁻ ω, {ω | B' ω ≠ 0}.indicator (fun _ ↦ ENNReal.ofReal (1 / p)) ω ∂μ :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (1 / p) * μ {ω | B' ω ≠ 0} := by
          rw [lintegral_indicator hS_meas, setLIntegral_const]
      _ = ENNReal.ofReal (1 / p) * μ {ω | B ω ≠ 0} := by rw [hmeas_eq]
      _ ≤ ENNReal.ofReal (1 / p) * ENNReal.ofReal p := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal hp_meas
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hp.ne', ENNReal.ofReal_one]
  have he_le : eOrliczPsiNorm 2 B μ ≤ (cNN : ℝ≥0∞) :=
    (eOrliczPsiNorm_le_coe_iff zero_lt_two hB.aestronglyMeasurable hcNN_pos).mpr hlint
  rw [← ENNReal.ofReal_coe_nnreal] at he_le
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top he_le,
    ENNReal.toReal_le_of_le_ofReal hc_pos.le he_le⟩

/-- **Sparse bounded-indicator $\psi_2$ bound for $p \le 1 / 2$**: under the hypotheses of
`psiOrliczNorm_two_le_of_abs_le_one_measure_ne_zero_le` with $0 < p \le 1 / 2$,
`psiOrliczNorm 2 B μ ≤ 2 / Real.sqrt (Real.log (1 / p))` (and likewise for the centered variable
`fun ω ↦ B ω - ∫ x, B x ∂μ`). -/
theorem psiOrliczNorm_two_le_of_abs_le_one_measure_ne_zero_le_of_le_half {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → ℝ}
    (hB : AEMeasurable B μ) (hB_le : ∀ᵐ ω ∂μ, |B ω| ≤ 1) {p : ℝ} (hp : 0 < p) (hp_half : p ≤ 1 / 2)
    (hp_meas : (μ {ω | B ω ≠ 0}).toReal ≤ p) :
    MemOrliczPsi 2 B μ ∧ psiOrliczNorm 2 B μ ≤ 2 / Real.sqrt (Real.log (1 / p)) ∧
      MemOrliczPsi 2 (fun ω ↦ B ω - ∫ x, B x ∂μ) μ ∧
      psiOrliczNorm 2 (fun ω ↦ B ω - ∫ x, B x ∂μ) μ ≤ 2 / Real.sqrt (Real.log (1 / p)) := by
  obtain ⟨hmem, hle⟩ := psiOrliczNorm_two_le_of_abs_le_one_measure_ne_zero_le hB hB_le hp hp_meas
  have h1p : 2 ≤ 1 / p := (le_div_iff₀ hp).mpr (by linarith)
  have hlog1p : 0 < Real.log (1 / p) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 / p) ≤ Real.log (1 + 1 / p) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsqrt_le : 1 / Real.sqrt (Real.log (1 + 1 / p)) ≤ 1 / Real.sqrt (Real.log (1 / p)) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hlog1p) (Real.sqrt_le_sqrt hlog_le)
  have hle1 : psiOrliczNorm 2 B μ ≤ 1 / Real.sqrt (Real.log (1 / p)) := hle.trans hsqrt_le
  have hle2 : psiOrliczNorm 2 B μ ≤ 2 / Real.sqrt (Real.log (1 / p)) :=
    hle1.trans (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _))
  obtain ⟨hmem_c, hle_c⟩ :=
    psiOrliczNorm_sub_integral_le_two_mul (by norm_num : (1 : ℝ) ≤ 2) hB.aestronglyMeasurable hmem
  refine ⟨hmem, hle2, hmem_c, hle_c.trans ?_⟩
  calc 2 * psiOrliczNorm 2 B μ
      ≤ 2 * (1 / Real.sqrt (Real.log (1 / p))) := mul_le_mul_of_nonneg_left hle1 zero_le_two
    _ = 2 / Real.sqrt (Real.log (1 / p)) := by ring

end SubgaussianBridges

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- **Positive $\psi_2$ Rademacher witness**: under `TauCeti.Probability.rademacherMeasure`,
`id ∈ L^{ψ_2}` with exact norm `1 / Real.sqrt (Real.log 2)`. -/
theorem memOrliczPsi_two_id_rademacherMeasure :
    MemOrliczPsi 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
      psiOrliczNorm 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure =
        1 / Real.sqrt (Real.log 2) := by
  obtain ⟨hmem, heq⟩ := memOrliczPsi_id_rademacherMeasure zero_lt_two
  refine ⟨hmem, heq.trans ?_⟩
  rw [Real.sqrt_eq_rpow]

/-- **Sharpness of $1 \le \alpha$ for convexity**: at $\alpha = 1 / 2$ and $c = 1$,
$u \mapsto \psi_{1/2}(|u| / 1)$ is not convex on $\mathbb{R}$. -/
theorem not_convexOn_psiOrlicz_abs_half :
    ¬ ConvexOn ℝ Set.univ (fun u : ℝ ↦ psiOrlicz (1 / 2) (|u| / 1)) := by
  intro hconv
  have hc := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, abs_zero,
    psiOrlicz_zero (by norm_num : (0 : ℝ) < 1 / 2), abs_one, div_one, psiOrlicz_def] at hc
  have h14 : (|(1 : ℝ) / 4|) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hsqrt : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    have h1 : (9 / 4 : ℝ) < Real.exp 1 := by
      have ht := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at ht
      linarith
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp1 : Real.exp ((1 : ℝ) ^ (1 / 2 : ℝ)) < 3 := by
    rw [Real.one_rpow]
    exact Real.exp_one_lt_three
  rw [h14] at hc
  linarith

/-- **Sharpness of `MemOrliczPsi` in `psiOrliczNorm_condExp_le`**: under
`ProbabilityTheory.paretoMeasure 1 2`, `id ∉ L^{ψ_α}` (so `psiOrliczNorm α id = 0`), whereas
conditioning on `⊥` gives the nonzero constant `2` with strictly positive `psiOrliczNorm`. -/
theorem not_psiOrliczNorm_condExp_le_paretoMeasure {α : ℝ} (hα : 0 < α) :
    let μ := paretoMeasure (1 : ℝ) 2
    ¬ MemOrliczPsi α (id : ℝ → ℝ) μ ∧
      ¬ (psiOrliczNorm α (μ[(id : ℝ → ℝ) | ⊥]) μ ≤ psiOrliczNorm α (id : ℝ → ℝ) μ) := by
  intro μ
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one two_pos
  have hnot_mem : ¬ MemOrliczPsi α (id : ℝ → ℝ) μ :=
    not_memOrliczPsi_id_paretoMeasure zero_lt_one two_pos hα
  have hzero : psiOrliczNorm α (id : ℝ → ℝ) μ = 0 := by
    rw [memOrliczPsi_iff, not_not] at hnot_mem
    rw [psiOrliczNorm_def, hnot_mem, ENNReal.toReal_top]
  have hint_eq : ∫ x : ℝ, x ∂μ = 2 := by
    have h := TauCeti.Probability.integral_id_paretoMeasure zero_lt_one (by norm_num : (1 : ℝ) < 2)
    simpa [μ] using h.trans (by norm_num)
  have hce_norm : psiOrliczNorm α (μ[(id : ℝ → ℝ) | ⊥]) μ = 2 / (Real.log 2) ^ (1 / α) := by
    rw [condExp_bot, show (fun _ : ℝ ↦ ∫ x : ℝ, (id : ℝ → ℝ) x ∂μ) = fun _ ↦ (2 : ℝ) by
      ext; exact hint_eq, psiOrliczNorm_const hα]
    norm_num
  refine ⟨hnot_mem, fun hle ↦ ?_⟩
  rw [hce_norm, hzero] at hle
  have hpos : 0 < 2 / (Real.log 2) ^ (1 / α) :=
    div_pos two_pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  linarith

/-- **Nontrivial sparse-equality and strict centering-factor witness**: on the nontrivial
probability space `(ℝ, (1/8) δ₁ + (7/8) δ₀)`, the non-constant coordinate `id` satisfies:
1. exact equality `psiOrliczNorm 2 id ν = 1 / Real.sqrt (Real.log 9)` in the sparse indicator
   bound at $p = 1 / 8$;
2. `psiOrliczNorm 1 (id - ν[id | ⊥]) ν > psiOrliczNorm 1 id ν`, proving that the factor `2` in
   `psiOrliczNorm_sub_condExp_le_two_mul` cannot be lowered to `1`. -/
theorem exists_nontrivial_psiOrliczNorm_condExp_strict_increase :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ν : Measure Ω)
      (_ : IsProbabilityMeasure ν) (X : Ω → ℝ),
      Measurable X ∧ X ≠ Function.const Ω (X (Classical.arbitrary Ω)) ∧
        (∀ᵐ ω ∂ν, |X ω| ≤ 1) ∧ (ν {ω | X ω ≠ 0}).toReal = 1 / 8 ∧
        psiOrliczNorm 2 X ν = 1 / Real.sqrt (Real.log 9) ∧
        psiOrliczNorm 1 X ν < psiOrliczNorm 1 (X - ν[X | ⊥]) ν := by
  let ν : Measure ℝ := (1 / 8 : ℝ≥0∞) • Measure.dirac 1 + (7 / 8 : ℝ≥0∞) • Measure.dirac 0
  have h18 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h78 : (7 / 8 : ℝ≥0∞) = ENNReal.ofReal (7 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [h18, h78, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hlint : ∀ f : ℝ → ℝ≥0∞, ∫⁻ x, f x ∂ν =
      (1 / 8 : ℝ≥0∞) * f 1 + (7 / 8 : ℝ≥0∞) * f 0 := fun f ↦ by
    simp [ν, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  have hint_real : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = (1 / 8 : ℝ) * f 1 + (7 / 8 : ℝ) * f 0 := fun f ↦ by
    have hf1 : Integrable f (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
    have hf0 : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
    dsimp only [ν]
    rw [integral_add_measure (hf1.smul_measure (h18 ▸ ENNReal.ofReal_ne_top))
        (hf0.smul_measure (h78 ▸ ENNReal.ofReal_ne_top)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, h18, h78,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    simp only [smul_eq_mul]
  have hae_le1 : ∀ᵐ x ∂ν, |(id : ℝ → ℝ) x| ≤ 1 := by
    rw [ae_iff]
    simp [ν]
  have hmeas_ne0 : (ν {x : ℝ | (id : ℝ → ℝ) x ≠ 0}).toReal = 1 / 8 := by
    have hset : {x : ℝ | (id : ℝ → ℝ) x ≠ 0} = ({0} : Set ℝ)ᶜ := by ext x; simp
    rw [hset]
    simp [ν, Measure.dirac_apply' _ (MeasurableSet.singleton (0 : ℝ)).compl]
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hnorm_formula : ∀ {α : ℝ} (hα : 0 < α),
      eOrliczPsiNorm α (id : ℝ → ℝ) ν = ENNReal.ofReal (1 / (Real.log 9) ^ (1 / α)) :=
    fun {α} hα ↦ by
      have hden : 0 < (Real.log 9) ^ (1 / α) := Real.rpow_pos_of_pos hlog9 _
      have hiff : ∀ c : ℝ≥0, 0 < c →
          (∫⁻ x, ENNReal.ofReal (psiOrlicz α (|(id : ℝ → ℝ) x| / (c : ℝ))) ∂ν ≤ 1 ↔
            1 / (Real.log 9) ^ (1 / α) ≤ (c : ℝ)) := fun c hc ↦ by
        have hc' : 0 < (c : ℝ) := hc
        rw [hlint, id_eq, id_eq, abs_zero, zero_div, psiOrlicz_zero hα, ENNReal.ofReal_zero,
          mul_zero, add_zero, abs_one, h18,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
          ENNReal.ofReal_le_ofReal_iff zero_le_one, psiOrlicz_def]
        have h9 : 1 / 8 * (Real.exp ((1 / (c : ℝ)) ^ α) - 1) ≤ 1 ↔
            Real.exp ((1 / (c : ℝ)) ^ α) ≤ 9 := by
          constructor <;> intro h <;> linarith
        rw [h9, ← Real.le_log_iff_exp_le (by norm_num),
          ← Real.rpow_le_rpow_iff (Real.rpow_nonneg (one_div_nonneg.mpr hc'.le) α) hlog9.le
            (one_div_pos.mpr hα),
          ← Real.rpow_mul (one_div_nonneg.mpr hc'.le), mul_one_div_cancel hα.ne', Real.rpow_one,
          div_le_iff₀ hc', div_le_iff₀ hden, mul_comm]
      set r : ℝ≥0 := ⟨1 / (Real.log 9) ^ (1 / α), by positivity⟩
      have hr : 0 < r := NNReal.coe_pos.mp (div_pos zero_lt_one hden)
      rw [eOrliczPsiNorm_def]
      refine le_antisymm ((iInf₂_le_of_le r hr (iInf_le _ ((hiff r hr).mpr le_rfl))).trans_eq
        ENNReal.ofReal_coe_nnreal.symm) (le_iInf₂ fun d hd ↦ le_iInf fun hint ↦ by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal ((hiff d hd).mp hint))
  have hnorm2 : psiOrliczNorm 2 (id : ℝ → ℝ) ν = 1 / Real.sqrt (Real.log 9) := by
    rw [psiOrliczNorm_def, hnorm_formula zero_lt_two,
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  have hnorm1 : psiOrliczNorm 1 (id : ℝ → ℝ) ν = 1 / Real.log 9 := by
    rw [psiOrliczNorm_def, hnorm_formula zero_lt_one,
      ENNReal.toReal_ofReal (by positivity), div_one, Real.rpow_one]
  have hstrict : psiOrliczNorm 1 (id : ℝ → ℝ) ν <
      psiOrliczNorm 1 ((id : ℝ → ℝ) - ν[(id : ℝ → ℝ) | ⊥]) ν := by
    have hmean : ∫ x : ℝ, (id : ℝ → ℝ) x ∂ν = 1 / 8 := by rw [hint_real]; norm_num
    have hce_eq : (id : ℝ → ℝ) - ν[(id : ℝ → ℝ) | ⊥] = fun x ↦ x - 1 / 8 := by
      rw [condExp_bot]; ext x; simp only [Pi.sub_apply, id_eq]
      rw [show ∫ y : ℝ, y ∂ν = 1 / 8 from hmean]
    rw [hce_eq, hnorm1]
    set c₀ : ℝ := 1 / Real.log 9
    have hc₀_pos : 0 < c₀ := div_pos zero_lt_one hlog9
    set c₀NN : ℝ≥0 := ⟨c₀, hc₀_pos.le⟩
    have hc₀NN_pos : 0 < c₀NN := NNReal.coe_pos.mp hc₀_pos
    have hmem_sub : MemOrliczPsi 1 (fun x : ℝ ↦ x - 1 / 8) ν := by
      rw [memOrliczPsi_iff, ← lt_top_iff_ne_top]
      have h_id_mem : MemOrliczPsi 1 (id : ℝ → ℝ) ν := by
        rw [memOrliczPsi_iff, hnorm_formula zero_lt_one]; exact ENNReal.ofReal_ne_top
      exact (eOrliczPsiNorm_add_le_of_one_le le_rfl aestronglyMeasurable_id
        aestronglyMeasurable_const).trans_lt (ENNReal.add_lt_top.mpr
          ⟨lt_top_iff_ne_top.mpr h_id_mem, by
            rw [eOrliczPsiNorm_const zero_lt_one]; exact ENNReal.ofReal_lt_top⟩)
    by_contra! hle
    have hle_e : eOrliczPsiNorm 1 (fun x : ℝ ↦ x - 1 / 8) ν ≤ (c₀NN : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hmem_sub]
      exact ENNReal.ofReal_le_ofReal hle
    have hmod_le := (eOrliczPsiNorm_le_coe_iff zero_lt_one
      (measurable_id.sub_const _).aestronglyMeasurable hc₀NN_pos).mp hle_e
    rw [hlint] at hmod_le
    have h9_18 : (9 : ℝ) ^ (1 / 8 : ℝ) > 9 / 7 := by
      set u : ℝ := (9 : ℝ) ^ (1 / 8 : ℝ)
      have hu0 : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
      have hu8 : u ^ 8 = 9 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra! hule
      have hpow : u ^ 8 ≤ (9 / 7 : ℝ) ^ 8 := pow_le_pow_left₀ hu0.le hule 8
      rw [hu8] at hpow
      norm_num at hpow
    have hmod_gt : 1 < 1 / 8 * psiOrlicz 1 (|(1 : ℝ) - 1 / 8| / c₀) +
        7 / 8 * psiOrlicz 1 (|(0 : ℝ) - 1 / 8| / c₀) := by
      rw [show |(1 : ℝ) - 1 / 8| / c₀ = (7 / 8) * Real.log 9 by norm_num [c₀],
        show |(0 : ℝ) - 1 / 8| / c₀ = (1 / 8) * Real.log 9 by norm_num [c₀],
        psiOrlicz_def, psiOrlicz_def, Real.rpow_one, Real.rpow_one]
      have hpow7 : Real.exp (7 / 8 * Real.log 9) = 9 / (9 : ℝ) ^ (1 / 8 : ℝ) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9),
          show (7 / 8 : ℝ) = 1 - 1 / 8 by norm_num,
          Real.rpow_sub (by norm_num : (0 : ℝ) < 9), Real.rpow_one]
      have hpow1 : Real.exp (1 / 8 * Real.log 9) = (9 : ℝ) ^ (1 / 8 : ℝ) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9)]
      rw [hpow7, hpow1]
      set u : ℝ := (9 : ℝ) ^ (1 / 8 : ℝ)
      have hu1 : 1 < u := Real.one_lt_rpow (by norm_num) (by norm_num)
      have hu0 : 0 < u := zero_lt_one.trans hu1
      have hprod : 0 < (7 * u - 9) * (u - 1) := mul_pos (by linarith) (by linarith)
      have hquad : 16 * u < 9 + 7 * u ^ 2 := by nlinarith
      have hdiv : 16 < 9 / u + 7 * u := by
        rw [← mul_lt_mul_iff_right₀ hu0]; nlinarith [div_mul_cancel₀ (9 : ℝ) hu0.ne']
      linarith
    have hmod_le' : 1 / 8 * psiOrlicz 1 (|(1 : ℝ) - 1 / 8| / c₀) +
        7 / 8 * psiOrlicz 1 (|(0 : ℝ) - 1 / 8| / c₀) ≤ 1 := by
      have hnn1 : 0 ≤ 1 / 8 * psiOrlicz 1 (|(1 : ℝ) - 1 / 8| / c₀) :=
        mul_nonneg (by norm_num) (psiOrlicz_nonneg 1 (by positivity))
      have hnn2 : 0 ≤ 7 / 8 * psiOrlicz 1 (|(0 : ℝ) - 1 / 8| / c₀) :=
        mul_nonneg (by norm_num) (psiOrlicz_nonneg 1 (by positivity))
      dsimp only [id_eq] at hmod_le
      rw [h18, h78, show (c₀NN : ℝ) = c₀ from rfl,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff zero_le_one] at hmod_le
      exact hmod_le
    linarith
  exact ⟨ℝ, inferInstance, inferInstance, ν, hν_prob, id, measurable_id, fun h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1
    dsimp [Function.const] at h0 h1; linarith,
    hae_le1, hmeas_ne0, hnorm2, hstrict⟩

end Witnesses

end ProbabilityTheory

end
