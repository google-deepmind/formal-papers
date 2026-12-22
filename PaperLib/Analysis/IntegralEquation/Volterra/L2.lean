module

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous-Kernel Volterra Operators and Neumann Invertibility on $L^2(a, b; E)$

Let $\mathbb{K}$ be a nontrivially normed field, let $E$ be a Banach space over $\mathbb{R}$ and
$\mathbb{K}$ with commuting scalar actions, let $a \le b$ in $\mathbb{R}$, and let
$K \colon \mathbb{R} \to \mathbb{R} \to E \to_L[\mathbb{K}] E$ be jointly continuous on
$[a, b] \times [a, b]$. On $\mu := \mathrm{vol}|_{(a, b)}$, this module develops the $L^2$
theory of both the forward causal Volterra operator
$(\mathcal{V}_{K, a}^- f)(x) := \int_a^x K(x, s)(f(s))\,ds$ and the backward anti-causal
Volterra operator $(\mathcal{V}_{K, b}^+ f)(x) := \int_x^b K(x, s)(f(s))\,ds$:

* Continuity on $[a, b]$ and pointwise Cauchy–Schwarz bounds
  $\|(\mathcal{V}_{K, a}^- f)(x)\| \le M \sqrt{x - a}\,\|f\|_{L^2}$ and
  $\|(\mathcal{V}_{K, b}^+ f)(x)\| \le M \sqrt{b - x}\,\|f\|_{L^2}$.
* Continuous linear operators `volterraLowerToContinuousMapL` and
  `volterraUpperToContinuousMapL` into $C([a, b], E)$ and endomorphisms `volterraLowerL2L` and
  `volterraUpperL2L` on $L^2((a, b); E)$ with norm at most $M (b - a)$.
* Factorial iterate decay $\|(V_K^\pm)^{m + 1}\| \le (M (b - a))^{m + 1} / m!$, unconditional
  summability of $\sum_{m = 0}^\infty (-1)^m (V_K^\pm)^m$, two-sided invertibility of
  $I + V_K^\pm$, `oneAddVolterraLowerL2CLE` / `oneAddVolterraUpperL2CLE`, the 3-step remainder
  $(I + V_K^+)^{-1} = I - V_K^+ + (V_K^+)^2 - (V_K^+)^3 (I + V_K^+)^{-1}$, and identification with
  `MeasureTheory.volterraNeumannSolution`.
* Positive constant-identity witness on $L^2((0, 1); \mathbb{C}^2)$ and non-Volterra rank-one
  sharpness witness on $L^2((0, 1); \mathbb{K})$.

## Main declarations

* `MeasureTheory.volterraLowerFun`, `MeasureTheory.volterraUpperFun`,
  `MeasureTheory.continuousOn_volterraLowerFun`, `MeasureTheory.continuousOn_volterraUpperFun`,
  `MeasureTheory.norm_volterraLowerFun_le`, `MeasureTheory.norm_volterraUpperFun_le`.
* `MeasureTheory.volterraLowerToContinuousMapL`, `MeasureTheory.volterraUpperToContinuousMapL`,
  `MeasureTheory.norm_volterraLowerToContinuousMapL_le`,
  `MeasureTheory.norm_volterraUpperToContinuousMapL_le`,
  `MeasureTheory.continuousMapIccToLpL`.
* `MeasureTheory.volterraLowerL2L`, `MeasureTheory.volterraUpperL2L`,
  `MeasureTheory.coeFn_volterraLowerL2L`, `MeasureTheory.coeFn_volterraUpperL2L`,
  `MeasureTheory.norm_volterraLowerL2L_le`, `MeasureTheory.norm_volterraUpperL2L_le`.
* `MeasureTheory.norm_volterraLowerFun_pow_le`, `MeasureTheory.norm_volterraUpperFun_pow_le`,
  `MeasureTheory.norm_volterraLowerL2L_pow_succ_le`,
  `MeasureTheory.norm_volterraUpperL2L_pow_succ_le`,
  `MeasureTheory.summable_neg_one_smul_volterraLowerL2L_pow`,
  `MeasureTheory.summable_neg_one_smul_volterraUpperL2L_pow`.
* `MeasureTheory.isUnit_one_add_volterraLowerL2L`,
  `MeasureTheory.isUnit_one_add_volterraUpperL2L`,
  `MeasureTheory.oneAddVolterraLowerL2CLE`, `MeasureTheory.oneAddVolterraUpperL2CLE`,
  `MeasureTheory.inv_one_add_volterraLowerL2L_eq_tsum`,
  `MeasureTheory.inv_one_add_volterraUpperL2L_eq_tsum`,
  `MeasureTheory.inv_one_add_volterraUpperL2L_eq_sub_add_sub`,
  `MeasureTheory.coeFn_inv_one_add_volterraLowerL2L_continuousMapIccToLpL`.
* `MeasureTheory.isUnit_one_add_volterraUpperL2L_id_unitInterval`,
  `MeasureTheory.oneAddVolterraUpperL2CLE_symm_const_id_unitInterval`,
  `MeasureTheory.volterraUpper_unitInterval_id_nontrivial_witness`,
  `MeasureTheory.fullIntervalNegAvgL2L`,
  `MeasureTheory.not_isUnit_one_add_fullIntervalNegAvgL2L`.

## References

* Sergey A. Simonov, *Smoothness of solutions to the initial-boundary value problem for the
  telegraph equation on the half-line with a locally summable potential*, arXiv:2503.09397
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter intervalIntegral
open scoped BoundedContinuousFunction ENNReal Interval Nat Topology

namespace MeasureTheory

/-! ### 1. Pointwise Volterra Integral Actions and Cauchy–Schwarz Estimates on $L^2$ -/

section PointwiseActions

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- The forward causal Volterra integral action
`(volterraLowerFun K a f) x = ∫ s in a..x, K x s (f s)` on
`f : Lp E 2 (volume.restrict (Ioo a b))`. -/
noncomputable def volterraLowerFun (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) {b : ℝ}
    (f : Lp E 2 (volume.restrict (Ioo a b))) (x : ℝ) : E :=
  ∫ s in a..x, K x s (f s)

/-- Function-level definitional equation for `MeasureTheory.volterraLowerFun`. -/
theorem volterraLowerFun_def (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) {b : ℝ}
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    volterraLowerFun K a f = fun x ↦ ∫ s in a..x, K x s (f s) := rfl

/-- Pointwise evaluation equation for `MeasureTheory.volterraLowerFun`. -/
theorem volterraLowerFun_apply (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) {b : ℝ}
    (f : Lp E 2 (volume.restrict (Ioo a b))) (x : ℝ) :
    volterraLowerFun K a f x = ∫ s in a..x, K x s (f s) := rfl

@[simp, grind =]
theorem volterraLowerFun_same (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) {b : ℝ}
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    volterraLowerFun K a f a = 0 := by simp [volterraLowerFun]

/-- Pointwise agreement of `MeasureTheory.volterraLowerFun` with `MeasureTheory.volterraOp` on the
chosen `Lp` representative. -/
theorem volterraLowerFun_eq_volterraOp (K : ℝ → ℝ → E →L[𝕜] E) (a : ℝ) {b : ℝ}
    (f : Lp E 2 (volume.restrict (Ioo a b))) (x : ℝ) :
    volterraLowerFun K a f x = volterraOp K a f x := rfl

/-- The backward anti-causal Volterra integral action
`(volterraUpperFun K b f) x = ∫ s in x..b, K x s (f s)` on
`f : Lp E 2 (volume.restrict (Ioo a b))`. -/
noncomputable def volterraUpperFun (K : ℝ → ℝ → E →L[𝕜] E) {a : ℝ} (b : ℝ)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (x : ℝ) : E :=
  ∫ s in x..b, K x s (f s)

/-- Function-level definitional equation for `MeasureTheory.volterraUpperFun`. -/
theorem volterraUpperFun_def (K : ℝ → ℝ → E →L[𝕜] E) {a : ℝ} (b : ℝ)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    volterraUpperFun K b f = fun x ↦ ∫ s in x..b, K x s (f s) := rfl

/-- Pointwise evaluation equation for `MeasureTheory.volterraUpperFun`. -/
theorem volterraUpperFun_apply (K : ℝ → ℝ → E →L[𝕜] E) {a : ℝ} (b : ℝ)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (x : ℝ) :
    volterraUpperFun K b f x = ∫ s in x..b, K x s (f s) := rfl

@[simp, grind =]
theorem volterraUpperFun_same (K : ℝ → ℝ → E →L[𝕜] E) {a : ℝ} (b : ℝ)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    volterraUpperFun K b f b = 0 := by simp [volterraUpperFun]

private lemma integrableOn_lp_Icc {F : Type*} [NormedAddCommGroup F] {a b : ℝ}
    (f : Lp F 2 (volume.restrict (Ioo a b))) :
    IntegrableOn f (Icc a b) volume :=
  IntegrableOn.congr_set_ae ((Lp.memLp f).integrable one_le_two) Ioo_ae_eq_Icc.symm

private lemma restrict_uIoc_subset_Icc {a b c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    Ι c d ⊆ Icc a b :=
  uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hd)

private lemma ae_uIoc_of_ae_Ioo {a b c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    {p : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Ioo a b), p s) :
    ∀ᵐ s ∂volume, s ∈ Ι c d → p s := by
  have hIcc : ∀ᵐ s ∂volume.restrict (Icc a b), p s := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ((ae_restrict_iff' measurableSet_Icc).1 hIcc).mono fun s hs hmem ↦
    hs (restrict_uIoc_subset_Icc hc hd hmem)

omit [NormedSpace ℝ E] in
private lemma exists_kernel_bound_Icc {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → ℝ → E →L[𝕜] E} (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  exact ⟨M, (norm_nonneg _).trans (hM (a, a) ⟨ha, ha⟩), fun x hx s hs ↦ hM (x, s) ⟨hx, hs⟩⟩

omit [NormedSpace ℝ E] in
private lemma integrableOn_kernel_apply_lp {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → ℝ → E →L[𝕜] E} (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) (f : Lp E 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun s ↦ K x s (f s)) (Icc a b) volume := by
  obtain ⟨M, _, hKM⟩ := exists_kernel_bound_Icc hab hK
  have hKx : ContinuousOn (K x) (Icc a b) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hx, hs⟩
  have hKx_meas : AEStronglyMeasurable (K x) (volume.restrict (Icc a b)) :=
    hKx.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact Lp.aestronglyMeasurable f
  have hprod_meas : AEStronglyMeasurable (fun s ↦ K x s (f s)) (volume.restrict (Icc a b)) :=
    ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] E) :
      (E →L[𝕜] E) →L[𝕜] E →L[𝕜] E)).aestronglyMeasurable_comp₂ hKx_meas hf_meas
  refine ((integrableOn_lp_Icc f).norm.const_mul M).mono' hprod_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ((K x s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hKM x hx s hs) (norm_nonneg _))

omit [NormedSpace ℝ E] in
private lemma intervalIntegrable_kernel_apply_lp {a b c d : ℝ} (hab : a ≤ b)
    {K : ℝ → ℝ → E →L[𝕜] E} (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    IntervalIntegrable (fun s ↦ K x s (f s)) volume c d :=
  IntegrableOn.intervalIntegrable
    ((integrableOn_kernel_apply_lp hab hK hx f).mono_set (uIcc_subset_Icc hc hd))

omit [NormedSpace ℝ E] in
private lemma integral_norm_lp_Ioo_le {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ∫ s in u..v, ‖f s‖ ≤ Real.sqrt (v - u) * ‖f‖ := by
  let ν : Measure ℝ := volume.restrict (Ioo u v)
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hνμ : ν ≤ μ := Measure.restrict_mono (Ioo_subset_Ioo hau hvb) le_rfl
  have hf_meas : AEStronglyMeasurable f ν := (Lp.aestronglyMeasurable f).mono_measure hνμ
  have hcs : eLpNorm f 1 ν ≤
      eLpNorm f 2 ν * ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hf_meas
  have hν_univ : ν univ = ENNReal.ofReal (v - u) := by simp [ν, Real.volume_Ioo]
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  have hrpow : ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (Real.sqrt (v - u)) := by
    rw [hν_univ, hexp, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 huv) (p := 1 / 2) (by norm_num)]
  have hle_prod : eLpNorm f 1 ν ≤ eLpNorm f 2 μ * ENNReal.ofReal (Real.sqrt (v - u)) := by
    refine hcs.trans ?_
    rw [hrpow]
    exact mul_le_mul_of_nonneg_right (eLpNorm_mono_measure f hνμ) bot_le
  have hint_eq : ∫ s in u..v, ‖f s‖ = (eLpNorm f 1 ν).toReal := by
    rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo,
      integral_norm_eq_lintegral_eNorm hf_meas, ← eLpNorm_one_eq_lintegral_eNorm hf_meas]
  have hne : eLpNorm f 2 μ * ENNReal.ofReal (Real.sqrt (v - u)) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ENNReal.ofReal_ne_top
  rw [hint_eq]
  refine (ENNReal.toReal_mono hne hle_prod).trans_eq ?_
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]

omit [NormedSpace ℝ E] in
private lemma abs_integral_norm_lp_le {a b c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    |∫ s in c..d, ‖f s‖| ≤ Real.sqrt |d - c| * ‖f‖ := by
  rcases le_total c d with hcd | hdc
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _),
      abs_of_nonneg (sub_nonneg.2 hcd)]
    exact integral_norm_lp_Ioo_le hc.1 hcd hd.2 f
  · rw [intervalIntegral.integral_symm d c, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hdc fun _ _ ↦ norm_nonneg _),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hdc)]
    exact integral_norm_lp_Ioo_le hd.1 hdc hc.2 f

private lemma norm_integral_op_apply_le {a b c d B : ℝ} {L : ℝ → E →L[𝕜] E}
    (hB : 0 ≤ B) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (f : Lp E 2 (volume.restrict (Ioo a b)))
    (hL_int : IntervalIntegrable (fun s ↦ L s (f s)) volume c d)
    (hLB : ∀ s ∈ Icc a b, ‖L s‖ ≤ B) :
    ‖∫ s in c..d, L s (f s)‖ ≤ B * |∫ s in c..d, ‖f s‖| := by
  have hint_norm : IntervalIntegrable (fun s ↦ ‖f s‖) volume c d :=
    IntegrableOn.intervalIntegrable ((integrableOn_lp_Icc f).mono_set (uIcc_subset_Icc hc hd)).norm
  have hmono : |∫ s in c..d, ‖L s (f s)‖| ≤ |∫ s in c..d, B * ‖f s‖| := by
    rcases le_total c d with hcd | hdc
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _),
        abs_of_nonneg (intervalIntegral.integral_nonneg hcd fun _ _ ↦ by positivity)]
      refine intervalIntegral.integral_mono_on hcd hL_int.norm (hint_norm.const_mul B) fun s hs ↦ ?_
      have hs_ab : s ∈ Icc a b := uIcc_subset_Icc hc hd (by simpa [uIcc_of_le hcd] using hs)
      exact ((L s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hLB s hs_ab) (norm_nonneg _))
    · rw [intervalIntegral.integral_symm d c,
        intervalIntegral.integral_symm d c (f := fun s ↦ B * ‖f s‖), abs_neg, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hdc fun _ _ ↦ norm_nonneg _),
        abs_of_nonneg (intervalIntegral.integral_nonneg hdc fun _ _ ↦ by positivity)]
      refine intervalIntegral.integral_mono_on hdc hL_int.norm.symm (hint_norm.symm.const_mul B)
        fun s hs ↦ ?_
      have hs_ab : s ∈ Icc a b :=
        uIcc_subset_Icc hc hd (by rw [uIcc_comm, uIcc_of_le hdc]; exact hs)
      exact ((L s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hLB s hs_ab) (norm_nonneg _))
  calc ‖∫ s in c..d, L s (f s)‖
      ≤ |∫ s in c..d, ‖L s (f s)‖| := intervalIntegral.norm_integral_le_abs_integral_norm
    _ ≤ |∫ s in c..d, B * ‖f s‖| := hmono
    _ = B * |∫ s in c..d, ‖f s‖| := by
        rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hB]

private lemma norm_integral_kernel_apply_le {K : ℝ → ℝ → E →L[𝕜] E} {a b c d M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x' ∈ Icc a b, ∀ s' ∈ Icc a b, ‖K x' s'‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ‖∫ s in c..d, K x s (f s)‖ ≤ M * Real.sqrt |d - c| * ‖f‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM x hx x hx)
  have h1 := norm_integral_op_apply_le (L := K x) hM0 hc hd f
    (intervalIntegrable_kernel_apply_lp hab hK hx hc hd f) (hKM x hx)
  calc ‖∫ s in c..d, K x s (f s)‖
      ≤ M * |∫ s in c..d, ‖f s‖| := h1
    _ ≤ M * (Real.sqrt |d - c| * ‖f‖) :=
        mul_le_mul_of_nonneg_left (abs_integral_norm_lp_le hc hd f) hM0
    _ = M * Real.sqrt |d - c| * ‖f‖ := (mul_assoc _ _ _).symm

private lemma continuousOn_intervalIntegral_kernel_lp {a b c : ℝ} (hab : a ≤ b)
    (hc : c ∈ Icc a b) {K : ℝ → ℝ → E →L[𝕜] E}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ContinuousOn (fun x ↦ ∫ s in c..x, K x s (f s)) (Icc a b) := by
  obtain ⟨M, hM0, hKM⟩ := exists_kernel_bound_Icc hab hK
  have huc : UniformContinuousOn K.uncurry (Icc a b ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK
  let I₁ : ℝ := ∫ s in Icc a b, ‖f s‖
  have hI₁_pos : 0 < I₁ + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hε1 : 0 < ε / (2 * (I₁ + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.1 huc _ hε1
  let δ₂ : ℝ := (ε / (2 * (M * ‖f‖ + 1))) ^ 2
  have hδ₂ : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hdist ↦ ?_⟩
  have hdist₁ : dist x x₀ < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdist₂ : dist x x₀ < δ₂ := hdist.trans_le (min_le_right _ _)
  have hint_cx₀ := intervalIntegrable_kernel_apply_lp hab hK hx hc hx₀ f
  have hint_x₀x := intervalIntegrable_kernel_apply_lp hab hK hx hx₀ hx f
  have hint_cx₀' := intervalIntegrable_kernel_apply_lp hab hK hx₀ hc hx₀ f
  have hsplit : (∫ s in c..x, K x s (f s)) - ∫ s in c..x₀, K x₀ s (f s) =
      (∫ s in c..x₀, (K x s - K x₀ s) (f s)) + ∫ s in x₀..x, K x s (f s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_cx₀ hint_x₀x,
      add_sub_right_comm, ← intervalIntegral.integral_sub hint_cx₀ hint_cx₀']
    exact congrArg (· + _) (intervalIntegral.integral_congr fun s _ ↦ by simp)
  have hdiff_bound : ∀ s ∈ Icc a b, ‖K x s - K x₀ s‖ ≤ ε / (2 * (I₁ + 1)) := fun s hs ↦ by
    have hd : dist (x, s) (x₀, s) < δ₁ := by
      simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist₁
    exact le_of_lt (by
      simpa [dist_eq_norm] using hδ₁_spec (x, s) ⟨hx, hs⟩ (x₀, s) ⟨hx₀, hs⟩ hd)
  have hsub_int : IntervalIntegrable (fun s ↦ (K x s - K x₀ s) (f s)) volume c x₀ :=
    (hint_cx₀.sub hint_cx₀').congr_ae (ae_of_all _ fun s ↦ by simp)
  have hI_le : |∫ s in c..x₀, ‖f s‖| ≤ I₁ := by
    have huIoc : Ι c x₀ ⊆ Icc a b := restrict_uIoc_subset_Icc hc hx₀
    have hle_uIoc : |∫ s in c..x₀, ‖f s‖| ≤ ∫ s in Ι c x₀, ‖f s‖ := by
      rcases le_total c x₀ with hcx₀ | hx₀c
      · rw [uIoc_of_le hcx₀, intervalIntegral.integral_of_le hcx₀,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
      · rw [uIoc_comm, uIoc_of_le hx₀c, intervalIntegral.integral_symm x₀ c, abs_neg,
          intervalIntegral.integral_of_le hx₀c,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)]
    exact hle_uIoc.trans (setIntegral_mono_set (integrableOn_lp_Icc f).norm
      (ae_of_all _ fun _ ↦ norm_nonneg _) huIoc.eventuallySubset)
  have hterm1_lt : ‖∫ s in c..x₀, (K x s - K x₀ s) (f s)‖ < ε / 2 := by
    have h1 := (norm_integral_op_apply_le (L := fun s ↦ K x s - K x₀ s) hε1.le hc hx₀ f hsub_int
      hdiff_bound).trans (mul_le_mul_of_nonneg_left hI_le hε1.le)
    calc ‖∫ s in c..x₀, (K x s - K x₀ s) (f s)‖
        ≤ (ε / (2 * (I₁ + 1))) * I₁ := h1
      _ < (ε / (2 * (I₁ + 1))) * (I₁ + 1) := mul_lt_mul_of_pos_left (lt_add_one I₁) hε1
      _ = ε / 2 := by field_simp [hI₁_pos.ne']
  have hterm2_lt : ‖∫ s in x₀..x, K x s (f s)‖ < ε / 2 := by
    have hsqrt_lt : Real.sqrt |x - x₀| < ε / (2 * (M * ‖f‖ + 1)) := by
      have hsq : |x - x₀| < (ε / (2 * (M * ‖f‖ + 1))) ^ 2 := by
        simpa [Real.dist_eq] using hdist₂
      calc Real.sqrt |x - x₀|
          < Real.sqrt ((ε / (2 * (M * ‖f‖ + 1))) ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) hsq
        _ = ε / (2 * (M * ‖f‖ + 1)) := Real.sqrt_sq (by positivity)
    calc ‖∫ s in x₀..x, K x s (f s)‖
        ≤ (M * ‖f‖) * Real.sqrt |x - x₀| :=
          (norm_integral_kernel_apply_le hab hK hKM hx hx₀ hx f).trans_eq (by ring)
      _ < (M * ‖f‖ + 1) * (ε / (2 * (M * ‖f‖ + 1))) := by
          have h1 : (M * ‖f‖) * Real.sqrt |x - x₀| ≤ (M * ‖f‖) * (ε / (2 * (M * ‖f‖ + 1))) :=
            mul_le_mul_of_nonneg_left hsqrt_lt.le (mul_nonneg hM0 (norm_nonneg _))
          have h2 : (M * ‖f‖) * (ε / (2 * (M * ‖f‖ + 1))) <
              (M * ‖f‖ + 1) * (ε / (2 * (M * ‖f‖ + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
          exact h1.trans_lt h2
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm, hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Continuity on `[a, b]` of `volterraLowerFun K a f` for every
`f : Lp E 2 (volume.restrict (Ioo a b))`. -/
theorem continuousOn_volterraLowerFun {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ContinuousOn (volterraLowerFun K a f) (Icc a b) :=
  continuousOn_intervalIntegral_kernel_lp hab ⟨le_rfl, hab⟩ hK f

/-- Continuity on `[a, b]` of `volterraUpperFun K b f` for every
`f : Lp E 2 (volume.restrict (Ioo a b))`. -/
theorem continuousOn_volterraUpperFun {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ContinuousOn (volterraUpperFun K b f) (Icc a b) := by
  have heq : volterraUpperFun K b f = fun x ↦ -(∫ s in b..x, K x s (f s)) := by
    ext x; rw [volterraUpperFun_apply, intervalIntegral.integral_symm]
  rw [heq]
  exact (continuousOn_intervalIntegral_kernel_lp hab ⟨hab, le_rfl⟩ hK f).neg

/-- **Pointwise Cauchy–Schwarz estimate for `MeasureTheory.volterraLowerFun`.** If `‖K x s‖ ≤ M`
on `[a, b] × [a, b]`, then `‖volterraLowerFun K a f x‖ ≤ M * Real.sqrt (x - a) * ‖f‖` for every
`x ∈ [a, b]`. -/
theorem norm_volterraLowerFun_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖volterraLowerFun K a f x‖ ≤ M * Real.sqrt (x - a) * ‖f‖ := by
  rw [volterraLowerFun_apply, ← abs_of_nonneg (sub_nonneg.2 hx.1)]
  exact norm_integral_kernel_apply_le hab hK hKM hx ⟨le_rfl, hab⟩ hx f

/-- **Pointwise Cauchy–Schwarz estimate for `MeasureTheory.volterraUpperFun`.** If `‖K x s‖ ≤ M`
on `[a, b] × [a, b]`, then `‖volterraUpperFun K b f x‖ ≤ M * Real.sqrt (b - x) * ‖f‖` for every
`x ∈ [a, b]`. -/
theorem norm_volterraUpperFun_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖volterraUpperFun K b f x‖ ≤ M * Real.sqrt (b - x) * ‖f‖ := by
  rw [volterraUpperFun_apply, ← abs_of_nonneg (sub_nonneg.2 hx.2)]
  exact norm_integral_kernel_apply_le hab hK hKM hx hx ⟨hab, le_rfl⟩ f

private lemma intervalIntegral_kernel_lp_add {K : ℝ → ℝ → E →L[𝕜] E} {a b c d x : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hx : x ∈ Icc a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (f g : Lp E 2 (volume.restrict (Ioo a b))) :
    (∫ s in c..d, K x s ((f + g : Lp E 2 (volume.restrict (Ioo a b))) s)) =
      (∫ s in c..d, K x s (f s)) + ∫ s in c..d, K x s (g s) := by
  have hadd : ∀ᵐ s ∂volume, s ∈ Ι c d →
      K x s ((f + g : Lp E 2 (volume.restrict (Ioo a b))) s) = K x s (f s) + K x s (g s) :=
    (ae_uIoc_of_ae_Ioo hc hd (Lp.coeFn_add f g)).mono fun s hs hmem ↦ by
      rw [hs hmem, Pi.add_apply, map_add]
  rw [intervalIntegral.integral_congr_ae hadd, intervalIntegral.integral_add
    (intervalIntegrable_kernel_apply_lp hab hK hx hc hd f)
    (intervalIntegrable_kernel_apply_lp hab hK hx hc hd g)]

/-- Additivity of `MeasureTheory.volterraLowerFun` at `x ∈ [a, b]`. -/
theorem volterraLowerFun_add {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f g : Lp E 2 (volume.restrict (Ioo a b))) {x : ℝ} (hx : x ∈ Icc a b) :
    volterraLowerFun K a (f + g) x = volterraLowerFun K a f x + volterraLowerFun K a g x :=
  intervalIntegral_kernel_lp_add hab hK hx ⟨le_rfl, hab⟩ hx f g

/-- Additivity of `MeasureTheory.volterraUpperFun` at `x ∈ [a, b]`. -/
theorem volterraUpperFun_add {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f g : Lp E 2 (volume.restrict (Ioo a b))) {x : ℝ} (hx : x ∈ Icc a b) :
    volterraUpperFun K b (f + g) x = volterraUpperFun K b f x + volterraUpperFun K b g x :=
  intervalIntegral_kernel_lp_add hab hK hx hx ⟨hab, le_rfl⟩ f g

end PointwiseActions

/-! ### 2. Continuous-Map and $L^2((a, b); E)$ Bounded Linear Volterra Operators -/

section BoundedOperators

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

local instance instSMulCommClassSymm : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E

private lemma intervalIntegral_kernel_lp_smul {K : ℝ → ℝ → E →L[𝕜] E} {a b c d x : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (r : 𝕜) (f : Lp E 2 (volume.restrict (Ioo a b))) :
    (∫ s in c..d, K x s ((r • f : Lp E 2 (volume.restrict (Ioo a b))) s)) =
      r • ∫ s in c..d, K x s (f s) := by
  have hsmul : ∀ᵐ s ∂volume, s ∈ Ι c d →
      K x s ((r • f : Lp E 2 (volume.restrict (Ioo a b))) s) = r • K x s (f s) :=
    (ae_uIoc_of_ae_Ioo hc hd (Lp.coeFn_smul r f)).mono fun s hs hmem ↦ by
      rw [hs hmem, Pi.smul_apply, map_smul]
  rw [intervalIntegral.integral_congr_ae hsmul, intervalIntegral.integral_smul]

/-- `𝕜`-homogeneity of `MeasureTheory.volterraLowerFun` at `x ∈ [a, b]`. -/
theorem volterraLowerFun_smul {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (c : 𝕜) (f : Lp E 2 (volume.restrict (Ioo a b))) {x : ℝ} (hx : x ∈ Icc a b) :
    volterraLowerFun K a (c • f) x = c • volterraLowerFun K a f x :=
  intervalIntegral_kernel_lp_smul ⟨le_rfl, hab⟩ hx c f

/-- `𝕜`-homogeneity of `MeasureTheory.volterraUpperFun` at `x ∈ [a, b]`. -/
theorem volterraUpperFun_smul {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (c : 𝕜) (f : Lp E 2 (volume.restrict (Ioo a b))) {x : ℝ} (hx : x ∈ Icc a b) :
    volterraUpperFun K b (c • f) x = c • volterraUpperFun K b f x :=
  intervalIntegral_kernel_lp_smul hx ⟨hab, le_rfl⟩ c f

/-- The forward causal Volterra operator as a continuous `𝕜`-linear map from
`Lp E 2 (volume.restrict (Ioo a b))` into `C(Icc a b, E)`. -/
noncomputable def volterraLowerToContinuousMapL (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] C(Icc a b, E) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ ⟨fun x ↦ volterraLowerFun K a f x,
        continuousOn_iff_continuous_domRestrict.1 (continuousOn_volterraLowerFun hab hK f)⟩
      map_add' := fun f g ↦ ContinuousMap.ext fun x ↦ volterraLowerFun_add hab hK f g x.property
      map_smul' := fun c f ↦ ContinuousMap.ext fun x ↦ volterraLowerFun_smul hab c f x.property }
    (by
      obtain ⟨M, hM0, hKM⟩ := exists_kernel_bound_Icc hab hK
      refine ⟨M * Real.sqrt (b - a), fun f ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_⟩
      refine (norm_volterraLowerFun_le hab hK hKM f x.property).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right x.property.2 a)) hM0)
        (norm_nonneg _))

/-- Evaluation equation for `MeasureTheory.volterraLowerToContinuousMapL` as a `ContinuousMap`. -/
theorem volterraLowerToContinuousMapL_def (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    volterraLowerToContinuousMapL K hab hK f =
      ⟨fun x ↦ volterraLowerFun K a f x,
        continuousOn_iff_continuous_domRestrict.1 (continuousOn_volterraLowerFun hab hK f)⟩ := rfl

@[simp, grind =]
theorem volterraLowerToContinuousMapL_apply (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) (x : Icc a b) :
    volterraLowerToContinuousMapL K hab hK f x = volterraLowerFun K a f x := rfl

/-- Supremum-norm bound on `volterraLowerToContinuousMapL K hab hK f` when `‖K x s‖ ≤ M` on
`[a, b] × [a, b]`. -/
theorem norm_volterraLowerToContinuousMapL_apply_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ‖volterraLowerToContinuousMapL K hab hK f‖ ≤ M * Real.sqrt (b - a) * ‖f‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  rw [volterraLowerToContinuousMapL_apply]
  refine (norm_volterraLowerFun_le hab hK hKM f x.property).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right x.property.2 a)) hM0)
        (norm_nonneg _)

/-- Operator-norm bound `‖volterraLowerToContinuousMapL K hab hK‖ ≤ M * Real.sqrt (b - a)`. -/
theorem norm_volterraLowerToContinuousMapL_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M) :
    ‖volterraLowerToContinuousMapL K hab hK‖ ≤ M * Real.sqrt (b - a) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    norm_volterraLowerToContinuousMapL_apply_le hab hK hKM f

/-- The backward anti-causal Volterra operator as a continuous `𝕜`-linear map from
`Lp E 2 (volume.restrict (Ioo a b))` into `C(Icc a b, E)`. -/
noncomputable def volterraUpperToContinuousMapL (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] C(Icc a b, E) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ ⟨fun x ↦ volterraUpperFun K b f x,
        continuousOn_iff_continuous_domRestrict.1 (continuousOn_volterraUpperFun hab hK f)⟩
      map_add' := fun f g ↦ ContinuousMap.ext fun x ↦ volterraUpperFun_add hab hK f g x.property
      map_smul' := fun c f ↦ ContinuousMap.ext fun x ↦ volterraUpperFun_smul hab c f x.property }
    (by
      obtain ⟨M, hM0, hKM⟩ := exists_kernel_bound_Icc hab hK
      refine ⟨M * Real.sqrt (b - a), fun f ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_⟩
      refine (norm_volterraUpperFun_le hab hK hKM f x.property).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left x.property.1 b)) hM0)
        (norm_nonneg _))

/-- Evaluation equation for `MeasureTheory.volterraUpperToContinuousMapL` as a `ContinuousMap`. -/
theorem volterraUpperToContinuousMapL_def (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    volterraUpperToContinuousMapL K hab hK f =
      ⟨fun x ↦ volterraUpperFun K b f x,
        continuousOn_iff_continuous_domRestrict.1 (continuousOn_volterraUpperFun hab hK f)⟩ := rfl

@[simp, grind =]
theorem volterraUpperToContinuousMapL_apply (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) (x : Icc a b) :
    volterraUpperToContinuousMapL K hab hK f x = volterraUpperFun K b f x := rfl

/-- Supremum-norm bound on `volterraUpperToContinuousMapL K hab hK f` when `‖K x s‖ ≤ M` on
`[a, b] × [a, b]`. -/
theorem norm_volterraUpperToContinuousMapL_apply_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ‖volterraUpperToContinuousMapL K hab hK f‖ ≤ M * Real.sqrt (b - a) * ‖f‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  rw [volterraUpperToContinuousMapL_apply]
  refine (norm_volterraUpperFun_le hab hK hKM f x.property).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left x.property.1 b)) hM0)
        (norm_nonneg _)

/-- Operator-norm bound `‖volterraUpperToContinuousMapL K hab hK‖ ≤ M * Real.sqrt (b - a)`. -/
theorem norm_volterraUpperToContinuousMapL_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M) :
    ‖volterraUpperToContinuousMapL K hab hK‖ ≤ M * Real.sqrt (b - a) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    norm_volterraUpperToContinuousMapL_apply_le hab hK hKM f

omit [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] in
/-- Metric-projection extension of a continuous function on `[a, b]` to a bounded continuous
function on `ℝ`. -/
noncomputable def projIccBCF {a b : ℝ} (hab : a ≤ b) (g : C(Icc a b, E)) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s ↦ g (Set.projIcc a b hab s)) (g.continuous.comp continuous_projIcc) ‖g‖
    (fun _ ↦ g.norm_coe_le_norm _)

omit [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] in
/-- Norm bound for the `L²` class of `projIccBCF hab g`. -/
theorem norm_projIccBCF_toLp_le {a b : ℝ} (hab : a ≤ b) (g : C(Icc a b, E)) :
    ‖BoundedContinuousFunction.toLp 2 (volume.restrict (Ioo a b)) 𝕜 (projIccBCF hab g)‖ ≤
      Real.sqrt (b - a) * ‖g‖ := by
  have h := Lp.norm_le_of_ae_bound (p := 2) (μ := volume.restrict (Ioo a b))
    (f := BoundedContinuousFunction.toLp 2 (volume.restrict (Ioo a b)) 𝕜 (projIccBCF hab g))
    (norm_nonneg g) (by
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Ioo a b)) 𝕜
        (projIccBCF hab g)] with s hs
      rw [hs]
      exact g.norm_coe_le_norm _)
  refine h.trans_eq ?_
  have h1 : (measureUnivNNReal (volume.restrict (Ioo a b)) : ℝ) = b - a := by
    have hvol : (measureUnivNNReal (volume.restrict (Ioo a b)) : ℝ) =
        (volume.restrict (Ioo a b)).real univ := rfl
    rw [hvol, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  rw [h1, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow, mul_comm]

omit [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] in
/-- Natural continuous `𝕜`-linear embedding of `C(Icc a b, E)` into
`Lp E 2 (volume.restrict (Ioo a b))` via the metric projection `Set.projIcc a b hab`. -/
noncomputable def continuousMapIccToLpL {a b : ℝ} (hab : a ≤ b) :
    C(Icc a b, E) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ BoundedContinuousFunction.toLp 2 (volume.restrict (Ioo a b)) 𝕜
        (projIccBCF hab g)
      map_add' := fun g₁ g₂ ↦ by
        have hsum : projIccBCF hab (g₁ + g₂) = projIccBCF hab g₁ + projIccBCF hab g₂ := by
          ext s; rfl
        rw [hsum, map_add]
      map_smul' := fun c g ↦ by
        have hsm : projIccBCF hab (c • g) = c • projIccBCF hab g := by
          ext s; rfl
        rw [hsm, map_smul, RingHom.id_apply] }
    (Real.sqrt (b - a))
    (fun g ↦ norm_projIccBCF_toLp_le hab g)

omit [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] in
/-- Almost-everywhere evaluation of `MeasureTheory.continuousMapIccToLpL` on `(a, b)`. -/
theorem coeFn_continuousMapIccToLpL {a b : ℝ} (hab : a ≤ b) (g : C(Icc a b, E)) :
    (continuousMapIccToLpL (𝕜 := 𝕜) hab g : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      fun s ↦ g (Set.projIcc a b hab s) :=
  BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Ioo a b)) 𝕜 (projIccBCF hab g)

omit [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] in
/-- `L²` norm bound on `continuousMapIccToLpL hab g`. -/
theorem norm_continuousMapIccToLpL_apply_le {a b : ℝ} (hab : a ≤ b) (g : C(Icc a b, E)) :
    ‖continuousMapIccToLpL (𝕜 := 𝕜) hab g‖ ≤ Real.sqrt (b - a) * ‖g‖ :=
  norm_projIccBCF_toLp_le hab g

omit [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] in
/-- Operator-norm bound on `continuousMapIccToLpL`. -/
theorem norm_continuousMapIccToLpL_le {a b : ℝ} (hab : a ≤ b) :
    ‖(continuousMapIccToLpL (𝕜 := 𝕜) hab :
      C(Icc a b, E) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b)))‖ ≤ Real.sqrt (b - a) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _)
    (fun g ↦ norm_continuousMapIccToLpL_apply_le hab g)

/-- The forward causal Volterra operator as a bounded `𝕜`-linear endomorphism of
`Lp E 2 (volume.restrict (Ioo a b))`. -/
noncomputable def volterraLowerL2L (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b)) :=
  (continuousMapIccToLpL (𝕜 := 𝕜) hab).comp (volterraLowerToContinuousMapL K hab hK)

/-- Factorization of `MeasureTheory.volterraLowerL2L` through `C(Icc a b, E)`. -/
theorem volterraLowerL2L_def (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    volterraLowerL2L K hab hK f =
      continuousMapIccToLpL (𝕜 := 𝕜) hab (volterraLowerToContinuousMapL K hab hK f) := rfl

/-- Almost-everywhere evaluation of `MeasureTheory.volterraLowerL2L` on `(a, b)`. -/
theorem coeFn_volterraLowerL2L {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    (volterraLowerL2L K hab hK f : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      volterraLowerFun K a f := by
  filter_upwards [coeFn_continuousMapIccToLpL (𝕜 := 𝕜) hab
    (volterraLowerToContinuousMapL K hab hK f), ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [volterraLowerL2L_def, hx, volterraLowerToContinuousMapL_apply,
    Set.projIcc_of_mem hab (Ioo_subset_Icc_self hmem)]

/-- `L²` norm bound on `volterraLowerL2L K hab hK f`. -/
theorem norm_volterraLowerL2L_apply_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ‖volterraLowerL2L K hab hK f‖ ≤ M * (b - a) * ‖f‖ := by
  calc ‖volterraLowerL2L K hab hK f‖
      ≤ Real.sqrt (b - a) * ‖volterraLowerToContinuousMapL K hab hK f‖ :=
        norm_continuousMapIccToLpL_apply_le hab _
    _ ≤ Real.sqrt (b - a) * (M * Real.sqrt (b - a) * ‖f‖) :=
        mul_le_mul_of_nonneg_left (norm_volterraLowerToContinuousMapL_apply_le hab hK hKM f)
          (Real.sqrt_nonneg _)
    _ = M * (Real.sqrt (b - a) * Real.sqrt (b - a)) * ‖f‖ := by ring
    _ = M * (b - a) * ‖f‖ := by rw [Real.mul_self_sqrt (sub_nonneg.2 hab)]

/-- Operator-norm bound `‖volterraLowerL2L K hab hK‖ ≤ M * (b - a)`. -/
theorem norm_volterraLowerL2L_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M) :
    ‖volterraLowerL2L K hab hK‖ ≤ M * (b - a) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 (sub_nonneg.2 hab)) fun f ↦
    norm_volterraLowerL2L_apply_le hab hK hKM f

/-- The backward anti-causal Volterra operator as a bounded `𝕜`-linear endomorphism of
`Lp E 2 (volume.restrict (Ioo a b))`. -/
noncomputable def volterraUpperL2L (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b)) :=
  (continuousMapIccToLpL (𝕜 := 𝕜) hab).comp (volterraUpperToContinuousMapL K hab hK)

/-- Factorization of `MeasureTheory.volterraUpperL2L` through `C(Icc a b, E)`. -/
theorem volterraUpperL2L_def (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    volterraUpperL2L K hab hK f =
      continuousMapIccToLpL (𝕜 := 𝕜) hab (volterraUpperToContinuousMapL K hab hK f) := rfl

/-- Almost-everywhere evaluation of `MeasureTheory.volterraUpperL2L` on `(a, b)`. -/
theorem coeFn_volterraUpperL2L {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    (volterraUpperL2L K hab hK f : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      volterraUpperFun K b f := by
  filter_upwards [coeFn_continuousMapIccToLpL (𝕜 := 𝕜) hab
    (volterraUpperToContinuousMapL K hab hK f), ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [volterraUpperL2L_def, hx, volterraUpperToContinuousMapL_apply,
    Set.projIcc_of_mem hab (Ioo_subset_Icc_self hmem)]

/-- `L²` norm bound on `volterraUpperL2L K hab hK f`. -/
theorem norm_volterraUpperL2L_apply_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    ‖volterraUpperL2L K hab hK f‖ ≤ M * (b - a) * ‖f‖ := by
  calc ‖volterraUpperL2L K hab hK f‖
      ≤ Real.sqrt (b - a) * ‖volterraUpperToContinuousMapL K hab hK f‖ :=
        norm_continuousMapIccToLpL_apply_le hab _
    _ ≤ Real.sqrt (b - a) * (M * Real.sqrt (b - a) * ‖f‖) :=
        mul_le_mul_of_nonneg_left (norm_volterraUpperToContinuousMapL_apply_le hab hK hKM f)
          (Real.sqrt_nonneg _)
    _ = M * (Real.sqrt (b - a) * Real.sqrt (b - a)) * ‖f‖ := by ring
    _ = M * (b - a) * ‖f‖ := by rw [Real.mul_self_sqrt (sub_nonneg.2 hab)]

/-- Operator-norm bound `‖volterraUpperL2L K hab hK‖ ≤ M * (b - a)`. -/
theorem norm_volterraUpperL2L_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M) :
    ‖volterraUpperL2L K hab hK‖ ≤ M * (b - a) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 (sub_nonneg.2 hab)) fun f ↦
    norm_volterraUpperL2L_apply_le hab hK hKM f

end BoundedOperators

/-! ### 3. Factorial Decay of Iterated Volterra Powers -/

section FactorialDecay

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

private lemma intervalIntegral_sub_right_pow (a x : ℝ) (m : ℕ) :
    ∫ s in a..x, (s - a) ^ m = (x - a) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ m) a, sub_self, integral_pow,
    zero_pow (Nat.succ_ne_zero m), sub_zero]
  push_cast
  rfl

private lemma intervalIntegral_sub_left_pow (x b : ℝ) (m : ℕ) :
    ∫ s in x..b, (b - s) ^ m = (b - x) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) b, sub_self, integral_pow,
    zero_pow (Nat.succ_ne_zero m), sub_zero]
  push_cast
  rfl

omit [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] in
private lemma norm_toLp_of_sup_factorial_bound {a b A C : ℝ} (hab : a ≤ b) (hA0 : 0 ≤ A)
    (hC0 : 0 ≤ C) {g : C(Icc a b, E)} {m : ℕ}
    (hg : ∀ x : Icc a b, ‖g x‖ ≤ A * C ^ m / (m ! : ℝ) * Real.sqrt (b - a)) :
    ‖continuousMapIccToLpL (𝕜 := 𝕜) hab g‖ ≤ A * (b - a) * C ^ m / (m ! : ℝ) := by
  have hgn : ‖g‖ ≤ A * C ^ m / (m ! : ℝ) * Real.sqrt (b - a) :=
    (ContinuousMap.norm_le _ (by positivity)).2 hg
  calc ‖continuousMapIccToLpL (𝕜 := 𝕜) hab g‖
      ≤ Real.sqrt (b - a) * ‖g‖ := norm_continuousMapIccToLpL_apply_le hab g
    _ ≤ Real.sqrt (b - a) * (A * C ^ m / (m ! : ℝ) * Real.sqrt (b - a)) :=
        mul_le_mul_of_nonneg_left hgn (Real.sqrt_nonneg _)
    _ = (A * C ^ m / (m ! : ℝ)) * (Real.sqrt (b - a) * Real.sqrt (b - a)) := by ring
    _ = A * (b - a) * C ^ m / (m ! : ℝ) := by
        rw [Real.mul_self_sqrt (sub_nonneg.2 hab)]; ring

/-- **Pointwise factorial bound on continuous representatives of forward Volterra iterates.** -/
theorem norm_volterraLowerFun_pow_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (m : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖volterraLowerFun K a ((volterraLowerL2L K hab hK ^ m) f) x‖ ≤
      M * (M * (x - a)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  induction m generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (norm_volterraLowerFun_le hab hK hKM f hx).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right hx.2 a)) hM0)
        (norm_nonneg _))
  | succ m ih =>
    let g := (volterraLowerL2L K hab hK ^ m) f
    have hpow : (volterraLowerL2L K hab hK ^ (m + 1)) f = volterraLowerL2L K hab hK g := by
      rw [pow_succ', mul_apply_eq_comp]
    have hae : ∀ᵐ s ∂volume, s ∈ Ι a x →
        K x s ((volterraLowerL2L K hab hK ^ (m + 1)) f s) = K x s (volterraLowerFun K a g s) :=
      (ae_uIoc_of_ae_Ioo ⟨le_rfl, hab⟩ hx (coeFn_volterraLowerL2L hab hK g)).mono fun s hs hmem ↦ by
        rw [hpow, hs hmem]
    let B : ℝ := M ^ (m + 2) / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖
    have hcont : Continuous (fun s ↦ B * (s - a) ^ m) := by fun_prop
    have hle_on : ∀ s ∈ Icc a x, ‖K x s (volterraLowerFun K a g s)‖ ≤ B * (s - a) ^ m := by
      intro s hs
      have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hx.2⟩
      calc ‖K x s (volterraLowerFun K a g s)‖
          ≤ ‖K x s‖ * ‖volterraLowerFun K a g s‖ := (K x s).le_opNorm _
        _ ≤ M * (M * (M * (s - a)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖) :=
            mul_le_mul (hKM x hx s hs_ab) (ih hs_ab) (norm_nonneg _) hM0
        _ = B * (s - a) ^ m := by simp only [B, mul_pow, pow_succ']; ring
    rw [volterraLowerFun_apply, intervalIntegral.integral_congr_ae hae]
    refine (intervalIntegral.norm_integral_le_of_norm_le hx.1
      (Eventually.of_forall fun s hs ↦ hle_on s (Ioc_subset_Icc_self hs))
      (hcont.intervalIntegrable a x)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_right_pow a x m,
      Nat.factorial_succ]
    simp only [B, mul_pow, pow_succ']; push_cast; field_simp

/-- Pointwise factorial bound on the `C(Icc a b, E)` representative of forward Volterra
iterates. -/
theorem norm_volterraLowerToContinuousMapL_pow_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (m : ℕ) (x : Icc a b) :
    ‖volterraLowerToContinuousMapL K hab hK ((volterraLowerL2L K hab hK ^ m) f) x‖ ≤
      M * (M * ((x : ℝ) - a)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖ :=
  norm_volterraLowerFun_pow_le hab hK hKM f m x.property

/-- Almost-everywhere pointwise factorial bound on `(volterraLowerL2L K hab hK ^ (m + 1)) f`. -/
theorem ae_norm_volterraLowerL2L_pow_succ_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (m : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      ‖((volterraLowerL2L K hab hK ^ (m + 1)) f : ℝ → E) x‖ ≤
        M * (M * (x - a)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖ := by
  have hpow : (volterraLowerL2L K hab hK ^ (m + 1)) f =
      volterraLowerL2L K hab hK ((volterraLowerL2L K hab hK ^ m) f) := by
    rw [pow_succ', mul_apply_eq_comp]
  filter_upwards [coeFn_volterraLowerL2L hab hK ((volterraLowerL2L K hab hK ^ m) f),
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [hpow, hx]
  exact norm_volterraLowerFun_pow_le hab hK hKM f m (Ioo_subset_Icc_self hmem)

/-- `L²` norm factorial bound on `(volterraLowerL2L K hab hK ^ (m + 1)) f`. -/
theorem norm_volterraLowerL2L_pow_succ_apply_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (m : ℕ) :
    ‖(volterraLowerL2L K hab hK ^ (m + 1)) f‖ ≤
      (M * (b - a)) ^ (m + 1) / (m ! : ℝ) * ‖f‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  have hpow : (volterraLowerL2L K hab hK ^ (m + 1)) f =
      continuousMapIccToLpL (𝕜 := 𝕜) hab
        (volterraLowerToContinuousMapL K hab hK ((volterraLowerL2L K hab hK ^ m) f)) := by
    rw [pow_succ', mul_apply_eq_comp, volterraLowerL2L_def]
  have hb := norm_toLp_of_sup_factorial_bound (𝕜 := 𝕜) hab (mul_nonneg hM0 (norm_nonneg f))
    (mul_nonneg hM0 (sub_nonneg.2 hab))
    (g := volterraLowerToContinuousMapL K hab hK ((volterraLowerL2L K hab hK ^ m) f)) (m := m)
    fun x ↦ by
      refine (norm_volterraLowerToContinuousMapL_pow_le hab hK hKM f m x).trans ?_
      have hx_nonneg : 0 ≤ (x : ℝ) - a := sub_nonneg.2 x.property.1
      have hx_le : (x : ℝ) - a ≤ b - a := sub_le_sub_right x.property.2 a
      calc M * (M * ((x : ℝ) - a)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖
          ≤ M * (M * (b - a)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖ := by gcongr
        _ = (M * ‖f‖) * (M * (b - a)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) := by ring
  rw [hpow]
  refine hb.trans_eq ?_
  rw [pow_succ', mul_pow]; ring

/-- **Factorial operator-norm decay for `MeasureTheory.volterraLowerL2L`.** For every `m : ℕ`,
`‖(volterraLowerL2L K hab hK) ^ (m + 1)‖ ≤ (M * (b - a)) ^ (m + 1) / m!`. -/
theorem norm_volterraLowerL2L_pow_succ_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M) (m : ℕ) :
    ‖(volterraLowerL2L K hab hK) ^ (m + 1)‖ ≤ (M * (b - a)) ^ (m + 1) / (m ! : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    norm_volterraLowerL2L_pow_succ_apply_le hab hK hKM f m

/-- **Pointwise factorial bound on continuous representatives of backward Volterra iterates.** -/
theorem norm_volterraUpperFun_pow_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (m : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖volterraUpperFun K b ((volterraUpperL2L K hab hK ^ m) f) x‖ ≤
      M * (M * (b - x)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  induction m generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (norm_volterraUpperFun_le hab hK hKM f hx).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left hx.1 b)) hM0)
        (norm_nonneg _))
  | succ m ih =>
    let g := (volterraUpperL2L K hab hK ^ m) f
    have hpow : (volterraUpperL2L K hab hK ^ (m + 1)) f = volterraUpperL2L K hab hK g := by
      rw [pow_succ', mul_apply_eq_comp]
    have hae : ∀ᵐ s ∂volume, s ∈ Ι x b →
        K x s ((volterraUpperL2L K hab hK ^ (m + 1)) f s) = K x s (volterraUpperFun K b g s) :=
      (ae_uIoc_of_ae_Ioo hx ⟨hab, le_rfl⟩ (coeFn_volterraUpperL2L hab hK g)).mono fun s hs hmem ↦ by
        rw [hpow, hs hmem]
    let B : ℝ := M ^ (m + 2) / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖
    have hcont : Continuous (fun s ↦ B * (b - s) ^ m) := by fun_prop
    have hle_on : ∀ s ∈ Icc x b, ‖K x s (volterraUpperFun K b g s)‖ ≤ B * (b - s) ^ m := by
      intro s hs
      have hs_ab : s ∈ Icc a b := ⟨hx.1.trans hs.1, hs.2⟩
      calc ‖K x s (volterraUpperFun K b g s)‖
          ≤ ‖K x s‖ * ‖volterraUpperFun K b g s‖ := (K x s).le_opNorm _
        _ ≤ M * (M * (M * (b - s)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖) :=
            mul_le_mul (hKM x hx s hs_ab) (ih hs_ab) (norm_nonneg _) hM0
        _ = B * (b - s) ^ m := by simp only [B, mul_pow, pow_succ']; ring
    rw [volterraUpperFun_apply, intervalIntegral.integral_congr_ae hae]
    refine (intervalIntegral.norm_integral_le_of_norm_le hx.2
      (Eventually.of_forall fun s hs ↦ hle_on s (Ioc_subset_Icc_self hs))
      (hcont.intervalIntegrable x b)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_left_pow x b m,
      Nat.factorial_succ]
    simp only [B, mul_pow, pow_succ']; push_cast; field_simp

/-- Pointwise factorial bound on the `C(Icc a b, E)` representative of backward Volterra
iterates. -/
theorem norm_volterraUpperToContinuousMapL_pow_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (m : ℕ) (x : Icc a b) :
    ‖volterraUpperToContinuousMapL K hab hK ((volterraUpperL2L K hab hK ^ m) f) x‖ ≤
      M * (M * (b - (x : ℝ))) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖ :=
  norm_volterraUpperFun_pow_le hab hK hKM f m x.property

/-- Almost-everywhere pointwise factorial bound on `(volterraUpperL2L K hab hK ^ (m + 1)) f`. -/
theorem ae_norm_volterraUpperL2L_pow_succ_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (m : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      ‖((volterraUpperL2L K hab hK ^ (m + 1)) f : ℝ → E) x‖ ≤
        M * (M * (b - x)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖ := by
  have hpow : (volterraUpperL2L K hab hK ^ (m + 1)) f =
      volterraUpperL2L K hab hK ((volterraUpperL2L K hab hK ^ m) f) := by
    rw [pow_succ', mul_apply_eq_comp]
  filter_upwards [coeFn_volterraUpperL2L hab hK ((volterraUpperL2L K hab hK ^ m) f),
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [hpow, hx]
  exact norm_volterraUpperFun_pow_le hab hK hKM f m (Ioo_subset_Icc_self hmem)

/-- `L²` norm factorial bound on `(volterraUpperL2L K hab hK ^ (m + 1)) f`. -/
theorem norm_volterraUpperL2L_pow_succ_apply_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (m : ℕ) :
    ‖(volterraUpperL2L K hab hK ^ (m + 1)) f‖ ≤
      (M * (b - a)) ^ (m + 1) / (m ! : ℝ) * ‖f‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  have hpow : (volterraUpperL2L K hab hK ^ (m + 1)) f =
      continuousMapIccToLpL (𝕜 := 𝕜) hab
        (volterraUpperToContinuousMapL K hab hK ((volterraUpperL2L K hab hK ^ m) f)) := by
    rw [pow_succ', mul_apply_eq_comp, volterraUpperL2L_def]
  have hb := norm_toLp_of_sup_factorial_bound (𝕜 := 𝕜) hab (mul_nonneg hM0 (norm_nonneg f))
    (mul_nonneg hM0 (sub_nonneg.2 hab))
    (g := volterraUpperToContinuousMapL K hab hK ((volterraUpperL2L K hab hK ^ m) f)) (m := m)
    fun x ↦ by
      refine (norm_volterraUpperToContinuousMapL_pow_le hab hK hKM f m x).trans ?_
      have hx_nonneg : 0 ≤ b - (x : ℝ) := sub_nonneg.2 x.property.2
      have hx_le : b - (x : ℝ) ≤ b - a := sub_le_sub_left x.property.1 b
      calc M * (M * (b - (x : ℝ))) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖
          ≤ M * (M * (b - a)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) * ‖f‖ := by gcongr
        _ = (M * ‖f‖) * (M * (b - a)) ^ m / (m ! : ℝ) * Real.sqrt (b - a) := by ring
  rw [hpow]
  refine hb.trans_eq ?_
  rw [pow_succ', mul_pow]; ring

/-- **Factorial operator-norm decay for `MeasureTheory.volterraUpperL2L`.** For every `m : ℕ`,
`‖(volterraUpperL2L K hab hK) ^ (m + 1)‖ ≤ (M * (b - a)) ^ (m + 1) / m!`. -/
theorem norm_volterraUpperL2L_pow_succ_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b, ‖K x s‖ ≤ M) (m : ℕ) :
    ‖(volterraUpperL2L K hab hK) ^ (m + 1)‖ ≤ (M * (b - a)) ^ (m + 1) / (m ! : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    norm_volterraUpperL2L_pow_succ_apply_le hab hK hKM f m

end FactorialDecay

/-! ### 4. Alternating Neumann Series, Invertibility, and Truncated Remainders -/

section NeumannInvertibility

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
  [CompleteSpace E]

private lemma summable_neg_one_smul_pow_of_factorial_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [CompleteSpace F] {A : F →L[𝕜] F} {C : ℝ}
    (hA : ∀ m : ℕ, ‖A ^ (m + 1)‖ ≤ C ^ (m + 1) / (m ! : ℝ)) :
    Summable fun m : ℕ ↦ (-1 : 𝕜) ^ m • A ^ m := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial C).mul_left C) fun m ↦ ?_
  calc ‖(-1 : 𝕜) ^ (m + 1) • A ^ (m + 1)‖
      = ‖(-1 : 𝕜) ^ (m + 1)‖ * ‖A ^ (m + 1)‖ := norm_smul _ _
    _ = ‖A ^ (m + 1)‖ := by rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ ≤ C ^ (m + 1) / (m ! : ℝ) := hA m
    _ = C * (C ^ m / (m ! : ℝ)) := by rw [pow_succ']; ring

private lemma neg_one_smul_pow_eq_neg_pow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (A : F →L[𝕜] F) (m : ℕ) :
    (-1 : 𝕜) ^ m • A ^ m = (-A) ^ m := by
  rw [← neg_one_smul 𝕜 A, smul_pow]

private lemma isUnit_and_inverse_one_add_of_summable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {A : F →L[𝕜] F}
    (hsum : Summable fun m : ℕ ↦ (-1 : 𝕜) ^ m • A ^ m) :
    IsUnit (1 + A) ∧ Ring.inverse (1 + A) = ∑' m : ℕ, (-1 : 𝕜) ^ m • A ^ m := by
  have hsum_neg : Summable fun m : ℕ ↦ (-A) ^ m := by
    simpa only [neg_one_smul_pow_eq_neg_pow] using hsum
  have hL : (1 + A) * ∑' m : ℕ, (-A) ^ m = 1 := by
    simpa only [sub_neg_eq_add] using hsum_neg.one_sub_mul_tsum_pow
  have hR : (∑' m : ℕ, (-A) ^ m) * (1 + A) = 1 := by
    simpa only [sub_neg_eq_add] using hsum_neg.tsum_pow_mul_one_sub
  let u : (F →L[𝕜] F)ˣ := ⟨1 + A, ∑' m : ℕ, (-A) ^ m, hL, hR⟩
  have hu : (u : F →L[𝕜] F) = 1 + A := rfl
  have hu_inv : (↑u⁻¹ : F →L[𝕜] F) = ∑' m : ℕ, (-A) ^ m := rfl
  refine ⟨⟨u, rfl⟩, ?_⟩
  rw [← hu, Ring.inverse_unit u, hu_inv]
  simp_rw [neg_one_smul_pow_eq_neg_pow]

private lemma inverse_one_add_eq_sub_add_sub_of_isUnit {R : Type*} [Ring R] {A : R}
    (hA : IsUnit (1 + A)) :
    Ring.inverse (1 + A) = 1 - A + A ^ 2 - A ^ 3 * Ring.inverse (1 + A) := by
  let B : R := Ring.inverse (1 + A)
  have hmul : (1 + A) * B = 1 := Ring.mul_inverse_cancel (1 + A) hA
  have hstep : B = 1 - A * B := by
    rw [add_mul, one_mul] at hmul
    exact eq_sub_of_add_eq hmul
  calc B = 1 - A * B := hstep
    _ = 1 - A * (1 - A * B) := by nth_rw 1 [hstep]
    _ = 1 - A + A ^ 2 * B := by rw [mul_sub, mul_one, ← mul_assoc, ← pow_two]; abel
    _ = 1 - A + A ^ 2 * (1 - A * B) := by nth_rw 1 [hstep]
    _ = 1 - A + A ^ 2 - A ^ 3 * B := by
        rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ]; abel

/-- **Unconditional summability of the alternating Neumann series for
`MeasureTheory.volterraLowerL2L`.** -/
theorem summable_neg_one_smul_volterraLowerL2L_pow {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Summable fun m : ℕ ↦ (-1 : 𝕜) ^ m • (volterraLowerL2L K hab hK) ^ m := by
  obtain ⟨M, _, hKM⟩ := exists_kernel_bound_Icc hab hK
  exact summable_neg_one_smul_pow_of_factorial_bound
    (norm_volterraLowerL2L_pow_succ_le hab hK hKM)

/-- **Unconditional summability of the alternating Neumann series for
`MeasureTheory.volterraUpperL2L`.** -/
theorem summable_neg_one_smul_volterraUpperL2L_pow {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Summable fun m : ℕ ↦ (-1 : 𝕜) ^ m • (volterraUpperL2L K hab hK) ^ m := by
  obtain ⟨M, _, hKM⟩ := exists_kernel_bound_Icc hab hK
  exact summable_neg_one_smul_pow_of_factorial_bound
    (norm_volterraUpperL2L_pow_succ_le hab hK hKM)

/-- **Unconditional invertibility of `1 + volterraLowerL2L K hab hK`** in
`Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))`. -/
theorem isUnit_one_add_volterraLowerL2L (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    IsUnit (1 + volterraLowerL2L K hab hK) :=
  (isUnit_and_inverse_one_add_of_summable
    (summable_neg_one_smul_volterraLowerL2L_pow hab hK)).1

/-- **Unconditional invertibility of `1 + volterraUpperL2L K hab hK`** in
`Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))`. -/
theorem isUnit_one_add_volterraUpperL2L (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    IsUnit (1 + volterraUpperL2L K hab hK) :=
  (isUnit_and_inverse_one_add_of_summable
    (summable_neg_one_smul_volterraUpperL2L_pow hab hK)).1

/-- Neumann-series inverse identity for `1 + volterraLowerL2L K hab hK`. -/
theorem inv_one_add_volterraLowerL2L_eq_tsum (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Ring.inverse (1 + volterraLowerL2L K hab hK) =
      ∑' m : ℕ, (-1 : 𝕜) ^ m • (volterraLowerL2L K hab hK) ^ m :=
  (isUnit_and_inverse_one_add_of_summable
    (summable_neg_one_smul_volterraLowerL2L_pow hab hK)).2

/-- Neumann-series inverse identity for `1 + volterraUpperL2L K hab hK`. -/
theorem inv_one_add_volterraUpperL2L_eq_tsum (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Ring.inverse (1 + volterraUpperL2L K hab hK) =
      ∑' m : ℕ, (-1 : 𝕜) ^ m • (volterraUpperL2L K hab hK) ^ m :=
  (isUnit_and_inverse_one_add_of_summable
    (summable_neg_one_smul_volterraUpperL2L_pow hab hK)).2

/-- Three-step truncated remainder expansion for `(1 + volterraLowerL2L K hab hK)⁻¹`:
`Ring.inverse (1 + A) = 1 - A + A ^ 2 - A ^ 3 * Ring.inverse (1 + A)`. -/
theorem inv_one_add_volterraLowerL2L_eq_sub_add_sub (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Ring.inverse (1 + volterraLowerL2L K hab hK) =
      1 - volterraLowerL2L K hab hK + (volterraLowerL2L K hab hK) ^ 2 -
        (volterraLowerL2L K hab hK) ^ 3 * Ring.inverse (1 + volterraLowerL2L K hab hK) :=
  inverse_one_add_eq_sub_add_sub_of_isUnit (isUnit_one_add_volterraLowerL2L K hab hK)

/-- Three-step truncated remainder expansion for `(1 + volterraUpperL2L K hab hK)⁻¹`:
`Ring.inverse (1 + A) = 1 - A + A ^ 2 - A ^ 3 * Ring.inverse (1 + A)`. -/
theorem inv_one_add_volterraUpperL2L_eq_sub_add_sub (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Ring.inverse (1 + volterraUpperL2L K hab hK) =
      1 - volterraUpperL2L K hab hK + (volterraUpperL2L K hab hK) ^ 2 -
        (volterraUpperL2L K hab hK) ^ 3 * Ring.inverse (1 + volterraUpperL2L K hab hK) :=
  inverse_one_add_eq_sub_add_sub_of_isUnit (isUnit_one_add_volterraUpperL2L K hab hK)

/-- Bundled continuous `𝕜`-linear automorphism `1 + volterraLowerL2L K hab hK` on
`Lp E 2 (volume.restrict (Ioo a b))`. -/
noncomputable def oneAddVolterraLowerL2CLE (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Lp E 2 (volume.restrict (Ioo a b)) ≃L[𝕜] Lp E 2 (volume.restrict (Ioo a b)) :=
  ContinuousLinearEquiv.ofUnit (isUnit_one_add_volterraLowerL2L K hab hK).unit

@[simp, grind =]
theorem oneAddVolterraLowerL2CLE_apply (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    oneAddVolterraLowerL2CLE K hab hK f = f + volterraLowerL2L K hab hK f := by
  change ((isUnit_one_add_volterraLowerL2L K hab hK).unit :
    Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))) f = _
  rw [IsUnit.unit_spec, add_apply, one_apply_eq_self]

/-- Coercion of `oneAddVolterraLowerL2CLE K hab hK` to a continuous linear map equals
`1 + volterraLowerL2L K hab hK`. -/
theorem coe_oneAddVolterraLowerL2CLE (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    (oneAddVolterraLowerL2CLE K hab hK :
      Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))) =
      1 + volterraLowerL2L K hab hK := by
  ext f; simp

/-- The inverse of `oneAddVolterraLowerL2CLE K hab hK` equals
`Ring.inverse (1 + volterraLowerL2L K hab hK)`. -/
theorem coe_oneAddVolterraLowerL2CLE_symm (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    ((oneAddVolterraLowerL2CLE K hab hK).symm :
      Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))) =
      Ring.inverse (1 + volterraLowerL2L K hab hK) := by
  let u := (isUnit_one_add_volterraLowerL2L K hab hK).unit
  have hu : (u : Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜]
      Lp E 2 (volume.restrict (Ioo a b))) = 1 + volterraLowerL2L K hab hK :=
    IsUnit.unit_spec _
  have hu_inv : ((oneAddVolterraLowerL2CLE K hab hK).symm :
      Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))) =
      (↑u⁻¹ : Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜]
        Lp E 2 (volume.restrict (Ioo a b))) := rfl
  rw [hu_inv, ← Ring.inverse_unit u, hu]

/-- Bundled continuous `𝕜`-linear automorphism `1 + volterraUpperL2L K hab hK` on
`Lp E 2 (volume.restrict (Ioo a b))`. -/
noncomputable def oneAddVolterraUpperL2CLE (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    Lp E 2 (volume.restrict (Ioo a b)) ≃L[𝕜] Lp E 2 (volume.restrict (Ioo a b)) :=
  ContinuousLinearEquiv.ofUnit (isUnit_one_add_volterraUpperL2L K hab hK).unit

@[simp, grind =]
theorem oneAddVolterraUpperL2CLE_apply (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (f : Lp E 2 (volume.restrict (Ioo a b))) :
    oneAddVolterraUpperL2CLE K hab hK f = f + volterraUpperL2L K hab hK f := by
  change ((isUnit_one_add_volterraUpperL2L K hab hK).unit :
    Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))) f = _
  rw [IsUnit.unit_spec, add_apply, one_apply_eq_self]

/-- Coercion of `oneAddVolterraUpperL2CLE K hab hK` to a continuous linear map equals
`1 + volterraUpperL2L K hab hK`. -/
theorem coe_oneAddVolterraUpperL2CLE (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    (oneAddVolterraUpperL2CLE K hab hK :
      Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))) =
      1 + volterraUpperL2L K hab hK := by
  ext f; simp

/-- The inverse of `oneAddVolterraUpperL2CLE K hab hK` equals
`Ring.inverse (1 + volterraUpperL2L K hab hK)`. -/
theorem coe_oneAddVolterraUpperL2CLE_symm (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    ((oneAddVolterraUpperL2CLE K hab hK).symm :
      Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))) =
      Ring.inverse (1 + volterraUpperL2L K hab hK) := by
  let u := (isUnit_one_add_volterraUpperL2L K hab hK).unit
  have hu : (u : Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜]
      Lp E 2 (volume.restrict (Ioo a b))) = 1 + volterraUpperL2L K hab hK :=
    IsUnit.unit_spec _
  have hu_inv : ((oneAddVolterraUpperL2CLE K hab hK).symm :
      Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜] Lp E 2 (volume.restrict (Ioo a b))) =
      (↑u⁻¹ : Lp E 2 (volume.restrict (Ioo a b)) →L[𝕜]
        Lp E 2 (volume.restrict (Ioo a b))) := rfl
  rw [hu_inv, ← Ring.inverse_unit u, hu]

/-- **Bridge between $L^2$ and continuous Volterra Neumann solutions.** For any continuous forcing
`g : C(Icc a b, E)`, the $L^2$ solution `Ring.inverse (1 + volterraLowerL2L K hab hK)
(continuousMapIccToLpL hab g)` agrees almost everywhere on `(a, b)` with the continuous Volterra
Neumann series `volterraNeumannSolution (-K) a (fun s ↦ g (Set.projIcc a b hab s))`. -/
theorem coeFn_inv_one_add_volterraLowerL2L_continuousMapIccToLpL
    (K : ℝ → ℝ → E →L[𝕜] E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) (g : C(Icc a b, E)) :
    (Ring.inverse (1 + volterraLowerL2L K hab hK)
        (continuousMapIccToLpL (𝕜 := 𝕜) hab g) : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      volterraNeumannSolution (-K) a (fun s ↦ g (Set.projIcc a b hab s)) := by
  let gExt : ℝ → E := fun s ↦ g (Set.projIcc a b hab s)
  have hgExt : ContinuousOn gExt (Icc a b) :=
    (g.continuous.comp continuous_projIcc).continuousOn
  have hKneg : ContinuousOn (-K).uncurry (Icc a b ×ˢ Icc a b) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ -(K p.1 p.2)) (Icc a b ×ˢ Icc a b)
    exact hK.neg
  have hsol := isVolterraSecondKindSolutionOn_volterraNeumannSolution hab hKneg hgExt
  let u₀ : ℝ → E := volterraNeumannSolution (-K) a gExt
  let uC : C(Icc a b, E) := ⟨fun x ↦ u₀ x, continuousOn_iff_continuous_domRestrict.1 hsol.1⟩
  let u : Lp E 2 (volume.restrict (Ioo a b)) := continuousMapIccToLpL (𝕜 := 𝕜) hab uC
  have hu_ae : (u : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] u₀ := by
    filter_upwards [coeFn_continuousMapIccToLpL (𝕜 := 𝕜) hab uC,
      ae_restrict_mem measurableSet_Ioo] with s hs hmem
    rw [hs, Set.projIcc_of_mem hab (Ioo_subset_Icc_self hmem)]; rfl
  have hlower_ae : (volterraLowerL2L K hab hK u : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ volterraOp K a u₀ x := by
    filter_upwards [coeFn_volterraLowerL2L hab hK u, ae_restrict_mem measurableSet_Ioo]
      with x hx hmem
    have hx_Icc : x ∈ Icc a b := Ioo_subset_Icc_self hmem
    rw [hx, volterraLowerFun_apply, volterraOp_apply]
    refine intervalIntegral.integral_congr_ae ?_
    exact (ae_uIoc_of_ae_Ioo ⟨le_rfl, hab⟩ hx_Icc hu_ae).mono fun s hs hmem' ↦ by rw [hs hmem']
  have heq : (1 + volterraLowerL2L K hab hK) u = continuousMapIccToLpL (𝕜 := 𝕜) hab g := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add u (volterraLowerL2L K hab hK u), hu_ae, hlower_ae,
      coeFn_continuousMapIccToLpL (𝕜 := 𝕜) hab g, ae_restrict_mem measurableSet_Ioo]
      with x hadd hux hVx hgx hmem
    have hx_Icc : x ∈ Icc a b := Ioo_subset_Icc_self hmem
    change ((u + volterraLowerL2L K hab hK u : Lp E 2 (volume.restrict (Ioo a b))) : ℝ → E) x = _
    rw [hadd, Pi.add_apply, hux, hVx, hgx]
    have hsub := hsol.2 x hx_Icc
    have hneg_op : volterraOp (-K) a u₀ x = -volterraOp K a u₀ x := by
      rw [volterraOp_apply, volterraOp_apply, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp
    rw [hneg_op, sub_neg_eq_add] at hsub
    exact hsub
  have hinv_eq : Ring.inverse (1 + volterraLowerL2L K hab hK)
      (continuousMapIccToLpL (𝕜 := 𝕜) hab g) = u := by
    rw [← heq]
    change (Ring.inverse (1 + volterraLowerL2L K hab hK) * (1 + volterraLowerL2L K hab hK)) u = u
    rw [Ring.inverse_mul_cancel _ (isUnit_one_add_volterraLowerL2L K hab hK), one_apply_eq_self]
  exact hinv_eq ▸ hu_ae

end NeumannInvertibility

/-! ### 5. Positive Constant-Kernel Witness and Non-Volterra Sharpness Counterexample -/

section Witnesses

/-- **Positive witness (invertibility).** For $E = \mathbb{C}^2$ on $[0, 1]$ and the constant
identity kernel $K(x, s) = \mathrm{id}_E$, $1 + \mathrm{volterraUpperL2L}$ is a unit in
$\mathcal{L}(L^2((0, 1); E))$. -/
theorem isUnit_one_add_volterraUpperL2L_id_unitInterval :
    let E := EuclideanSpace ℂ (Fin 2)
    let K : ℝ → ℝ → E →L[ℂ] E := fun _ _ ↦ ContinuousLinearMap.id ℂ E
    IsUnit (1 + volterraUpperL2L K zero_le_one
      (continuousOn_const : ContinuousOn K.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :=
  isUnit_one_add_volterraUpperL2L _ zero_le_one continuousOn_const

/-- **Positive witness (explicit inverse solution).** For $E = \mathbb{C}^2$ on $[0, 1]$, constant
identity kernel $K(x, s) = \mathrm{id}_E$, and any $v_0 \in E$,
`(oneAddVolterraUpperL2CLE ...).symm (Lp.const 2 μ v₀)` agrees almost everywhere on $(0, 1)$ with
$x \mapsto e^{x - 1} v_0$. -/
theorem oneAddVolterraUpperL2CLE_symm_const_id_unitInterval (v₀ : EuclideanSpace ℂ (Fin 2)) :
    let E := EuclideanSpace ℂ (Fin 2)
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let K : ℝ → ℝ → E →L[ℂ] E := fun _ _ ↦ ContinuousLinearMap.id ℂ E
    have hK : ContinuousOn K.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := continuousOn_const
    ((oneAddVolterraUpperL2CLE K zero_le_one hK).symm (Lp.const 2 μ v₀) : ℝ → E) =ᵐ[μ]
      fun x ↦ Real.exp (x - 1) • v₀ := by
  intro E μ K hK
  let u₀ : ℝ → E := fun x ↦ Real.exp (x - 1) • v₀
  have hu₀_cont : Continuous u₀ := by fun_prop
  let uC : C(Icc (0 : ℝ) 1, E) := ⟨fun x ↦ u₀ x, hu₀_cont.continuousOn.domRestrict⟩
  let u : Lp E 2 μ := continuousMapIccToLpL (𝕜 := ℂ) zero_le_one uC
  have hu_ae : (u : ℝ → E) =ᵐ[μ] u₀ := by
    filter_upwards [coeFn_continuousMapIccToLpL (𝕜 := ℂ) zero_le_one uC,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; rfl
  have hU_ae : (volterraUpperL2L K zero_le_one hK u : ℝ → E) =ᵐ[μ]
      fun x ↦ (1 - Real.exp (x - 1)) • v₀ := by
    filter_upwards [coeFn_volterraUpperL2L zero_le_one hK u, ae_restrict_mem measurableSet_Ioo]
      with x hx hmem
    have hx_Icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hx, volterraUpperFun_apply]
    have hcongr : (∫ s in x..1, K x s (u s)) = ∫ s in x..1, Real.exp (s - 1) • v₀ := by
      refine intervalIntegral.integral_congr_ae ?_
      exact (ae_uIoc_of_ae_Ioo hx_Icc ⟨zero_le_one, le_rfl⟩ hu_ae).mono fun s hs hmem' ↦ by
        simp [K, hs hmem', u₀]
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun t : ℝ ↦ Real.exp (t - 1)) (Real.exp (s - 1)) s := fun s ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ t - 1) 1 s := (hasDerivAt_id s).sub_const 1
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (s - 1)).comp s hd
    have hint : (∫ s in x..1, Real.exp (s - 1)) = 1 - Real.exp (x - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s - 1)).intervalIntegrable x 1)]
      simp
    rw [hcongr, intervalIntegral.integral_smul_const, hint]
  have heq : oneAddVolterraUpperL2CLE K zero_le_one hK u = Lp.const 2 μ v₀ := by
    rw [oneAddVolterraUpperL2CLE_apply]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add u (volterraUpperL2L K zero_le_one hK u), hu_ae, hU_ae,
      Lp.coeFn_const 2 μ v₀] with x hadd hux hUx hcx
    rw [hadd, Pi.add_apply, hux, hUx, hcx, Function.const_apply]
    dsimp only [u₀]
    rw [← add_smul, add_sub_cancel, one_smul]
  have hsymm : (oneAddVolterraUpperL2CLE K zero_le_one hK).symm (Lp.const 2 μ v₀) = u :=
    (ContinuousLinearEquiv.symm_apply_eq _).2 heq.symm
  rw [hsymm]
  exact hu_ae

/-- **Full nontrivial witness on $L^2((0, 1); \mathbb{C}^2)$.** For $v_0 = (1, 1) \in \mathbb{C}^2$,
$v_0 \ne 0$, $1 + V_K^+$ is invertible, its inverse on the constant class $v_0$ is genuinely
different from $v_0$, and agrees a.e. with $x \mapsto e^{x - 1} v_0$. -/
theorem volterraUpper_unitInterval_id_nontrivial_witness :
    let E := EuclideanSpace ℂ (Fin 2)
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let K : ℝ → ℝ → E →L[ℂ] E := fun _ _ ↦ ContinuousLinearMap.id ℂ E
    have hK : ContinuousOn K.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := continuousOn_const
    let v₀ : E := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))
    v₀ ≠ 0 ∧
      IsUnit (1 + volterraUpperL2L K zero_le_one hK) ∧
      (oneAddVolterraUpperL2CLE K zero_le_one hK).symm (Lp.const 2 μ v₀) ≠ Lp.const 2 μ v₀ ∧
      ((oneAddVolterraUpperL2CLE K zero_le_one hK).symm (Lp.const 2 μ v₀) : ℝ → E) =ᵐ[μ]
        fun x ↦ Real.exp (x - 1) • v₀ := by
  intro E μ K hK v₀
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : E ↦ z 0) h
    simp [v₀] at h0
  have hsol := oneAddVolterraUpperL2CLE_symm_const_id_unitInterval v₀
  have hne : (oneAddVolterraUpperL2CLE K zero_le_one hK).symm (Lp.const 2 μ v₀) ≠
      Lp.const 2 μ v₀ := by
    intro heq
    have hae : (fun x : ℝ ↦ Real.exp (x - 1) • v₀) =ᵐ[μ] fun _ ↦ v₀ :=
      hsol.symm.trans ((Lp.ext_iff.1 heq).trans (Lp.coeFn_const 2 μ v₀))
    have hne_zero : μ ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun m : Measure ℝ ↦ m univ) h0
      simp [μ, Real.volume_Ioo] at hval
    have : (ae μ).NeBot := ae_neBot.2 hne_zero
    obtain ⟨x, hx, hxv⟩ := ((ae_restrict_mem measurableSet_Ioo).and hae).exists
    change Real.exp (x - 1) • v₀ = v₀ at hxv
    have hdiff : (Real.exp (x - 1) - 1) • v₀ = 0 := by rw [sub_smul, one_smul, hxv, sub_self]
    rcases smul_eq_zero.1 hdiff with hexp | hv
    · have hx1 : x - 1 = 0 := (Real.exp_eq_one_iff _).1 (sub_eq_zero.1 hexp)
      linarith [hx.2]
    · exact hv₀ hv
  exact ⟨hv₀, isUnit_one_add_volterraUpperL2L_id_unitInterval, hne, hsol⟩

/-- **Non-Volterra full-interval rank-one operator on $L^2((0, 1); \mathbb{K})$**:
`fullIntervalNegAvgL2L 𝕜 f = (-(∫ s in (0 : ℝ)..1, f s)) • Lp.const 2 μ (1 : 𝕜)`. -/
noncomputable def fullIntervalNegAvgL2L (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[𝕜]
      Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  LinearMap.mkContinuous
    { toFun := fun f ↦ (-(∫ s in (0 : ℝ)..1, f s)) • Lp.const 2 μ (1 : 𝕜)
      map_add' := fun f g ↦ by
        have hfI : IntegrableOn f (Ioo (0 : ℝ) 1) volume := (Lp.memLp f).integrable one_le_two
        have hgI : IntegrableOn g (Ioo (0 : ℝ) 1) volume := (Lp.memLp g).integrable one_le_two
        have hf : IntervalIntegrable f volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact IntegrableOn.congr_set_ae hfI Ioo_ae_eq_Ioc.symm
        have hg : IntervalIntegrable g volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact IntegrableOn.congr_set_ae hgI Ioo_ae_eq_Ioc.symm
        have hadd : ∀ᵐ s ∂volume, s ∈ Ι 0 1 → ((f + g : Lp 𝕜 2 μ) s) = f s + g s :=
          (ae_uIoc_of_ae_Ioo ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
            (Lp.coeFn_add f g)).mono fun s hs hmem ↦ hs hmem
        rw [intervalIntegral.integral_congr_ae hadd, intervalIntegral.integral_add hf hg,
          neg_add, add_smul]
      map_smul' := fun c f ↦ by
        have hsmul : ∀ᵐ s ∂volume, s ∈ Ι 0 1 → ((c • f : Lp 𝕜 2 μ) s) = c • f s :=
          (ae_uIoc_of_ae_Ioo ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
            (Lp.coeFn_smul c f)).mono fun s hs hmem ↦ hs hmem
        rw [intervalIntegral.integral_congr_ae hsmul, intervalIntegral.integral_smul,
          RingHom.id_apply, smul_eq_mul, smul_smul, mul_neg] }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hμ_univ : μ.real univ = 1 := by simp [μ, Measure.real, Real.volume_Ioo]
      have hconst_norm : ‖Lp.const 2 μ (1 : 𝕜)‖ = 1 := by
        rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, hμ_univ, Real.one_rpow,
          mul_one, norm_one]
      have hint_le : ‖∫ s in (0 : ℝ)..1, f s‖ ≤ ‖f‖ := by
        refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans ?_
        simpa using abs_integral_norm_lp_le (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩
          ⟨zero_le_one, le_rfl⟩ f
      rw [one_mul, norm_smul, hconst_norm, mul_one, norm_neg]
      exact hint_le

@[simp, grind =]
theorem fullIntervalNegAvgL2L_apply (𝕜 : Type*) [RCLike 𝕜]
    (f : Lp 𝕜 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    fullIntervalNegAvgL2L 𝕜 f =
      (-(∫ s in (0 : ℝ)..1, f s)) • Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : 𝕜) := rfl

/-- The constant function `1` lies in the kernel of `1 + fullIntervalNegAvgL2L 𝕜`. -/
theorem one_add_fullIntervalNegAvgL2L_const_one (𝕜 : Type*) [RCLike 𝕜] :
    (1 + fullIntervalNegAvgL2L 𝕜)
      (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : 𝕜)) = 0 := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hint : (∫ s in (0 : ℝ)..1, (Lp.const 2 μ (1 : 𝕜) : ℝ → 𝕜) s) = 1 := by
    have hae : ∀ᵐ s ∂volume, s ∈ Ι 0 1 → (Lp.const 2 μ (1 : 𝕜) : ℝ → 𝕜) s = 1 :=
      (ae_uIoc_of_ae_Ioo ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (Lp.coeFn_const 2 μ (1 : 𝕜))).mono fun s hs hmem ↦ hs hmem
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
    simp
  rw [add_apply, one_apply_eq_self, fullIntervalNegAvgL2L_apply, hint, neg_smul, one_smul,
    add_neg_cancel]

/-- **Sharpness counterexample.** For the non-Volterra full-interval rank-one operator
`fullIntervalNegAvgL2L 𝕜`, `1 + fullIntervalNegAvgL2L 𝕜` has nontrivial kernel and is not a unit
in `Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ`. -/
theorem not_isUnit_one_add_fullIntervalNegAvgL2L (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsUnit (1 + fullIntervalNegAvgL2L 𝕜) := by
  intro hu
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let e : Lp 𝕜 2 μ := Lp.const 2 μ (1 : 𝕜)
  have he0 : e = 0 := by
    have h0 : (1 + fullIntervalNegAvgL2L 𝕜) e = 0 := one_add_fullIntervalNegAvgL2L_const_one 𝕜
    have h1 := congrArg (fun T ↦ T e) (Ring.inverse_mul_cancel _ hu)
    rw [mul_apply_eq_comp, h0, map_zero, one_apply_eq_self] at h1
    exact h1.symm
  have hμ_univ : μ.real univ = 1 := by simp [μ, Measure.real, Real.volume_Ioo]
  have hnorm : ‖e‖ = 1 := by
    rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, hμ_univ, Real.one_rpow,
      mul_one, norm_one]
  rw [he0, norm_zero] at hnorm
  exact zero_ne_one hnorm

end Witnesses

end MeasureTheory


