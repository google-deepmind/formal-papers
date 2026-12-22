/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HeisenbergHeat.HeatKernelBounds
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.RightTranslation

/-!
# $L^p$ Semigroup, Ultracontractive Dispersive Decay, and $C_0$ Smoothing on $\mathbf{H}_n$

This module develops the $L^p$ and $L^p$–$L^q$ theory of `HeisenbergGroupN.heisenbergHeatSemigroup`
on `HeisenbergGroupN n` ($n \ge 1$, homogeneous dimension $Q = 2n + 2$): $L^r$ kernel bounds,
convolution integrability, linearity, monotonicity, $L^p$ contractivity, the semigroup law,
ultracontractive $L^p$–$L^q$ dispersive bounds ($1 \le p \le q \le \infty$), $L^p \to C_0$
smoothing, strong $L^p$ continuity ($p < \infty$), bundled `Lp` operators, and small-time vanishing.

## Main declarations

- `HeisenbergGroupN.eLpNorm_heisenbergHeatKernel_one`, `HeisenbergGroupN.memLp_heisenbergHeatKernel`
- `HeisenbergGroupN.integrable_mul_heisenbergHeatKernel_of_memLp`
- `HeisenbergGroupN.heisenbergHeatSemigroup_add_of_memLp`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_sub_of_memLp`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_const_mul`,
  `HeisenbergGroupN.abs_heisenbergHeatSemigroup_le_of_memLp`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_mono_of_memLp`
- `MeasureTheory.MemLp.heisenbergHeatSemigroup`,
  `HeisenbergGroupN.eLpNorm_heisenbergHeatSemigroup_le`,
  `HeisenbergGroupN.heisenbergHeatSemigroup_heisenbergHeatSemigroup_of_memLp`
- `HeisenbergGroupN.exists_eLpNorm_heisenbergHeatSemigroup_ennreal_le`,
  `HeisenbergGroupN.exists_eLpNorm_heisenbergHeatSemigroup_rpow_le`,
  `HeisenbergGroupN.exists_abs_heisenbergHeatSemigroup_le_of_memLp`,
  `HeisenbergGroupN.heisenbergHeatSemigroupToZeroAtInftyOfMemLp`,
  `HeisenbergGroupN.exists_norm_heisenbergHeatSemigroupToZeroAtInftyOfMemLp_le`
- `HeisenbergGroupN.tendsto_eLpNorm_heisenbergHeatSemigroup_sub`,
  `HeisenbergGroupN.heisenbergHeatSemigroupLp`, `HeisenbergGroupN.heisenbergHeatSemigroupLp_add`,
  `HeisenbergGroupN.continuous_heisenbergHeatSemigroupLp`,
  `HeisenbergGroupN.heisenbergHeatSemigroupToLp`,
  `HeisenbergGroupN.tendsto_rpow_mul_eLpNorm_heisenbergHeatSemigroup_zero`,
  `HeisenbergGroupN.tendsto_rpow_mul_norm_heisenbergHeatSemigroupToLp_zero`

## References

* Zineb Sabbagh, Ahmad Z. Fino, Mokhtar Kirane, *The Fujita exponent for a heat equation with
  mixed local and nonlocal nonlinearities on the Heisenberg group*, arXiv:2507.16411 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace HeisenbergGroupN

/-! ### 1. Kernel $L^r$ Estimates, Integrability, Linearity, Order, and $L^p$ Contractivity -/

section KernelAndContractivity

private instance instSigmaFiniteVolume (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private instance instIsHaarMeasureVolume (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private instance instRegularVolume (n : ℕ) : (volume : Measure (HeisenbergGroupN n)).Regular :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

variable {n : ℕ}

private theorem measurePreserving_inv_mul_right (η : HeisenbergGroupN n) :
    MeasurePreserving (fun ζ : HeisenbergGroupN n ↦ ζ⁻¹ * η) volume volume :=
  (measurePreserving_mul_right volume η).comp (Measure.measurePreserving_inv volume)

private theorem measurePreserving_mul_inv_left (η : HeisenbergGroupN n) :
    MeasurePreserving (fun ζ : HeisenbergGroupN n ↦ η * ζ⁻¹) volume volume :=
  (measurePreserving_mul_left volume η).comp (Measure.measurePreserving_inv volume)

private theorem continuous_dilation_uncurry :
    Continuous (fun p : ℝ × HeisenbergGroupN n ↦ dilation p.1 p.2) := by
  have hc := (homeomorphProd (n := n)).continuous.comp (continuous_snd (X := ℝ))
  have hc2 := continuous_snd.comp hc
  exact homeomorphProd.symm.continuous.comp ((continuous_fst.smul (continuous_fst.comp hc)).prodMk
    ((continuous_fst.smul (continuous_fst.comp hc2)).prodMk
      (((continuous_pow 2).comp continuous_fst).mul (continuous_snd.comp hc2))))

private theorem continuous_dilation (r : ℝ) :
    Continuous (dilation r : HeisenbergGroupN n → HeisenbergGroupN n) :=
  continuous_dilation_uncurry.comp (continuous_const.prodMk continuous_id)

/-- The Gaveau–Hulanicki heat kernel has unit $L^1$ seminorm for every $t > 0$ ($n \ge 1$). -/
theorem eLpNorm_heisenbergHeatKernel_one (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    eLpNorm (heisenbergHeatKernel n t) 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (continuous_heisenbergHeatKernel hn ht).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_heisenbergHeatKernel hn ht)]
  simp_rw [Real.norm_eq_abs]
  rw [integral_abs_heisenbergHeatKernel_eq_one hn ht, ENNReal.ofReal_one]

private theorem exists_heisenbergHeatKernel_norm_le (hn : 1 ≤ n) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n,
      heisenbergHeatKernel n t η ≤
        C₀ * t ^ (-homDim n / 2) * Real.exp (-c₀ * koranyiNorm η ^ 2 / t) ∧
      ‖heisenbergHeatKernel n t η‖ ≤ C₀ * t ^ (-homDim n / 2) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbounds⟩ := exists_heisenbergHeatKernel_two_sided_rpow_bounds hn
  refine ⟨c₀, C₀, hc₀, hC₀, fun {t} ht η ↦ ⟨(hbounds ht η).2, ?_⟩⟩
  rw [Real.norm_of_nonneg (heisenbergHeatKernel_nonneg hn t η)]
  have hexp : Real.exp (-c₀ * koranyiNorm η ^ 2 / t) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le)
      (sq_nonneg _)) ht.le)
  simpa using (hbounds ht η).2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

private theorem exists_eLpNorm_heisenbergHeatKernel_le (hn : 1 ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r : ℝ≥0∞}, 1 ≤ r → ∀ {t : ℝ}, 0 < t →
      MemLp (heisenbergHeatKernel n t) r volume ∧
      eLpNorm (heisenbergHeatKernel n t) r volume ≤
        ENNReal.ofReal (C * t ^ (-((homDimNat n : ℝ) / 2) * (1 - r.toReal⁻¹))) := by
  obtain ⟨_, C₀, _, _, hbd⟩ := exists_heisenbergHeatKernel_norm_le hn
  set C : ℝ := max 1 C₀; have hC1 : 1 ≤ C := le_max_left 1 C₀
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨C, hC1, fun {r} hr {t} ht ↦ ?_⟩
  set K := heisenbergHeatKernel n t; set B : ℝ := C * t ^ (-homDim n / 2)
  have hpt : ∀ η, ‖K η‖ ≤ B := fun η ↦
    (hbd ht η).2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (by positivity))
  have hmeas : AEStronglyMeasurable K volume :=
    (continuous_heisenbergHeatKernel hn ht).aestronglyMeasurable
  have htop : MemLp K ⊤ volume := memLp_top_of_bound hmeas B (Eventually.of_forall hpt)
  have hone : MemLp K 1 volume :=
    memLp_one_iff_integrable.mpr (integrable_heisenbergHeatKernel hn ht)
  refine ⟨hone.of_le_of_le htop one_ne_zero hr le_top, ?_⟩
  set θ : ℝ := 1 - r.toReal⁻¹
  have hr_inv_le : r.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne r ⊤ with rfl | hr_top; · simp
    exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hr_top hr)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr_inv_le, sub_le_self 1 (by positivity)⟩
  have hrinv : r⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * ⊤⁻¹ := by
    simp only [θ, sub_sub_cancel, inv_one, mul_one, ENNReal.inv_top, mul_zero, add_zero]
    rcases eq_or_ne r ⊤ with rfl | hr_top; · simp
    have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr
    rw [ENNReal.ofReal_inv_of_pos (zero_lt_one.trans_le hr1), ENNReal.ofReal_toReal hr_top]
  have hinterp := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := K) (μ := volume) hθ hrinv
  rw [eLpNorm_heisenbergHeatKernel_one hn ht, ENNReal.one_rpow, one_mul] at hinterp
  have htop_le : eLpNorm K ⊤ volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hmeas]; exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hpt)
  refine ((hinterp.trans (ENNReal.rpow_le_rpow htop_le hθ.1)).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.1)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul ht.le, ← homDim_apply,
    show (-homDim n / 2) * θ = -(homDim n / 2) * θ by ring]
  exact mul_le_mul_of_nonneg_right
    (by simpa using Real.rpow_le_rpow_of_exponent_le hC1 hθ.2) (by positivity)

/-- For $n \ge 1$, $1 \le r \le \infty$, and $t > 0$, $h_t \in L^r(\mathbf{H}_n)$. -/
theorem memLp_heisenbergHeatKernel (hn : 1 ≤ n) {r : ℝ≥0∞} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t) :
    MemLp (heisenbergHeatKernel n t) r volume :=
  ((exists_eLpNorm_heisenbergHeatKernel_le hn).choose_spec.2 hr ht).1

/-- For $f \in L^p(\mathbf{H}_n)$ ($1 \le p \le \infty$) and $t > 0$,
$\zeta \mapsto f(\zeta) h_t(\zeta^{-1}\eta)$ is Haar-integrable. -/
theorem integrable_mul_heisenbergHeatKernel_of_memLp (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    Integrable (fun ζ : HeisenbergGroupN n ↦ f ζ * heisenbergHeatKernel n t (ζ⁻¹ * η)) volume := by
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have : ENNReal.HolderConjugate p q :=
    ⟨by rw [inv_inv, inv_one, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hp)]⟩
  exact hf.integrable_mul ((memLp_heisenbergHeatKernel hn
    (ENNReal.HolderConjugate.one_le q p) ht).comp_measurePreserving
    (measurePreserving_inv_mul_right η))

private theorem heisenbergHeatSemigroup_congr_ae (t : ℝ) {f g : HeisenbergGroupN n → ℝ}
    (hfg : f =ᵐ[volume] g) :
    heisenbergHeatSemigroup n t f =ᵐ[volume] heisenbergHeatSemigroup n t g := by
  rcases le_or_gt t 0 with ht | ht
  · exact hfg.mono fun η hη ↦ by simp [heisenbergHeatSemigroup_of_nonpos ht, hη]
  · refine Eventually.of_forall fun η ↦ ?_
    rw [heisenbergHeatSemigroup_of_pos ht, heisenbergHeatSemigroup_of_pos ht]
    exact integral_congr_ae (hfg.mono fun ζ hζ ↦ by dsimp only; rw [hζ])

/-- Pointwise additivity of `heisenbergHeatSemigroup` on $L^p(\mathbf{H}_n)$. -/
theorem heisenbergHeatSemigroup_add_of_memLp (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) (hg : MemLp g p volume) (t : ℝ)
    (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t (f + g) η =
      heisenbergHeatSemigroup n t f η + heisenbergHeatSemigroup n t g η := by
  rcases le_or_gt t 0 with ht | ht; · simp [heisenbergHeatSemigroup_of_nonpos ht]
  rw [heisenbergHeatSemigroup_of_pos ht, heisenbergHeatSemigroup_of_pos ht,
    heisenbergHeatSemigroup_of_pos ht,
    ← integral_add (integrable_mul_heisenbergHeatKernel_of_memLp hn hp hf ht η)
      (integrable_mul_heisenbergHeatKernel_of_memLp hn hp hg ht η)]
  exact integral_congr_ae (Eventually.of_forall fun ζ ↦ add_mul (f ζ) (g ζ) _)

/-- Pointwise scalar homogeneity of `heisenbergHeatSemigroup` for every $c, t \in \mathbb{R}$. -/
theorem heisenbergHeatSemigroup_const_mul (c : ℝ) (f : HeisenbergGroupN n → ℝ) (t : ℝ)
    (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t (fun ζ ↦ c * f ζ) η = c * heisenbergHeatSemigroup n t f η := by
  rcases le_or_gt t 0 with ht | ht; · simp [heisenbergHeatSemigroup_of_nonpos ht]
  rw [heisenbergHeatSemigroup_of_pos ht, heisenbergHeatSemigroup_of_pos ht, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ζ ↦ mul_assoc c (f ζ) _)

/-- Pointwise subtraction linearity of `heisenbergHeatSemigroup` on $L^p(\mathbf{H}_n)$. -/
theorem heisenbergHeatSemigroup_sub_of_memLp (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) (hg : MemLp g p volume) (t : ℝ)
    (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t (f - g) η =
      heisenbergHeatSemigroup n t f η - heisenbergHeatSemigroup n t g η := by
  rcases le_or_gt t 0 with ht | ht; · simp [heisenbergHeatSemigroup_of_nonpos ht]
  rw [heisenbergHeatSemigroup_of_pos ht, heisenbergHeatSemigroup_of_pos ht,
    heisenbergHeatSemigroup_of_pos ht,
    ← integral_sub (integrable_mul_heisenbergHeatKernel_of_memLp hn hp hf ht η)
      (integrable_mul_heisenbergHeatKernel_of_memLp hn hp hg ht η)]
  exact integral_congr_ae (Eventually.of_forall fun ζ ↦ sub_mul (f ζ) (g ζ) _)

/-- Pointwise monotonicity of `heisenbergHeatSemigroup` on $L^p(\mathbf{H}_n)$. -/
theorem heisenbergHeatSemigroup_mono_of_memLp (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) (hg : MemLp g p volume) (hfg : f ≤ g)
    (t : ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t f η ≤ heisenbergHeatSemigroup n t g η := by
  rcases le_or_gt t 0 with ht | ht; · simpa [heisenbergHeatSemigroup_of_nonpos ht] using hfg η
  rw [heisenbergHeatSemigroup_of_pos ht, heisenbergHeatSemigroup_of_pos ht]
  exact integral_mono (integrable_mul_heisenbergHeatKernel_of_memLp hn hp hf ht η)
    (integrable_mul_heisenbergHeatKernel_of_memLp hn hp hg ht η) fun ζ ↦
      mul_le_mul_of_nonneg_right (hfg ζ) (heisenbergHeatKernel_nonneg hn t _)

/-- Pointwise modulus bound $|e^{t\Delta_{\mathrm{H}}} f(\eta)| \le
e^{t\Delta_{\mathrm{H}}} |f|(\eta)$ on $L^p(\mathbf{H}_n)$. -/
theorem abs_heisenbergHeatSemigroup_le_of_memLp (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) (t : ℝ) (η : HeisenbergGroupN n) :
    |heisenbergHeatSemigroup n t f η| ≤ heisenbergHeatSemigroup n t (fun ζ ↦ |f ζ|) η := by
  have hf_abs : MemLp (fun ζ ↦ |f ζ|) p volume := by simpa only [Real.norm_eq_abs] using hf.norm
  refine abs_le.mpr ⟨?_, heisenbergHeatSemigroup_mono_of_memLp hn hp hf hf_abs
    (fun ζ ↦ le_abs_self (f ζ)) t η⟩
  rw [show -heisenbergHeatSemigroup n t (fun ζ ↦ |f ζ|) η =
      heisenbergHeatSemigroup n t (fun ζ ↦ -|f ζ|) η by
    simpa using (heisenbergHeatSemigroup_const_mul (-1) (fun ζ ↦ |f ζ|) t η).symm]
  exact heisenbergHeatSemigroup_mono_of_memLp hn hp hf_abs.neg hf (fun ζ ↦ neg_abs_le (f ζ)) t η

private theorem aestronglyMeasurable_heisenbergHeatSemigroup (hn : 1 ≤ n)
    {f : HeisenbergGroupN n → ℝ} (hf : AEStronglyMeasurable f volume) (t : ℝ) :
    AEStronglyMeasurable (heisenbergHeatSemigroup n t f) volume := by
  rcases le_or_gt t 0 with ht | ht; · rwa [funext (heisenbergHeatSemigroup_of_nonpos ht f)]
  exact (hf.comp_snd.mul (((continuous_heisenbergHeatKernel hn ht).comp
    (continuous_snd.inv.mul continuous_fst)).aestronglyMeasurable)).integral_prod_right'.congr
    (Eventually.of_forall fun η ↦ (heisenbergHeatSemigroup_of_pos ht f η).symm)

private theorem enorm_heisenbergHeatSemigroup_le_of_memLp (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    ‖heisenbergHeatSemigroup n t f η‖ₑ ≤
      eLpNorm f p volume * eLpNorm (heisenbergHeatKernel n t) (1 - p⁻¹)⁻¹ volume := by
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have : ENNReal.HolderConjugate p q :=
    ⟨by rw [inv_inv, inv_one, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hp)]⟩
  have hK_meas : AEStronglyMeasurable (heisenbergHeatKernel n t) volume :=
    (continuous_heisenbergHeatKernel hn ht).aestronglyMeasurable
  have hKη := hK_meas.comp_measurePreserving (measurePreserving_inv_mul_right η)
  calc ‖heisenbergHeatSemigroup n t f η‖ₑ
      ≤ ∫⁻ ζ, ‖f ζ * heisenbergHeatKernel n t (ζ⁻¹ * η)‖ₑ := by
        rw [heisenbergHeatSemigroup_of_pos ht]; exact eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (f • (heisenbergHeatKernel n t ∘ fun ξ ↦ ξ⁻¹ * η)) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.smul hKη)]; rfl
    _ ≤ eLpNorm f p volume * eLpNorm (heisenbergHeatKernel n t ∘ fun ζ ↦ ζ⁻¹ * η) q volume :=
        eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hKη
    _ = eLpNorm f p volume * eLpNorm (heisenbergHeatKernel n t) q volume := by
        rw [eLpNorm_comp_measurePreserving hK_meas (measurePreserving_inv_mul_right η)]

private theorem lintegral_rpow_integral_mul_kernel_le
    {G : HeisenbergGroupN n → HeisenbergGroupN n → ℝ} (hG : Measurable (Function.uncurry G))
    {K : HeisenbergGroupN n → ℝ} (hK : Measurable K) (hK_one : ∫⁻ ξ, ‖K ξ‖ₑ = 1) {P : ℝ}
    (hP1 : 1 ≤ P) :
    ∫⁻ η, ‖∫ ξ, G η ξ * K ξ‖ₑ ^ P ≤ ∫⁻ ξ, (∫⁻ η, ‖G η ξ‖ₑ ^ P) * ‖K ξ‖ₑ := by
  have hP_pos : 0 < P := zero_lt_one.trans_le hP1
  have hα₁ : 0 ≤ 1 / P := by positivity
  have hα₂ : 0 ≤ 1 - 1 / P := sub_nonneg.mpr (div_le_one_of_le₀ hP1 hP_pos.le)
  have hG_pow : Measurable (fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦
      ‖G q.1 q.2‖ₑ ^ P) := hG.eNorm.pow_const P
  have hpt : ∀ η, ‖∫ ξ, G η ξ * K ξ‖ₑ ^ P ≤ ∫⁻ ξ, ‖G η ξ‖ₑ ^ P * ‖K ξ‖ₑ := fun η ↦ by
    have h1 : ‖∫ ξ, G η ξ * K ξ‖ₑ ≤
        ∫⁻ ξ, (‖G η ξ‖ₑ ^ P * ‖K ξ‖ₑ) ^ (1 / P) * ‖K ξ‖ₑ ^ (1 - 1 / P) :=
      (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ξ ↦ by
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hα₁, ← ENNReal.rpow_mul,
          mul_one_div_cancel hP_pos.ne', ENNReal.rpow_one, mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ hα₁ hα₂, add_sub_cancel, ENNReal.rpow_one])
    have hm_ξ : AEMeasurable (fun ξ ↦ ‖G η ξ‖ₑ ^ P * ‖K ξ‖ₑ) volume :=
      ((hG_pow.comp ((measurable_const (a := η)).prodMk measurable_id)).mul hK.eNorm).aemeasurable
    have h2 := ENNReal.lintegral_mul_norm_pow_le hm_ξ hK.eNorm.aemeasurable hα₁ hα₂
      (add_sub_cancel _ _)
    rw [hK_one, ENNReal.one_rpow, mul_one] at h2
    exact (ENNReal.rpow_le_rpow (h1.trans h2) hP_pos.le).trans_eq
      (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hP_pos.ne', ENNReal.rpow_one])
  refine ((lintegral_mono hpt).trans (lintegral_lintegral_swap
    (hG_pow.mul (hK.comp continuous_snd.measurable).eNorm).aemeasurable).le).trans_eq ?_
  exact lintegral_congr fun ξ ↦ lintegral_mul_const'' _
    (hG_pow.comp (measurable_id.prodMk measurable_const)).aemeasurable

/-- **$L^p$ contractivity** of `heisenbergHeatSemigroup` ($1 \le p \le \infty$). -/
theorem eLpNorm_heisenbergHeatSemigroup_le (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) (t : ℝ) :
    eLpNorm (heisenbergHeatSemigroup n t f) p volume ≤ eLpNorm f p volume := by
  rcases le_or_gt t 0 with ht | ht; · rw [funext (heisenbergHeatSemigroup_of_nonpos ht f)]
  have hmeas_sem := aestronglyMeasurable_heisenbergHeatSemigroup hn hf.aestronglyMeasurable t
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [eLpNorm_exponent_top hmeas_sem]; refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    exact Eventually.of_forall fun η ↦ by
      simpa [eLpNorm_heisenbergHeatKernel_one hn ht] using
        enorm_heisenbergHeatSemigroup_le_of_memLp hn le_top hf ht η
  let f₀ := hf.aestronglyMeasurable.mk f; have hf_eq := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.measurable_mk
  rw [eLpNorm_congr_ae (heisenbergHeatSemigroup_congr_ae t hf_eq), eLpNorm_congr_ae hf_eq]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set P : ℝ := p.toReal; have hP1 : 1 ≤ P := by simpa [P] using ENNReal.toReal_mono hp_top hp
  set K := heisenbergHeatKernel n t; have hK_cont := continuous_heisenbergHeatKernel hn ht
  have hK_one : ∫⁻ ξ, ‖K ξ‖ₑ = 1 := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hK_cont.aestronglyMeasurable]
    exact eLpNorm_heisenbergHeatKernel_one hn ht
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (aestronglyMeasurable_heisenbergHeatSemigroup hn hf₀_meas.aestronglyMeasurable t),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf₀_meas.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [show ∫⁻ η, ‖heisenbergHeatSemigroup n t f₀ η‖ₑ ^ P = ∫⁻ η, ‖∫ ξ, f₀ (η * ξ⁻¹) * K ξ‖ₑ ^ P from
    lintegral_congr fun η ↦ by rw [heisenbergHeatSemigroup_eq_right ht f₀ η]]
  refine (lintegral_rpow_integral_mul_kernel_le (G := fun η ξ ↦ f₀ (η * ξ⁻¹))
    (hf₀_meas.comp (continuous_fst.mul (continuous_inv.comp continuous_snd)).measurable)
    hK_cont.measurable hK_one hP1).trans_eq ?_
  simp_rw [lintegral_mul_right_eq_self (fun η ↦ ‖f₀ η‖ₑ ^ P)]
  rw [lintegral_const_mul'' _ hK_cont.measurable.eNorm.aemeasurable, hK_one, mul_one]

end KernelAndContractivity

end HeisenbergGroupN

namespace MeasureTheory

/-- `heisenbergHeatSemigroup` preserves $L^p(\mathbf{H}_n)$ for all $1 \le p \le \infty$. -/
theorem MemLp.heisenbergHeatSemigroup {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) (t : ℝ) :
    MemLp (HeisenbergGroupN.heisenbergHeatSemigroup n t f) p volume :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr
    ((HeisenbergGroupN.eLpNorm_heisenbergHeatSemigroup_le hn hp hf t).trans_lt hf.eLpNorm_lt_top)

end MeasureTheory

namespace HeisenbergGroupN

section KernelAndContractivity

variable {n : ℕ}

/-- **Pointwise semigroup convolution law** on $L^p(\mathbf{H}_n)$ for $s, t \ge 0$. -/
theorem heisenbergHeatSemigroup_heisenbergHeatSemigroup_of_memLp (hn : 1 ≤ n) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n s (heisenbergHeatSemigroup n t f) η =
      heisenbergHeatSemigroup n (s + t) f η := by
  rcases hs.eq_or_lt with rfl | hs_pos; · rw [zero_add, heisenbergHeatSemigroup_zero]
  rcases ht.eq_or_lt with rfl | ht_pos; · rw [funext (heisenbergHeatSemigroup_zero f), add_zero]
  set Kt := heisenbergHeatKernel n t; set Ks := heisenbergHeatKernel n s
  let F : HeisenbergGroupN n → HeisenbergGroupN n → ℝ := fun ξ ζ ↦
    f ζ * Kt (ζ⁻¹ * ξ) * Ks (ξ⁻¹ * η)
  have hgrp : ∀ ζ ω, Kt (ζ⁻¹ * (ζ * ω)) * Ks ((ζ * ω)⁻¹ * η) = Kt ω * Ks (ω⁻¹ * (ζ⁻¹ * η)) :=
    fun ζ ω ↦ by rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    ((hf.aestronglyMeasurable.comp_snd.mul (((continuous_heisenbergHeatKernel hn ht_pos).comp
      (continuous_snd.inv.mul continuous_fst)).aestronglyMeasurable)).mul
      (((continuous_heisenbergHeatKernel hn hs_pos).comp
        (continuous_fst.inv.mul continuous_const)).aestronglyMeasurable))
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ⟨hF_meas, ?_⟩; change ∫⁻ z, ‖Function.uncurry F z‖ₑ ∂(volume.prod volume) < ⊤
    rw [lintegral_prod _ hF_meas.eNorm, lintegral_lintegral_swap hF_meas.eNorm]
    have hinner : ∀ ζ, ∫⁻ ξ, ‖F ξ ζ‖ₑ =
        ‖f ζ * heisenbergHeatKernel n (t + s) (ζ⁻¹ * η)‖ₑ := fun ζ ↦ by
      have hrew : (fun ξ ↦ ‖F ξ ζ‖ₑ) = fun ξ ↦ ‖f ζ‖ₑ *
          ENNReal.ofReal (Kt (ζ⁻¹ * ξ) * Ks (ξ⁻¹ * η)) := by
        ext ξ; rw [eNorm_mul, eNorm_mul, mul_assoc,
          Real.eNorm_of_nonneg (heisenbergHeatKernel_nonneg hn t _),
          Real.eNorm_of_nonneg (heisenbergHeatKernel_nonneg hn s _),
          ENNReal.ofReal_mul (heisenbergHeatKernel_nonneg hn t _)]
      have hm_in : AEMeasurable (fun ξ ↦ ENNReal.ofReal (Kt (ζ⁻¹ * ξ) * Ks (ξ⁻¹ * η))) volume :=
        (((continuous_heisenbergHeatKernel hn ht_pos).comp (continuous_const.mul continuous_id)).mul
          ((continuous_heisenbergHeatKernel hn hs_pos).comp
            (continuous_inv.mul continuous_const))).measurable.ennreal_ofReal.aemeasurable
      have hconv_int := integrable_mul_heisenbergHeatKernel_of_memLp hn le_rfl
        (memLp_heisenbergHeatKernel hn le_rfl ht_pos) hs_pos (ζ⁻¹ * η)
      rw [hrew, lintegral_const_mul'' _ hm_in, ← lintegral_mul_left_eq_self _ ζ]; simp_rw [hgrp ζ]
      rw [← ofReal_integral_eq_lintegral_ofReal hconv_int (Eventually.of_forall fun ω ↦
          mul_nonneg (heisenbergHeatKernel_nonneg hn t _) (heisenbergHeatKernel_nonneg hn s _)),
        heisenbergHeatKernel_conv hn ht_pos hs_pos (ζ⁻¹ * η),
        ← Real.eNorm_of_nonneg (heisenbergHeatKernel_nonneg hn (t + s) _), ← eNorm_mul]
    dsimp only [Function.uncurry]; simp_rw [hinner]
    exact (integrable_mul_heisenbergHeatKernel_of_memLp hn hp hf
      (add_pos ht_pos hs_pos) η).hasFiniteIntegral
  rw [heisenbergHeatSemigroup_of_pos hs_pos, heisenbergHeatSemigroup_of_pos (add_pos hs_pos ht_pos)]
  calc ∫ ξ, heisenbergHeatSemigroup n t f ξ * Ks (ξ⁻¹ * η)
      = ∫ ξ, ∫ ζ, F ξ ζ := integral_congr_ae (Eventually.of_forall fun ξ ↦ by
          dsimp only; rw [heisenbergHeatSemigroup_of_pos ht_pos, ← integral_mul_const])
    _ = ∫ ζ, ∫ ξ, F ξ ζ := integral_integral_swap hF_int
    _ = ∫ ζ, f ζ * heisenbergHeatKernel n (s + t) (ζ⁻¹ * η) :=
        integral_congr_ae (Eventually.of_forall fun ζ ↦ by
          dsimp only [F]; simp_rw [mul_assoc]
          rw [integral_const_mul, ← integral_mul_left_eq_self _ ζ]
          simp_rw [hgrp ζ]; rw [heisenbergHeatKernel_conv hn ht_pos hs_pos (ζ⁻¹ * η), add_comm t s])

end KernelAndContractivity

/-! ### 2. Ultracontractive $L^p$–$L^q$ Dispersive Bounds and $L^p \to C_0$ Smoothing -/

section DispersiveAndC0
variable {n : ℕ}

private theorem one_sub_inv_conj_toReal {p : ℝ≥0∞} (hp : 1 ≤ p) :
    1 - ((1 - p⁻¹)⁻¹).toReal⁻¹ = 1 / p.toReal := by
  rcases eq_or_ne p ⊤ with rfl | hp_top; · simp
  rcases eq_or_ne p 1 with rfl | hp1; · simp
  rw [ENNReal.toReal_inv, inv_inv,
    ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hp) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv]; ring

/-- **Ultracontractive $L^p$–$L^q$ dispersive bound (`ℝ≥0∞`-exponent form)** for
$1 \le p \le q \le \infty$ (`1 / ⊤.toReal = 0`) and $t > 0$. -/
theorem exists_eLpNorm_heisenbergHeatSemigroup_ennreal_le (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {p q : ℝ≥0∞}, 1 ≤ p → p ≤ q →
      ∀ {f : HeisenbergGroupN n → ℝ}, MemLp f p volume → ∀ {t : ℝ}, 0 < t →
        MemLp (heisenbergHeatSemigroup n t f) q volume ∧
        eLpNorm (heisenbergHeatSemigroup n t f) q volume ≤
          ENNReal.ofReal (C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p.toReal - 1 / q.toReal))) *
            eLpNorm f p volume ∧
        (eLpNorm (heisenbergHeatSemigroup n t f) q volume).toReal ≤
          C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p.toReal - 1 / q.toReal)) *
            (eLpNorm f p volume).toReal := by
  obtain ⟨C, hC1, hK⟩ := exists_eLpNorm_heisenbergHeatKernel_le hn
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨C, hC0, fun {p q} hp hpq {f} hf {t} ht ↦ ?_⟩
  have hKr := (hK (ENNReal.one_le_inv.mpr (tsub_le_self : 1 - p⁻¹ ≤ 1)) ht).2
  rw [one_sub_inv_conj_toReal hp] at hKr
  set Bp : ℝ := C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p.toReal))
  have hBp_pos : 0 < Bp := by positivity
  have htop_le : eLpNorm (heisenbergHeatSemigroup n t f) ⊤ volume ≤
      ENNReal.ofReal Bp * eLpNorm f p volume := by
    rw [eLpNorm_exponent_top (aestronglyMeasurable_heisenbergHeatSemigroup hn
      hf.aestronglyMeasurable t)]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun η ↦
      (enorm_heisenbergHeatSemigroup_le_of_memLp hn hp hf ht η).trans
        ((mul_le_mul_of_nonneg_left hKr zero_le).trans_eq (mul_comm _ _)))
  set A : ℝ := C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p.toReal - 1 / q.toReal))
  have hA_nn : 0 ≤ A := by positivity
  have hle_enn : eLpNorm (heisenbergHeatSemigroup n t f) q volume ≤
      ENNReal.ofReal A * eLpNorm f p volume := by
    rcases eq_or_ne q ⊤ with rfl | hq_top; · simpa [A, Bp] using htop_le
    have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq_top hpq
    set P : ℝ := p.toReal; set Q : ℝ := q.toReal
    have hP_pos : 0 < P := zero_lt_one.trans_le (by simpa [P] using ENNReal.toReal_mono hp_top hp)
    have hPQ : P ≤ Q := ENNReal.toReal_mono hq_top hpq
    have hQ_pos : 0 < Q := hP_pos.trans_le hPQ
    set θ : ℝ := 1 - P / Q
    have h1θ : 0 ≤ 1 - θ := by simp only [θ, sub_sub_cancel]; positivity
    have hθ : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_one hQ_pos).mpr hPQ), sub_le_self 1 (by positivity)⟩
    have hqinv : q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * ⊤⁻¹ := by
      simp only [θ, sub_sub_cancel, ENNReal.inv_top, mul_zero, add_zero, div_eq_mul_inv]
      rw [ENNReal.ofReal_mul hP_pos.le, ENNReal.ofReal_inv_of_pos hQ_pos,
        ENNReal.ofReal_toReal hp_top, ENNReal.ofReal_toReal hq_top, mul_right_comm,
        ENNReal.mul_inv_cancel (zero_lt_one.trans_le hp).ne' hp_top, one_mul]
    refine ((eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hqinv).trans
      (mul_le_mul (ENNReal.rpow_le_rpow (eLpNorm_heisenbergHeatSemigroup_le hn hp hf t) h1θ)
        (ENNReal.rpow_le_rpow htop_le hθ.1) zero_le zero_le)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1, ENNReal.ofReal_rpow_of_nonneg hBp_pos.le hθ.1,
      mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ.1, sub_add_cancel, ENNReal.rpow_one]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul ht.le,
      show (-((homDimNat n : ℝ) / 2) * (1 / P)) * θ =
        -((homDimNat n : ℝ) / 2) * (1 / P - 1 / Q) by simp only [θ]; field_simp]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hC1 hθ.2) (by positivity)
  have hfin : ENNReal.ofReal A * eLpNorm f p volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne
  exact ⟨(memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le (hp.trans hpq))).mpr
      (hle_enn.trans_lt hfin.lt_top), hle_enn,
    (ENNReal.toReal_mono hfin hle_enn).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA_nn])⟩

/-- **Ultracontractive $L^p$–$L^q$ dispersive bound (real-exponent form)** ($1 \le p \le q$). -/
theorem exists_eLpNorm_heisenbergHeatSemigroup_rpow_le (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {p q : ℝ}, 1 ≤ p → p ≤ q →
      ∀ {f : HeisenbergGroupN n → ℝ}, MemLp f (ENNReal.ofReal p) volume → ∀ {t : ℝ}, 0 < t →
        MemLp (heisenbergHeatSemigroup n t f) (ENNReal.ofReal q) volume ∧
        (eLpNorm (heisenbergHeatSemigroup n t f) (ENNReal.ofReal q) volume).toReal ≤
          C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p - 1 / q)) *
            (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨C, hC, hdisp⟩ := exists_eLpNorm_heisenbergHeatSemigroup_ennreal_le hn
  refine ⟨C, hC, fun {p q} hp hpq {f} hf {t} ht ↦ ?_⟩
  obtain ⟨hmem, _, hle⟩ := hdisp (by simpa using ENNReal.ofReal_le_ofReal hp)
    (ENNReal.ofReal_le_ofReal hpq) hf ht
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hp),
    ENNReal.toReal_ofReal (zero_le_one.trans (hp.trans hpq))] at hle; exact ⟨hmem, hle⟩

/-- **Pointwise $L^p \to L^\infty$ ultracontractive bound** ($1 \le p < \infty$, $t > 0$). -/
theorem exists_abs_heisenbergHeatSemigroup_le_of_memLp (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {p : ℝ}, 1 ≤ p →
      ∀ {f : HeisenbergGroupN n → ℝ}, MemLp f (ENNReal.ofReal p) volume → ∀ {t : ℝ}, 0 < t →
        ∀ η : HeisenbergGroupN n, |heisenbergHeatSemigroup n t f η| ≤
          C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p)) *
            (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨C, hC1, hK⟩ := exists_eLpNorm_heisenbergHeatKernel_le hn
  refine ⟨C, zero_lt_one.trans_le hC1, fun {p} hp {f} hf {t} ht η ↦ ?_⟩
  have hp_enn : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hKr := (hK (ENNReal.one_le_inv.mpr (tsub_le_self : 1 - (ENNReal.ofReal p)⁻¹ ≤ 1)) ht).2
  rw [one_sub_inv_conj_toReal hp_enn, ENNReal.toReal_ofReal (zero_le_one.trans hp)] at hKr
  set A : ℝ := C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p))
  have hA_nn : 0 ≤ A := mul_nonneg (zero_le_one.trans hC1) (Real.rpow_nonneg ht.le _)
  have hen := (enorm_heisenbergHeatSemigroup_le_of_memLp hn hp_enn hf ht η).trans
    ((mul_le_mul_of_nonneg_left hKr zero_le).trans_eq (mul_comm _ _))
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne) hen
  rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA_nn] at htr

private theorem c0_heisenbergHeatSemigroup_of_hasCompactSupport (hn : 1 ≤ n)
    {g : HeisenbergGroupN n → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {t : ℝ} (ht : 0 < t) :
    Continuous (heisenbergHeatSemigroup n t g) ∧
      Tendsto (heisenbergHeatSemigroup n t g) (cocompact (HeisenbergGroupN n)) (𝓝 0) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := exists_heisenbergHeatKernel_norm_le hn
  have hcont : Continuous (heisenbergHeatSemigroup n t g) :=
    (MeasureTheory.continuous_of_dominated
      (fun η ↦ (hg_cont.mul ((continuous_heisenbergHeatKernel hn ht).comp
        (continuous_inv.mul continuous_const))).aestronglyMeasurable)
      (fun η ↦ Eventually.of_forall fun ζ ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
        exact mul_le_mul_of_nonneg_left (hbd ht (ζ⁻¹ * η)).2 (norm_nonneg _))
      ((hg_cont.integrable_of_hasCompactSupport hg_supp).norm.mul_const _)
      (Eventually.of_forall fun ζ ↦ continuous_const.mul
        ((continuous_heisenbergHeatKernel hn ht).comp (continuous_const.mul continuous_id)))).congr
      fun η ↦ (heisenbergHeatSemigroup_of_pos ht g η).symm
  refine ⟨hcont, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hK_compact : IsCompact (tsupport g) := hg_supp
  obtain ⟨R, _, hR_sub⟩ : ∃ R ≥ 0, tsupport g ⊆ Metric.closedBall 1 R := by
    rcases (tsupport g).eq_empty_or_nonempty with hempty | hne
    · exact ⟨0, le_rfl, hempty ▸ empty_subset _⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK_compact.exists_isMaxOn hne continuous_koranyiNorm.continuousOn
      exact ⟨koranyiNorm x₀, koranyiNorm_nonneg x₀, fun x hx ↦ by
        simpa [Metric.mem_closedBall, dist_eq] using isMaxOn_iff.mp hx₀ x hx⟩
  set Ig : ℝ := ∫ ζ, |g ζ|
  have hg_int := (hg_cont.integrable_of_hasCompactSupport (μ := volume) hg_supp).abs
  have hlim : Tendsto (fun M : ℝ ↦
      Ig * (C₀ * t ^ (-homDim n / 2) * Real.exp (-c₀ * M ^ 2 / t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ -c₀ * M ^ 2 / t) atTop atBot :=
      (Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hc₀) ht)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr fun M ↦ by ring
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul (C₀ * t ^ (-homDim n / 2))).const_mul Ig
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  set M : ℝ := max 1 M₀; have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left 1 M₀)
  filter_upwards [(isCompact_closedBall_one (n := n) (R + M)).compl_mem_cocompact] with η hη
  have hη_gt : R + M < koranyiNorm η := by simpa [Metric.mem_closedBall, dist_eq, not_le] using hη
  rw [Real.dist_eq, sub_zero, heisenbergHeatSemigroup_of_pos ht]
  have hpt : ∀ ζ, |g ζ * heisenbergHeatKernel n t (ζ⁻¹ * η)| ≤
      |g ζ| * (C₀ * t ^ (-homDim n / 2) * Real.exp (-c₀ * M ^ 2 / t)) := fun ζ ↦ by
    by_cases hζ : ζ ∈ tsupport g
    · have hζ_le : koranyiNorm ζ ≤ R := by simpa [Metric.mem_closedBall, dist_eq] using hR_sub hζ
      have hdiff : M ≤ koranyiNorm (ζ⁻¹ * η) := by
        linarith [(le_abs_self (koranyiNorm η - koranyiNorm ζ)).trans (abs_koranyiNorm_sub_le η ζ)]
      have hexp : Real.exp (-c₀ * koranyiNorm (ζ⁻¹ * η) ^ 2 / t) ≤ Real.exp (-c₀ * M ^ 2 / t) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hM_pos.le hdiff 2)
            (neg_nonpos.mpr hc₀.le)) ht.le)
      rw [abs_mul, abs_of_nonneg (heisenbergHeatKernel_nonneg hn t _)]
      exact mul_le_mul_of_nonneg_left
        ((hbd ht (ζ⁻¹ * η)).1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hζ, zero_mul, abs_zero, zero_mul]
  exact (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (hg_int.mul_const _)
    (Eventually.of_forall hpt))).trans_lt ((integral_mul_const _ _).trans_lt
      (hM₀ M (le_max_right 1 M₀)))

/-- Combined **$L^p \to C_0(\mathbf{H}_n)$ smoothing** for $1 \le p < \infty$ and $t > 0$. -/
theorem continuous_and_tendsto_cocompact_heisenbergHeatSemigroup_of_memLp (hn : 1 ≤ n) {p : ℝ}
    (hp : 1 ≤ p) {f : HeisenbergGroupN n → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume)
    {t : ℝ} (ht : 0 < t) :
    Continuous (heisenbergHeatSemigroup n t f) ∧
      Tendsto (heisenbergHeatSemigroup n t f) (cocompact (HeisenbergGroupN n)) (𝓝 0) := by
  obtain ⟨C, hC, hsup⟩ := exists_abs_heisenbergHeatSemigroup_le_of_memLp hn
  set A : ℝ := C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p)); have hA_pos : 0 < A := by positivity
  have hp_enn : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  set u := heisenbergHeatSemigroup n t f
  have happrox : ∀ {δ : ℝ}, 0 < δ → ∃ v : HeisenbergGroupN n → ℝ,
      (Continuous v ∧ Tendsto v (cocompact (HeisenbergGroupN n)) (𝓝 0)) ∧ ∀ η, |u η - v η| ≤ δ := by
    intro δ hδ; have hη_pos : 0 < δ / A := div_pos hδ hA_pos
    obtain ⟨g, hg_supp, hfg_le, hg_cont, hg_mem⟩ :=
      hf.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.ofReal_ne_top
        (ENNReal.ofReal_pos.mpr hη_pos).ne'
    refine ⟨heisenbergHeatSemigroup n t g,
      c0_heisenbergHeatSemigroup_of_hasCompactSupport hn hg_cont hg_supp ht, fun η ↦ ?_⟩
    rw [← heisenbergHeatSemigroup_sub_of_memLp hn hp_enn hf hg_mem t η]
    exact (hsup hp (hf.sub hg_mem) ht η).trans ((mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal hη_pos.le hfg_le) hA_pos.le).trans_eq
        (mul_div_cancel₀ δ hA_pos.ne'))
  refine ⟨Metric.continuous_iff.mpr fun η₀ ε hε ↦ ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨v, ⟨hv_cont, _⟩, hunif⟩ := happrox (by positivity : 0 < ε / 4)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hv_cont η₀ (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun η hη ↦ ?_⟩; rw [Real.dist_eq]
    have h3 : |v η - v η₀| < ε / 2 := by simpa [Real.dist_eq] using hball η hη
    linarith [hunif η, hunif η₀, abs_sub_le (u η) (v η) (u η₀),
      abs_sub_le (v η) (v η₀) (u η₀), abs_sub_comm (v η₀) (u η₀)]
  · obtain ⟨v, ⟨_, hv_cocomp⟩, hunif⟩ := happrox (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hv_cocomp (ε / 2) (half_pos hε)] with η hη
    rw [Real.dist_eq, sub_zero] at hη ⊢
    linarith [hunif η, show |u η| ≤ |u η - v η| + |v η| by simpa using abs_add_le (u η - v η) (v η)]

/-- **$L^p \to C_0(\mathbf{H}_n)$ spatial continuity** ($1 \le p < \infty$, $t > 0$). -/
theorem continuous_heisenbergHeatSemigroup_of_memLp (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) :
    Continuous (heisenbergHeatSemigroup n t f) :=
  (continuous_and_tendsto_cocompact_heisenbergHeatSemigroup_of_memLp hn hp hf ht).1

/-- **$L^p \to C_0(\mathbf{H}_n)$ spatial vanishing at infinity** ($1 \le p < \infty$, $t > 0$). -/
theorem tendsto_heisenbergHeatSemigroup_cocompact_of_memLp (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) :
    Tendsto (heisenbergHeatSemigroup n t f) (cocompact (HeisenbergGroupN n)) (𝓝 0) :=
  (continuous_and_tendsto_cocompact_heisenbergHeatSemigroup_of_memLp hn hp hf ht).2

/-- Bundled **$L^p \to C_0(\mathbf{H}_n)$ heat-semigroup element** ($1 \le p < \infty$, $t > 0$). -/
noncomputable def heisenbergHeatSemigroupToZeroAtInftyOfMemLp (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) :
    C₀(HeisenbergGroupN n, ℝ) :=
  ⟨⟨heisenbergHeatSemigroup n t f, continuous_heisenbergHeatSemigroup_of_memLp hn hp hf ht⟩,
    tendsto_heisenbergHeatSemigroup_cocompact_of_memLp hn hp hf ht⟩

/-- Definitional unfolding of `heisenbergHeatSemigroupToZeroAtInftyOfMemLp`. -/
theorem heisenbergHeatSemigroupToZeroAtInftyOfMemLp_def (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) :
    (heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp hf ht : HeisenbergGroupN n → ℝ) =
      heisenbergHeatSemigroup n t f := rfl

/-- Pointwise evaluation of `heisenbergHeatSemigroupToZeroAtInftyOfMemLp`. -/
@[simp, grind =] theorem heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply (hn : 1 ≤ n) {p : ℝ}
    (hp : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp hf ht η = heisenbergHeatSemigroup n t f η :=
  rfl

/-- Supremum-norm bound on `heisenbergHeatSemigroupToZeroAtInftyOfMemLp` in $C_0(\mathbf{H}_n)$. -/
theorem exists_norm_heisenbergHeatSemigroupToZeroAtInftyOfMemLp_le (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {p : ℝ} (hp : 1 ≤ p) {f : HeisenbergGroupN n → ℝ}
      (hf : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t),
        ‖heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp hf ht‖ ≤
          C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p)) *
            (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨C, hC, hsup⟩ := exists_abs_heisenbergHeatSemigroup_le_of_memLp hn
  refine ⟨C, hC, fun {p} hp {f} hf {t} ht ↦ ?_⟩; rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity) ENNReal.toReal_nonneg)).mpr
    fun η ↦ by simpa [Real.norm_eq_abs] using hsup hp hf ht η

end DispersiveAndC0

/-! ### 3. Strong Continuity on $L^p$, Bundled `Lp` Semigroup, and Small-Time Vanishing -/

section StrongContinuity
variable {n : ℕ}

private theorem heisenbergHeatSemigroup_sub_self_eq_unit_integral (hn : 1 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t f η - f η =
      ∫ ξ, (f (η * (dilation (Real.sqrt t) ξ)⁻¹) - f η) * heisenbergHeatKernel n 1 ξ := by
  have hint1 : Integrable (fun ζ ↦ f (η * ζ⁻¹) * heisenbergHeatKernel n t ζ) volume :=
    (memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr
      (integrable_mul_heisenbergHeatKernel_of_memLp hn hp1 hf ht η)).comp_measurePreserving
      (measurePreserving_mul_inv_left η))).congr (Eventually.of_forall fun ζ ↦ by simp)
  have hint2 := (integrable_heisenbergHeatKernel hn ht).const_mul (f η)
  have hsub : heisenbergHeatSemigroup n t f η - f η =
      ∫ ζ, (f (η * ζ⁻¹) - f η) * heisenbergHeatKernel n t ζ := by
    conv_lhs => rw [heisenbergHeatSemigroup_eq_right ht f η,
      show f η = ∫ ζ, f η * heisenbergHeatKernel n t ζ by
        rw [integral_const_mul, integral_heisenbergHeatKernel hn ht, mul_one],
      ← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun ζ ↦ (sub_mul _ _ _).symm)
  set r : ℝ := Real.sqrt t; have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hdil := integral_comp_dilation_real (r := r) hr
    (fun ζ ↦ (f (η * ζ⁻¹) - f η) * heisenbergHeatKernel n t ζ)
  rw [hsub, show ∫ ζ, (f (η * ζ⁻¹) - f η) * heisenbergHeatKernel n t ζ =
      (r ^ (-(2 * n + 2 : ℝ)))⁻¹ * ∫ ξ,
        (f (η * (dilation r ξ)⁻¹) - f η) * heisenbergHeatKernel n t (dilation r ξ) by
    rw [hdil, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr _).ne'], ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only
  have hscale := heisenbergHeatKernel_scaling n zero_lt_one hr ξ
  rw [mul_one, Real.sq_sqrt ht.le] at hscale
  rw [hscale, ← Real.rpow_neg hr.le, neg_neg, ← Real.rpow_natCast r (2 * n + 2),
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring

private theorem tendsto_eLpNorm_heisenbergHeatSemigroup_sub_zero_right (hn : 1 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun t : ℝ ↦ eLpNorm (heisenbergHeatSemigroup n t f - f) p volume) (𝓝[>] 0) (𝓝 0) := by
  let f₀ := hf.aestronglyMeasurable.mk f; have hf_eq := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀ : MemLp f₀ p volume := hf.ae_eq hf_eq
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.measurable_mk
  simp_rw [show ∀ t : ℝ, eLpNorm (heisenbergHeatSemigroup n t f - f) p volume =
      eLpNorm (heisenbergHeatSemigroup n t f₀ - f₀) p volume from fun t ↦
    eLpNorm_congr_ae ((heisenbergHeatSemigroup_congr_ae t hf_eq).sub hf_eq)]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'; set P : ℝ := p.toReal
  have hP1 : 1 ≤ P := by simpa [P] using ENNReal.toReal_mono hptop hp1
  have hP_pos : 0 < P := zero_lt_one.trans_le hP1
  set K₁ := heisenbergHeatKernel n 1; have hK₁_cont := continuous_heisenbergHeatKernel hn one_pos
  have hK₁_meas : Measurable K₁ := hK₁_cont.measurable
  have hK₁_one : ∫⁻ ξ, ‖K₁ ξ‖ₑ = 1 :=
    (eLpNorm_one_eq_lintegral_eNorm hK₁_cont.aestronglyMeasurable).symm.trans
      (eLpNorm_heisenbergHeatKernel_one hn zero_lt_one)
  let D : ℝ → HeisenbergGroupN n → HeisenbergGroupN n := fun t ξ ↦ (dilation (Real.sqrt t) ξ)⁻¹
  have hm_diff : ∀ t, Measurable (fun q : HeisenbergGroupN n × HeisenbergGroupN n ↦
      f₀ (q.1 * D t q.2) - f₀ q.1) := fun t ↦
    (hf₀_meas.comp (continuous_fst.mul (continuous_inv.comp
      ((continuous_dilation (Real.sqrt t)).comp continuous_snd))).measurable).sub
      (hf₀_meas.comp continuous_fst.measurable)
  let Φ : ℝ → HeisenbergGroupN n → ℝ≥0∞ := fun t ξ ↦
    (∫⁻ η, ‖f₀ (η * D t ξ) - f₀ η‖ₑ ^ P) * ‖K₁ ξ‖ₑ
  have hΦ_meas : ∀ t, Measurable (Φ t) := fun t ↦
    (((hm_diff t).eNorm.pow_const P).lintegral_prod_left').mul hK₁_meas.eNorm
  have hΦ_eq_eLp : ∀ t ξ, Φ t ξ = eLpNorm (fun η ↦ f₀ (η * D t ξ) - f₀ η) p volume ^ P *
      ‖K₁ ξ‖ₑ := fun t ξ ↦ by
    have hm : AEStronglyMeasurable (fun η ↦ f₀ (η * D t ξ) - f₀ η) volume :=
      ((hf₀_meas.comp (continuous_id.mul continuous_const).measurable).sub
        hf₀_meas).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm,
      ← ENNReal.rpow_mul, one_div_mul_cancel hP_pos.ne', ENNReal.rpow_one]
  have hmink : ∀ {t}, 0 < t →
      eLpNorm (heisenbergHeatSemigroup n t f₀ - f₀) p volume ≤ (∫⁻ ξ, Φ t ξ) ^ P⁻¹ := fun ht ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      ((aestronglyMeasurable_heisenbergHeatSemigroup hn hf₀.aestronglyMeasurable _).sub
        hf₀.aestronglyMeasurable), one_div]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [show ∫⁻ η, ‖(heisenbergHeatSemigroup n _ f₀ - f₀) η‖ₑ ^ P =
        ∫⁻ η, ‖∫ ξ, (f₀ (η * D _ ξ) - f₀ η) * K₁ ξ‖ₑ ^ P from lintegral_congr fun η ↦ by
      rw [Pi.sub_apply, heisenbergHeatSemigroup_sub_self_eq_unit_integral hn hp1 hf₀ ht η]]
    exact lintegral_rpow_integral_mul_kernel_le (hm_diff _) hK₁_meas hK₁_one hP1
  set B : HeisenbergGroupN n → ℝ≥0∞ := fun ξ ↦ (2 * eLpNorm f₀ p volume) ^ P * ‖K₁ ξ‖ₑ
  have hB_fin : ∫⁻ ξ, B ξ ≠ ⊤ := by
    rw [lintegral_const_mul'' _ hK₁_meas.eNorm.aemeasurable, hK₁_one, mul_one]
    exact ENNReal.rpow_ne_top_of_nonneg hP_pos.le
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf₀.eLpNorm_lt_top.ne)
  have hΦ_le : ∀ t ξ, Φ t ξ ≤ B ξ := fun t ξ ↦ by
    rw [hΦ_eq_eLp]; refine mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow ?_ hP_pos.le) zero_le
    exact (eLpNorm_sub_le hp1).trans_eq (by
      change eLpNorm (f₀ ∘ (· * D t ξ)) p volume + eLpNorm f₀ p volume = 2 * eLpNorm f₀ p volume
      rw [eLpNorm_comp_measurePreserving hf₀.aestronglyMeasurable
        (measurePreserving_mul_right volume (D t ξ)), ← two_mul])
  have hΦ_tendsto : ∀ ξ, Tendsto (fun t ↦ Φ t ξ) (𝓝 0) (𝓝 0) := fun ξ ↦ by
    have hc : Continuous (fun r : ℝ ↦ (dilation r ξ)⁻¹) :=
      continuous_inv.comp (continuous_dilation_uncurry.comp (continuous_id.prodMk continuous_const))
    have hg_lim : Tendsto (fun t ↦ D t ξ) (𝓝 0) (𝓝 1) := by
      simpa [D, Function.comp_def] using (hc.tendsto 0).comp
        (by simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0)
    have hrpow : Tendsto (fun t ↦ eLpNorm (fun η ↦ f₀ (η * D t ξ) - f₀ η) p volume ^ P)
        (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hP_pos] using
        ((ENNReal.continuous_rpow_const (y := P)).tendsto 0).comp
          ((hf₀.tendsto_eLpNorm_comp_mul_right_sub_of_regular hp1 hptop).comp hg_lim)
    simpa only [zero_mul, ← hΦ_eq_eLp] using
      ENNReal.Tendsto.mul_const hrpow (Or.inr (eNorm_ne_top : ‖K₁ ξ‖ₑ ≠ ⊤))
  have hlint_tendsto : Tendsto (fun t ↦ ∫⁻ ξ, Φ t ξ) (𝓝[>] 0) (𝓝 0) := by
    rw [Filter.tendsto_iff_seq_tendsto]; intro u hu
    simpa [Function.comp_def] using tendsto_lintegral_of_dominated_convergence (f := fun _ ↦ 0) B
      (fun k ↦ hΦ_meas (u k)) (fun k ↦ Eventually.of_forall (hΦ_le (u k))) hB_fin
      (Eventually.of_forall fun ξ ↦ (hΦ_tendsto ξ).comp (hu.mono_right nhdsWithin_le_nhds))
  have hrpow_tendsto : Tendsto (fun t ↦ (∫⁻ ξ, Φ t ξ) ^ P⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hP_pos)] using
      ((ENNReal.continuous_rpow_const (y := P⁻¹)).tendsto 0).comp hlint_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_tendsto
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht; exact hmink ht

private theorem tendsto_eLpNorm_heisenbergHeatSemigroup_sub_zero (hn : 1 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun t : ℝ ↦ eLpNorm (heisenbergHeatSemigroup n t f - f) p volume) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (ENNReal.tendsto_nhds_zero.mp
      (tendsto_eLpNorm_heisenbergHeatSemigroup_sub_zero_right hn hp1 hptop hf) ε hε))
  filter_upwards [isOpen_Iio.mem_nhds hδ] with t ht
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [funext (heisenbergHeatSemigroup_of_nonpos ht0 f), sub_self, eLpNorm_zero]; exact zero_le
  · exact hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht) ht0

private theorem eLpNorm_heisenbergHeatSemigroup_sub_le (hn : 1 ≤ n) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    eLpNorm (heisenbergHeatSemigroup n t f - heisenbergHeatSemigroup n s f) p volume ≤
      eLpNorm (heisenbergHeatSemigroup n |t - s| f - f) p volume := by
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      eLpNorm (heisenbergHeatSemigroup n b f - heisenbergHeatSemigroup n a f) p volume ≤
        eLpNorm (heisenbergHeatSemigroup n (b - a) f - f) p volume := fun {a b} ha hab ↦ by
    rw [show heisenbergHeatSemigroup n b f - heisenbergHeatSemigroup n a f =
        heisenbergHeatSemigroup n a (heisenbergHeatSemigroup n (b - a) f - f) by
      ext η; rw [Pi.sub_apply, heisenbergHeatSemigroup_sub_of_memLp hn hp1
          (hf.heisenbergHeatSemigroup hn hp1 (b - a)) hf a η,
        heisenbergHeatSemigroup_heisenbergHeatSemigroup_of_memLp hn hp1 hf ha
          (sub_nonneg.mpr hab) η, add_sub_cancel]]
    exact eLpNorm_heisenbergHeatSemigroup_le hn hp1
      ((hf.heisenbergHeatSemigroup hn hp1 (b - a)).sub hf) a
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hstep hs hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts), ← eLpNorm_neg, neg_sub]
    exact hstep ht hts

/-- **Strong continuity** of `heisenbergHeatSemigroup` on $L^p(\mathbf{H}_n)$ ($p < \infty$). -/
theorem tendsto_eLpNorm_heisenbergHeatSemigroup_sub (hn : 1 ≤ n) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hptop : p ≠ ⊤) {f : HeisenbergGroupN n → ℝ} (hf : MemLp f p volume) (s : ℝ) :
    Tendsto (fun t : ℝ ↦
      eLpNorm (heisenbergHeatSemigroup n t f - heisenbergHeatSemigroup n s f) p volume) (𝓝 s)
      (𝓝 0) := by
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · refine tendsto_const_nhds.congr' ?_; filter_upwards [isOpen_Iio.mem_nhds hs_neg] with t ht
    rw [funext (heisenbergHeatSemigroup_of_nonpos ht.le f),
      funext (heisenbergHeatSemigroup_of_nonpos hs_neg.le f), sub_self, eLpNorm_zero]
  · simpa only [funext (heisenbergHeatSemigroup_zero f)] using
      tendsto_eLpNorm_heisenbergHeatSemigroup_sub_zero hn hp1 hptop hf
  · have habs_lim : Tendsto (fun t : ℝ ↦ |t - s|) (𝓝 s) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := s))).abs).tendsto s
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_eLpNorm_heisenbergHeatSemigroup_sub_zero hn hp1 hptop hf).comp habs_lim)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with t ht
    exact eLpNorm_heisenbergHeatSemigroup_sub_le hn hp1 hf hs_pos.le ht.le

end StrongContinuity

section BundledLpAndVanishing

/-- Bundled **Heisenberg heat contraction semigroup** on $L^p(\mathbf{H}_n)$. -/
noncomputable def heisenbergHeatSemigroupLp (n : ℕ) (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    Lp ℝ p (volume : Measure (HeisenbergGroupN n)) →L[ℝ]
      Lp ℝ p (volume : Measure (HeisenbergGroupN n)) :=
  LinearMap.mkContinuous
    { toFun φ := ((Lp.memLp φ).heisenbergHeatSemigroup hn Fact.out t).toLp
        (heisenbergHeatSemigroup n t φ)
      map_add' φ ψ := by
        apply Lp.ext; have hφ := (Lp.memLp φ).heisenbergHeatSemigroup hn Fact.out t
        have hψ := (Lp.memLp ψ).heisenbergHeatSemigroup hn Fact.out t
        filter_upwards [((Lp.memLp (φ + ψ)).heisenbergHeatSemigroup hn Fact.out t).coeFn_toLp,
          Lp.coeFn_add (hφ.toLp _) (hψ.toLp _), hφ.coeFn_toLp, hψ.coeFn_toLp,
          heisenbergHeatSemigroup_congr_ae t (Lp.coeFn_add φ ψ)] with η h1 h2 h3 h4 h5
        rw [h1, h5, heisenbergHeatSemigroup_add_of_memLp hn Fact.out (Lp.memLp φ) (Lp.memLp ψ) t η,
          h2, Pi.add_apply, h3, h4]
      map_smul' c φ := by
        apply Lp.ext; have hφ := (Lp.memLp φ).heisenbergHeatSemigroup hn Fact.out t
        filter_upwards [((Lp.memLp (c • φ)).heisenbergHeatSemigroup hn Fact.out t).coeFn_toLp,
          Lp.coeFn_smul c (hφ.toLp _), hφ.coeFn_toLp,
          heisenbergHeatSemigroup_congr_ae t (Lp.coeFn_smul c φ)] with η h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h4]; change heisenbergHeatSemigroup n t (fun ζ ↦ c * φ ζ) η = _
        rw [heisenbergHeatSemigroup_const_mul c φ t η, h2, Pi.smul_apply, smul_eq_mul, h3] }
    1 fun φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top φ)
        (eLpNorm_heisenbergHeatSemigroup_le hn Fact.out (Lp.memLp φ) t)

/-- Definitional unfolding of `heisenbergHeatSemigroupLp` on `φ : Lp ℝ p volume`. -/
theorem heisenbergHeatSemigroupLp_def (n : ℕ) (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ)
    (φ : Lp ℝ p (volume : Measure (HeisenbergGroupN n))) :
    heisenbergHeatSemigroupLp n hn p t φ =
      ((Lp.memLp φ).heisenbergHeatSemigroup hn Fact.out t).toLp (heisenbergHeatSemigroup n t φ) :=
  rfl

/-- Almost-everywhere representative formula for `heisenbergHeatSemigroupLp`. -/
theorem coeFn_heisenbergHeatSemigroupLp {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (t : ℝ)
    (φ : Lp ℝ p (volume : Measure (HeisenbergGroupN n))) :
    heisenbergHeatSemigroupLp n hn p t φ =ᵐ[volume] heisenbergHeatSemigroup n t φ :=
  ((Lp.memLp φ).heisenbergHeatSemigroup hn Fact.out t).coeFn_toLp

/-- Operator-norm contractivity `‖heisenbergHeatSemigroupLp n hn p t‖ ≤ 1`. -/
theorem norm_heisenbergHeatSemigroupLp_le {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    ‖heisenbergHeatSemigroupLp n hn p t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For $t \le 0$, `heisenbergHeatSemigroupLp` is the identity continuous linear map on `Lp`. -/
@[simp, grind =] theorem heisenbergHeatSemigroupLp_of_nonpos {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {t : ℝ} (ht : t ≤ 0) :
    heisenbergHeatSemigroupLp n hn p t =
      ContinuousLinearMap.id ℝ (Lp ℝ p (volume : Measure (HeisenbergGroupN n))) := by
  ext1 φ; apply Lp.ext; filter_upwards [coeFn_heisenbergHeatSemigroupLp hn t φ] with η hη
  simpa [heisenbergHeatSemigroup_of_nonpos ht] using hη

/-- **Semigroup composition law** for `heisenbergHeatSemigroupLp` at $s, t \ge 0$. -/
theorem heisenbergHeatSemigroupLp_add {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heisenbergHeatSemigroupLp n hn p (s + t) =
      (heisenbergHeatSemigroupLp n hn p s).comp (heisenbergHeatSemigroupLp n hn p t) := by
  ext1 φ; apply Lp.ext
  filter_upwards [coeFn_heisenbergHeatSemigroupLp hn (s + t) φ,
    coeFn_heisenbergHeatSemigroupLp hn s (heisenbergHeatSemigroupLp n hn p t φ),
    heisenbergHeatSemigroup_congr_ae s (coeFn_heisenbergHeatSemigroupLp hn t φ)] with η hst hsψ hc
  rw [ContinuousLinearMap.comp_apply, hsψ, hc, hst,
    heisenbergHeatSemigroup_heisenbergHeatSemigroup_of_memLp hn Fact.out (Lp.memLp φ) hs ht η]

/-- **Strong continuity** of `heisenbergHeatSemigroupLp` on $L^p(\mathbf{H}_n)$ for `p ≠ ⊤`. -/
theorem continuous_heisenbergHeatSemigroupLp {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hptop : p ≠ ⊤) (φ : Lp ℝ p (volume : Measure (HeisenbergGroupN n))) :
    Continuous (fun t : ℝ ↦ heisenbergHeatSemigroupLp n hn p t φ) := by
  rw [continuous_iff_continuousAt]; intro s; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have heq : ∀ t, ‖heisenbergHeatSemigroupLp n hn p t φ - heisenbergHeatSemigroupLp n hn p s φ‖ =
      (eLpNorm (heisenbergHeatSemigroup n t φ - heisenbergHeatSemigroup n s φ) p volume).toReal :=
    fun t ↦ by
      rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (heisenbergHeatSemigroupLp n hn p t φ)
          (heisenbergHeatSemigroupLp n hn p s φ),
        coeFn_heisenbergHeatSemigroupLp hn t φ, coeFn_heisenbergHeatSemigroupLp hn s φ]
        with η hsub ht hs
      rw [hsub, Pi.sub_apply, Pi.sub_apply, ht, hs]
  simp_rw [heq]; simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_heisenbergHeatSemigroup_sub hn Fact.out hptop (Lp.memLp φ) s)

/-- Dispersive `Lp`-class lift of `heisenbergHeatSemigroup` from $L^q$ to $L^r$ ($q \le r$). -/
noncomputable def heisenbergHeatSemigroupToLp {n : ℕ} (hn : 1 ≤ n) {q r : ℝ} (hq : 1 ≤ q)
    (hqr : q ≤ r) (t : ℝ) (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n)) :=
  if ht : 0 < t then
    (((exists_eLpNorm_heisenbergHeatSemigroup_rpow_le hn).choose_spec.2 hq hqr (Lp.memLp φ) ht).1)
      |>.toLp (heisenbergHeatSemigroup n t φ)
  else 0

/-- Definitional unfolding of `heisenbergHeatSemigroupToLp`. -/
theorem heisenbergHeatSemigroupToLp_def {n : ℕ} (hn : 1 ≤ n) {q r : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r)
    (t : ℝ) (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    heisenbergHeatSemigroupToLp hn hq hqr t φ = if ht : 0 < t then
      (((exists_eLpNorm_heisenbergHeatSemigroup_rpow_le hn).choose_spec.2 hq hqr
        (Lp.memLp φ) ht).1).toLp (heisenbergHeatSemigroup n t φ) else 0 := rfl

/-- For $t \le 0$, `heisenbergHeatSemigroupToLp` vanishes by convention. -/
@[simp, grind =] theorem heisenbergHeatSemigroupToLp_of_nonpos {n : ℕ} (hn : 1 ≤ n) {q r : ℝ}
    (hq : 1 ≤ q) (hqr : q ≤ r) {t : ℝ} (ht : t ≤ 0)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    heisenbergHeatSemigroupToLp hn hq hqr t φ = 0 := by
  simp [heisenbergHeatSemigroupToLp, not_lt.mpr ht]

/-- **Small-time asymptotic vanishing** on $L^q(\mathbf{H}_n)$ for $1 \le q < r < \infty$. -/
theorem tendsto_rpow_mul_eLpNorm_heisenbergHeatSemigroup_zero {n : ℕ} (hn : 1 ≤ n) {q r : ℝ}
    (hq : 1 ≤ q) (hqr : q < r) {φ : HeisenbergGroupN n → ℝ}
    (hφ : MemLp φ (ENNReal.ofReal q) volume) :
    Tendsto (fun t : ℝ ↦ t ^ (((homDimNat n : ℝ) / 2) * (1 / q - 1 / r)) *
      (eLpNorm (heisenbergHeatSemigroup n t φ) (ENNReal.ofReal r) volume).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  set α : ℝ := ((homDimNat n : ℝ) / 2) * (1 / q - 1 / r)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq; have hr1 : 1 ≤ r := hq.trans hqr.le
  have hα_pos : 0 < α := mul_pos (by rw [← homDim_apply]; exact half_pos (homDim_pos n))
    (sub_pos.mpr (one_div_lt_one_div_of_lt hq_pos hqr))
  obtain ⟨C, hC, hdisp⟩ := exists_eLpNorm_heisenbergHeatSemigroup_rpow_le hn
  rw [Metric.tendsto_nhds]; intro ε hε
  have hδ_pos : 0 < ε / (2 * C) := div_pos hε (by positivity)
  obtain ⟨ψ, hψ_supp, hφψ_le, hψ_cont, hψ_mem_q⟩ :=
    hφ.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hφψ_real := ENNReal.toReal_le_of_le_ofReal hδ_pos.le hφψ_le
  have hψ_mem_r : MemLp ψ (ENNReal.ofReal r) volume := hψ_cont.memLp_of_hasCompactSupport hψ_supp
  have hq_enn : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hr_enn : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr1
  have hlim_ψ : Tendsto (fun t ↦ t ^ α * (eLpNorm ψ (ENNReal.ofReal r) volume).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    have hrpow0 : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα_pos.ne'] using
        (Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)).tendsto
    simpa using (hrpow0.mono_left nhdsWithin_le_nhds).mul_const _
  filter_upwards [self_mem_nhdsWithin, hlim_ψ.eventually (gt_mem_nhds (half_pos hε))] with t ht ht_ψ
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg)]
  have hsplit : heisenbergHeatSemigroup n t φ =
      heisenbergHeatSemigroup n t (φ - ψ) + heisenbergHeatSemigroup n t ψ := by
    ext η; have h := heisenbergHeatSemigroup_add_of_memLp hn hq_enn (hφ.sub hψ_mem_q) hψ_mem_q t η
    rwa [sub_add_cancel] at h
  obtain ⟨hmem_diff_r, hle_diff_r⟩ := hdisp hq hqr.le (hφ.sub hψ_mem_q) ht
  have hmem_ψ_r := hψ_mem_r.heisenbergHeatSemigroup hn hr_enn t
  have htri_real : (eLpNorm (heisenbergHeatSemigroup n t φ) (ENNReal.ofReal r) volume).toReal ≤
      (eLpNorm (heisenbergHeatSemigroup n t (φ - ψ)) (ENNReal.ofReal r) volume).toReal +
        (eLpNorm (heisenbergHeatSemigroup n t ψ) (ENNReal.ofReal r) volume).toReal := by
    rw [← ENNReal.toReal_add hmem_diff_r.eLpNorm_lt_top.ne hmem_ψ_r.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hmem_diff_r.eLpNorm_lt_top.ne, hmem_ψ_r.eLpNorm_lt_top.ne⟩)
      (hsplit ▸ eLpNorm_add_le hr_enn)
  have hle_ψ_r := ENNReal.toReal_mono hψ_mem_r.eLpNorm_lt_top.ne
    (eLpNorm_heisenbergHeatSemigroup_le hn hr_enn hψ_mem_r t)
  rw [show -((homDimNat n : ℝ) / 2) * (1 / q - 1 / r) = -α by ring] at hle_diff_r
  calc t ^ α * (eLpNorm (heisenbergHeatSemigroup n t φ) (ENNReal.ofReal r) volume).toReal
      ≤ t ^ α * (C * t ^ (-α) * (eLpNorm (φ - ψ) (ENNReal.ofReal q) volume).toReal +
          (eLpNorm ψ (ENNReal.ofReal r) volume).toReal) :=
        mul_le_mul_of_nonneg_left (htri_real.trans (add_le_add hle_diff_r hle_ψ_r))
          (Real.rpow_nonneg ht.le _)
    _ = C * (eLpNorm (φ - ψ) (ENNReal.ofReal q) volume).toReal +
          t ^ α * (eLpNorm ψ (ENNReal.ofReal r) volume).toReal := by
        rw [mul_add, show t ^ α * (C * t ^ (-α) *
            (eLpNorm (φ - ψ) (ENNReal.ofReal q) volume).toReal) =
          C * (t ^ α * t ^ (-α)) * (eLpNorm (φ - ψ) (ENNReal.ofReal q) volume).toReal by ring,
          ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ C * (ε / (2 * C)) + t ^ α * (eLpNorm ψ (ENNReal.ofReal r) volume).toReal := by gcongr
    _ = ε / 2 + t ^ α * (eLpNorm ψ (ENNReal.ofReal r) volume).toReal := by congr 1; field_simp
    _ < ε / 2 + ε / 2 := add_lt_add_right ht_ψ (ε / 2)
    _ = ε := add_halves ε

/-- `Lp`-norm formulation of **small-time asymptotic vanishing** for $1 \le q < r < \infty$. -/
theorem tendsto_rpow_mul_norm_heisenbergHeatSemigroupToLp_zero {n : ℕ} (hn : 1 ≤ n)
    {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r)
    (φ : Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n))) :
    Tendsto (fun t : ℝ ↦ t ^ (((homDimNat n : ℝ) / 2) * (1 / q - 1 / r)) *
      ‖heisenbergHeatSemigroupToLp hn hq hqr.le t φ‖) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_rpow_mul_eLpNorm_heisenbergHeatSemigroup_zero hn hq hqr (Lp.memLp φ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [heisenbergHeatSemigroupToLp_def, mem_Ioi.mp ht, ↓reduceDIte, Lp.norm_toLp]

end BundledLpAndVanishing

end HeisenbergGroupN
