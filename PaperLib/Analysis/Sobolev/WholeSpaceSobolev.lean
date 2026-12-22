/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Exponential
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Whole-Space $H^1(\mathbb{R}^N)$ Sobolev Embeddings and Product Integration by Parts

Whole-space Sobolev embeddings $H^1(\mathbb{R}^N) \hookrightarrow L^q(\mathbb{R}^N)$ across all
dimensions $N \ge 1$ (`exists_eLpNorm_value_le`, `memLp_value_of_sobolev`, and the dual-exponent
corollary `eLpNorm_value_le_of_dual_exp`), product integration by parts (`h1_product_ibp`), smooth
radial cutoff functions (`smoothRadialCutoff`), and directional orthogonality
(`h1_integral_value_mul_inner_gradient_eq_zero`), proved under standard Lean axioms.

## Main declarations

* `PaperLib.Sobolev.exists_eLpNorm_value_le`: whole-space Sobolev embedding
  $H^1(\mathbb{R}^N) \hookrightarrow L^q(\mathbb{R}^N)$ for $N \ge 1$ and $2 \le q \le \infty$
  with $q \ne \infty$ when $N = 2$ and $q \le 2N / (N - 2)$ when $N \ge 3$.
* `PaperLib.Sobolev.memLp_value_of_sobolev`: $L^q(\mathbb{R}^N)$ membership of every
  $v \in H^1(\mathbb{R}^N)$ in the Sobolev embedding range.
* `PaperLib.Sobolev.eLpNorm_value_le_of_dual_exp`: dual-exponent corollary
  $H^1(\mathbb{R}^N) \hookrightarrow L^{2\ell'}(\mathbb{R}^N)$ for $\ell \ge \max(1, N/2)$
  ($\ell \ne 1$ if $N = 2$).
* `PaperLib.Sobolev.sqrt_integral_value_norm_sq`,
  `PaperLib.Sobolev.sqrt_integral_gradient_norm_sq`: $L^2(\mathbb{R}^N)$ norm identities for
  `W1p.value` and `W1p.gradient`.
* `PaperLib.Sobolev.h1_product_ibp`: product integration by parts in $H^1(\mathbb{R}^N)$ against
  smooth compactly supported test functions.
* `PaperLib.Sobolev.smoothRadialCutoff`, `PaperLib.Sobolev.smoothRadialCutoff_nonneg`,
  `PaperLib.Sobolev.smoothRadialCutoff_le_one`,
  `PaperLib.Sobolev.smoothRadialCutoff_eq_one_of_norm_le`,
  `PaperLib.Sobolev.smoothRadialCutoff_eq_zero_of_two_mul_le_norm`,
  `PaperLib.Sobolev.contDiff_smoothRadialCutoff`,
  `PaperLib.Sobolev.hasCompactSupport_smoothRadialCutoff`,
  `PaperLib.Sobolev.hasFDerivAt_norm_euclidean`,
  `PaperLib.Sobolev.exists_bound_lineDeriv_smoothRadialCutoff`,
  `PaperLib.Sobolev.tendsto_integral_smoothRadialCutoff_mul`: smooth radial cutoff functions on
  $\mathbb{R}^N$, uniform $O(1/R)$ directional derivative bounds, and dominated convergence.
* `PaperLib.Sobolev.h1_integral_value_mul_inner_gradient_eq_zero`: directional orthogonality
  $\int_{\mathbb{R}^N} h \langle \nabla h, w \rangle = 0$ on $H^1(\mathbb{R}^N)$.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010 (DOI: `10.1007/978-0-387-70914-7`).
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised ed.,
  Chapman and Hall/CRC, 2015 (DOI: `10.1201/b18333`).
* P.-L. Lions, *The concentration-compactness principle in the Calculus of Variations. The locally
  compact case, part 1*, Ann. Inst. H. Poincaré C Anal. Non Linéaire **1** (1984), no. 2, 109–145
  (DOI: `10.1016/s0294-1449(16)30428-0`).
-/

public section
noncomputable section

namespace PaperLib.Sobolev

open Filter _root_.MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H¹(" Ω ")" => W1p volume Ω 2

/-! ### Elementary $L^p$ interpolation on whole space -/

section LpInterpolation

private lemma eLpNorm_le_two_mul_add_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {q r : ℝ≥0∞}
    (hq2 : 2 ≤ q) (hqr : q ≤ r) (hr : r ≠ ⊤)
    (h2 : eLpNorm f 2 μ ≠ ⊤) (hr' : eLpNorm f r μ ≠ ⊤) :
    eLpNorm f q μ ≤ 2 * (eLpNorm f 2 μ + eLpNorm f r μ) := by
  have hq0 : q ≠ 0 := (by norm_num : (0 : ℝ≥0∞) < 2).trans_le hq2 |>.ne'
  have hqt : q ≠ ⊤ := (hqr.trans_lt (lt_top_iff_ne_top.mpr hr)).ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hq_ge2 : (2 : ℝ) ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hqt hq2
  have hqr_real : q.toReal ≤ r.toReal := ENNReal.toReal_mono hr hqr
  have hr0 : r ≠ 0 := (by norm_num : (0 : ℝ≥0∞) < 2).trans_le (hq2.trans hqr) |>.ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  set M : ℝ≥0∞ := eLpNorm f 2 μ + eLpNorm f r μ
  by_cases hM0 : M = 0
  · have h20 : eLpNorm f 2 μ = 0 := (add_eq_zero.mp hM0).1
    have hfae : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp h20
    rw [eLpNorm_congr_ae hfae, eLpNorm_zero]; simp
  · have hMt : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h2, hr'⟩
    have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hM0 hMt
    have hinv_pos : 0 < M.toReal⁻¹ := inv_pos.mpr hM_pos
    have hpt : ∀ x, ENNReal.ofReal (|f x / M.toReal| ^ q.toReal) ≤
        ENNReal.ofReal (|f x / M.toReal| ^ (2 : ℝ)) +
        ENNReal.ofReal (|f x / M.toReal| ^ r.toReal) := by
      intro x
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set t : ℝ := |f x / M.toReal|
      by_cases ht : t ≤ 1
      · have hle : t ^ q.toReal ≤ t ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ht (by norm_num) hq_ge2
        exact hle.trans (le_add_of_nonneg_right (by positivity))
      · push Not at ht
        have hle : t ^ q.toReal ≤ t ^ r.toReal :=
          Real.rpow_le_rpow_of_exponent_le ht.le hqr_real
        exact hle.trans (le_add_of_nonneg_left (by positivity))
    have hdiv_enorm : ∀ (p : ℝ≥0∞), p ≠ 0 → p ≠ ⊤ →
        (∫⁻ x, ENNReal.ofReal (|f x / M.toReal| ^ p.toReal) ∂μ) =
        (eLpNorm f p μ / M) ^ p.toReal := by
      intro p hp0 hpt
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      have hscale : ∀ x, ENNReal.ofReal (|f x / M.toReal| ^ p.toReal) =
          (‖M.toReal⁻¹ * f x‖ₑ) ^ p.toReal := by
        intro x
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        congr 2; rw [div_eq_inv_mul]
      simp_rw [hscale]
      have hmul : eLpNorm (fun x ↦ M.toReal⁻¹ * f x) p μ = M⁻¹ * eLpNorm f p μ := by
        have h1 := eLpNorm_const_smul M.toReal⁻¹ f (p := p) (μ := μ)
        simpa only [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos hinv_pos,
          ENNReal.ofReal_inv_of_pos hM_pos, ENNReal.ofReal_toReal hMt] using h1
      have hlhs := congrArg (· ^ p.toReal) hmul
      have hfm : AEStronglyMeasurable (fun x ↦ M.toReal⁻¹ * f x) μ := hf.const_mul _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hfm, one_div,
        ← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at hlhs
      rw [hlhs, div_eq_mul_inv, mul_comm]
    have hle1 : (eLpNorm f 2 μ / M) ^ (2 : ℝ) ≤ 1 := by
      refine ENNReal.rpow_le_one ?_ (by positivity)
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
    have hle2 : (eLpNorm f r μ / M) ^ r.toReal ≤ 1 := by
      refine ENNReal.rpow_le_one ?_ hr_pos.le
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
    have hdiv2 : (∫⁻ x, ENNReal.ofReal (|f x / M.toReal| ^ (2 : ℝ)) ∂μ) =
        (eLpNorm f 2 μ / M) ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat] using hdiv_enorm 2 (by norm_num) (by norm_num)
    have hq_pow : (eLpNorm f q μ / M) ^ q.toReal ≤ 2 := by
      rw [← hdiv_enorm q hq0 hqt]
      calc ∫⁻ x, ENNReal.ofReal (|f x / M.toReal| ^ q.toReal) ∂μ
          ≤ ∫⁻ x, (ENNReal.ofReal (|f x / M.toReal| ^ (2 : ℝ)) +
              ENNReal.ofReal (|f x / M.toReal| ^ r.toReal)) ∂μ := lintegral_mono hpt
        _ = (∫⁻ x, ENNReal.ofReal (|f x / M.toReal| ^ (2 : ℝ)) ∂μ) +
            (∫⁻ x, ENNReal.ofReal (|f x / M.toReal| ^ r.toReal) ∂μ) := by
            refine lintegral_add_left' ?_ _
            have hmeas : AEMeasurable (fun x ↦ |f x / M.toReal| ^ (2 : ℝ)) μ :=
              (hf.aemeasurable.div_const M.toReal).norm.pow_const 2
            exact hmeas.ennreal_ofReal
        _ = (eLpNorm f 2 μ / M) ^ (2 : ℝ) + (eLpNorm f r μ / M) ^ r.toReal := by
            rw [hdiv2, hdiv_enorm r hr0 hr]
        _ ≤ 1 + 1 := add_le_add hle1 hle2
        _ = 2 := by norm_num
    have hdiv_le : eLpNorm f q μ / M ≤ 2 := by
      have h1 := ENNReal.rpow_le_rpow hq_pow (inv_nonneg.mpr hq_pos.le)
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one] at h1
      refine h1.trans ?_
      have hinv_le : q.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc (2 : ℝ≥0∞) ^ q.toReal⁻¹ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hinv_le
        _ = 2 := ENNReal.rpow_one 2
    exact (ENNReal.div_le_iff_le_mul (Or.inl hM0) (Or.inl hMt)).mp hdiv_le

private lemma eLpNorm_le_add_of_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {q : ℝ≥0∞} (hq2 : 2 ≤ q)
    (htop : eLpNorm f ⊤ μ ≠ ⊤) :
    eLpNorm f q μ ≤ eLpNorm f 2 μ + eLpNorm f ⊤ μ := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · exact le_add_self
  have hq0 : q ≠ 0 := (by norm_num : (0 : ℝ≥0∞) < 2).trans_le hq2 |>.ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hq_ge2 : (2 : ℝ) ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hqt hq2
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
    rw [eLpNorm_exponent_top hf]; exact ae_le_eLpNormEssSup
  have hint : ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ ≤
      (eLpNorm f ⊤ μ) ^ (q.toReal - 2) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) htop)]
    refine lintegral_mono_ae (hbound.mono fun x hx ↦ ?_)
    have hsplit : ‖f x‖ₑ ^ q.toReal = ‖f x‖ₑ ^ (q.toReal - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg (q.toReal - 2) (2 : ℝ) (by linarith) (by positivity)]
      congr 1; ring
    rw [hsplit]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow hx (by linarith)) _
  have h2eq : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = (eLpNorm f 2 μ) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  rw [h2eq] at hint
  have hpow := ENNReal.rpow_le_rpow hint (inv_nonneg.mpr hq_pos.le)
  rw [← one_div, ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hf, one_div,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq_pos.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
  set M : ℝ≥0∞ := eLpNorm f 2 μ + eLpNorm f ⊤ μ
  calc eLpNorm f q μ
      ≤ eLpNorm f ⊤ μ ^ ((q.toReal - 2) * q.toReal⁻¹) * eLpNorm f 2 μ ^ (2 * q.toReal⁻¹) := hpow
    _ ≤ M ^ ((q.toReal - 2) * q.toReal⁻¹) * M ^ (2 * q.toReal⁻¹) := by
        gcongr
        · exact le_add_self
        · exact le_self_add
    _ = M ^ ((q.toReal - 2) * q.toReal⁻¹ + 2 * q.toReal⁻¹) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    _ = M := by
        have hexp : (q.toReal - 2) * q.toReal⁻¹ + 2 * q.toReal⁻¹ = 1 := by
          field_simp [hq_pos.ne']; ring
        rw [hexp, ENNReal.rpow_one]

/-! ### Whole-space $H^1(\mathbb{R}^N) \hookrightarrow L^q(\mathbb{R}^N)$ embedding -/

private lemma eLpNorm_value_two_le {N : ℕ} (v : H¹(⊤Ω[N])) :
    eLpNorm (W1p.value v : ℝ^[N] → ℝ) 2 volume ≤ ‖v‖ₑ := by
  have h1 : eLpNorm (W1p.value v : ℝ^[N] → ℝ) 2 volume = ‖W1p.value v‖ₑ := by
    rw [Lp.eNorm_def]
    congr 1
    simp [Opens.coe_top]
  rw [h1, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (W1p.norm_value_le v)

private lemma abs_testFunction_le_dim1 (φ : 𝓓(⊤Ω[1], ℝ)) (x : ℝ^[1]) :
    |(φ : ℝ^[1] → ℝ) x| ≤ √2 * ‖W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ‖ := by
  let e₀ : ℝ^[1] := PiLp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  let iso : ℝ ≃ₗᵢ[ℝ] ℝ^[1] :=
    { toFun := fun t ↦ t • e₀
      invFun := fun y ↦ y 0
      map_add' := fun a b ↦ add_smul a b e₀
      map_smul' := fun c a ↦ mul_smul c a e₀
      left_inv := fun t ↦ by change (t • e₀) 0 = t; simp [e₀]
      right_inv := fun y ↦ by
        ext i; fin_cases i; simp [e₀]
      norm_map' := fun t ↦ by change ‖t • e₀‖ = ‖t‖; rw [norm_smul, he₀_norm, mul_one] }
  have hmp : MeasurePreserving iso volume volume := iso.measurePreserving
  obtain ⟨R0, hR0⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ^[1])
  let R : ℝ := max (|x 0| + 1) (R0 + 1)
  have hR_gt : -R ≤ x 0 := by
    have : |x 0| + 1 ≤ R := le_max_left _ _
    linarith [neg_abs_le (x 0)]
  have hφ_negR : (φ : ℝ^[1] → ℝ) (iso (-R)) = 0 := by
    by_contra hne
    have hmem : iso (-R) ∈ closedBall (0 : ℝ^[1]) R0 :=
      hR0 (subset_tsupport _ (Function.mem_support.mpr hne))
    rw [mem_closedBall_zero_iff, iso.norm_map, Real.norm_eq_abs, abs_neg] at hmem
    have : R0 + 1 ≤ R := le_max_right _ _
    have hR_pos : 0 ≤ R := by linarith [abs_nonneg (x 0), le_max_left (|x 0| + 1) (R0 + 1)]
    rw [abs_of_nonneg hR_pos] at hmem
    linarith
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (φ : ℝ^[1] → ℝ) (iso s) ^ 2)
      (2 * (φ : ℝ^[1] → ℝ) (iso t) * fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀) t := by
    intro t
    have h1 : HasFDerivAt (φ : ℝ^[1] → ℝ) (fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t)) (iso t) :=
      (φ.contDiff.differentiable (by simp) (iso t)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ iso s) e₀ t := by
      have hhd := (iso.toContinuousLinearMap.hasFDerivAt (x := t)).hasDerivAt
      have h1e : iso.toContinuousLinearMap 1 = e₀ := one_smul ℝ e₀
      rwa [h1e] at hhd
    have hcomp : HasDerivAt (fun s : ℝ ↦ (φ : ℝ^[1] → ℝ) (iso s))
        (fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀) t := h1.comp_hasDerivAt t h2
    convert hcomp.pow 2 using 1
    simp only [Nat.cast_ofNat]; ring
  have hcont_d : Continuous (fun t : ℝ ↦
      2 * (φ : ℝ^[1] → ℝ) (iso t) * fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀) :=
    ((continuous_const.mul (φ.contDiff.continuous.comp iso.continuous)).mul
      (((φ.contDiff.continuous_fderiv (by simp)).comp iso.continuous).clm_apply continuous_const))
  have hftc : (φ : ℝ^[1] → ℝ) (iso (x 0)) ^ 2 - (φ : ℝ^[1] → ℝ) (iso (-R)) ^ 2 =
      ∫ t in (-R)..(x 0),
        2 * (φ : ℝ^[1] → ℝ) (iso t) * fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont_d.intervalIntegrable _ _)).symm
  have hsq_eq : (φ : ℝ^[1] → ℝ) x ^ 2 =
      ∫ t in Ioc (-R) (x 0),
        2 * (φ : ℝ^[1] → ℝ) (iso t) * fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀ := by
    have hx_eq : iso (x 0) = x := iso.right_inv x
    rw [hx_eq, hφ_negR, zero_pow two_ne_zero, sub_zero,
      intervalIntegral.integral_of_le hR_gt] at hftc
    exact hftc
  have hi_val : Integrable (fun y : ℝ^[1] ↦ (φ : ℝ^[1] → ℝ) y ^ 2) volume :=
    (φ.contDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := fun r : ℝ ↦ r ^ 2) (zero_pow two_ne_zero))
  have hi_grad : Integrable (fun y : ℝ^[1] ↦ ‖fderiv ℝ (φ : ℝ^[1] → ℝ) y‖ ^ 2) volume := by
    have hcont : Continuous fun y : ℝ^[1] ↦ ‖fderiv ℝ (φ : ℝ^[1] → ℝ) y‖ ^ 2 :=
      ((φ.contDiff.continuous_fderiv (by simp)).norm).pow 2
    have hsupp : HasCompactSupport fun y : ℝ^[1] ↦ ‖fderiv ℝ (φ : ℝ^[1] → ℝ) y‖ ^ 2 :=
      φ.hasCompactSupport.mono' fun y hy ↦ by_contra fun h ↦
        hy (by simp only [fderiv_of_notMem_tsupport ℝ h, norm_zero, zero_pow two_ne_zero])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hi_val_c : Integrable (fun t : ℝ ↦ (φ : ℝ^[1] → ℝ) (iso t) ^ 2) volume :=
    (hmp.integrable_comp_emb iso.toHomeomorph.measurableEmbedding).mpr hi_val
  have hi_grad_c : Integrable (fun t : ℝ ↦ ‖fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t)‖ ^ 2) volume :=
    (hmp.integrable_comp_emb iso.toHomeomorph.measurableEmbedding).mpr hi_grad
  have hi_sum : Integrable (fun t : ℝ ↦
      (φ : ℝ^[1] → ℝ) (iso t) ^ 2 + ‖fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t)‖ ^ 2) volume :=
    hi_val_c.add hi_grad_c
  have hsq_le : (φ : ℝ^[1] → ℝ) x ^ 2 ≤
      2 * ‖W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ‖ ^ 2 := by
    calc (φ : ℝ^[1] → ℝ) x ^ 2
        = ∫ t in Ioc (-R) (x 0),
            2 * (φ : ℝ^[1] → ℝ) (iso t) * fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀ := hsq_eq
      _ ≤ ∫ t in Ioc (-R) (x 0),
            ((φ : ℝ^[1] → ℝ) (iso t) ^ 2 + ‖fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t)‖ ^ 2) := by
          refine setIntegral_mono_on (hcont_d.integrableOn_Ioc) hi_sum.integrableOn
            measurableSet_Ioc fun t _ ↦ ?_
          have hfd : |fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀| ≤
              ‖fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t)‖ := by
            simpa only [he₀_norm, mul_one, Real.norm_eq_abs] using
              (fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t)).le_opNorm e₀
          have h2ab : 2 * (φ : ℝ^[1] → ℝ) (iso t) * fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀ ≤
              (φ : ℝ^[1] → ℝ) (iso t) ^ 2 + (fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀) ^ 2 := by
            nlinarith [sq_nonneg ((φ : ℝ^[1] → ℝ) (iso t) - fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀)]
          have hsq' : (fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t) e₀) ^ 2 ≤
              ‖fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t)‖ ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hfd 2
          linarith
      _ ≤ ∫ t : ℝ,
            ((φ : ℝ^[1] → ℝ) (iso t) ^ 2 + ‖fderiv ℝ (φ : ℝ^[1] → ℝ) (iso t)‖ ^ 2) :=
          setIntegral_le_integral hi_sum (Eventually.of_forall fun _ ↦ by positivity)
      _ = (∫ y : ℝ^[1], (φ : ℝ^[1] → ℝ) y ^ 2) +
            (∫ y : ℝ^[1], ‖fderiv ℝ (φ : ℝ^[1] → ℝ) y‖ ^ 2) := by
          rw [integral_add hi_val_c hi_grad_c,
            hmp.integral_comp iso.toHomeomorph.measurableEmbedding (fun y ↦ (φ : ℝ^[1] → ℝ) y ^ 2),
            hmp.integral_comp iso.toHomeomorph.measurableEmbedding
              (fun y ↦ ‖fderiv ℝ (φ : ℝ^[1] → ℝ) y‖ ^ 2)]
      _ = ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ)‖ ^ 2 +
            ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ)‖ ^ 2 := by
          rw [W1p.norm_value_ofTestFunctionₗ_top_sq (mu := volume) φ,
            W1p.norm_gradient_ofTestFunctionₗ_top_sq (mu := volume) φ]
      _ ≤ ‖W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ‖ ^ 2 +
            ‖W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ‖ ^ 2 := by
          gcongr
          · exact W1p.norm_value_le _
          · exact W1p.norm_gradient_le _
      _ = 2 * ‖W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 φ‖ ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

private lemma eLpNorm_value_le_dim1 {q : ℝ≥0∞} (hq : 2 ≤ q) :
    ∃ C : ℝ≥0, ∀ v : H¹(⊤Ω[1]),
      eLpNorm (W1p.value v : ℝ^[1] → ℝ) q volume ≤ C * ‖v‖ₑ := by
  have htop_eq : (volume : Measure ℝ^[1]).restrict (⊤Ω[1] : Set ℝ^[1]) = volume := by
    simp [Opens.coe_top]
  have hae_top : ae ((volume : Measure ℝ^[1]).restrict (⊤Ω[1] : Set ℝ^[1])) = ae volume := by
    rw [htop_eq]
  refine ⟨1 + Real.toNNReal √2, fun v ↦ ?_⟩
  have hv2 : eLpNorm (W1p.value v : ℝ^[1] → ℝ) 2 volume ≤ ‖v‖ₑ := eLpNorm_value_two_le v
  have hvtop : eLpNorm (W1p.value v : ℝ^[1] → ℝ) ⊤ volume ≤ (Real.toNNReal √2 : ℝ≥0∞) * ‖v‖ₑ := by
    obtain ⟨u_seq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (E := ℝ^[1]) (p := 2)
        ENNReal.ofNat_ne_top v)
    choose φ hφ using hu_mem
    have hlim : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 (φ k)) atTop (𝓝 v) :=
      hu_lim.congr fun k ↦ (hφ k).symm
    obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((W1p.value.continuous.tendsto v).comp hlim)).exists_seq_tendsto_ae
    have hns' : ∀ᵐ x : ℝ^[1],
        Tendsto (fun i ↦ W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 (φ (ns i))) x)
          atTop (𝓝 (W1p.value v x)) := by
      rw [← hae_top]
      simpa only [Function.comp_apply] using hns
    have hval_ae : ∀ᵐ x : ℝ^[1], ∀ k,
        W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 (φ k)) x = (φ k : ℝ^[1] → ℝ) x := by
      rw [ae_all_iff]; intro k
      exact W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ k)
    have hae_bd : ∀ᵐ x : ℝ^[1], |W1p.value v x| ≤ √2 * ‖v‖ := by
      filter_upwards [hns', hval_ae] with x hx hvx
      have hx' : Tendsto (fun k ↦ |(φ (ns k) : ℝ^[1] → ℝ) x|) atTop (𝓝 |W1p.value v x|) := by
        simpa only [hvx] using hx.abs
      have hnorm : Tendsto (fun k ↦ √2 * ‖W1p.ofTestFunctionₗ volume ⊤Ω[1] 2 (φ (ns k))‖)
          atTop (𝓝 (√2 * ‖v‖)) :=
        tendsto_const_nhds.mul ((hlim.comp hmono.tendsto_atTop).norm)
      exact le_of_tendsto_of_tendsto' hx' hnorm fun k ↦ abs_testFunction_le_dim1 (φ (ns k)) x
    have hmeas : AEStronglyMeasurable (W1p.value v : ℝ^[1] → ℝ) volume := by
      simpa only [htop_eq] using Lp.aestronglyMeasurable (W1p.value v)
    have hbd := eLpNorm_le_of_ae_bound (p := ⊤) (μ := volume) hmeas
      (hae_bd.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
    rw [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul,
      ENNReal.ofReal_mul (Real.sqrt_nonneg 2), ofReal_norm] at hbd
    exact hbd
  have hmeas : AEStronglyMeasurable (W1p.value v : ℝ^[1] → ℝ) volume := by
    simpa only [htop_eq] using Lp.aestronglyMeasurable (W1p.value v)
  calc eLpNorm (W1p.value v : ℝ^[1] → ℝ) q volume
      ≤ eLpNorm (W1p.value v : ℝ^[1] → ℝ) 2 volume +
        eLpNorm (W1p.value v : ℝ^[1] → ℝ) ⊤ volume :=
          eLpNorm_le_add_of_top hmeas hq
            (hvtop.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)).ne
    _ ≤ 1 * ‖v‖ₑ + (Real.toNNReal √2 : ℝ≥0∞) * ‖v‖ₑ := by
        rw [one_mul]; exact add_le_add hv2 hvtop
    _ = ((1 + Real.toNNReal √2 : ℝ≥0) : ℝ≥0∞) * ‖v‖ₑ := by push_cast; ring

private lemma eLpNorm_test_le_dim2_even (n : ℕ) (φ : 𝓓(⊤Ω[2], ℝ)) :
    let G : ℝ := (lintegralPowLePowLIntegralFDerivConst (volume : Measure ℝ^[2]) 2 : ℝ)
    let K : ℝ := (max G 1 ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2) ^ (((2 * n + 2 : ℕ) : ℝ)⁻¹)
    eLpNorm (φ : ℝ^[2] → ℝ) ((2 * n + 2 : ℕ) : ℝ≥0∞) volume ≤
      (Real.toNNReal K : ℝ≥0∞) * ‖W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 φ‖ₑ := by
  intro G K
  have hE : Module.finrank ℝ ℝ^[2] = 2 := finrank_euclideanSpace_fin
  let m : ℕ := 2 * n + 2
  have hm_pos : (0 : ℝ) < m := by positivity
  have hK_nn : 0 ≤ K := by positivity
  have hpow := integral_pow_le_mul_factorial_sq_mul (volume : Measure ℝ^[2]) hE
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport n
  let Nφ : ℝ := ‖W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 φ‖
  have hNφ_nn : 0 ≤ Nφ := norm_nonneg _
  have hval_sq : ∫ x : ℝ^[2], (φ : ℝ^[2] → ℝ) x ^ 2 ≤ Nφ ^ 2 := by
    have h1 := W1p.norm_value_ofTestFunctionₗ_top_sq (mu := volume) φ
    have h2 := W1p.norm_value_le (W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 φ)
    rw [← h1]; gcongr
  have hgrad_sq : ∫ x : ℝ^[2], ‖fderiv ℝ (φ : ℝ^[2] → ℝ) x‖ ^ 2 ≤ Nφ ^ 2 := by
    have h1 := W1p.norm_gradient_ofTestFunctionₗ_top_sq (mu := volume) φ
    have h2 := W1p.norm_gradient_le (W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 φ)
    rw [← h1]; gcongr
  have hgi_nn : 0 ≤ ∫ x : ℝ^[2], ‖fderiv ℝ (φ : ℝ^[2] → ℝ) x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hGA : G * ∫ x : ℝ^[2], ‖fderiv ℝ (φ : ℝ^[2] → ℝ) x‖ ^ 2 ≤ max G 1 * Nφ ^ 2 := by
    calc G * ∫ x : ℝ^[2], ‖fderiv ℝ (φ : ℝ^[2] → ℝ) x‖ ^ 2
        ≤ max G 1 * ∫ x : ℝ^[2], ‖fderiv ℝ (φ : ℝ^[2] → ℝ) x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left G 1) hgi_nn
      _ ≤ max G 1 * Nφ ^ 2 :=
          mul_le_mul_of_nonneg_left hgrad_sq (le_trans zero_le_one (le_max_right G 1))
  have hint_le : ∫ x : ℝ^[2], |(φ : ℝ^[2] → ℝ) x| ^ (m : ℝ) ≤ (K * Nφ) ^ (m : ℝ) := by
    have heven : ∀ x : ℝ^[2], |(φ : ℝ^[2] → ℝ) x| ^ (m : ℝ) = (φ : ℝ^[2] → ℝ) x ^ m := by
      intro x
      rw [Real.rpow_natCast, show m = 2 * (n + 1) by omega, pow_mul, sq_abs, ← pow_mul]
    simp_rw [heven]
    have hG_nn : 0 ≤ G * ∫ x : ℝ^[2], ‖fderiv ℝ (φ : ℝ^[2] → ℝ) x‖ ^ 2 :=
      mul_nonneg (NNReal.coe_nonneg _) hgi_nn
    have hval_nn : 0 ≤ ∫ x : ℝ^[2], (φ : ℝ^[2] → ℝ) x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hKpow : K ^ (m : ℝ) = max G 1 ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2 := by
      dsimp only [K, m]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
    calc ∫ x : ℝ^[2], (φ : ℝ^[2] → ℝ) x ^ m
        ≤ (G * ∫ x : ℝ^[2], ‖fderiv ℝ (φ : ℝ^[2] → ℝ) x‖ ^ 2) ^ n *
            (Nat.factorial (n + 1) : ℝ) ^ 2 * ∫ x : ℝ^[2], (φ : ℝ^[2] → ℝ) x ^ 2 := hpow
      _ ≤ (max G 1 * Nφ ^ 2) ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2 * Nφ ^ 2 := by
          gcongr
      _ = (max G 1 ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2) * Nφ ^ m := by
          rw [mul_pow, ← pow_mul, show m = 2 * n + 2 by rfl]; ring
      _ = (K * Nφ) ^ (m : ℝ) := by
          rw [Real.mul_rpow hK_nn hNφ_nn, hKpow, Real.rpow_natCast]
  have hmem : Integrable (fun x : ℝ^[2] ↦ |(φ : ℝ^[2] → ℝ) x| ^ (m : ℝ)) volume := by
    have hcont : Continuous (fun x : ℝ^[2] ↦ |(φ : ℝ^[2] → ℝ) x| ^ (m : ℝ)) :=
      φ.contDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hm_pos.le
    exact hcont.integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := fun r : ℝ ↦ |r| ^ (m : ℝ))
        (by rw [abs_zero, Real.zero_rpow hm_pos.ne']))
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmt φ.aestronglyMeasurable,
    ENNReal.toReal_natCast, one_div]
  have hlint : ∫⁻ x : ℝ^[2], ‖(φ : ℝ^[2] → ℝ) x‖ₑ ^ (m : ℝ) =
      ENNReal.ofReal (∫ x : ℝ^[2], |(φ : ℝ^[2] → ℝ) x| ^ (m : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hmem (Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hm_pos.le]
  rw [hlint]
  calc (ENNReal.ofReal (∫ x : ℝ^[2], |(φ : ℝ^[2] → ℝ) x| ^ (m : ℝ))) ^ (m : ℝ)⁻¹
      ≤ (ENNReal.ofReal ((K * Nφ) ^ (m : ℝ))) ^ (m : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_le) (by positivity)
    _ = ENNReal.ofReal (K * Nφ) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK_nn hNφ_nn) hm_pos.le,
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hm_pos.ne', ENNReal.rpow_one]
    _ = (Real.toNNReal K : ℝ≥0∞) * ‖W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 φ‖ₑ := by
        rw [ENNReal.ofReal_mul hK_nn, ← ofReal_norm]; rfl

private lemma eLpNorm_value_le_dim2_even (n : ℕ) :
    ∃ C : ℝ≥0, ∀ v : H¹(⊤Ω[2]),
      eLpNorm (W1p.value v : ℝ^[2] → ℝ) ((2 * n + 2 : ℕ) : ℝ≥0∞) volume ≤ C * ‖v‖ₑ := by
  let G : ℝ := (lintegralPowLePowLIntegralFDerivConst (volume : Measure ℝ^[2]) 2 : ℝ)
  let m : ℕ := 2 * n + 2
  let K : ℝ := (max G 1 ^ n * (Nat.factorial (n + 1) : ℝ) ^ 2) ^ ((m : ℝ)⁻¹)
  refine ⟨Real.toNNReal K, fun v ↦ ?_⟩
  have htop_eq : (volume : Measure ℝ^[2]).restrict (⊤Ω[2] : Set ℝ^[2]) = volume := by
    simp [Opens.coe_top]
  have hae_top : ae ((volume : Measure ℝ^[2]).restrict (⊤Ω[2] : Set ℝ^[2])) = ae volume := by
    rw [htop_eq]
  obtain ⟨u_seq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (E := ℝ^[2]) (p := 2) ENNReal.ofNat_ne_top v)
  choose φ hφ using hu_mem
  have hlim : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 (φ k)) atTop (𝓝 v) :=
    hu_lim.congr fun k ↦ (hφ k).symm
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W1p.value.continuous.tendsto v).comp hlim)).exists_seq_tendsto_ae
  have hns' : ∀ᵐ x : ℝ^[2],
      Tendsto (fun i ↦ W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 (φ (ns i))) x)
        atTop (𝓝 (W1p.value v x)) := by
    rw [← hae_top]
    simpa only [Function.comp_apply] using hns
  have hval_ae : ∀ᵐ x : ℝ^[2], ∀ k,
      W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 (φ k)) x = (φ k : ℝ^[2] → ℝ) x := by
    rw [ae_all_iff]; intro k
    exact W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ k)
  have hae : ∀ᵐ x : ℝ^[2],
      Tendsto (fun k ↦ (φ (ns k) : ℝ^[2] → ℝ) x) atTop (𝓝 (W1p.value v x)) := by
    filter_upwards [hns', hval_ae] with x hx hvx
    simpa only [hvx] using hx
  have hnorm_lim : Tendsto (fun k ↦ (Real.toNNReal K : ℝ≥0∞) *
      ‖W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 (φ (ns k))‖ₑ) atTop
      (𝓝 ((Real.toNNReal K : ℝ≥0∞) * ‖v‖ₑ)) :=
    ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto v).comp (hlim.comp hmono.tendsto_atTop))
      (Or.inr ENNReal.coe_ne_top)
  calc eLpNorm (W1p.value v : ℝ^[2] → ℝ) (m : ℝ≥0∞) volume
      ≤ atTop.liminf (fun k ↦ eLpNorm (φ (ns k) : ℝ^[2] → ℝ) (m : ℝ≥0∞) volume) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (φ (ns k)).aestronglyMeasurable) _
          (by simpa only [htop_eq] using Lp.aestronglyMeasurable (W1p.value v)) hae
    _ ≤ atTop.liminf (fun k ↦ (Real.toNNReal K : ℝ≥0∞) *
          ‖W1p.ofTestFunctionₗ volume ⊤Ω[2] 2 (φ (ns k))‖ₑ) :=
        liminf_le_liminf (.of_forall fun k ↦ eLpNorm_test_le_dim2_even n (φ (ns k)))
    _ = (Real.toNNReal K : ℝ≥0∞) * ‖v‖ₑ := hnorm_lim.liminf_eq

private lemma eLpNorm_value_le_dim_ge3 {N : ℕ} (hN3 : 3 ≤ N) {q : ℝ≥0∞}
    (hq2 : 2 ≤ q) (hqr : q ≤ ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2))) :
    ∃ C : ℝ≥0, ∀ v : H¹(⊤Ω[N]),
      eLpNorm (W1p.value v : ℝ^[N] → ℝ) q volume ≤ C * ‖v‖ₑ := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  have hN_real : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN3
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  set pstar : ℝ≥0∞ := ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2))
  have hpstar_ne_top : pstar ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpstar_pos : (0 : ℝ) < 2 * (N : ℝ) / ((N : ℝ) - 2) := by positivity
  have hexp_real : (2 * (N : ℝ) / ((N : ℝ) - 2))⁻¹ + (N : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
    field_simp [hN_pos.ne', hN2_pos.ne']; ring
  have hexp : pstar⁻¹ + (Module.finrank ℝ ℝ^[N] : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_inv_of_pos hN_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity), h2, hexp_real]
  let _ : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  let S := W1p.sobolevEmbeddingTopL (E := ℝ^[N]) (mu := volume) (p := 2) hpstar_ne_top hexp
  let Cs : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℝ^[N]) 2
  refine ⟨2 * (1 + Cs), fun v ↦ ?_⟩
  have hv2 : eLpNorm (W1p.value v : ℝ^[N] → ℝ) 2 volume ≤ ‖v‖ₑ := eLpNorm_value_two_le v
  have hv_pstar : eLpNorm (W1p.value v : ℝ^[N] → ℝ) pstar volume ≤ Cs * ‖v‖ₑ := by
    have hae : (S v : ℝ^[N] → ℝ) =ᵐ[volume] W1p.value v := by
      simpa only [htop_eq] using W1p.coeFn_sobolevEmbeddingTopL hpstar_ne_top hexp v
    rw [← eLpNorm_congr_ae hae]
    have heq : eLpNorm (S v : ℝ^[N] → ℝ) pstar volume = ‖S v‖ₑ := by
      rw [Lp.eNorm_def]; congr 1; exact htop_eq.symm
    rw [heq, ← ofReal_norm, ← ofReal_norm]
    have hbd : ‖S v‖ ≤ (Cs : ℝ) * ‖W1p.gradient v‖ := by
      simpa using W1p.norm_sobolevEmbeddingTopL_le hpstar_ne_top hexp v
    have hbd' : ‖S v‖ ≤ (Cs : ℝ) * ‖v‖ :=
      hbd.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le v) Cs.coe_nonneg)
    calc ENNReal.ofReal ‖S v‖ ≤ ENNReal.ofReal ((Cs : ℝ) * ‖v‖) := ENNReal.ofReal_le_ofReal hbd'
      _ = Cs * ENNReal.ofReal ‖v‖ := by
          rw [ENNReal.ofReal_mul Cs.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hmeas : AEStronglyMeasurable (W1p.value v : ℝ^[N] → ℝ) volume := by
    simpa only [htop_eq] using Lp.aestronglyMeasurable (W1p.value v)
  calc eLpNorm (W1p.value v : ℝ^[N] → ℝ) q volume
      ≤ 2 * (eLpNorm (W1p.value v : ℝ^[N] → ℝ) 2 volume +
          eLpNorm (W1p.value v : ℝ^[N] → ℝ) pstar volume) :=
        eLpNorm_le_two_mul_add_of_le hmeas hq2 hqr hpstar_ne_top
          (hv2.trans_lt eNorm_lt_top).ne
          (hv_pstar.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)).ne
    _ ≤ 2 * (1 * ‖v‖ₑ + Cs * ‖v‖ₑ) := by
        gcongr; rw [one_mul]; exact hv2
    _ = ((2 * (1 + Cs) : ℝ≥0) : ℝ≥0∞) * ‖v‖ₑ := by push_cast; ring

/-- Whole-space Sobolev embedding $H^1(\mathbb{R}^N) \hookrightarrow L^q(\mathbb{R}^N)$
for $N \ge 1$ and $2 \le q \le \infty$ with $q \ne \infty$ if $N = 2$ and
$q \le \frac{2N}{N - 2}$ if $N \ge 3$. -/
theorem exists_eLpNorm_value_le {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0∞}
    (hq2 : 2 ≤ q) (hq_dim2 : N = 2 → q ≠ ⊤)
    (hq_dim3 : 3 ≤ N → q ≤ ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2))) :
    ∃ C : ℝ≥0, ∀ v : H¹(⊤Ω[N]),
      eLpNorm (W1p.value v : ℝ^[N] → ℝ) q volume ≤ C * ‖v‖ₑ := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  rcases eq_or_ne N 1 with rfl | hN1
  · exact eLpNorm_value_le_dim1 hq2
  rcases eq_or_ne N 2 with rfl | hN2
  · have hq_ne_top : q ≠ ⊤ := hq_dim2 rfl
    obtain ⟨n, hn⟩ := exists_nat_gt (q.toReal / 2)
    have hqr : q ≤ ((2 * n + 2 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hq_ne_top, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
    obtain ⟨C, hC⟩ := eLpNorm_value_le_dim2_even n
    refine ⟨2 * (1 + C), fun v ↦ ?_⟩
    have hv2 := eLpNorm_value_two_le v
    have hmeas : AEStronglyMeasurable (W1p.value v : ℝ^[2] → ℝ) volume := by
      simpa only [htop_eq] using Lp.aestronglyMeasurable (W1p.value v)
    calc eLpNorm (W1p.value v : ℝ^[2] → ℝ) q volume
        ≤ 2 * (eLpNorm (W1p.value v : ℝ^[2] → ℝ) 2 volume +
            eLpNorm (W1p.value v : ℝ^[2] → ℝ) ((2 * n + 2 : ℕ) : ℝ≥0∞) volume) :=
          eLpNorm_le_two_mul_add_of_le hmeas hq2 hqr (ENNReal.natCast_ne_top _)
            (hv2.trans_lt eNorm_lt_top).ne
            ((hC v).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)).ne
      _ ≤ 2 * (1 * ‖v‖ₑ + C * ‖v‖ₑ) := by
          gcongr
          · rw [one_mul]; exact hv2
          · exact hC v
      _ = ((2 * (1 + C) : ℝ≥0) : ℝ≥0∞) * ‖v‖ₑ := by push_cast; ring
  · have hN3 : 3 ≤ N := by omega
    exact eLpNorm_value_le_dim_ge3 hN3 hq2 (hq_dim3 hN3)

/-- Every $v \in H^1(\mathbb{R}^N)$ belongs to $L^q(\mathbb{R}^N)$ for $N \ge 1$ and
$2 \le q \le \infty$ ($q \ne \infty$ if $N = 2$, $q \le \frac{2N}{N - 2}$ if $N \ge 3$). -/
theorem memLp_value_of_sobolev {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0∞}
    (hq2 : 2 ≤ q) (hq_dim2 : N = 2 → q ≠ ⊤)
    (hq_dim3 : 3 ≤ N → q ≤ ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2)))
    (v : H¹(⊤Ω[N])) :
    MemLp (W1p.value v : ℝ^[N] → ℝ) q volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_value_le hN hq2 hq_dim2 hq_dim3
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_two.trans_le hq2).ne').mpr
    ((hC v).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))

/-- Dual-exponent whole-space Sobolev embedding
$H^1(\mathbb{R}^N) \hookrightarrow L^{2\ell'}(\mathbb{R}^N)$ for
$\ell \ge \max(1, N/2)$ ($\ell \ne 1$ if $N = 2$). -/
theorem eLpNorm_value_le_of_dual_exp {N : ℕ} (hN : 1 ≤ N) {ℓ : ℝ≥0∞}
    (hℓ : max (1 : ℝ≥0∞) (ENNReal.ofReal ((N : ℝ) / 2)) ≤ ℓ) (hℓ2 : N = 2 → ℓ ≠ 1) :
    ∃ C : ℝ≥0, ∀ v : H¹(⊤Ω[N]),
      eLpNorm (W1p.value v : ℝ^[N] → ℝ) (2 * ENNReal.conjExponent ℓ) volume ≤ C * ‖v‖ₑ := by
  set ℓ' := ENNReal.conjExponent ℓ
  have hℓ1 : (1 : ℝ≥0∞) ≤ ℓ := (le_max_left _ _).trans hℓ
  have hhc : ℓ.HolderConjugate ℓ' := ENNReal.HolderConjugate.conjExponent hℓ1
  have hℓ'1 : (1 : ℝ≥0∞) ≤ ℓ' := hhc.symm.one_le
  set q : ℝ≥0∞ := 2 * ℓ'
  have hq2 : (2 : ℝ≥0∞) ≤ q := by
    simpa only [mul_one] using mul_le_mul_right hℓ'1 2
  have hq_dim2 : N = 2 → q ≠ ⊤ := by
    intro hN2
    rcases eq_or_ne ℓ ⊤ with rfl | hℓ_ne_top
    · have hℓ'_eq : ℓ' = 1 := by simp [ℓ', ENNReal.conjExponent]
      rw [show q = 2 * ℓ' from rfl, hℓ'_eq, mul_one]
      exact ENNReal.ofNat_ne_top
    · have hℓ'_ne_top : ℓ' ≠ ⊤ := by
        intro htop
        have hinv : ℓ⁻¹ + ℓ'⁻¹ = 1 := hhc.inv_add_inv_eq_one
        rw [htop, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hinv
        exact hℓ2 hN2 hinv
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hℓ'_ne_top
  have hq_dim3 : 3 ≤ N → q ≤ ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2)) := by
    intro hN3
    have hN_real : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN3
    have hN_pos : (0 : ℝ) < N := by linarith
    have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    rcases eq_or_ne ℓ ⊤ with rfl | hℓ_ne_top
    · have hℓ'_eq : ℓ' = 1 := by simp [ℓ', ENNReal.conjExponent]
      rw [show q = 2 * ℓ' from rfl, hℓ'_eq, mul_one,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hN2_pos]
      linarith
    · have hℓ_pos : (0 : ℝ) < ℓ.toReal :=
        ENNReal.toReal_pos ((by norm_num : (0 : ℝ≥0∞) < 1).trans_le hℓ1).ne' hℓ_ne_top
      have hℓ_ge_half : (N : ℝ) / 2 ≤ ℓ.toReal := by
        have h1 : ENNReal.ofReal ((N : ℝ) / 2) ≤ ℓ := (le_max_right _ _).trans hℓ
        have h2 := ENNReal.toReal_mono hℓ_ne_top h1
        rwa [ENNReal.toReal_ofReal (by positivity)] at h2
      have hℓ'_ne_top : ℓ' ≠ ⊤ := by
        intro htop
        have hinv := hhc.inv_add_inv_eq_one
        rw [htop, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hinv
        have : ℓ.toReal = 1 := by simp [hinv]
        linarith
      have hℓ'_pos : (0 : ℝ) < ℓ'.toReal :=
        ENNReal.toReal_pos ((by norm_num : (0 : ℝ≥0∞) < 1).trans_le hℓ'1).ne' hℓ'_ne_top
      have hinv_real : (ℓ.toReal)⁻¹ + (ℓ'.toReal)⁻¹ = 1 := by
        have h1 := congrArg ENNReal.toReal hhc.inv_add_inv_eq_one
        rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (by positivity))
          (ENNReal.inv_ne_top.mpr (by positivity)), ENNReal.toReal_inv, ENNReal.toReal_inv,
          ENNReal.toReal_one] at h1
        exact h1
      have hq_ne_top : q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hℓ'_ne_top
      rw [← ENNReal.ofReal_toReal hq_ne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
      have h1 : (ℓ.toReal)⁻¹ ≤ 2 / (N : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hℓ_pos hN_pos]; linarith
      have h2 : ((N : ℝ) - 2) / (N : ℝ) ≤ (ℓ'.toReal)⁻¹ := by
        have : ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) := by field_simp [hN_pos.ne']
        linarith
      rw [inv_eq_one_div, div_le_div_iff₀ hN_pos hℓ'_pos] at h2
      rw [le_div_iff₀ hN2_pos]
      linarith
  exact exists_eLpNorm_value_le hN hq2 hq_dim2 hq_dim3

end LpInterpolation

/-! ### $H^1$ product integration by parts and directional orthogonality -/

section ProductIBP

/-- The square root of $\int_{\mathbb{R}^N} \|u(x)\|^2\,dx$ equals $\|u\|_{L^2(\mathbb{R}^N)}$
for $u \in H^1(\mathbb{R}^N)$. -/
lemma sqrt_integral_value_norm_sq {N : ℕ} (u : H¹(⊤Ω[N])) :
    √(∫ x : ℝ^[N], ‖W1p.value u x‖ ^ 2) = ‖W1p.value u‖ := by
  have h := W1p.inner_value_eq_setIntegral u u
  simp only [Opens.coe_top, setIntegral_univ, real_inner_self_eq_norm_sq] at h
  rw [← Real.sqrt_sq (norm_nonneg (W1p.value u)), h]
  exact congrArg Real.sqrt (integral_congr_ae (.of_forall fun _ ↦ by simp [sq]))

/-- The square root of $\int_{\mathbb{R}^N} \|\nabla u(x)\|^2\,dx$ equals
$\|\nabla u\|_{L^2(\mathbb{R}^N)}$ for $u \in H^1(\mathbb{R}^N)$. -/
lemma sqrt_integral_gradient_norm_sq {N : ℕ} (u : H¹(⊤Ω[N])) :
    √(∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2) = ‖W1p.gradient u‖ := by
  have h : ⟪W1p.gradient u, W1p.gradient u⟫_ℝ =
      ∫ x in (⊤Ω[N] : Set ℝ^[N]), ⟪W1p.gradient u x, W1p.gradient u x⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ, real_inner_self_eq_norm_sq] at h
  rw [← Real.sqrt_sq (norm_nonneg (W1p.gradient u)), h]

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hf0) (Eventually.of_forall hg0)
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

private def ibpDefect {N : ℕ} (φ : 𝓓(⊤Ω[N], ℝ)) (w : ℝ^[N]) (u v : H¹(⊤Ω[N])) : ℝ :=
  (∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value u x * W1p.value v x) +
  (∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
    (⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x + W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ))

private lemma ibpDefect_symm {N : ℕ} (φ : 𝓓(⊤Ω[N], ℝ)) (w : ℝ^[N]) (u v : H¹(⊤Ω[N])) :
    ibpDefect φ w u v = ibpDefect φ w v u := by
  dsimp only [ibpDefect]
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  · exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma ibpDefect_bound {N : ℕ} (φ : 𝓓(⊤Ω[N], ℝ)) (w : ℝ^[N])
    {M₀ M₁ : ℝ} (hM₀ : ∀ x, ‖(φ : ℝ^[N] → ℝ) x‖ ≤ M₀)
    (hM₁ : ∀ x, ‖lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w‖ ≤ M₁) (u v : H¹(⊤Ω[N])) :
    |ibpDefect φ w u v| ≤ (M₁ + 2 * M₀ * ‖w‖) * ‖u‖ * ‖v‖ := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  have hu_v : MemLp (W1p.value u : ℝ^[N] → ℝ) 2 volume := by
    simpa only [htop_eq] using Lp.memLp (W1p.value u)
  have hv_v : MemLp (W1p.value v : ℝ^[N] → ℝ) 2 volume := by
    simpa only [htop_eq] using Lp.memLp (W1p.value v)
  have hgu_m : MemLp (fun x ↦ ‖W1p.gradient u x‖) 2 volume := by
    simpa only [htop_eq] using (Lp.memLp (W1p.gradient u)).norm
  have hgv_m : MemLp (fun x ↦ ‖W1p.gradient v x‖) 2 volume := by
    simpa only [htop_eq] using (Lp.memLp (W1p.gradient v)).norm
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hbound1 :
      |∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value u x * W1p.value v x| ≤
      M₁ * ‖u‖ * ‖v‖ := by
    calc |∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value u x * W1p.value v x|
        ≤ ∫ x : ℝ^[N], |lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value u x * W1p.value v x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ^[N], M₁ * (‖W1p.value u x‖ * ‖W1p.value v x‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((hu_v.norm.integrable_mul hv_v.norm).const_mul M₁) (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [abs_mul, abs_mul, mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM₁ x) (by positivity)
      _ = M₁ * ∫ x : ℝ^[N], ‖W1p.value u x‖ * ‖W1p.value v x‖ := integral_const_mul _ _
      _ ≤ M₁ * (‖W1p.value u‖ * ‖W1p.value v‖) := by
          gcongr
          simpa only [sqrt_integral_value_norm_sq] using
            integral_mul_le_sqrt_mul_sqrt hu_v.norm hv_v.norm
              (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      _ ≤ M₁ * (‖u‖ * ‖v‖) := by
          gcongr
          · exact W1p.norm_value_le u
          · exact W1p.norm_value_le v
      _ = M₁ * ‖u‖ * ‖v‖ := by ring
  have hbound2 : |∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
        (⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x + W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ)| ≤
      2 * M₀ * ‖w‖ * ‖u‖ * ‖v‖ := by
    have hi_gu_v : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ * ‖W1p.value v x‖) volume :=
      hgu_m.integrable_mul hv_v.norm
    have hi_u_gv : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value u x‖ * ‖W1p.gradient v x‖) volume :=
      hu_v.norm.integrable_mul hgv_m
    have hmaj : Integrable (fun x : ℝ^[N] ↦
        M₀ * ‖w‖ * (‖W1p.gradient u x‖ * ‖W1p.value v x‖ +
          ‖W1p.value u x‖ * ‖W1p.gradient v x‖)) volume :=
      (hi_gu_v.add hi_u_gv).const_mul _
    calc |∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
          (⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x + W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ)|
        ≤ ∫ x : ℝ^[N], |(φ : ℝ^[N] → ℝ) x *
          (⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x + W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ)| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ^[N], M₀ * ‖w‖ * (‖W1p.gradient u x‖ * ‖W1p.value v x‖ +
            ‖W1p.value u x‖ * ‖W1p.gradient v x‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hmaj
            (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [abs_mul]
          have h1 : |⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x| ≤
              ‖W1p.gradient u x‖ * ‖w‖ * ‖W1p.value v x‖ := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
          have h2 : |W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ| ≤
              ‖W1p.value u x‖ * (‖W1p.gradient v x‖ * ‖w‖) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          have hsum : |⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x +
              W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ| ≤
              ‖w‖ * (‖W1p.gradient u x‖ * ‖W1p.value v x‖ +
                ‖W1p.value u x‖ * ‖W1p.gradient v x‖) := by
            calc _ ≤ _ + _ := abs_add_le _ _
              _ ≤ _ + _ := add_le_add h1 h2
              _ = _ := by ring
          calc |(φ : ℝ^[N] → ℝ) x| * |⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x +
                W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ|
              ≤ M₀ * (‖w‖ * (‖W1p.gradient u x‖ * ‖W1p.value v x‖ +
                  ‖W1p.value u x‖ * ‖W1p.gradient v x‖)) :=
                mul_le_mul (hM₀ x) hsum (abs_nonneg _) hM₀_nn
            _ = _ := by ring
      _ = M₀ * ‖w‖ * ((∫ x : ℝ^[N], ‖W1p.gradient u x‖ * ‖W1p.value v x‖) +
            (∫ x : ℝ^[N], ‖W1p.value u x‖ * ‖W1p.gradient v x‖)) := by
          rw [integral_const_mul, integral_add hi_gu_v hi_u_gv]
      _ ≤ M₀ * ‖w‖ * (‖W1p.gradient u‖ * ‖W1p.value v‖ + ‖W1p.value u‖ * ‖W1p.gradient v‖) := by
          gcongr
          · simpa only [sqrt_integral_gradient_norm_sq, sqrt_integral_value_norm_sq] using
              integral_mul_le_sqrt_mul_sqrt hgu_m hv_v.norm
                (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
          · simpa only [sqrt_integral_value_norm_sq, sqrt_integral_gradient_norm_sq] using
              integral_mul_le_sqrt_mul_sqrt hu_v.norm hgv_m
                (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      _ ≤ M₀ * ‖w‖ * (‖u‖ * ‖v‖ + ‖u‖ * ‖v‖) := by
          gcongr
          · exact W1p.norm_gradient_le u
          · exact W1p.norm_value_le v
          · exact W1p.norm_value_le u
          · exact W1p.norm_gradient_le v
      _ = 2 * M₀ * ‖w‖ * ‖u‖ * ‖v‖ := by ring
  calc |ibpDefect φ w u v|
      ≤ |∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value u x * W1p.value v x| +
        |∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
          (⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x + W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ)| :=
          abs_add_le _ _
    _ ≤ M₁ * ‖u‖ * ‖v‖ + 2 * M₀ * ‖w‖ * ‖u‖ * ‖v‖ := add_le_add hbound1 hbound2
    _ = (M₁ + 2 * M₀ * ‖w‖) * ‖u‖ * ‖v‖ := by ring

private lemma ibpDefect_sub_left {N : ℕ} (φ : 𝓓(⊤Ω[N], ℝ)) (w : ℝ^[N])
    {M₀ M₁ : ℝ} (hM₀ : ∀ x, ‖(φ : ℝ^[N] → ℝ) x‖ ≤ M₀)
    (hM₁ : ∀ x, ‖lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w‖ ≤ M₁)
    (hdw_cont : Continuous fun x : ℝ^[N] ↦ lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w)
    (u₁ u₂ v : H¹(⊤Ω[N])) :
    ibpDefect φ w u₁ v - ibpDefect φ w u₂ v = ibpDefect φ w (u₁ - u₂) v := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  have hae_top : ae ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) = ae volume := by
    rw [htop_eq]
  have hv_sub : ∀ᵐ x : ℝ^[N], W1p.value (u₁ - u₂) x = W1p.value u₁ x - W1p.value u₂ x := by
    rw [← hae_top]
    exact W1p.value_sub_ae u₁ u₂
  have hg_sub : ∀ᵐ x : ℝ^[N], W1p.gradient (u₁ - u₂) x = W1p.gradient u₁ x - W1p.gradient u₂ x := by
    rw [← hae_top]
    have h := Lp.coeFn_sub (W1p.gradient u₁) (W1p.gradient u₂)
    rw [← map_sub W1p.gradient] at h
    exact h
  have hi1 : ∀ u : H¹(⊤Ω[N]), Integrable
      (fun x : ℝ^[N] ↦ lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value u x * W1p.value v x)
      volume := by
    intro u
    have hu : MemLp (W1p.value u : ℝ^[N] → ℝ) 2 volume := by
      simpa only [htop_eq] using Lp.memLp (W1p.value u)
    have hv : MemLp (W1p.value v : ℝ^[N] → ℝ) 2 volume := by
      simpa only [htop_eq] using Lp.memLp (W1p.value v)
    refine ((hu.integrable_mul hv).norm.const_mul M₁).mono'
      ((hdw_cont.aestronglyMeasurable.mul hu.aestronglyMeasurable).mul hv.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [mul_assoc, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₁ x) (abs_nonneg _)
  have hi2 : ∀ u : H¹(⊤Ω[N]), Integrable (fun x : ℝ^[N] ↦ (φ : ℝ^[N] → ℝ) x *
      (⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x + W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ))
      volume := by
    intro u
    have hu : MemLp (W1p.value u : ℝ^[N] → ℝ) 2 volume := by
      simpa only [htop_eq] using Lp.memLp (W1p.value u)
    have hv : MemLp (W1p.value v : ℝ^[N] → ℝ) 2 volume := by
      simpa only [htop_eq] using Lp.memLp (W1p.value v)
    have hgu : MemLp (fun x ↦ ⟪W1p.gradient u x, w⟫_ℝ) 2 volume := by
      simpa only [htop_eq] using (Lp.memLp (W1p.gradient u)).inner_const w
    have hgv : MemLp (fun x ↦ ⟪W1p.gradient v x, w⟫_ℝ) 2 volume := by
      simpa only [htop_eq] using (Lp.memLp (W1p.gradient v)).inner_const w
    have hsum := (hgu.integrable_mul hv).add (hu.integrable_mul hgv)
    refine (hsum.norm.const_mul M₀).mono'
      (φ.contDiff.continuous.aestronglyMeasurable.mul hsum.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₀ x) (abs_nonneg _)
  have he1 : (∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value u₁ x * W1p.value v x) -
      (∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value u₂ x * W1p.value v x) =
      ∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value (u₁ - u₂) x * W1p.value v x := by
    rw [← integral_sub (hi1 u₁) (hi1 u₂)]
    refine integral_congr_ae (hv_sub.mono fun x hx ↦ by simp only [hx]; ring)
  have he2 : (∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
        (⟪W1p.gradient u₁ x, w⟫_ℝ * W1p.value v x + W1p.value u₁ x * ⟪W1p.gradient v x, w⟫_ℝ)) -
      (∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
        (⟪W1p.gradient u₂ x, w⟫_ℝ * W1p.value v x + W1p.value u₂ x * ⟪W1p.gradient v x, w⟫_ℝ)) =
      ∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
        (⟪W1p.gradient (u₁ - u₂) x, w⟫_ℝ * W1p.value v x +
          W1p.value (u₁ - u₂) x * ⟪W1p.gradient v x, w⟫_ℝ) := by
    rw [← integral_sub (hi2 u₁) (hi2 u₂)]
    refine integral_congr_ae ?_
    filter_upwards [hv_sub, hg_sub] with x hxv hxg
    simp only [hxv, hxg, inner_sub_left]; ring
  dsimp only [ibpDefect]; linarith

private lemma ibpDefect_ofTestFunction {N : ℕ} (φ ψ₁ ψ₂ : 𝓓(⊤Ω[N], ℝ)) (w : ℝ^[N]) :
    ibpDefect φ w (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ₁)
      (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ₂) = 0 := by
  have hprod_cd : ContDiff ℝ 1 (fun x : ℝ^[N] ↦ (ψ₁ : ℝ^[N] → ℝ) x * (ψ₂ : ℝ^[N] → ℝ) x) :=
    (ψ₁.contDiff.of_le (by simp)).mul (ψ₂.contDiff.of_le (by simp))
  obtain ⟨L, hL⟩ := (φ.contDiff.of_le (by simp)).lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport one_ne_zero
  have hibp := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) isOpen_univ
    hprod_cd.contDiffOn hL φ.hasCompactSupport (subset_univ _) w
  have hderiv : ∀ x : ℝ^[N],
      fderiv ℝ (fun y ↦ (ψ₁ : ℝ^[N] → ℝ) y * (ψ₂ : ℝ^[N] → ℝ) y) x w =
        ⟪∇ (ψ₁ : ℝ^[N] → ℝ) x, w⟫_ℝ * (ψ₂ : ℝ^[N] → ℝ) x +
        (ψ₁ : ℝ^[N] → ℝ) x * ⟪∇ (ψ₂ : ℝ^[N] → ℝ) x, w⟫_ℝ := by
    intro x
    have h1 : HasFDerivAt (ψ₁ : ℝ^[N] → ℝ) (fderiv ℝ (ψ₁ : ℝ^[N] → ℝ) x) x :=
      (ψ₁.contDiff.differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (ψ₂ : ℝ^[N] → ℝ) (fderiv ℝ (ψ₂ : ℝ^[N] → ℝ) x) x :=
      (ψ₂.contDiff.differentiable (by simp) x).hasFDerivAt
    change (fderiv ℝ ((ψ₁ : ℝ^[N] → ℝ) * (ψ₂ : ℝ^[N] → ℝ)) x) w = _
    rw [(h1.mul h2).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, inner_gradient_left]
    ring
  have hsmooth :
      ∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * (ψ₁ : ℝ^[N] → ℝ) x * (ψ₂ : ℝ^[N] → ℝ) x =
        -∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
          (⟪∇ (ψ₁ : ℝ^[N] → ℝ) x, w⟫_ℝ * (ψ₂ : ℝ^[N] → ℝ) x +
            (ψ₁ : ℝ^[N] → ℝ) x * ⟪∇ (ψ₂ : ℝ^[N] → ℝ) x, w⟫_ℝ) := by
    simpa only [mul_assoc, hderiv] using hibp
  dsimp only [ibpDefect]
  have h1 := W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ₁
  have h2 := W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ₂
  have hg1 := W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ₁
  have hg2 := W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ₂
  have he1 : (∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w *
        W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ₁) x *
        W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ₂) x) =
      ∫ x : ℝ^[N],
        lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * (ψ₁ : ℝ^[N] → ℝ) x * (ψ₂ : ℝ^[N] → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2; rw [hx1, hx2]
  have he2 : (∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
        (⟪W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ₁) x, w⟫_ℝ *
            W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ₂) x +
          W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ₁) x *
            ⟪W1p.gradient (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 ψ₂) x, w⟫_ℝ)) =
      ∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
        (⟪∇ (ψ₁ : ℝ^[N] → ℝ) x, w⟫_ℝ * (ψ₂ : ℝ^[N] → ℝ) x +
          (ψ₁ : ℝ^[N] → ℝ) x * ⟪∇ (ψ₂ : ℝ^[N] → ℝ) x, w⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [h1, h2, hg1, hg2] with x hx1 hx2 hxg1 hxg2
    rw [hx1, hx2, hxg1, hxg2]
  rw [he1, he2, hsmooth, neg_add_cancel]

/-- Product integration by parts in $H^1(\mathbb{R}^N)$ against test functions. -/
theorem h1_product_ibp {N : ℕ} (a b : H¹(⊤Ω[N])) (φ : 𝓓(⊤Ω[N], ℝ)) (w : ℝ^[N]) :
    ∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value a x * W1p.value b x =
      -∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
        (⟪W1p.gradient a x, w⟫_ℝ * W1p.value b x +
          W1p.value a x * ⟪W1p.gradient b x, w⟫_ℝ) := by
  obtain ⟨M₀, hM₀_ub⟩ := φ.contDiff.continuous.norm.bddAbove_range_of_hasCompactSupport
    φ.hasCompactSupport.norm
  have hM₀ : ∀ x, ‖(φ : ℝ^[N] → ℝ) x‖ ≤ M₀ := fun x ↦ hM₀_ub ⟨x, rfl⟩
  have hdw_cont : Continuous fun x : ℝ^[N] ↦ lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w := by
    have heq : (fun x : ℝ^[N] ↦ lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w) =
        fun x ↦ fderiv ℝ (φ : ℝ^[N] → ℝ) x w := funext fun x ↦
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq]
    exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdw_supp : HasCompactSupport fun x : ℝ^[N] ↦ lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w :=
    φ.hasCompactSupport.mono' fun x hx ↦ by_contra fun h ↦ hx (lineDeriv_of_notMem_tsupport h w)
  obtain ⟨M₁, hM₁_ub⟩ := hdw_cont.norm.bddAbove_range_of_hasCompactSupport hdw_supp.norm
  have hM₁ : ∀ x, ‖lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w‖ ≤ M₁ := fun x ↦ hM₁_ub ⟨x, rfl⟩
  obtain ⟨ua, hua_mem, hua_lim⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (E := ℝ^[N]) (p := 2) ENNReal.ofNat_ne_top a)
  choose ψa hψa using hua_mem
  have hlim_a : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)) atTop (𝓝 a) :=
    hua_lim.congr fun k ↦ (hψa k).symm
  obtain ⟨ub, hub_mem, hub_lim⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (E := ℝ^[N]) (p := 2) ENNReal.ofNat_ne_top b)
  choose ψb hψb using hub_mem
  have hlim_b : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψb k)) atTop (𝓝 b) :=
    hub_lim.congr fun k ↦ (hψb k).symm
  have hsplit : ∀ k : ℕ, ibpDefect φ w a b =
      ibpDefect φ w (a - W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)) b +
      ibpDefect φ w (b - W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψb k))
        (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)) := by
    intro k
    have h1 := ibpDefect_sub_left φ w hM₀ hM₁ hdw_cont a
      (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)) b
    have h2 := ibpDefect_sub_left φ w hM₀ hM₁ hdw_cont b
      (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψb k)) (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k))
    rw [ibpDefect_symm φ w b _, ibpDefect_ofTestFunction] at h2
    linarith
  have hna : Tendsto (fun k ↦ ‖a - W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := a)).sub hlim_a).norm
  have hnb : Tendsto (fun k ↦ ‖b - W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψb k)‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := b)).sub hlim_b).norm
  have hna_norm : Tendsto (fun k ↦ ‖W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)‖) atTop (𝓝 ‖a‖) :=
    hlim_a.norm
  have hbd_lim : Tendsto (fun k ↦
      (M₁ + 2 * M₀ * ‖w‖) * ‖a - W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)‖ * ‖b‖ +
      (M₁ + 2 * M₀ * ‖w‖) * ‖b - W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψb k)‖ *
        ‖W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((tendsto_const_nhds.mul hna).mul tendsto_const_nhds).add
        ((tendsto_const_nhds.mul hnb).mul hna_norm)
  have habs_le : ∀ k : ℕ, |ibpDefect φ w a b| ≤
      (M₁ + 2 * M₀ * ‖w‖) * ‖a - W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)‖ * ‖b‖ +
      (M₁ + 2 * M₀ * ‖w‖) * ‖b - W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψb k)‖ *
        ‖W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 (ψa k)‖ := fun k ↦ by
    rw [hsplit k]
    exact (abs_add_le _ _).trans
      (add_le_add (ibpDefect_bound φ w hM₀ hM₁ _ _) (ibpDefect_bound φ w hM₀ hM₁ _ _))
  have hD_zero : ibpDefect φ w a b = 0 := abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hbd_lim habs_le) (abs_nonneg _))
  dsimp only [ibpDefect] at hD_zero
  linarith

/-- Smooth radial cutoff $\chi_R(x) = \mathrm{smoothTransition}((2R - \|x\|)/R)$ for $R > 0$. -/
def smoothRadialCutoff {N : ℕ} (R : ℝ) (x : ℝ^[N]) : ℝ :=
  Real.smoothTransition ((2 * R - ‖x‖) / R)

/-- Nonnegativity of `smoothRadialCutoff`. -/
lemma smoothRadialCutoff_nonneg {N : ℕ} (R : ℝ) (x : ℝ^[N]) : 0 ≤ smoothRadialCutoff R x :=
  Real.smoothTransition.nonneg _

/-- Upper bound `smoothRadialCutoff R x ≤ 1`. -/
lemma smoothRadialCutoff_le_one {N : ℕ} (R : ℝ) (x : ℝ^[N]) : smoothRadialCutoff R x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- On the closed ball $\|x\| \le R$ ($R > 0$), `smoothRadialCutoff R x = 1`. -/
lemma smoothRadialCutoff_eq_one_of_norm_le {N : ℕ} {R : ℝ} (hR : 0 < R) {x : ℝ^[N]} (hx : ‖x‖ ≤ R) :
    smoothRadialCutoff R x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div hR]; linarith

/-- Outside the ball of radius $2R$ ($\|x\| \ge 2R$, $R > 0$), `smoothRadialCutoff R x = 0`. -/
lemma smoothRadialCutoff_eq_zero_of_two_mul_le_norm {N : ℕ} {R : ℝ} (hR : 0 < R) {x : ℝ^[N]}
    (hx : 2 * R ≤ ‖x‖) : smoothRadialCutoff R x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le

/-- Smoothness ($C^\infty$) of `smoothRadialCutoff R` on $\mathbb{R}^N$ for $R > 0$. -/
lemma contDiff_smoothRadialCutoff {N : ℕ} {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothRadialCutoff (N := N) R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hcont : ContinuousAt (fun y : ℝ^[N] ↦ (2 * R - ‖y‖) / R) 0 := by fun_prop
    have hev : ∀ᶠ y in 𝓝 (0 : ℝ^[N]), 1 ≤ (2 * R - ‖y‖) / R := by
      refine hcont.eventually (le_mem_nhds ?_)
      dsimp only
      rw [norm_zero, sub_zero, mul_div_cancel_right₀ 2 hR.ne']; norm_num
    exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (hev.mono fun y hy ↦ Real.smoothTransition.one_of_one_le hy)
  · exact Real.smoothTransition.contDiffAt.comp x
      ((contDiffAt_const.sub (contDiffAt_norm ℝ hx)).div_const R)

/-- Compact support of `smoothRadialCutoff R` on $\mathbb{R}^N$ for $R > 0$. -/
lemma hasCompactSupport_smoothRadialCutoff {N : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (smoothRadialCutoff (N := N) R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ^[N]) (2 * R)) ?_
  intro x hx
  rw [Function.mem_support, smoothRadialCutoff, ne_eq, Real.smoothTransition.zero_iff_nonpos,
    not_le, div_pos_iff_of_pos_right hR] at hx
  rw [mem_closedBall_zero_iff]; linarith

/-- Fréchet derivative of the Euclidean norm $y \mapsto \|y\|$ at $x \ne 0$. -/
lemma hasFDerivAt_norm_euclidean {N : ℕ} {x : ℝ^[N]} (hx : x ≠ 0) :
    HasFDerivAt (fun y : ℝ^[N] ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : ℝ^[N] ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt := Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have heq : (Real.sqrt ∘ fun y : ℝ^[N] ↦ ‖y‖ ^ 2) = fun y : ℝ^[N] ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hcomp
  convert hcomp using 1
  ext y
  rw [Real.sqrt_sq (norm_nonneg x)]
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- Uniform $O(1/R)$ bound on the directional derivative of `smoothRadialCutoff R`
on $\mathbb{R}^N$. -/
lemma exists_bound_lineDeriv_smoothRadialCutoff {N : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ (x w : ℝ^[N]),
      |lineDeriv ℝ (smoothRadialCutoff (N := N) R) x w| ≤ (C / R) * ‖w‖ := by
  have hcd := Real.smoothTransition.contDiff (n := (1 : ℕ∞))
  have hcont : Continuous (deriv Real.smoothTransition) := hcd.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun {R} hR x w ↦ ?_⟩
  have hd_le : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ max C 0 := fun s ↦ by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact (hC s hs).trans (le_max_left _ _)
    · have hzero : deriv Real.smoothTransition s = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hs | hs
        · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
            (gt_mem_nhds hs).mono fun t ht ↦ Real.smoothTransition.zero_of_nonpos ht.le
          rw [hev.deriv_eq, deriv_const]
        · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
            (lt_mem_nhds hs).mono fun t ht ↦ Real.smoothTransition.one_of_one_le ht.le
          rw [hev.deriv_eq, deriv_const]
      rw [hzero, abs_zero]; exact le_max_right _ _
  have hdiff : DifferentiableAt ℝ (smoothRadialCutoff R) x :=
    ((contDiff_smoothRadialCutoff hR).differentiable (by simp)) x
  rw [hdiff.lineDeriv_eq_fderiv]
  rcases eq_or_ne x 0 with rfl | hx
  · have hcont0 : ContinuousAt (fun y : ℝ^[N] ↦ (2 * R - ‖y‖) / R) 0 := by fun_prop
    have hev : smoothRadialCutoff R =ᶠ[𝓝 (0 : ℝ^[N])] fun _ ↦ (1 : ℝ) := by
      have h1 : ∀ᶠ y in 𝓝 (0 : ℝ^[N]), 1 ≤ (2 * R - ‖y‖) / R := by
        refine hcont0.eventually (le_mem_nhds ?_)
        dsimp only
        rw [norm_zero, sub_zero, mul_div_cancel_right₀ 2 hR.ne']; norm_num
      exact h1.mono fun y hy ↦ Real.smoothTransition.one_of_one_le hy
    rw [hev.fderiv_eq, fderiv_const_apply, zero_apply, abs_zero]
    positivity
  · have hnorm_fd : HasFDerivAt (fun y : ℝ^[N] ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x :=
      hasFDerivAt_norm_euclidean hx
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 * R - t) / R) (-R⁻¹) ‖x‖ := by
      simpa [neg_div, one_div] using ((hasDerivAt_id ‖x‖).const_sub (2 * R)).div_const R
    have harg_fd : HasFDerivAt (fun y : ℝ^[N] ↦ (2 * R - ‖y‖) / R)
        ((-R⁻¹) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      hlin.comp_hasFDerivAt x hnorm_fd
    have hcomp : HasFDerivAt (smoothRadialCutoff R)
        (deriv Real.smoothTransition ((2 * R - ‖x‖) / R) • ((-R⁻¹) • (‖x‖⁻¹ • innerSL ℝ x))) x :=
      (hcd.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x harg_fd
    rw [hcomp.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_inv, abs_of_pos hR, abs_of_pos (norm_pos_iff.mpr hx)]
    have hcs : |⟪x, w⟫_ℝ| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
    have h1 : ‖x‖⁻¹ * |⟪x, w⟫_ℝ| ≤ ‖w‖ := by
      calc ‖x‖⁻¹ * |⟪x, w⟫_ℝ| ≤ ‖x‖⁻¹ * (‖x‖ * ‖w‖) := by gcongr
        _ = ‖w‖ := by rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
    calc |deriv Real.smoothTransition ((2 * R - ‖x‖) / R)| * (R⁻¹ * (‖x‖⁻¹ * |⟪x, w⟫_ℝ|))
        ≤ max C 0 * (R⁻¹ * ‖w‖) := by gcongr; exact hd_le _
      _ = (max C 0 / R) * ‖w‖ := by ring

/-- Dominated convergence for cutoff-weighted integrals $\int \chi_{k+1} f \to \int f$. -/
lemma tendsto_integral_smoothRadialCutoff_mul {N : ℕ} {f : ℝ^[N] → ℝ} (hf : Integrable f volume) :
    Tendsto (fun k : ℕ ↦ ∫ x : ℝ^[N], smoothRadialCutoff ((k : ℝ) + 1) x * f x)
      atTop (𝓝 (∫ x : ℝ^[N], f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x|) ?_ hf.abs ?_ ?_
  · intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact (contDiff_smoothRadialCutoff hk).continuous.aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · intro k
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothRadialCutoff_nonneg _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (smoothRadialCutoff_le_one _ _)
  · refine Eventually.of_forall fun x ↦ ?_
    have hev : ∀ᶠ k : ℕ in atTop, smoothRadialCutoff ((k : ℝ) + 1) x * f x = f x := by
      obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      have hkx : ‖x‖ ≤ (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      rw [smoothRadialCutoff_eq_one_of_norm_le (by positivity) hkx, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)

/-- Directional orthogonality $\int_{\mathbb{R}^N} h \langle \nabla h, w \rangle = 0$ on $H^1$. -/
theorem h1_integral_value_mul_inner_gradient_eq_zero {N : ℕ} (h : H¹(⊤Ω[N])) (w : ℝ^[N]) :
    ∫ x : ℝ^[N], W1p.value h x * ⟪W1p.gradient h x, w⟫_ℝ = 0 := by
  have htop_eq : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    simp [Opens.coe_top]
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_lineDeriv_smoothRadialCutoff (N := N)
  have hv_mem : MemLp (W1p.value h : ℝ^[N] → ℝ) 2 volume := by
    simpa only [htop_eq] using Lp.memLp (W1p.value h)
  have hg_mem : MemLp (fun x ↦ ⟪W1p.gradient h x, w⟫_ℝ) 2 volume := by
    simpa only [htop_eq] using (Lp.memLp (W1p.gradient h)).inner_const w
  have hint_prod : Integrable (fun x : ℝ^[N] ↦ W1p.value h x * ⟪W1p.gradient h x, w⟫_ℝ) volume :=
    hv_mem.integrable_mul hg_mem
  have hint_sq : Integrable (fun x : ℝ^[N] ↦ W1p.value h x ^ 2) volume := hv_mem.integrable_sq
  have hid : ∀ k : ℕ,
      2 * ∫ x : ℝ^[N], smoothRadialCutoff ((k : ℝ) + 1) x *
          (W1p.value h x * ⟪W1p.gradient h x, w⟫_ℝ) =
      -∫ x : ℝ^[N], lineDeriv ℝ (smoothRadialCutoff ((k : ℝ) + 1)) x w * W1p.value h x ^ 2 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let φ : 𝓓(⊤Ω[N], ℝ) := ⟨smoothRadialCutoff ((k : ℝ) + 1), contDiff_smoothRadialCutoff hk,
      hasCompactSupport_smoothRadialCutoff hk, subset_univ _⟩
    have hibp := h1_product_ibp h h φ w
    have hlhs : (∫ x : ℝ^[N], lineDeriv ℝ (φ : ℝ^[N] → ℝ) x w * W1p.value h x * W1p.value h x) =
        ∫ x : ℝ^[N], lineDeriv ℝ (smoothRadialCutoff ((k : ℝ) + 1)) x w * W1p.value h x ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [φ]; ring)
    have hrhs : (∫ x : ℝ^[N], (φ : ℝ^[N] → ℝ) x *
          (⟪W1p.gradient h x, w⟫_ℝ * W1p.value h x + W1p.value h x * ⟪W1p.gradient h x, w⟫_ℝ)) =
        2 * ∫ x : ℝ^[N], smoothRadialCutoff ((k : ℝ) + 1) x *
          (W1p.value h x * ⟪W1p.gradient h x, w⟫_ℝ) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [φ]; ring)
    rw [hlhs, hrhs] at hibp
    linarith
  have hlhs_lim : Tendsto (fun k : ℕ ↦
      2 * ∫ x : ℝ^[N], smoothRadialCutoff ((k : ℝ) + 1) x *
        (W1p.value h x * ⟪W1p.gradient h x, w⟫_ℝ))
      atTop (𝓝 (2 * ∫ x : ℝ^[N], W1p.value h x * ⟪W1p.gradient h x, w⟫_ℝ)) :=
    tendsto_const_nhds.mul (tendsto_integral_smoothRadialCutoff_mul hint_prod)
  have hrhs_lim : Tendsto (fun k : ℕ ↦
      -∫ x : ℝ^[N], lineDeriv ℝ (smoothRadialCutoff ((k : ℝ) + 1)) x w * W1p.value h x ^ 2)
      atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Filter.Tendsto.neg (squeeze_zero_norm (a := fun k : ℕ ↦
        (C * ‖w‖ * ∫ x : ℝ^[N], W1p.value h x ^ 2) / ((k : ℝ) + 1)) ?_ ?_)
    · intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs]
      calc |∫ x : ℝ^[N], lineDeriv ℝ (smoothRadialCutoff ((k : ℝ) + 1)) x w * W1p.value h x ^ 2|
          ≤ ∫ x : ℝ^[N], |lineDeriv ℝ (smoothRadialCutoff ((k : ℝ) + 1)) x w * W1p.value h x ^ 2| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ^[N], ((C / ((k : ℝ) + 1)) * ‖w‖) * W1p.value h x ^ 2 := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hint_sq.const_mul _) (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (sq_nonneg (W1p.value h x))]
            exact mul_le_mul_of_nonneg_right (hC hk x w) (sq_nonneg _)
        _ = (C * ‖w‖ * ∫ x : ℝ^[N], W1p.value h x ^ 2) / ((k : ℝ) + 1) := by
            rw [integral_const_mul]; ring
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2eq : 2 * ∫ x : ℝ^[N], W1p.value h x * ⟪W1p.gradient h x, w⟫_ℝ = 0 :=
    tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k ↦ (hid k).symm)
  linarith

end ProductIBP

end PaperLib.Sobolev
