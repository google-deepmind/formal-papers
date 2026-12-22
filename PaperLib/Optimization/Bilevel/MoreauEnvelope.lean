/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Bilevel.BivariateWeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.FirstOrder.RelativeSmoothness
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Parametric Moreau Envelopes, Composite Error Bounds, and Parametric Fenchel Conjugates

Parametric optimization theory on real inner product and Hilbert spaces `H₁` and `H₂`:
parametric Moreau envelopes and proximal solutions (`paramLowerEreal`, `paramMoreauEnv`,
`paramProxSol`), strongly convex composite quadratic growth and proximal-gradient residual error
bounds, parametric Fenchel conjugates (`paramFenchelConj`, `paramFenchelArgmax`), and a bivariate
weak-convexity sharpness example on `ℝ × ℝ`.

## Main declarations

- **Parametric Moreau envelope**: `paramLowerEreal`, `paramMoreauEnv`, `paramProxSol`,
  `paramMoreauEnv_eq_eval`, `paramMoreauEnv_add_quad_le`, `paramProxSol_eq_self_iff_isMinOn`,
  `sub_paramMoreauEnv_eq_zero_iff_isMinOn`, `norm_paramProxSol_sub_le_right`,
  `norm_paramProxSol_sub_le`, `isWeaklyConvexOn_paramMoreauEnv_left`,
  `convexOn_paramMoreauEnv_right`, `isBivariateWeaklyConvexOn_paramMoreauEnv`,
  `hasFDerivWithinAt_paramMoreauEnv`, `hasFDerivWithinAt_paramMoreauEnv_left`,
  `hasGradientAt_paramMoreauEnv_right`, `continuousOn_paramProxSol`,
  `continuousOn_paramMoreauEnv_grad`, `neg_paramMoreauEnv_le_left`, `neg_paramMoreauEnv_le_right`.
- **Composite growth & error bound**: `composite_sub_le_div_norm_add_sq`,
  `norm_sub_isMinOn_le_mul_proxGrad`, `norm_sub_paramProxSol_le_mul_proxGrad`,
  `norm_sub_paramProxSol_le_mul_proxGrad_global`.
- **Parametric Fenchel conjugate**: `paramFenchelConj`, `paramFenchelArgmax`,
  `existsUnique_isMaxOn_paramFenchel`, `paramFenchelConj_eq_eval`, `sub_le_paramFenchelConj`,
  `paramFenchelArgmax_eq_of_hasFDerivWithinAt`, `norm_paramFenchelArgmax_sub_le`,
  `hasFDerivAt_paramFenchelConj`, `continuous_paramFenchelConj_grad`.
- **Sharpness**: `exists_bivariateWeaklyConvex_and_not`.

## References

* Xiaoning Bai, Shangzhi Zeng, Jin Zhang, Lezhi Zhang, *Alternating Gradient-Type Algorithm for
  Bilevel Optimization with Inexact Lower-Level Solutions via Moreau Envelope-based
  Reformulation*, arXiv:2412.18929 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology Optimization.Bilevel
open scoped NNReal InnerProductSpace Gradient BigOperators

namespace PaperLib.Optimization.Bilevel

/-! ### Private Hilbert-space and calculus helpers -/

private lemma norm_convex_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

private lemma convexOn_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : ConvexOn ℝ s (fun x : E ↦ ‖x‖ ^ 2) :=
  ⟨hs, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]; rw [norm_convex_combo_sq x y ha hb hab]
    nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]⟩

private lemma norm_fst_le_prodLp {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p : WithLp 2 (E × F)) : ‖p.fst‖ ≤ ‖p‖ :=
  (abs_le_of_sq_le_sq' (by
    have := WithLp.prod_norm_sq_eq_of_L2 p
    nlinarith [sq_nonneg ‖p.snd‖, sq_nonneg ‖p.fst‖]) (norm_nonneg _)).2

private lemma norm_snd_le_prodLp {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p : WithLp 2 (E × F)) : ‖p.snd‖ ≤ ‖p‖ :=
  (abs_le_of_sq_le_sq' (by
    have := WithLp.prod_norm_sq_eq_of_L2 p
    nlinarith [sq_nonneg ‖p.fst‖, sq_nonneg ‖p.snd‖]) (norm_nonneg _)).2

private lemma norm_prodLp_comb_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q p : WithLp 2 (E × F)) :
    a * ‖q.fst - p.fst‖ + b * ‖q.snd - p.snd‖ ≤ (a + b) * ‖q - p‖ := by
  have h1 : a * ‖q.fst - p.fst‖ ≤ a * ‖q - p‖ :=
    mul_le_mul_of_nonneg_left (norm_fst_le_prodLp (q - p)) ha
  have h2 : b * ‖q.snd - p.snd‖ ≤ b * ‖q - p‖ :=
    mul_le_mul_of_nonneg_left (norm_snd_le_prodLp (q - p)) hb
  linarith

private lemma continuousOn_of_lip {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {s : Set E} {f : E → F} {K : ℝ} (hK : 0 < K)
    (hlip : ∀ q ∈ s, ∀ p ∈ s, ‖f q - f p‖ ≤ K * ‖q - p‖) : ContinuousOn f s :=
  Metric.continuousOn_iff.2 fun p hp ε hε ↦ ⟨ε / K, div_pos hε hK, fun q hq hd ↦ by
    rw [dist_eq_norm] at hd ⊢; exact (hlip q hq p hp).trans_lt ((lt_div_iff₀' hK).1 hd)⟩

private lemma hasFDerivWithinAt_of_quad_err {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {L : E →L[ℝ] ℝ} {p : E} {C : ℝ} (hC : 0 < C)
    (herr : ∀ q ∈ s, |f q - f p - L (q - p)| ≤ C * ‖q - p‖ ^ 2) : HasFDerivWithinAt f L s p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p (div_pos hε hC)),
    self_mem_nhdsWithin] with q hq_ball hq_mem
  rw [Real.norm_eq_abs]
  have hball : ‖q - p‖ ≤ ε / C := by simpa [dist_eq_norm] using (Metric.mem_ball.1 hq_ball).le
  calc |f q - f p - L (q - p)| ≤ (C * ‖q - p‖) * ‖q - p‖ := by nlinarith [herr q hq_mem]
    _ ≤ ε * ‖q - p‖ := by gcongr; exact (le_div_iff₀' hC).1 hball

private lemma abs_le_of_deriv_le_on_Icc {k k' B B' : ℝ → ℝ} (hk0 : k 0 = 0) (hB0 : B 0 = 0)
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt k (k' t) t)
    (hB : ∀ t : ℝ, HasDerivAt B (B' t) t)
    (hbd : ∀ t ∈ Ico (0 : ℝ) 1, |k' t| ≤ B' t) : |k 1| ≤ B 1 := by
  have hup := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hk t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hk t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by rw [hk0, hB0])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt) (fun t _ ↦ (hB t).hasDerivWithinAt)
    (fun t ht ↦ (le_abs_self _).trans (hbd t ht)) (right_mem_Icc.2 zero_le_one)
  have hlo := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hk t ht).neg.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hk t ⟨ht.1, ht.2.le⟩).neg.hasDerivWithinAt) (by simp [hk0, hB0])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt) (fun t _ ↦ (hB t).hasDerivWithinAt)
    (fun t ht ↦ (neg_le_abs _).trans (hbd t ht)) (right_mem_Icc.2 zero_le_one)
  simp only [Pi.neg_apply] at hlo; exact abs_le.2 ⟨by linarith, hup⟩

private lemma abs_sub_sub_inner_le_of_lip_on {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {f : E → ℝ} {g : E → E} {L : ℝ}
    (hf : ∀ x ∈ S, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hlip : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖g x₁ - g x₂‖ ≤ L * ‖x₁ - x₂‖)
    {x x' : E} (hx : x ∈ S) (hx' : x' ∈ S) :
    |f x' - f x - ⟪g x, x' - x⟫_ℝ| ≤ (L / 2) * ‖x' - x‖ ^ 2 := by
  let γ := AffineMap.lineMap (k := ℝ) x x'
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    simpa [γ, AffineMap.lineMap_apply_module] using
      hS hx hx' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have h := abs_le_of_deriv_le_on_Icc
    (k := fun t ↦ f (γ t) - f x - t * ⟪g x, x' - x⟫_ℝ)
    (k' := fun t ↦ ⟪g (γ t) - g x, x' - x⟫_ℝ)
    (B := fun t ↦ (L / 2) * ‖x' - x‖ ^ 2 * t ^ 2)
    (B' := fun t ↦ L * ‖x' - x‖ ^ 2 * t) (by simp [γ]) (by simp)
    (fun t ht ↦ by
      have h1 := (hf _ (hline t ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
      have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, x' - x⟫_ℝ) ⟪g x, x' - x⟫_ℝ t := by
        simpa using (hasDerivAt_id t).mul_const ⟪g x, x' - x⟫_ℝ
      refine ((h1.sub_const (f x)).sub h2).congr_deriv ?_
      rw [inner_sub_left]; rfl)
    (fun t ↦ by convert (hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖x' - x‖ ^ 2) using 1; ring)
    (fun t ht ↦ by
      have hlt := hlip _ (hline t ⟨ht.1, ht.2.le⟩) x hx
      rw [show γ t - x = t • (x' - x) by
        simp [γ, AffineMap.lineMap_apply_module'], norm_smul, Real.norm_of_nonneg ht.1] at hlt
      calc |⟪g (γ t) - g x, x' - x⟫_ℝ| ≤ ‖g (γ t) - g x‖ * ‖x' - x‖ := abs_real_inner_le_norm _ _
        _ ≤ (L * (t * ‖x' - x‖)) * ‖x' - x‖ := by gcongr
        _ = L * ‖x' - x‖ ^ 2 * t := by ring)
  simpa [γ] using h

private lemma abs_mixed_diff_le_of_lip_on {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {ψ₁ ψ₂ : E → ℝ} {g₁ g₂ : E → E} {M : ℝ}
    (h1 : ∀ z ∈ S, HasFDerivAt ψ₁ (innerSL ℝ (g₁ z)) z)
    (h2 : ∀ z ∈ S, HasFDerivAt ψ₂ (innerSL ℝ (g₂ z)) z)
    (hM : ∀ z ∈ S, ‖g₁ z - g₂ z‖ ≤ M) {z₁ z₂ : E} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) :
    |(ψ₁ z₁ - ψ₂ z₁) - (ψ₁ z₂ - ψ₂ z₂)| ≤ M * ‖z₁ - z₂‖ := by
  let γ := AffineMap.lineMap (k := ℝ) z₂ z₁
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    simpa [γ, AffineMap.lineMap_apply_module] using
      hS hz₂ hz₁ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have h := abs_le_of_deriv_le_on_Icc
    (k := fun t ↦ (ψ₁ (γ t) - ψ₂ (γ t)) - (ψ₁ z₂ - ψ₂ z₂))
    (k' := fun t ↦ ⟪g₁ (γ t) - g₂ (γ t), z₁ - z₂⟫_ℝ)
    (B := fun t ↦ M * ‖z₁ - z₂‖ * t) (B' := fun _ ↦ M * ‖z₁ - z₂‖)
    (by simp [γ]) (by simp)
    (fun t ht ↦ by
      have hd1 := (h1 _ (hline t ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
      have hd2 := (h2 _ (hline t ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
      simpa [inner_sub_left] using (hd1.sub hd2).sub_const (ψ₁ z₂ - ψ₂ z₂))
    (fun t ↦ by simpa using (hasDerivAt_id t).const_mul (M * ‖z₁ - z₂‖))
    (fun t ht ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM _ (hline t ⟨ht.1, ht.2.le⟩)) (norm_nonneg _)))
  simpa [γ] using h

private lemma norm_sub_sq_lower_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : (1 / 2 : ℝ) * ‖u‖ ^ 2 - ‖v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  have h : 0 ≤ ‖u - (2 : ℝ) • v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  rw [norm_sub_sq_real]; linarith

section ParametricLowerErealDefs

variable {H₁ H₂ : Type*}

/-- Extended-real lower-level objective `(φ x θ : EReal) + δ_Y(θ)`. -/
@[expose] noncomputable def paramLowerEreal (φ : H₁ → H₂ → ℝ) (Y : Set H₂) (x : H₁) (θ : H₂) :
    EReal :=
  (φ x θ : EReal) + VariationalAnalysis.charIndicator Y θ

/-- Definitional unfolding of `paramLowerEreal`. -/
theorem paramLowerEreal_def (φ : H₁ → H₂ → ℝ) (Y : Set H₂) (x : H₁) (θ : H₂) :
    paramLowerEreal φ Y x θ = (φ x θ : EReal) + VariationalAnalysis.charIndicator Y θ := rfl

@[simp, grind =] theorem paramLowerEreal_of_mem {φ : H₁ → H₂ → ℝ} {Y : Set H₂} {x : H₁} {θ : H₂}
    (hθ : θ ∈ Y) : paramLowerEreal φ Y x θ = (φ x θ : EReal) := by simp [paramLowerEreal_def, hθ]

@[simp, grind =] theorem paramLowerEreal_of_notMem {φ : H₁ → H₂ → ℝ} {Y : Set H₂} {x : H₁}
    {θ : H₂} (hθ : θ ∉ Y) : paramLowerEreal φ Y x θ = ⊤ := by simp [paramLowerEreal_def, hθ]

@[simp, grind .] theorem paramLowerEreal_ne_bot (φ : H₁ → H₂ → ℝ) (Y : Set H₂) (x : H₁) (θ : H₂) :
    paramLowerEreal φ Y x θ ≠ ⊥ := by by_cases hθ : θ ∈ Y <;> simp [hθ]

@[simp, grind =] theorem paramLowerEreal_eq_top_iff {φ : H₁ → H₂ → ℝ} {Y : Set H₂} {x : H₁}
    {θ : H₂} : paramLowerEreal φ Y x θ = ⊤ ↔ θ ∉ Y := by by_cases hθ : θ ∈ Y <;> simp [hθ]

/-- Properness of `paramLowerEreal φ Y x` whenever `Y` is nonempty. -/
theorem isProper_paramLowerEreal {φ : H₁ → H₂ → ℝ} {Y : Set H₂} (hYne : Y.Nonempty) (x : H₁) :
    VariationalAnalysis.IsProperPotential (paramLowerEreal φ Y x) :=
  ⟨paramLowerEreal_ne_bot φ Y x, let ⟨y₀, hy₀⟩ := hYne; ⟨y₀, by simp [hy₀]⟩⟩

end ParametricLowerErealDefs

section ParametricMoreauDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₂]

/-- Parametric Moreau envelope `v_γ(x, y) = inf_{θ ∈ Y} {φ(x, θ) + (1 / (2 γ)) ‖θ - y‖²}`. -/
@[expose] noncomputable def paramMoreauEnv (φ : H₁ → H₂ → ℝ) (Y : Set H₂) (γ : ℝ) (x : H₁)
    (y : H₂) : ℝ :=
  (TauCeti.moreauYosida (paramLowerEreal φ Y x) γ.toNNReal y).toReal

/-- Definitional unfolding of `paramMoreauEnv`. -/
theorem paramMoreauEnv_def (φ : H₁ → H₂ → ℝ) (Y : Set H₂) (γ : ℝ) (x : H₁) (y : H₂) :
    paramMoreauEnv φ Y γ x y =
      (TauCeti.moreauYosida (paramLowerEreal φ Y x) γ.toNNReal y).toReal := rfl

/-- Parametric proximal solution `θ*_γ(x, y) = argmin_{θ ∈ Y} {φ(x, θ) + (1 / (2 γ)) ‖θ - y‖²}`.
-/
@[expose] noncomputable def paramProxSol (φ : H₁ → H₂ → ℝ) (Y : Set H₂) (γ : ℝ) (x : H₁)
    (y : H₂) : H₂ :=
  VariationalAnalysis.proximalOp (paramLowerEreal φ Y x) γ.toNNReal y

/-- Definitional unfolding of `paramProxSol`. -/
theorem paramProxSol_def (φ : H₁ → H₂ → ℝ) (Y : Set H₂) (γ : ℝ) (x : H₁) (y : H₂) :
    paramProxSol φ Y γ x y =
      VariationalAnalysis.proximalOp (paramLowerEreal φ Y x) γ.toNNReal y := rfl

/-- Lower semicontinuity of `paramLowerEreal φ Y x` for closed `Y` and continuous `φ x` on `Y`. -/
theorem lowerSemicontinuous_paramLowerEreal {φ : H₁ → H₂ → ℝ} {Y : Set H₂} {x : H₁}
    (hYcl : IsClosed Y) (hcont : ContinuousOn (φ x) Y) :
    LowerSemicontinuous (paramLowerEreal φ Y x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro t; induction t with
  | bot => convert isClosed_empty using 1; ext θ; simp [paramLowerEreal_ne_bot]
  | top => convert isClosed_univ using 1; ext θ; simp
  | coe r =>
    have heq : paramLowerEreal φ Y x ⁻¹' Iic (r : EReal) = Y ∩ φ x ⁻¹' Iic r := by
      ext θ; by_cases hθ : θ ∈ Y <;> simp [hθ]
    rw [heq]; exact hcont.preimage_isClosed_of_isClosed hYcl isClosed_Iic

/-- Epigraph convexity of `paramLowerEreal φ Y x` when `φ x` is convex on `Y`. -/
theorem convex_epigraph_paramLowerEreal [NormedSpace ℝ H₂] {φ : H₁ → H₂ → ℝ} {Y : Set H₂}
    {x : H₁} (hconv : ConvexOn ℝ Y (φ x)) :
    Convex ℝ {p : H₂ × ℝ | paramLowerEreal φ Y x p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hpY : p.1 ∈ Y := by
    by_contra h; rw [paramLowerEreal_of_notMem h, top_le_iff] at hp; exact EReal.coe_ne_top _ hp
  have hqY : q.1 ∈ Y := by
    by_contra h; rw [paramLowerEreal_of_notMem h, top_le_iff] at hq; exact EReal.coe_ne_top _ hq
  rw [paramLowerEreal_of_mem hpY, EReal.coe_le_coe_iff] at hp
  rw [paramLowerEreal_of_mem hqY, EReal.coe_le_coe_iff] at hq
  rw [paramLowerEreal_of_mem (hconv.1 hpY hqY ha hb hab), EReal.coe_le_coe_iff]
  have hcv := hconv.2 hpY hqY ha hb hab; simp only [smul_eq_mul] at hcv; nlinarith

end ParametricMoreauDefs

section ParametricMoreauBasic

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {φ : H₁ → H₂ → ℝ} {Y : Set H₂} {γ : ℝ} {x : H₁}
  (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hconv : ConvexOn ℝ Y (φ x))
  (hcont : ContinuousOn (φ x) Y) (hγ : 0 < γ)

include hYne hYcl hconv hcont hγ

/-- Feasibility of the parametric proximal solution: `paramProxSol φ Y γ x y ∈ Y`. -/
theorem paramProxSol_mem (y : H₂) : paramProxSol φ Y γ x y ∈ Y := by
  have hnt := VariationalAnalysis.apply_proximalOp_ne_top (isProper_paramLowerEreal hYne x)
    (convex_epigraph_paramLowerEreal hconv) (lowerSemicontinuous_paramLowerEreal hYcl hcont)
    (Real.toNNReal_pos.2 hγ) y
  rwa [← paramProxSol_def, ne_eq, paramLowerEreal_eq_top_iff, not_not] at hnt

/-- Exact evaluation formula for `paramMoreauEnv` at `paramProxSol`. -/
theorem paramMoreauEnv_eq_eval (y : H₂) :
    paramMoreauEnv φ Y γ x y =
      φ x (paramProxSol φ Y γ x y) + (1 / (2 * γ)) * ‖paramProxSol φ Y γ x y - y‖ ^ 2 := by
  have heq := VariationalAnalysis.toReal_moreauYosida_eq (isProper_paramLowerEreal hYne x)
    (convex_epigraph_paramLowerEreal hconv) (lowerSemicontinuous_paramLowerEreal hYcl hcont)
    (Real.toNNReal_pos.2 hγ) y
  rw [← paramMoreauEnv_def, ← paramProxSol_def,
    paramLowerEreal_of_mem (paramProxSol_mem hYne hYcl hconv hcont hγ y), EReal.toReal_coe,
    Real.coe_toNNReal γ hγ.le, norm_sub_rev] at heq
  rw [heq]; ring

/-- Quadratic growth of the proximal objective around `paramProxSol`. -/
theorem paramMoreauEnv_add_quad_le (y : H₂) {θ : H₂} (hθ : θ ∈ Y) :
    paramMoreauEnv φ Y γ x y + (1 / (2 * γ)) * ‖θ - paramProxSol φ Y γ x y‖ ^ 2 ≤
      φ x θ + (1 / (2 * γ)) * ‖θ - y‖ ^ 2 := by
  set p := paramProxSol φ Y γ x y
  have hpY : p ∈ Y := paramProxSol_mem hYne hYcl hconv hcont hγ y
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    (isProper_paramLowerEreal hYne x) (convex_epigraph_paramLowerEreal hconv)
    (lowerSemicontinuous_paramLowerEreal hYcl hcont) (Real.toNNReal_pos.2 hγ) y
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hsub
    (x' := θ) (by simp [hθ])
  rw [← paramProxSol_def, paramLowerEreal_of_mem hpY, paramLowerEreal_of_mem hθ,
    EReal.toReal_coe, EReal.toReal_coe, Real.coe_toNNReal γ hγ.le, innerₗ_apply_apply,
    real_inner_smul_right, real_inner_comm] at hle
  have hsq : ‖θ - y‖ ^ 2 =
      ‖θ - p‖ ^ 2 - 2 * ⟪y - p, θ - p⟫_ℝ + ‖p - y‖ ^ 2 := by
    rw [show θ - y = (θ - p) - (y - p) by abel, norm_sub_sq_real, norm_sub_rev p y,
      real_inner_comm (θ - p) (y - p)]
  rw [paramMoreauEnv_eq_eval hYne hYcl hconv hcont hγ y, hsq]
  have hγne : γ ≠ 0 := hγ.ne'
  have hid : (1 / (2 * γ)) * (‖θ - p‖ ^ 2 - 2 * ⟪y - p, θ - p⟫_ℝ + ‖p - y‖ ^ 2) =
      (1 / (2 * γ)) * ‖p - y‖ ^ 2 + (1 / (2 * γ)) * ‖θ - p‖ ^ 2 -
        γ⁻¹ * ⟪y - p, θ - p⟫_ℝ := by
    field_simp; ring
  linarith

/-- Upper bound for `paramMoreauEnv` by any feasible point `θ ∈ Y`. -/
theorem paramMoreauEnv_le (y : H₂) {θ : H₂} (hθ : θ ∈ Y) :
    paramMoreauEnv φ Y γ x y ≤ φ x θ + (1 / (2 * γ)) * ‖θ - y‖ ^ 2 :=
  (le_add_of_nonneg_right (by positivity)).trans
    (paramMoreauEnv_add_quad_le hYne hYcl hconv hcont hγ y hθ)

/-- For `y ∈ Y`, `paramMoreauEnv φ Y γ x y ≤ φ x y`. -/
theorem paramMoreauEnv_le_self {y : H₂} (hy : y ∈ Y) : paramMoreauEnv φ Y γ x y ≤ φ x y := by
  simpa using paramMoreauEnv_le hYne hYcl hconv hcont hγ y hy

/-- `paramProxSol φ Y γ x y` minimizes `θ ↦ φ x θ + (1 / (2 * γ)) * ‖θ - y‖ ^ 2` on `Y`. -/
theorem isMinOn_paramProxObj (y : H₂) :
    IsMinOn (fun θ ↦ φ x θ + (1 / (2 * γ)) * ‖θ - y‖ ^ 2) Y (paramProxSol φ Y γ x y) :=
  fun θ hθ ↦ by
    change φ x (paramProxSol φ Y γ x y) + (1 / (2 * γ)) * ‖paramProxSol φ Y γ x y - y‖ ^ 2 ≤ _
    rw [← paramMoreauEnv_eq_eval hYne hYcl hconv hcont hγ y]
    exact paramMoreauEnv_le hYne hYcl hconv hcont hγ y hθ

/-- Uniqueness characterization of `paramProxSol`. -/
theorem paramProxSol_eq_of_isMinOn {y θStar : H₂} (hθStar : θStar ∈ Y)
    (hmin : IsMinOn (fun θ ↦ φ x θ + (1 / (2 * γ)) * ‖θ - y‖ ^ 2) Y θStar) :
    paramProxSol φ Y γ x y = θStar := by
  have h1 := paramMoreauEnv_add_quad_le hYne hYcl hconv hcont hγ y hθStar
  have h2 : φ x θStar + (1 / (2 * γ)) * ‖θStar - y‖ ^ 2 ≤ paramMoreauEnv φ Y γ x y := by
    rw [paramMoreauEnv_eq_eval hYne hYcl hconv hcont hγ y]
    exact hmin (paramProxSol_mem hYne hYcl hconv hcont hγ y)
  have hsq : ‖θStar - paramProxSol φ Y γ x y‖ ^ 2 ≤ 0 := by
    nlinarith [show (0 : ℝ) < 1 / (2 * γ) by positivity]
  exact (sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (by nlinarith [norm_nonneg (θStar - paramProxSol φ Y γ x y)])
      (norm_nonneg _)))).symm

/-- Fixed-point optimality: for `y ∈ Y`, `paramProxSol φ Y γ x y = y ↔ IsMinOn (φ x) Y y`. -/
theorem paramProxSol_eq_self_iff_isMinOn {y : H₂} (hy : y ∈ Y) :
    paramProxSol φ Y γ x y = y ↔ IsMinOn (φ x) Y y := by
  rw [paramProxSol_def, VariationalAnalysis.proximalOp_eq_self_iff_isMinOn
    (isProper_paramLowerEreal hYne x) (convex_epigraph_paramLowerEreal hconv)
    (lowerSemicontinuous_paramLowerEreal hYcl hcont) (Real.toNNReal_pos.2 hγ), isMinOn_univ_iff]
  exact ⟨fun h θ hθ ↦ by simpa [hy, hθ] using h θ,
    fun h θ ↦ by by_cases hθ : θ ∈ Y <;> [simpa [hy, hθ] using h hθ; simp [hθ]]⟩

/-- Value-gap optimality: for `y ∈ Y`, `φ x y - paramMoreauEnv φ Y γ x y = 0 ↔ IsMinOn (φ x) Y y`.
-/
theorem sub_paramMoreauEnv_eq_zero_iff_isMinOn {y : H₂} (hy : y ∈ Y) :
    φ x y - paramMoreauEnv φ Y γ x y = 0 ↔ IsMinOn (φ x) Y y := by
  rw [← paramProxSol_eq_self_iff_isMinOn hYne hYcl hconv hcont hγ hy]
  refine ⟨fun h0 ↦ ?_, fun hfp ↦ by
    rw [paramMoreauEnv_eq_eval hYne hYcl hconv hcont hγ y, hfp]; simp⟩
  have hq := paramMoreauEnv_add_quad_le hYne hYcl hconv hcont hγ y hy
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hq
  have hsq : ‖y - paramProxSol φ Y γ x y‖ ^ 2 ≤ 0 := by
    nlinarith [show (0 : ℝ) < 1 / (2 * γ) by positivity]
  exact (sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (by nlinarith [norm_nonneg (y - paramProxSol φ Y γ x y)]) (norm_nonneg _)))).symm

/-- `1`-Lipschitz continuity of `paramProxSol φ Y γ x` in the proximal center `y`. -/
theorem norm_paramProxSol_sub_le_right (y₁ y₂ : H₂) :
    ‖paramProxSol φ Y γ x y₁ - paramProxSol φ Y γ x y₂‖ ≤ ‖y₁ - y₂‖ := by
  simpa [paramProxSol_def, dist_eq_norm] using
    (VariationalAnalysis.lipschitzWith_one_proximalOp (isProper_paramLowerEreal hYne x)
      (convex_epigraph_paramLowerEreal hconv) (lowerSemicontinuous_paramLowerEreal hYcl hcont)
      (Real.toNNReal_pos.2 hγ)).dist_le_mul y₁ y₂

omit [CompleteSpace H₂] in
/-- Convexity of `y ↦ paramMoreauEnv φ Y γ x y` on `univ`. -/
theorem convexOn_paramMoreauEnv_right : ConvexOn ℝ Set.univ (fun y ↦ paramMoreauEnv φ Y γ x y) :=
  VariationalAnalysis.convexOn_toReal_moreauYosida (isProper_paramLowerEreal hYne x)
    (convex_epigraph_paramLowerEreal hconv) (lowerSemicontinuous_paramLowerEreal hYcl hcont)
    (Real.toNNReal_pos.2 hγ)

/-- Exact Fréchet gradient `∇_y v_γ(x, y) = (1 / γ) • (y - θ*_γ(x, y))`. -/
theorem hasGradientAt_paramMoreauEnv_right (y : H₂) :
    HasGradientAt (fun z ↦ paramMoreauEnv φ Y γ x z)
      ((1 / γ) • (y - paramProxSol φ Y γ x y)) y := by
  have hg := VariationalAnalysis.hasGradientAt_toReal_moreauYosida (isProper_paramLowerEreal hYne x)
    (convex_epigraph_paramLowerEreal hconv) (lowerSemicontinuous_paramLowerEreal hYcl hcont)
    (Real.toNNReal_pos.2 hγ) y
  rwa [Real.coe_toNNReal γ hγ.le, ← one_div] at hg

/-- First-order negative-envelope inequality in `y`. -/
theorem neg_paramMoreauEnv_le_right (y yBar : H₂) :
    -paramMoreauEnv φ Y γ x y ≤
      -paramMoreauEnv φ Y γ x yBar -
        ⟪(1 / γ) • (yBar - paramProxSol φ Y γ x yBar), y - yBar⟫_ℝ := by
  have hle := (strongConvexOn_zero.2
    (convexOn_paramMoreauEnv_right hYne hYcl hconv hcont hγ)).add_add_le_of_hasFDerivWithinAt
    (mem_univ yBar) (mem_univ y)
    (hasGradientAt_paramMoreauEnv_right hYne hYcl hconv hcont hγ yBar).hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at hle
  linarith

end ParametricMoreauBasic

section ParametricMoreauJoint

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Joint global Lipschitz continuity of `paramProxSol`**:
`‖θ*_γ(x₁, y₁) - θ*_γ(x₂, y₂)‖ ≤ γ * L_xy * ‖x₁ - x₂‖ + ‖y₁ - y₂‖`. -/
theorem norm_paramProxSol_sub_le {φ : H₁ → H₂ → ℝ} {g_x : H₁ → H₂ → H₁} {X : Set H₁} {Y : Set H₂}
    {γ L_xy : ℝ} (hX : Convex ℝ X) (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hconv : ∀ x ∈ X, ConvexOn ℝ Y (φ x)) (hcont : ∀ x ∈ X, ContinuousOn (φ x) Y)
    (hγ : 0 < γ) (hLxy_nn : 0 ≤ L_xy)
    (hfx : ∀ x ∈ X, ∀ θ ∈ Y, HasFDerivAt (fun z ↦ φ z θ) (innerSL ℝ (g_x x θ)) x)
    (hLxy : ∀ x ∈ X, ∀ θ₁ ∈ Y, ∀ θ₂ ∈ Y, ‖g_x x θ₁ - g_x x θ₂‖ ≤ L_xy * ‖θ₁ - θ₂‖)
    {x₁ x₂ : H₁} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (y₁ y₂ : H₂) :
    ‖paramProxSol φ Y γ x₁ y₁ - paramProxSol φ Y γ x₂ y₂‖ ≤
      γ * L_xy * ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
  set θ₁ := paramProxSol φ Y γ x₁ y₁; set θ₂ := paramProxSol φ Y γ x₂ y₂
  have hθ₁ := paramProxSol_mem hYne hYcl (hconv x₁ hx₁) (hcont x₁ hx₁) hγ y₁
  have hθ₂ := paramProxSol_mem hYne hYcl (hconv x₂ hx₂) (hcont x₂ hx₂) hγ y₂
  have hq₁ : φ x₁ θ₁ + (1 / (2 * γ)) * ‖θ₁ - y₁‖ ^ 2 + (1 / (2 * γ)) * ‖θ₁ - θ₂‖ ^ 2 ≤
      φ x₁ θ₂ + (1 / (2 * γ)) * ‖θ₂ - y₁‖ ^ 2 := by
    have := paramMoreauEnv_add_quad_le hYne hYcl (hconv x₁ hx₁) (hcont x₁ hx₁) hγ y₁ hθ₂
    rwa [paramMoreauEnv_eq_eval hYne hYcl (hconv x₁ hx₁) (hcont x₁ hx₁) hγ y₁,
      norm_sub_rev θ₂ θ₁] at this
  have hq₂ : φ x₂ θ₂ + (1 / (2 * γ)) * ‖θ₂ - y₂‖ ^ 2 + (1 / (2 * γ)) * ‖θ₁ - θ₂‖ ^ 2 ≤
      φ x₂ θ₁ + (1 / (2 * γ)) * ‖θ₁ - y₂‖ ^ 2 := by
    have := paramMoreauEnv_add_quad_le hYne hYcl (hconv x₂ hx₂) (hcont x₂ hx₂) hγ y₂ hθ₁
    rwa [paramMoreauEnv_eq_eval hYne hYcl (hconv x₂ hx₂) (hcont x₂ hx₂) hγ y₂] at this
  have hquad_id : ‖θ₂ - y₁‖ ^ 2 - ‖θ₁ - y₁‖ ^ 2 + ‖θ₁ - y₂‖ ^ 2 - ‖θ₂ - y₂‖ ^ 2 =
      2 * ⟪θ₁ - θ₂, y₁ - y₂⟫_ℝ := by
    rw [norm_sub_sq_real θ₂ y₁, norm_sub_sq_real θ₁ y₁, norm_sub_sq_real θ₁ y₂,
      norm_sub_sq_real θ₂ y₂, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hmix := (le_abs_self _).trans <| abs_mixed_diff_le_of_lip_on hX (M := L_xy * ‖θ₁ - θ₂‖)
    (fun z hz ↦ hfx z hz θ₂ hθ₂) (fun z hz ↦ hfx z hz θ₁ hθ₁)
    (fun z hz ↦ by rw [← norm_sub_rev θ₂ θ₁]; exact hLxy z hz θ₂ hθ₂ θ₁ hθ₁) hx₁ hx₂
  have hmul_cs : (1 / (2 * γ)) * (2 * ⟪θ₁ - θ₂, y₁ - y₂⟫_ℝ) ≤
      (1 / γ) * (‖θ₁ - θ₂‖ * ‖y₁ - y₂‖) := by
    rw [show (1 / (2 * γ)) * (2 * ⟪θ₁ - θ₂, y₁ - y₂⟫_ℝ) = (1 / γ) * ⟪θ₁ - θ₂, y₁ - y₂⟫_ℝ by
      field_simp]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
  have hq_comb : (1 / (2 * γ)) * (‖θ₂ - y₁‖ ^ 2 - ‖θ₁ - y₁‖ ^ 2 + ‖θ₁ - y₂‖ ^ 2 - ‖θ₂ - y₂‖ ^ 2) ≤
      (1 / γ) * (‖θ₁ - θ₂‖ * ‖y₁ - y₂‖) := hquad_id ▸ hmul_cs
  have hsum : (1 / γ) * ‖θ₁ - θ₂‖ ^ 2 ≤
      L_xy * ‖θ₁ - θ₂‖ * ‖x₁ - x₂‖ + (1 / γ) * (‖θ₁ - θ₂‖ * ‖y₁ - y₂‖) := by
    linarith [hq₁, hq₂, hmix, hq_comb,
      show (1 / (2 * γ)) * ‖θ₁ - θ₂‖ ^ 2 + (1 / (2 * γ)) * ‖θ₁ - θ₂‖ ^ 2 =
        (1 / γ) * ‖θ₁ - θ₂‖ ^ 2 by ring,
      show (1 / (2 * γ)) * ‖θ₂ - y₁‖ ^ 2 - (1 / (2 * γ)) * ‖θ₁ - y₁‖ ^ 2 +
          (1 / (2 * γ)) * ‖θ₁ - y₂‖ ^ 2 - (1 / (2 * γ)) * ‖θ₂ - y₂‖ ^ 2 =
        (1 / (2 * γ)) * (‖θ₂ - y₁‖ ^ 2 - ‖θ₁ - y₁‖ ^ 2 + ‖θ₁ - y₂‖ ^ 2 - ‖θ₂ - y₂‖ ^ 2) by ring]
  have hsq : ‖θ₁ - θ₂‖ ^ 2 ≤ (γ * L_xy * ‖x₁ - x₂‖ + ‖y₁ - y₂‖) * ‖θ₁ - θ₂‖ := by
    have hmul := mul_le_mul_of_nonneg_left hsum hγ.le
    rw [show γ * ((1 / γ) * ‖θ₁ - θ₂‖ ^ 2) = ‖θ₁ - θ₂‖ ^ 2 by field_simp,
      show γ * (L_xy * ‖θ₁ - θ₂‖ * ‖x₁ - x₂‖ + (1 / γ) * (‖θ₁ - θ₂‖ * ‖y₁ - y₂‖)) =
        (γ * L_xy * ‖x₁ - x₂‖ + ‖y₁ - y₂‖) * ‖θ₁ - θ₂‖ by field_simp] at hmul; exact hmul
  by_cases h0 : ‖θ₁ - θ₂‖ = 0
  · rw [h0]; positivity
  · exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- **Partial weak convexity in `x` of `paramMoreauEnv`**: if `φ` is `(ρ₁, ρ₂)`-weakly convex on
`X × Y` and `γ * ρ₂ ≤ 1`, then `x ↦ paramMoreauEnv φ Y γ x y` is `ρ₁`-weakly convex on `X`. -/
theorem isWeaklyConvexOn_paramMoreauEnv_left {φ : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
    {ρ₁ ρ₂ γ : ℝ} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hbwc : IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y (fun p ↦ φ p.1 p.2))
    (hconv : ∀ x ∈ X, ConvexOn ℝ Y (φ x)) (hcont : ∀ x ∈ X, ContinuousOn (φ x) Y)
    (hγ : 0 < γ) (hγρ₂ : γ * ρ₂ ≤ 1) (y : H₂) :
    NonsmoothOptimization.IsWeaklyConvexOn ρ₁ X (fun x ↦ paramMoreauEnv φ Y γ x y) := by
  obtain ⟨y₀, hy₀⟩ := hYne
  have hX : Convex ℝ X := (hbwc.isWeaklyConvexOn_left hy₀).1
  rw [NonsmoothOptimization.isWeaklyConvexOn_iff]
  refine ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hx : a • x₁ + b • x₂ ∈ X := hX hx₁ hx₂ ha hb hab
  set θ₁ := paramProxSol φ Y γ x₁ y; set θ₂ := paramProxSol φ Y γ x₂ y
  have hθ₁ := paramProxSol_mem ⟨y₀, hy₀⟩ hYcl (hconv x₁ hx₁) (hcont x₁ hx₁) hγ y
  have hθ₂ := paramProxSol_mem ⟨y₀, hy₀⟩ hYcl (hconv x₂ hx₂) (hcont x₂ hx₂) hγ y
  have hle : paramMoreauEnv φ Y γ (a • x₁ + b • x₂) y ≤
      φ (a • x₁ + b • x₂) (a • θ₁ + b • θ₂) + (1 / (2 * γ)) * ‖a • θ₁ + b • θ₂ - y‖ ^ 2 :=
    paramMoreauEnv_le ⟨y₀, hy₀⟩ hYcl (hconv _ hx) (hcont _ hx) hγ y
      ((hconv _ hx).1 hθ₁ hθ₂ ha hb hab)
  have hφ_sec := (isBivariateWeaklyConvexOn_iff_secant.1 hbwc).2 x₁ hx₁ θ₁ hθ₁ x₂ hx₂ θ₂ hθ₂
    ha hb hab
  dsimp only at hφ_sec
  have hθ_sq : ‖a • θ₁ + b • θ₂ - y‖ ^ 2 =
      a * ‖θ₁ - y‖ ^ 2 + b * ‖θ₂ - y‖ ^ 2 - a * b * ‖θ₁ - θ₂‖ ^ 2 := by
    have hsub : a • θ₁ + b • θ₂ - y = a • (θ₁ - y) + b • (θ₂ - y) := by
      calc a • θ₁ + b • θ₂ - y = a • θ₁ + b • θ₂ - (a + b) • y := by rw [hab, one_smul]
        _ = a • (θ₁ - y) + b • (θ₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, norm_convex_combo_sq (θ₁ - y) (θ₂ - y) ha hb hab,
      show (θ₁ - y) - (θ₂ - y) = θ₁ - θ₂ by abel]
  have hx_sq := norm_convex_combo_sq x₁ x₂ ha hb hab
  have he₁ : a * paramMoreauEnv φ Y γ x₁ y =
      a * φ x₁ θ₁ + a * ((1 / (2 * γ)) * ‖θ₁ - y‖ ^ 2) := by
    rw [paramMoreauEnv_eq_eval ⟨y₀, hy₀⟩ hYcl (hconv x₁ hx₁) (hcont x₁ hx₁) hγ y]; ring
  have he₂ : b * paramMoreauEnv φ Y γ x₂ y =
      b * φ x₂ θ₂ + b * ((1 / (2 * γ)) * ‖θ₂ - y‖ ^ 2) := by
    rw [paramMoreauEnv_eq_eval ⟨y₀, hy₀⟩ hYcl (hconv x₂ hx₂) (hcont x₂ hx₂) hγ y]; ring
  have hnonpos : (ρ₂ / 2 - 1 / (2 * γ)) * (a * b * ‖θ₁ - θ₂‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by
      have : ρ₂ ≤ 1 / γ := (le_div_iff₀ hγ).2 (by linarith)
      linarith [show 1 / (2 * γ) = (1 / γ) / 2 by ring]) (by positivity)
  have hgoal_le : paramMoreauEnv φ Y γ (a • x₁ + b • x₂) y +
        (ρ₁ / 2) * (a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - a * b * ‖x₁ - x₂‖ ^ 2) ≤
      a * (paramMoreauEnv φ Y γ x₁ y + (ρ₁ / 2) * ‖x₁‖ ^ 2) +
        b * (paramMoreauEnv φ Y γ x₂ y + (ρ₁ / 2) * ‖x₂‖ ^ 2) := by
    rw [hθ_sq] at hle
    have hmul : 1 / (2 * γ) * (a * ‖θ₁ - y‖ ^ 2 + b * ‖θ₂ - y‖ ^ 2 - a * b * ‖θ₁ - θ₂‖ ^ 2) +
          ρ₂ / 2 * a * b * ‖θ₁ - θ₂‖ ^ 2 =
        a * (1 / (2 * γ) * ‖θ₁ - y‖ ^ 2) + b * (1 / (2 * γ) * ‖θ₂ - y‖ ^ 2) +
          (ρ₂ / 2 - 1 / (2 * γ)) * (a * b * ‖θ₁ - θ₂‖ ^ 2) := by ring
    have hmulx : ρ₁ / 2 * (a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - a * b * ‖x₁ - x₂‖ ^ 2) +
          ρ₁ / 2 * a * b * ‖x₁ - x₂‖ ^ 2 =
        a * (ρ₁ / 2 * ‖x₁‖ ^ 2) + b * (ρ₁ / 2 * ‖x₂‖ ^ 2) := by ring
    linarith [hle, hφ_sec, he₁, he₂, hnonpos, hmul, hmulx]
  rwa [← hx_sq] at hgoal_le

/-- **Joint weak convexity of `paramMoreauEnv`**: if `φ` is `(ρ₁, ρ₂)`-weakly convex on `X × Y`
with `2 * γ * ρ₂ ≤ 1`, then `(x, y) ↦ paramMoreauEnv φ Y γ x y` is `(ρ_v1, ρ_v2)`-weakly convex
on `X × univ` for any `ρ_v1 ≥ ρ₁` and `ρ_v2 ≥ 1 / γ`. -/
theorem isBivariateWeaklyConvexOn_paramMoreauEnv {φ : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
    {ρ₁ ρ₂ γ ρ_v1 ρ_v2 : ℝ} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hbwc : IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y (fun p ↦ φ p.1 p.2))
    (hconv : ∀ x ∈ X, ConvexOn ℝ Y (φ x)) (hcont : ∀ x ∈ X, ContinuousOn (φ x) Y)
    (hγ : 0 < γ) (h2γρ₂ : 2 * γ * ρ₂ ≤ 1) (hρ₁ : ρ₁ ≤ ρ_v1) (hρ₂ : 1 / γ ≤ ρ_v2) :
    IsBivariateWeaklyConvexOn ρ_v1 ρ_v2 X Set.univ
      (fun p : H₁ × H₂ ↦ paramMoreauEnv φ Y γ p.1 p.2) := by
  refine IsBivariateWeaklyConvexOn.mono ?_ hρ₁ hρ₂
  obtain ⟨y₀, hy₀⟩ := hYne
  have hX : Convex ℝ X := (hbwc.isWeaklyConvexOn_left hy₀).1
  rw [isBivariateWeaklyConvexOn_iff_secant]
  refine ⟨hX.prod convex_univ, fun x₁ hx₁ y₁ _ x₂ hx₂ y₂ _ a b ha hb hab ↦ ?_⟩
  have hx : a • x₁ + b • x₂ ∈ X := hX hx₁ hx₂ ha hb hab
  set θ₁ := paramProxSol φ Y γ x₁ y₁; set θ₂ := paramProxSol φ Y γ x₂ y₂
  have hθ₁ := paramProxSol_mem ⟨y₀, hy₀⟩ hYcl (hconv x₁ hx₁) (hcont x₁ hx₁) hγ y₁
  have hθ₂ := paramProxSol_mem ⟨y₀, hy₀⟩ hYcl (hconv x₂ hx₂) (hcont x₂ hx₂) hγ y₂
  have hle : paramMoreauEnv φ Y γ (a • x₁ + b • x₂) (a • y₁ + b • y₂) ≤
      φ (a • x₁ + b • x₂) (a • θ₁ + b • θ₂) +
        (1 / (2 * γ)) * ‖a • θ₁ + b • θ₂ - (a • y₁ + b • y₂)‖ ^ 2 :=
    paramMoreauEnv_le ⟨y₀, hy₀⟩ hYcl (hconv _ hx) (hcont _ hx) hγ (a • y₁ + b • y₂)
      ((hconv _ hx).1 hθ₁ hθ₂ ha hb hab)
  have hφ_sec := (isBivariateWeaklyConvexOn_iff_secant.1 hbwc).2 x₁ hx₁ θ₁ hθ₁ x₂ hx₂ θ₂ hθ₂
    ha hb hab
  dsimp only at hφ_sec
  have hθ_sq : ‖a • θ₁ + b • θ₂ - (a • y₁ + b • y₂)‖ ^ 2 =
      a * ‖θ₁ - y₁‖ ^ 2 + b * ‖θ₂ - y₂‖ ^ 2 - a * b * ‖(θ₁ - θ₂) - (y₁ - y₂)‖ ^ 2 := by
    rw [show a • θ₁ + b • θ₂ - (a • y₁ + b • y₂) = a • (θ₁ - y₁) + b • (θ₂ - y₂) by
        rw [smul_sub, smul_sub]; abel,
      norm_convex_combo_sq (θ₁ - y₁) (θ₂ - y₂) ha hb hab,
      show (θ₁ - y₁) - (θ₂ - y₂) = (θ₁ - θ₂) - (y₁ - y₂) by abel]
  have he₁ : a * paramMoreauEnv φ Y γ x₁ y₁ =
      a * φ x₁ θ₁ + a * ((1 / (2 * γ)) * ‖θ₁ - y₁‖ ^ 2) := by
    rw [paramMoreauEnv_eq_eval ⟨y₀, hy₀⟩ hYcl (hconv x₁ hx₁) (hcont x₁ hx₁) hγ y₁]; ring
  have he₂ : b * paramMoreauEnv φ Y γ x₂ y₂ =
      b * φ x₂ θ₂ + b * ((1 / (2 * γ)) * ‖θ₂ - y₂‖ ^ 2) := by
    rw [paramMoreauEnv_eq_eval ⟨y₀, hy₀⟩ hYcl (hconv x₂ hx₂) (hcont x₂ hx₂) hγ y₂]; ring
  have hnonpos : (ρ₂ / 2 - 1 / (4 * γ)) * (a * b * ‖θ₁ - θ₂‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by
      have : 2 * ρ₂ ≤ 1 / γ := (le_div_iff₀ hγ).2 (by linarith)
      linarith [show 1 / (4 * γ) = (1 / γ) / 4 by ring]) (by positivity)
  have hdiv_ab := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_sub_sq_lower_half (θ₁ - θ₂) (y₁ - y₂)) (by positivity :
      (0 : ℝ) ≤ 1 / (2 * γ))) (mul_nonneg ha hb)
  have hsub_le : (1 / (2 * γ)) * (a * ‖θ₁ - y₁‖ ^ 2 + b * ‖θ₂ - y₂‖ ^ 2 -
        a * b * ‖(θ₁ - θ₂) - (y₁ - y₂)‖ ^ 2) ≤
      (1 / (2 * γ)) * (a * ‖θ₁ - y₁‖ ^ 2 + b * ‖θ₂ - y₂‖ ^ 2 -
        a * b * ((1 / 2) * ‖θ₁ - θ₂‖ ^ 2 - ‖y₁ - y₂‖ ^ 2)) := by
    linarith [hdiv_ab,
      show (1 / (2 * γ)) * (a * b * ((1 / 2) * ‖θ₁ - θ₂‖ ^ 2 - ‖y₁ - y₂‖ ^ 2)) =
        a * b * ((1 / (2 * γ)) * ((1 / 2) * ‖θ₁ - θ₂‖ ^ 2 - ‖y₁ - y₂‖ ^ 2)) by ring,
      show (1 / (2 * γ)) * (a * b * ‖(θ₁ - θ₂) - (y₁ - y₂)‖ ^ 2) =
        a * b * ((1 / (2 * γ)) * ‖(θ₁ - θ₂) - (y₁ - y₂)‖ ^ 2) by ring]
  rw [hθ_sq] at hle
  have halg : 1 / (2 * γ) * (a * ‖θ₁ - y₁‖ ^ 2 + b * ‖θ₂ - y₂‖ ^ 2 -
        a * b * (1 / 2 * ‖θ₁ - θ₂‖ ^ 2 - ‖y₁ - y₂‖ ^ 2)) +
        ρ₂ / 2 * a * b * ‖θ₁ - θ₂‖ ^ 2 =
      a * (1 / (2 * γ) * ‖θ₁ - y₁‖ ^ 2) + b * (1 / (2 * γ) * ‖θ₂ - y₂‖ ^ 2) +
        (ρ₂ / 2 - 1 / (4 * γ)) * (a * b * ‖θ₁ - θ₂‖ ^ 2) +
        1 / γ / 2 * a * b * ‖y₁ - y₂‖ ^ 2 := by
    have hγne : γ ≠ 0 := hγ.ne'
    field_simp; ring
  change paramMoreauEnv φ Y γ (a • x₁ + b • x₂) (a • y₁ + b • y₂) ≤
    a * paramMoreauEnv φ Y γ x₁ y₁ + b * paramMoreauEnv φ Y γ x₂ y₂ +
      (ρ₁ / 2) * a * b * ‖x₁ - x₂‖ ^ 2 + ((1 / γ) / 2) * a * b * ‖y₁ - y₂‖ ^ 2
  linarith [hle, hφ_sec, he₁, he₂, hnonpos, hsub_le, halg]

/-- **Exact joint Fréchet differentiability of `paramMoreauEnv`**: under Lipschitz partial
gradients `g_x` on `X × Y`, `p ↦ paramMoreauEnv φ Y γ p.fst p.snd` on `WithLp 2 (H₁ × H₂)` has
Fréchet derivative `(dx, dy) ↦ ⟪g_x x (θ*_γ(x, y)), dx⟫ + ⟪(1 / γ) • (y - θ*_γ(x, y)), dy⟫`
within `WithLp.ofLp ⁻¹' (X ×ˢ univ)`. -/
theorem hasFDerivWithinAt_paramMoreauEnv {φ : H₁ → H₂ → ℝ} {g_x : H₁ → H₂ → H₁}
    {X : Set H₁} {Y : Set H₂} {γ L_xx L_xy : ℝ} (hX : Convex ℝ X) (hYne : Y.Nonempty)
    (hYcl : IsClosed Y) (hconv : ∀ x ∈ X, ConvexOn ℝ Y (φ x))
    (hcont : ∀ x ∈ X, ContinuousOn (φ x) Y) (hγ : 0 < γ)
    (hfx : ∀ x ∈ X, ∀ θ ∈ Y, HasFDerivAt (fun z ↦ φ z θ) (innerSL ℝ (g_x x θ)) x)
    (hLxx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ θ ∈ Y, ‖g_x x₁ θ - g_x x₂ θ‖ ≤ L_xx * ‖x₁ - x₂‖)
    (hLxy : ∀ x ∈ X, ∀ θ₁ ∈ Y, ∀ θ₂ ∈ Y, ‖g_x x θ₁ - g_x x θ₂‖ ≤ L_xy * ‖θ₁ - θ₂‖)
    {p : WithLp 2 (H₁ × H₂)} (hp : p.fst ∈ X) :
    HasFDerivWithinAt
      (fun q : WithLp 2 (H₁ × H₂) ↦ paramMoreauEnv φ Y γ q.fst q.snd)
      (innerSL ℝ (WithLp.toLp 2
        (g_x p.fst (paramProxSol φ Y γ p.fst p.snd),
          (1 / γ) • (p.snd - paramProxSol φ Y γ p.fst p.snd))))
      (WithLp.ofLp ⁻¹' (X ×ˢ Set.univ)) p := by
  let Lxx := max L_xx 0; let Lxy := max L_xy 0
  have hLxy_nn : 0 ≤ Lxy := le_max_right _ _
  have hLxx' : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ θ ∈ Y, ‖g_x x₁ θ - g_x x₂ θ‖ ≤ Lxx * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ θ hθ ↦
      (hLxx x₁ hx₁ x₂ hx₂ θ hθ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hLxy' : ∀ x ∈ X, ∀ θ₁ ∈ Y, ∀ θ₂ ∈ Y, ‖g_x x θ₁ - g_x x θ₂‖ ≤ Lxy * ‖θ₁ - θ₂‖ :=
    fun x hx θ₁ hθ₁ θ₂ hθ₂ ↦
      (hLxy x hx θ₁ hθ₁ θ₂ hθ₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set x := p.fst; set y := p.snd; set θStar := paramProxSol φ Y γ x y
  have hθStar := paramProxSol_mem hYne hYcl (hconv x hp) (hcont x hp) hγ y
  set C : ℝ := Lxx / 2 + 1 / (2 * γ) + (Lxy + 1 / γ) * (γ * Lxy + 1) + 1
  refine hasFDerivWithinAt_of_quad_err (C := C) (by positivity) fun q hq_mem ↦ ?_
  have hqX : q.fst ∈ X := hq_mem.1
  set dx := q.fst - x; set dy := q.snd - y
  have hdx_le : ‖dx‖ ≤ ‖q - p‖ := norm_fst_le_prodLp (q - p)
  have hdy_le : ‖dy‖ ≤ ‖q - p‖ := norm_snd_le_prodLp (q - p)
  have hdx2 : ‖dx‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by nlinarith [norm_nonneg dx]
  have hdy2 : ‖dy‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by nlinarith [norm_nonneg dy]
  have hlin : (innerSL ℝ (WithLp.toLp 2 (g_x x θStar, (1 / γ) • (y - θStar)))) (q - p) =
      ⟪g_x x θStar, dx⟫_ℝ + ⟪(1 / γ) • (y - θStar), dy⟫_ℝ := by
    simp [innerSL_apply_apply, WithLp.prod_inner_apply, dx, dy, x, y]
  rw [hlin]
  have hup_env : paramMoreauEnv φ Y γ q.fst q.snd ≤
      φ q.fst θStar + (1 / (2 * γ)) * ‖θStar - q.snd‖ ^ 2 :=
    paramMoreauEnv_le hYne hYcl (hconv q.fst hqX) (hcont q.fst hqX) hγ q.snd hθStar
  have he_p : paramMoreauEnv φ Y γ x y = φ x θStar + (1 / (2 * γ)) * ‖θStar - y‖ ^ 2 :=
    paramMoreauEnv_eq_eval hYne hYcl (hconv x hp) (hcont x hp) hγ y
  have hq_up : (1 / (2 * γ)) * (‖θStar - q.snd‖ ^ 2 - ‖θStar - y‖ ^ 2) =
      ⟪(1 / γ) • (y - θStar), dy⟫_ℝ + (1 / (2 * γ)) * ‖dy‖ ^ 2 := by
    rw [show θStar - q.snd = (θStar - y) - dy by simp [dy], norm_sub_sq_real,
      show ⟪θStar - y, dy⟫_ℝ = -⟪y - θStar, dy⟫_ℝ by rw [← inner_neg_left, neg_sub],
      real_inner_smul_left]; field_simp; ring
  have hsm_up : φ q.fst θStar - φ x θStar - ⟪g_x x θStar, dx⟫_ℝ ≤ (Lxx / 2) * ‖dx‖ ^ 2 :=
    (abs_le.1 (abs_sub_sub_inner_le_of_lip_on hX
      (fun z hz ↦ hfx z hz θStar hθStar) (fun x₁ hx₁ x₂ hx₂ ↦ hLxx' x₁ hx₁ x₂ hx₂ θStar hθStar)
      hp hqX)).2
  have hLxx_dx2 : (Lxx / 2) * ‖dx‖ ^ 2 ≤ (Lxx / 2) * ‖q - p‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdx2 (by positivity)
  have hγ_dy2 : (1 / (2 * γ)) * ‖dy‖ ^ 2 ≤ (1 / (2 * γ)) * ‖q - p‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdy2 (by positivity)
  have hupper : paramMoreauEnv φ Y γ q.fst q.snd - paramMoreauEnv φ Y γ x y -
      (⟪g_x x θStar, dx⟫_ℝ + ⟪(1 / γ) • (y - θStar), dy⟫_ℝ) ≤ C * ‖q - p‖ ^ 2 := by
    have hC1 : (Lxx / 2 + 1 / (2 * γ)) * ‖q - p‖ ^ 2 ≤ C * ‖q - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by
        dsimp only [C]; linarith [show 0 ≤ (Lxy + 1 / γ) * (γ * Lxy + 1) + 1 by positivity])
        (sq_nonneg _)
    linarith [hup_env, he_p, hq_up, hsm_up, hLxx_dx2, hγ_dy2, hC1]
  set θ' := paramProxSol φ Y γ q.fst q.snd
  have hθ' := paramProxSol_mem hYne hYcl (hconv q.fst hqX) (hcont q.fst hqX) hγ q.snd
  have hlow_env : paramMoreauEnv φ Y γ x y ≤ φ x θ' + (1 / (2 * γ)) * ‖θ' - y‖ ^ 2 :=
    paramMoreauEnv_le hYne hYcl (hconv x hp) (hcont x hp) hγ y hθ'
  have he_q : paramMoreauEnv φ Y γ q.fst q.snd = φ q.fst θ' + (1 / (2 * γ)) * ‖θ' - q.snd‖ ^ 2 :=
    paramMoreauEnv_eq_eval hYne hYcl (hconv q.fst hqX) (hcont q.fst hqX) hγ q.snd
  have hq_lo : (1 / (2 * γ)) * (‖θ' - q.snd‖ ^ 2 - ‖θ' - y‖ ^ 2) =
      ⟪(1 / γ) • (y - θStar), dy⟫_ℝ + (1 / γ) * ⟪θStar - θ', dy⟫_ℝ +
        (1 / (2 * γ)) * ‖dy‖ ^ 2 := by
    have hθ_split : ⟪θ' - y, dy⟫_ℝ = -⟪y - θStar, dy⟫_ℝ - ⟪θStar - θ', dy⟫_ℝ := by
      have : θ' - y = -(y - θStar) - (θStar - θ') := by abel
      rw [this, inner_sub_left, inner_neg_left]
    rw [show θ' - q.snd = (θ' - y) - dy by simp [dy], norm_sub_sq_real, hθ_split,
      real_inner_smul_left]; field_simp; ring
  have hsm_lo : -((Lxx / 2) * ‖dx‖ ^ 2) ≤ φ q.fst θ' - φ x θ' - ⟪g_x x θ', dx⟫_ℝ :=
    (abs_le.1 (abs_sub_sub_inner_le_of_lip_on hX
      (fun z hz ↦ hfx z hz θ' hθ') (fun x₁ hx₁ x₂ hx₂ ↦ hLxx' x₁ hx₁ x₂ hx₂ θ' hθ') hp hqX)).1
  have hsol_le : ‖θ' - θStar‖ ≤ (γ * Lxy + 1) * ‖q - p‖ := by
    have h1 : ‖θ' - θStar‖ ≤ γ * Lxy * ‖q.fst - p.fst‖ + ‖q.snd - p.snd‖ :=
      norm_paramProxSol_sub_le hX hYne hYcl hconv hcont hγ hLxy_nn hfx hLxy' hqX hp q.snd y
    have h2 := norm_prodLp_comb_le (by positivity : 0 ≤ γ * Lxy) zero_le_one q p
    linarith
  have hgx_diff : -(Lxy * (‖θ' - θStar‖ * ‖dx‖)) ≤ ⟪g_x x θ' - g_x x θStar, dx⟫_ℝ := by
    have h1 := (abs_le.1 (abs_real_inner_le_norm (g_x x θ' - g_x x θStar) dx)).1
    have h2 := mul_le_mul_of_nonneg_right (hLxy' x hp θ' hθ' θStar hθStar) (norm_nonneg dx)
    linarith [h1, h2, show Lxy * (‖θ' - θStar‖ * ‖dx‖) = Lxy * ‖θ' - θStar‖ * ‖dx‖ by ring]
  have hθ_diff : -(‖θ' - θStar‖ * ‖dy‖) ≤ ⟪θStar - θ', dy⟫_ℝ := by
    have h1 := (abs_le.1 (abs_real_inner_le_norm (θStar - θ') dy)).1
    rw [norm_sub_rev] at h1; linarith
  have hlower : -(C * ‖q - p‖ ^ 2) ≤ paramMoreauEnv φ Y γ q.fst q.snd - paramMoreauEnv φ Y γ x y -
      (⟪g_x x θStar, dx⟫_ℝ + ⟪(1 / γ) • (y - θStar), dy⟫_ℝ) := by
    have hsplit : ⟪g_x x θ', dx⟫_ℝ = ⟪g_x x θStar, dx⟫_ℝ + ⟪g_x x θ' - g_x x θStar, dx⟫_ℝ := by
      rw [inner_sub_left]; ring
    have ht1 : Lxy * (‖θ' - θStar‖ * ‖dx‖) ≤ Lxy * ((γ * Lxy + 1) * ‖q - p‖ ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul hsol_le hdx_le (norm_nonneg _) (by positivity)) hLxy_nn
      linarith [h2, show (γ * Lxy + 1) * ‖q - p‖ * ‖q - p‖ = (γ * Lxy + 1) * ‖q - p‖ ^ 2 by ring]
    have ht2 : (1 / γ) * (‖θ' - θStar‖ * ‖dy‖) ≤ (1 / γ) * ((γ * Lxy + 1) * ‖q - p‖ ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul hsol_le hdy_le (norm_nonneg _) (by positivity))
        (by positivity : (0 : ℝ) ≤ 1 / γ)
      linarith [h2, show (γ * Lxy + 1) * ‖q - p‖ * ‖q - p‖ = (γ * Lxy + 1) * ‖q - p‖ ^ 2 by ring]
    have hq_s := mul_le_mul_of_nonneg_left hθ_diff (by positivity : (0 : ℝ) ≤ 1 / γ)
    have hC2 : (Lxx / 2 + (Lxy + 1 / γ) * (γ * Lxy + 1)) * ‖q - p‖ ^ 2 ≤ C * ‖q - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by
        dsimp only [C]; linarith [show (0 : ℝ) ≤ 1 / (2 * γ) + 1 by positivity]) (sq_nonneg _)
    linarith [hlow_env, he_q, hq_lo, hsm_lo, hgx_diff, hsplit, ht1, ht2, hq_s, hLxx_dx2, hC2,
      show (0 : ℝ) ≤ (1 / (2 * γ)) * ‖dy‖ ^ 2 by positivity,
      show Lxy * ((γ * Lxy + 1) * ‖q - p‖ ^ 2) + (1 / γ) * ((γ * Lxy + 1) * ‖q - p‖ ^ 2) =
        ((Lxy + 1 / γ) * (γ * Lxy + 1)) * ‖q - p‖ ^ 2 by ring]
  exact abs_le.2 ⟨hlower, hupper⟩

/-- Partial Fréchet differentiability of `x ↦ paramMoreauEnv φ Y γ x y` within `X`, with gradient
`g_x x (paramProxSol φ Y γ x y)`. -/
theorem hasFDerivWithinAt_paramMoreauEnv_left {φ : H₁ → H₂ → ℝ} {g_x : H₁ → H₂ → H₁}
    {X : Set H₁} {Y : Set H₂} {γ L_xx L_xy : ℝ} (hX : Convex ℝ X) (hYne : Y.Nonempty)
    (hYcl : IsClosed Y) (hconv : ∀ x ∈ X, ConvexOn ℝ Y (φ x))
    (hcont : ∀ x ∈ X, ContinuousOn (φ x) Y) (hγ : 0 < γ)
    (hfx : ∀ x ∈ X, ∀ θ ∈ Y, HasFDerivAt (fun z ↦ φ z θ) (innerSL ℝ (g_x x θ)) x)
    (hLxx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ θ ∈ Y, ‖g_x x₁ θ - g_x x₂ θ‖ ≤ L_xx * ‖x₁ - x₂‖)
    (hLxy : ∀ x ∈ X, ∀ θ₁ ∈ Y, ∀ θ₂ ∈ Y, ‖g_x x θ₁ - g_x x θ₂‖ ≤ L_xy * ‖θ₁ - θ₂‖)
    {x : H₁} (hx : x ∈ X) (y : H₂) :
    HasFDerivWithinAt (fun z ↦ paramMoreauEnv φ Y γ z y)
      (innerSL ℝ (g_x x (paramProxSol φ Y γ x y))) X x := by
  let ι : H₁ → WithLp 2 (H₁ × H₂) := fun z ↦ WithLp.toLp 2 (z, y)
  let L : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ H₁).prod (0 : H₁ →L[ℝ] H₂))
  have hι : HasFDerivWithinAt ι L X x :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).hasFDerivWithinAt
  have hcomp : HasFDerivWithinAt (fun z ↦ paramMoreauEnv φ Y γ z y) _ X x :=
    (hasFDerivWithinAt_paramMoreauEnv hX hYne hYcl hconv hcont hγ hfx hLxx hLxy
      (p := ι x) hx).comp x hι (fun z hz ↦ ⟨hz, trivial⟩)
  refine hcomp.congr_fderiv ?_
  ext dx
  change ⟪g_x (ι x).fst (paramProxSol φ Y γ (ι x).fst (ι x).snd), (L dx).fst⟫_ℝ +
      ⟪(1 / γ) • ((ι x).snd - paramProxSol φ Y γ (ι x).fst (ι x).snd), (L dx).snd⟫_ℝ =
    ⟪g_x x (paramProxSol φ Y γ x y), dx⟫_ℝ
  have hfst : (L dx).fst = dx := rfl
  have hsnd : (L dx).snd = 0 := rfl
  rw [hfst, hsnd, inner_zero_right, add_zero]; rfl

/-- Continuity of `paramProxSol` on `WithLp.ofLp ⁻¹' (X ×ˢ univ)`. -/
theorem continuousOn_paramProxSol {φ : H₁ → H₂ → ℝ} {g_x : H₁ → H₂ → H₁}
    {X : Set H₁} {Y : Set H₂} {γ L_xy : ℝ} (hX : Convex ℝ X) (hYne : Y.Nonempty)
    (hYcl : IsClosed Y) (hconv : ∀ x ∈ X, ConvexOn ℝ Y (φ x))
    (hcont : ∀ x ∈ X, ContinuousOn (φ x) Y) (hγ : 0 < γ)
    (hfx : ∀ x ∈ X, ∀ θ ∈ Y, HasFDerivAt (fun z ↦ φ z θ) (innerSL ℝ (g_x x θ)) x)
    (hLxy : ∀ x ∈ X, ∀ θ₁ ∈ Y, ∀ θ₂ ∈ Y, ‖g_x x θ₁ - g_x x θ₂‖ ≤ L_xy * ‖θ₁ - θ₂‖) :
    ContinuousOn (fun p : WithLp 2 (H₁ × H₂) ↦ paramProxSol φ Y γ p.fst p.snd)
      (WithLp.ofLp ⁻¹' (X ×ˢ Set.univ)) := by
  let Lxy := max L_xy 0
  have hLxy' : ∀ x ∈ X, ∀ θ₁ ∈ Y, ∀ θ₂ ∈ Y, ‖g_x x θ₁ - g_x x θ₂‖ ≤ Lxy * ‖θ₁ - θ₂‖ :=
    fun x hx θ₁ hθ₁ θ₂ hθ₂ ↦
      (hLxy x hx θ₁ hθ₁ θ₂ hθ₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine continuousOn_of_lip (K := γ * Lxy + 1) (by positivity) fun q hq p hp ↦ ?_
  have h1 : ‖paramProxSol φ Y γ q.fst q.snd - paramProxSol φ Y γ p.fst p.snd‖ ≤
      γ * Lxy * ‖q.fst - p.fst‖ + ‖q.snd - p.snd‖ :=
    norm_paramProxSol_sub_le hX hYne hYcl hconv hcont hγ (le_max_right _ _)
      hfx hLxy' hq.1 hp.1 q.snd p.snd
  have h2 := norm_prodLp_comb_le (by positivity : 0 ≤ γ * Lxy) zero_le_one q p
  linarith

/-- Continuity of the joint gradient `p ↦ (g_x p.fst (θ*_γ(p)), (1 / γ) • (p.snd - θ*_γ(p)))` on
`WithLp.ofLp ⁻¹' (X ×ˢ univ)`. -/
theorem continuousOn_paramMoreauEnv_grad {φ : H₁ → H₂ → ℝ} {g_x : H₁ → H₂ → H₁}
    {X : Set H₁} {Y : Set H₂} {γ L_xx L_xy : ℝ} (hX : Convex ℝ X) (hYne : Y.Nonempty)
    (hYcl : IsClosed Y) (hconv : ∀ x ∈ X, ConvexOn ℝ Y (φ x))
    (hcont : ∀ x ∈ X, ContinuousOn (φ x) Y) (hγ : 0 < γ)
    (hfx : ∀ x ∈ X, ∀ θ ∈ Y, HasFDerivAt (fun z ↦ φ z θ) (innerSL ℝ (g_x x θ)) x)
    (hLxx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ θ ∈ Y, ‖g_x x₁ θ - g_x x₂ θ‖ ≤ L_xx * ‖x₁ - x₂‖)
    (hLxy : ∀ x ∈ X, ∀ θ₁ ∈ Y, ∀ θ₂ ∈ Y, ‖g_x x θ₁ - g_x x θ₂‖ ≤ L_xy * ‖θ₁ - θ₂‖) :
    ContinuousOn
      (fun p : WithLp 2 (H₁ × H₂) ↦ WithLp.toLp 2
        (g_x p.fst (paramProxSol φ Y γ p.fst p.snd),
          (1 / γ) • (p.snd - paramProxSol φ Y γ p.fst p.snd)))
      (WithLp.ofLp ⁻¹' (X ×ˢ Set.univ)) := by
  let Lxx := max L_xx 0; let Lxy := max L_xy 0
  have hLxx' : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ θ ∈ Y, ‖g_x x₁ θ - g_x x₂ θ‖ ≤ Lxx * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ θ hθ ↦
      (hLxx x₁ hx₁ x₂ hx₂ θ hθ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hLxy' : ∀ x ∈ X, ∀ θ₁ ∈ Y, ∀ θ₂ ∈ Y, ‖g_x x θ₁ - g_x x θ₂‖ ≤ Lxy * ‖θ₁ - θ₂‖ :=
    fun x hx θ₁ hθ₁ θ₂ hθ₂ ↦
      (hLxy x hx θ₁ hθ₁ θ₂ hθ₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hcont_snd : ContinuousOn
      (fun p : WithLp 2 (H₁ × H₂) ↦ (1 / γ) • (p.snd - paramProxSol φ Y γ p.fst p.snd))
      (WithLp.ofLp ⁻¹' (X ×ˢ Set.univ)) :=
    ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H₁ H₂)).continuousOn.sub
      (continuousOn_paramProxSol hX hYne hYcl hconv hcont hγ hfx hLxy)).const_smul (1 / γ)
  have hcont_fst : ContinuousOn
      (fun p : WithLp 2 (H₁ × H₂) ↦ g_x p.fst (paramProxSol φ Y γ p.fst p.snd))
      (WithLp.ofLp ⁻¹' (X ×ˢ Set.univ)) := by
    refine continuousOn_of_lip (K := Lxx + Lxy * (γ * Lxy + 1) + 1) (by positivity)
      fun q hq p hp ↦ ?_
    have hθq := paramProxSol_mem hYne hYcl (hconv q.fst hq.1) (hcont q.fst hq.1) hγ q.snd
    have hθp := paramProxSol_mem hYne hYcl (hconv p.fst hp.1) (hcont p.fst hp.1) hγ p.snd
    have hsol : ‖paramProxSol φ Y γ q.fst q.snd - paramProxSol φ Y γ p.fst p.snd‖ ≤
        (γ * Lxy + 1) * ‖q - p‖ := by
      have ha : ‖paramProxSol φ Y γ q.fst q.snd - paramProxSol φ Y γ p.fst p.snd‖ ≤
          γ * Lxy * ‖q.fst - p.fst‖ + ‖q.snd - p.snd‖ :=
        norm_paramProxSol_sub_le hX hYne hYcl hconv hcont hγ (le_max_right _ _)
          hfx hLxy' hq.1 hp.1 q.snd p.snd
      have hb := norm_prodLp_comb_le (by positivity : 0 ≤ γ * Lxy) zero_le_one q p
      linarith
    have htri := norm_sub_le_norm_sub_add_norm_sub (g_x q.fst (paramProxSol φ Y γ q.fst q.snd))
      (g_x p.fst (paramProxSol φ Y γ q.fst q.snd)) (g_x p.fst (paramProxSol φ Y γ p.fst p.snd))
    have h1 := hLxx' q.fst hq.1 p.fst hp.1 _ hθq; have h2 := hLxy' p.fst hp.1 _ hθq _ hθp
    have hdx : ‖q.fst - p.fst‖ ≤ ‖q - p‖ := norm_fst_le_prodLp (q - p)
    linarith [htri, h1, h2, mul_le_mul_of_nonneg_left hdx (le_max_right L_xx 0),
      mul_le_mul_of_nonneg_left hsol (le_max_right L_xy 0), norm_nonneg (q - p)]
  exact (WithLp.prod_continuous_toLp 2 H₁ H₂).comp_continuousOn (hcont_fst.prodMk hcont_snd)

/-- First-order negative-envelope inequality in `x`: under `(ρ₁, ρ₂)`-weak convexity of `φ` on
`X × Y` with `γ * ρ₂ ≤ 1`,
`-v_γ(x, ȳ) ≤ -v_γ(x̄, ȳ) - ⟪g, x - x̄⟫ + (ρ₁ / 2) * ‖x̄ - x‖ ^ 2`. -/
theorem neg_paramMoreauEnv_le_left {φ : H₁ → H₂ → ℝ} {X : Set H₁} {Y : Set H₂}
    {ρ₁ ρ₂ γ : ℝ} {g : H₁} {x xBar : H₁} {yBar : H₂}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hbwc : IsBivariateWeaklyConvexOn ρ₁ ρ₂ X Y (fun p ↦ φ p.1 p.2))
    (hconv : ∀ z ∈ X, ConvexOn ℝ Y (φ z)) (hcont : ∀ z ∈ X, ContinuousOn (φ z) Y)
    (hγ : 0 < γ) (hγρ₂ : γ * ρ₂ ≤ 1) (hx : x ∈ X) (hxBar : xBar ∈ X)
    (hderiv : HasFDerivWithinAt (fun z ↦ paramMoreauEnv φ Y γ z yBar) (innerSL ℝ g) X xBar) :
    -paramMoreauEnv φ Y γ x yBar ≤
      -paramMoreauEnv φ Y γ xBar yBar - ⟪g, x - xBar⟫_ℝ + (ρ₁ / 2) * ‖xBar - x‖ ^ 2 := by
  have hwc := NonsmoothOptimization.isWeaklyConvexOn_iff.1
    (isWeaklyConvexOn_paramMoreauEnv_left hYne hYcl hbwc hconv hcont hγ hγρ₂ yBar)
  have hsq_d : HasFDerivWithinAt (fun z : H₁ ↦ (ρ₁ / 2) * ‖z‖ ^ 2)
      (innerSL ℝ (ρ₁ • xBar)) X xBar := by
    convert (((hasStrictFDerivAt_norm_sq xBar).hasFDerivAt).const_mul (ρ₁ / 2)).hasFDerivWithinAt
      (s := X) using 1
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]; ring
  have hle := (strongConvexOn_zero.2 hwc).add_add_le_of_hasFDerivWithinAt hxBar hx
    (hderiv.add hsq_d)
  simp only [add_apply, innerSL_apply_apply, real_inner_smul_left,
    zero_div, zero_mul, add_zero] at hle
  have hnorm : ‖x - xBar‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪xBar, x - xBar⟫_ℝ - ‖xBar‖ ^ 2 := by
    have h1 := norm_add_sq_real xBar (x - xBar)
    rw [show xBar + (x - xBar) = x by abel] at h1; linarith
  rw [norm_sub_rev xBar x, hnorm]; linarith

end ParametricMoreauJoint

/-! ### Section 3: Strongly Convex Composite Quadratic Growth and Proximal-Gradient Error Bound -/

section CompositeErrorBound

variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Strongly convex composite quadratic growth (Łojasiewicz-`1/2` inequality)**: for `μ`-strongly
convex `h` on `Y` (`μ > 0`) with derivative `innerSL ℝ (gh θ)` within `Y` at `θ ∈ Y` and
`w ∈ ∂(g + δ_Y)(θ)`, `(h θ + g θ) - (h θStar + g θStar) ≤ (1 / (2 * μ)) * ‖gh θ + w‖ ^ 2`. -/
theorem composite_sub_le_div_norm_add_sq {Y : Set H₂} {h g : H₂ → ℝ} {gh : H₂ → H₂}
    {μ : ℝ} {θ θStar w : H₂} (hμ : 0 < μ) (hh_sc : StrongConvexOn Y μ h)
    (hh_deriv : HasFDerivWithinAt h (innerSL ℝ (gh θ)) Y θ)
    (hθ : θ ∈ Y) (hθStar : θStar ∈ Y)
    (hw : w ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun z ↦ (g z : EReal) + VariationalAnalysis.charIndicator Y z) θ) :
    (h θ + g θ) - (h θStar + g θStar) ≤ (1 / (2 * μ)) * ‖gh θ + w‖ ^ 2 := by
  have hh_le := hh_sc.add_add_le_of_hasFDerivWithinAt hθ hθStar hh_deriv
  simp only [innerSL_apply_apply] at hh_le
  have hg_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hw
    (x' := θStar) (by simp [hθStar])
  simp only [VariationalAnalysis.charIndicator_of_mem hθ,
    VariationalAnalysis.charIndicator_of_mem hθStar, add_zero, EReal.toReal_coe,
    innerₗ_apply_apply] at hg_le
  rw [real_inner_comm w (θStar - θ)] at hg_le
  have hcomp : 0 ≤ (μ / 2) * ‖(θ - θStar) - (1 / μ) • (gh θ + w)‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, real_inner_comm (gh θ + w) (θ - θStar)] at hcomp
  have hexpand : (μ / 2) * (‖θ - θStar‖ ^ 2 - 2 * ((1 / μ) * ⟪gh θ + w, θ - θStar⟫_ℝ) +
      (1 / μ) ^ 2 * ‖gh θ + w‖ ^ 2) =
      (μ / 2) * ‖θ - θStar‖ ^ 2 - ⟪gh θ + w, θ - θStar⟫_ℝ + (1 / (2 * μ)) * ‖gh θ + w‖ ^ 2 := by
    field_simp
  have hinner : ⟪gh θ + w, θ - θStar⟫_ℝ = -(⟪gh θ, θStar - θ⟫_ℝ + ⟪w, θStar - θ⟫_ℝ) := by
    rw [inner_add_left, show θ - θStar = -(θStar - θ) by abel, inner_neg_right, inner_neg_right]
    ring
  rw [norm_sub_rev θStar θ] at hh_le; linarith

/-- Nonnegativity and Łojasiewicz-`1/2` quadratic growth at a composite minimizer `θStar ∈ Y` of
`h + g`. -/
theorem composite_sub_nonneg_and_le_of_isMinOn {Y : Set H₂} {h g : H₂ → ℝ} {gh : H₂ → H₂}
    {μ : ℝ} {θ θStar w : H₂} (hμ : 0 < μ) (hh_sc : StrongConvexOn Y μ h)
    (hh_deriv : HasFDerivWithinAt h (innerSL ℝ (gh θ)) Y θ)
    (hθ : θ ∈ Y) (hθStar : θStar ∈ Y) (hmin : IsMinOn (fun z ↦ h z + g z) Y θStar)
    (hw : w ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun z ↦ (g z : EReal) + VariationalAnalysis.charIndicator Y z) θ) :
    0 ≤ (h θ + g θ) - (h θStar + g θStar) ∧
      (h θ + g θ) - (h θStar + g θStar) ≤ (1 / (2 * μ)) * ‖gh θ + w‖ ^ 2 :=
  ⟨sub_nonneg.2 (hmin hθ), composite_sub_le_div_norm_add_sq hμ hh_sc hh_deriv hθ hθStar hw⟩

private lemma neg_grad_mem_subdifferential_of_isMinOn {Y : Set H₂} {h g : H₂ → ℝ} {gh : H₂ → H₂}
    {θStar : H₂} (hg_conv : ConvexOn ℝ Y g)
    (hh_deriv : HasFDerivAt h (innerSL ℝ (gh θStar)) θStar)
    (hθStar : θStar ∈ Y) (hmin : IsMinOn (fun z ↦ h z + g z) Y θStar) :
    -gh θStar ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun z ↦ (g z : EReal) + VariationalAnalysis.charIndicator Y z) θStar := by
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₂)
    (fun z ↦ by by_cases hz : z ∈ Y <;> simp [hz]) (by simp [hθStar])).2 fun z hz ↦ ?_
  have hzY : z ∈ Y := by by_contra hnot; exact hz (by simp [hnot])
  simp only [VariationalAnalysis.charIndicator_of_mem hθStar,
    VariationalAnalysis.charIndicator_of_mem hzY, add_zero, EReal.toReal_coe,
    innerₗ_apply_apply, inner_neg_right]
  let k : ℝ → ℝ := fun t ↦ h (θStar + t • (z - θStar))
  have hk_d : HasDerivAt k ⟪gh θStar, z - θStar⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ θStar + t • (z - θStar)) (z - θStar) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - θStar)).const_add θStar
    have h0 : θStar + (0 : ℝ) • (z - θStar) = θStar := by simp
    have hh0 : HasFDerivAt h (innerSL ℝ (gh θStar)) (θStar + (0 : ℝ) • (z - θStar)) :=
      h0.symm ▸ hh_deriv
    exact hh0.comp_hasDerivAt (0 : ℝ) hline
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hk_d.hasDerivWithinAt
  have hge : ∀ t ∈ Ioo (0 : ℝ) 1, -(g z - g θStar) ≤ slope k 0 t := fun t ht ↦ by
    have hmem : θStar + t • (z - θStar) ∈ Y := by
      rw [show θStar + t • (z - θStar) = (1 - t) • θStar + t • z by module]
      exact hg_conv.1 hθStar hzY (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hm : h θStar + g θStar ≤ h (θStar + t • (z - θStar)) + g (θStar + t • (z - θStar)) :=
      hmin hmem
    have hgc := hg_conv.2 hθStar hzY (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • θStar + t • z = θStar + t • (z - θStar) by module] at hgc
    simp only [smul_eq_mul, slope_def_field, k, sub_zero, zero_smul, add_zero] at hgc ⊢
    rw [le_div_iff₀ ht.1]; nlinarith
  have hlim := ge_of_tendsto hslope (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hge)
  rw [real_inner_comm (gh θStar) (z - θStar)]; linarith

variable [CompleteSpace H₂]

/-- **Proximal-gradient residual error bound** for any minimizer `θStar ∈ Y` of
`z ↦ f z + g z + (1 / (2 * γ)) * ‖z - y‖ ^ 2` on `Y`:
`‖θ - θStar‖ ≤ (2 + γ * L_f + γ / η) * ‖θ - θ⁺‖`. -/
theorem norm_sub_isMinOn_le_mul_proxGrad {Y : Set H₂} {f g : H₂ → ℝ} {gf : H₂ → H₂}
    {L_f γ η : ℝ} {y θ θStar : H₂}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hf_conv : ConvexOn ℝ Y f)
    (hg_conv : ConvexOn ℝ Y g) (hg_cont : ContinuousOn g Y)
    (hf_deriv : ∀ z ∈ Y, HasFDerivAt f (innerSL ℝ (gf z)) z)
    (hγ : 0 < γ) (hη : 0 < η) (hθStar : θStar ∈ Y)
    (hmin : IsMinOn (fun z ↦ f z + g z + (1 / (2 * γ)) * ‖z - y‖ ^ 2) Y θStar)
    (hlip : ‖gf (VariationalAnalysis.proximalOp
      (fun z ↦ (g z : EReal) + VariationalAnalysis.charIndicator Y z) η.toNNReal
      (θ - η • (gf θ + (1 / γ) • (θ - y)))) - gf θ‖ ≤
      L_f * ‖VariationalAnalysis.proximalOp
        (fun z ↦ (g z : EReal) + VariationalAnalysis.charIndicator Y z) η.toNNReal
        (θ - η • (gf θ + (1 / γ) • (θ - y))) - θ‖) :
    ‖θ - θStar‖ ≤ (2 + γ * L_f + γ / η) *
      ‖θ - VariationalAnalysis.proximalOp
        (fun z ↦ (g z : EReal) + VariationalAnalysis.charIndicator Y z) η.toNNReal
        (θ - η • (gf θ + (1 / γ) • (θ - y)))‖ := by
  let r : H₂ → EReal := paramLowerEreal (fun (_ : Unit) ↦ g) Y ()
  have hr_p := isProper_paramLowerEreal (φ := fun (_ : Unit) ↦ g) hYne ()
  have hr_c := convex_epigraph_paramLowerEreal (φ := fun (_ : Unit) ↦ g) (x := ()) hg_conv
  have hr_l := lowerSemicontinuous_paramLowerEreal (φ := fun (_ : Unit) ↦ g) (x := ()) hYcl hg_cont
  let h : H₂ → ℝ := fun z ↦ f z + (1 / (2 * γ)) * ‖z - y‖ ^ 2
  let gh : H₂ → H₂ := fun z ↦ gf z + (1 / γ) • (z - y)
  have hh_deriv : ∀ z ∈ Y, HasFDerivAt h (innerSL ℝ (gh z)) z := fun z hz ↦ by
    have hq : HasFDerivAt (fun w : H₂ ↦ (1 / (2 * γ)) * ‖w - y‖ ^ 2)
        (innerSL ℝ ((1 / γ) • (z - y))) z := by
      have hn : HasFDerivAt (fun w : H₂ ↦ ‖w - y‖ ^ 2)
          (innerSL ℝ ((2 : ℝ) • (z - y))) z := by
        have hcomp := (hasStrictFDerivAt_norm_sq (z - y)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const y)
        refine hcomp.congr_fderiv ?_
        ext v; simp
      refine (hn.const_mul (1 / (2 * γ))).congr_fderiv ?_
      ext v; simp; ring
    refine ((hf_deriv z hz).add hq).congr_fderiv ?_
    ext v; simp [gh]
  have hh_sc : StrongConvexOn Y (1 / γ) h := by
    rw [strongConvexOn_iff_convex]
    have haff : ConvexOn ℝ Y (fun z : H₂ ↦ (1 / (2 * γ)) * ‖y‖ ^ 2 - (1 / γ) * ⟪z, y⟫_ℝ) :=
      ⟨hf_conv.1, fun z₁ _ z₂ _ a b _ _ hab ↦ by
        simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
        nlinarith [show a * ((1 / (2 * γ)) * ‖y‖ ^ 2) + b * ((1 / (2 * γ)) * ‖y‖ ^ 2) =
          (1 / (2 * γ)) * ‖y‖ ^ 2 by rw [← add_mul, hab, one_mul]]⟩
    convert hf_conv.add haff using 1
    ext z; simp only [h, Pi.add_apply, norm_sub_sq_real]; field_simp; ring
  have hstat : -gh θStar ∈ TauCeti.subdifferential (innerₗ H₂) r θStar :=
    neg_grad_mem_subdifferential_of_isMinOn hg_conv (hh_deriv θStar hθStar) hθStar fun z hz ↦ by
      have hm : f θStar + g θStar + _ ≤ f z + g z + _ := hmin hz; change h θStar + _ ≤ _; linarith
  set θPlus := VariationalAnalysis.proximalOp r η.toNNReal (θ - η • gh θ)
  have hθPlus_mem : θPlus ∈ Y := paramProxSol_mem hYne hYcl hg_conv hg_cont hη _
  have hwPlus : (1 / η) • (θ - θPlus) - gh θ ∈ TauCeti.subdifferential (innerₗ H₂) r θPlus := by
    have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hr_p hr_c hr_l
      (Real.toNNReal_pos.2 hη) (θ - η • gh θ)
    rw [Real.coe_toNNReal η hη.le] at hsub
    convert hsub using 1
    have hne : η ≠ 0 := hη.ne'
    simp only [one_div, smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
    abel
  have herr := Optimization.mul_norm_sub_le_norm_add_subdifferential hf_conv.1 hh_deriv hh_sc
    hθStar hstat (by simp) hθPlus_mem hwPlus
  rw [show gh θPlus + ((1 / η) • (θ - θPlus) - gh θ) =
    (gf θPlus - gf θ) + (1 / γ) • (θPlus - θ) + (1 / η) • (θ - θPlus) by simp only [gh]; module]
    at herr
  have htri1 : ‖(gf θPlus - gf θ) + (1 / γ) • (θPlus - θ) + (1 / η) • (θ - θPlus)‖ ≤
      ‖gf θPlus - gf θ‖ + (1 / γ) * ‖θ - θPlus‖ + (1 / η) * ‖θ - θPlus‖ := by
    calc _ ≤ ‖(gf θPlus - gf θ) + (1 / γ) • (θPlus - θ)‖ + ‖(1 / η) • (θ - θPlus)‖ :=
            norm_add_le _ _
      _ ≤ ‖gf θPlus - gf θ‖ + ‖(1 / γ) • (θPlus - θ)‖ + ‖(1 / η) • (θ - θPlus)‖ := by
            gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity), norm_sub_rev θPlus θ]
  have hlip' : ‖gf θPlus - gf θ‖ ≤ L_f * ‖θ - θPlus‖ := by
    have h0 : ‖gf θPlus - gf θ‖ ≤ L_f * ‖θPlus - θ‖ := hlip
    rwa [norm_sub_rev θPlus θ] at h0
  have hcomb : (1 / γ) * ‖θPlus - θStar‖ ≤
      L_f * ‖θ - θPlus‖ + (1 / γ) * ‖θ - θPlus‖ + (1 / η) * ‖θ - θPlus‖ := by linarith
  have hstep1 : ‖θPlus - θStar‖ ≤ (γ * L_f + 1 + γ / η) * ‖θ - θPlus‖ := by
    have hmul := mul_le_mul_of_nonneg_left hcomb hγ.le
    rw [show γ * ((1 / γ) * ‖θPlus - θStar‖) = ‖θPlus - θStar‖ by field_simp,
      show γ * (L_f * ‖θ - θPlus‖ + (1 / γ) * ‖θ - θPlus‖ + (1 / η) * ‖θ - θPlus‖) =
        (γ * L_f + 1 + γ / η) * ‖θ - θPlus‖ by field_simp] at hmul; exact hmul
  have htri2 := norm_sub_le_norm_sub_add_norm_sub θ θPlus θStar
  change ‖θ - θStar‖ ≤ (2 + γ * L_f + γ / η) * ‖θ - θPlus‖
  linarith [htri2, hstep1, show (2 + γ * L_f + γ / η) * ‖θ - θPlus‖ =
    ‖θ - θPlus‖ + (γ * L_f + 1 + γ / η) * ‖θ - θPlus‖ by ring]

/-- **Constrained proximal-gradient residual error bound** for `paramProxSol` at `θ ∈ Y`. -/
theorem norm_sub_paramProxSol_le_mul_proxGrad {H₁ : Type*} {Y : Set H₂} {f g : H₁ → H₂ → ℝ}
    {gf : H₂ → H₂} {L_f γ η : ℝ} {x : H₁} {y θ : H₂}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hf_conv : ConvexOn ℝ Y (f x))
    (hf_cont : ContinuousOn (f x) Y) (hg_conv : ConvexOn ℝ Y (g x))
    (hg_cont : ContinuousOn (g x) Y)
    (hf_deriv : ∀ z ∈ Y, HasFDerivAt (f x) (innerSL ℝ (gf z)) z)
    (hf_lip : ∀ z₁ ∈ Y, ∀ z₂ ∈ Y, ‖gf z₁ - gf z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hγ : 0 < γ) (hη : 0 < η) (hθ : θ ∈ Y) :
    ‖θ - paramProxSol (fun u z ↦ f u z + g u z) Y γ x y‖ ≤
      (2 + γ * L_f + γ / η) *
        ‖θ - VariationalAnalysis.proximalOp
          (fun z ↦ (g x z : EReal) + VariationalAnalysis.charIndicator Y z) η.toNNReal
          (θ - η • (gf θ + (1 / γ) • (θ - y)))‖ :=
  norm_sub_isMinOn_le_mul_proxGrad hYne hYcl hf_conv hg_conv hg_cont hf_deriv hγ hη
    (paramProxSol_mem hYne hYcl (hf_conv.add hg_conv) (hf_cont.add hg_cont) hγ y)
    (isMinOn_paramProxObj hYne hYcl (hf_conv.add hg_conv) (hf_cont.add hg_cont) hγ y)
    (hf_lip _ (paramProxSol_mem hYne hYcl hg_conv hg_cont hη _) θ hθ)

/-- **Global proximal-gradient residual error bound** for `paramProxSol` at every `θ : H₂`. -/
theorem norm_sub_paramProxSol_le_mul_proxGrad_global {H₁ : Type*} {Y : Set H₂} {f g : H₁ → H₂ → ℝ}
    {gf : H₂ → H₂} {L_f γ η : ℝ} {x : H₁} {y : H₂}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hf_conv : ConvexOn ℝ Y (f x))
    (hf_cont : ContinuousOn (f x) Y) (hg_conv : ConvexOn ℝ Y (g x))
    (hg_cont : ContinuousOn (g x) Y)
    (hf_deriv : ∀ z ∈ Y, HasFDerivAt (f x) (innerSL ℝ (gf z)) z)
    (hf_lip : ∀ z₁ z₂ : H₂, ‖gf z₁ - gf z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hγ : 0 < γ) (hη : 0 < η) (θ : H₂) :
    ‖θ - paramProxSol (fun u z ↦ f u z + g u z) Y γ x y‖ ≤
      (2 + γ * L_f + γ / η) *
        ‖θ - VariationalAnalysis.proximalOp
          (fun z ↦ (g x z : EReal) + VariationalAnalysis.charIndicator Y z) η.toNNReal
          (θ - η • (gf θ + (1 / γ) • (θ - y)))‖ :=
  norm_sub_isMinOn_le_mul_proxGrad hYne hYcl hf_conv hg_conv hg_cont hf_deriv hγ hη
    (paramProxSol_mem hYne hYcl (hf_conv.add hg_conv) (hf_cont.add hg_cont) hγ y)
    (isMinOn_paramProxObj hYne hYcl (hf_conv.add hg_conv) (hf_cont.add hg_cont) hγ y) (hf_lip _ θ)

end CompositeErrorBound

/-! ### Section 4: Parametric Fenchel Conjugate of a Partially Strongly Convex Function -/

section ParametricFenchelDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Parametric Fenchel conjugate `v*(u, y) = sup_{x ∈ X} (⟪u, x⟫ - v(x, y))`. -/
@[expose] noncomputable def paramFenchelConj (v : H₁ → H₂ → ℝ) (X : Set H₁) (u : H₁) (y : H₂) :
    ℝ :=
  sSup ((fun x ↦ ⟪u, x⟫_ℝ - v x y) '' X)

/-- Definitional unfolding of `paramFenchelConj`. -/
theorem paramFenchelConj_def (v : H₁ → H₂ → ℝ) (X : Set H₁) (u : H₁) (y : H₂) :
    paramFenchelConj v X u y = sSup ((fun x ↦ ⟪u, x⟫_ℝ - v x y) '' X) := rfl

/-- Parametric Fenchel argmax `x*(u, y) ∈ argmax_{x ∈ X} (⟪u, x⟫ - v(x, y))` (or `0` if none). -/
@[expose] noncomputable def paramFenchelArgmax (v : H₁ → H₂ → ℝ) (X : Set H₁) (u : H₁) (y : H₂) :
    H₁ := by
  classical
  exact if h : ∃ x ∈ X, IsMaxOn (fun z ↦ ⟪u, z⟫_ℝ - v z y) X x then h.choose else 0

/-- Definitional unfolding of `paramFenchelArgmax`. -/
theorem paramFenchelArgmax_def (v : H₁ → H₂ → ℝ) (X : Set H₁) (u : H₁) (y : H₂) :
    paramFenchelArgmax v X u y =
      (by classical
        exact if h : ∃ x ∈ X, IsMaxOn (fun z ↦ ⟪u, z⟫_ℝ - v z y) X x then h.choose else 0) := rfl

private lemma paramFenchel_prox_id {v : H₁ → H₂ → ℝ} {μ : ℝ} (hμ : 0 < μ) (u x : H₁) (y : H₂) :
    (v x y - (μ / 2) * ‖x‖ ^ 2) + (1 / (2 * (1 / μ))) * ‖x - (1 / μ) • u‖ ^ 2 =
      (v x y - ⟪u, x⟫_ℝ) + (1 / (2 * μ)) * ‖u‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, real_inner_comm x u]; field_simp; ring

end ParametricFenchelDefs

section ParametricFenchelSingle

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  {v : H₁ → H₂ → ℝ} {X : Set H₁} {μ : ℝ} {y : H₂}
  (hXne : X.Nonempty) (hXcl : IsClosed X) (hμ : 0 < μ)
  (hsc : StrongConvexOn X μ (fun x ↦ v x y)) (hcont : ContinuousOn (fun x ↦ v x y) X)

include hXne hXcl hμ hsc hcont

/-- **Existence and uniqueness of the Fenchel maximizer** for `μ`-strongly convex continuous
`v(·, y)` on nonempty closed convex `X`. -/
theorem existsUnique_isMaxOn_paramFenchel (u : H₁) :
    ∃! xStar, xStar ∈ X ∧ IsMaxOn (fun x ↦ ⟪u, x⟫_ℝ - v x y) X xStar := by
  let φ : Unit → H₁ → ℝ := fun _ x ↦ v x y - (μ / 2) * ‖x‖ ^ 2
  have hφ_c : ConvexOn ℝ X (φ ()) := strongConvexOn_iff_convex.1 hsc
  have hφ_t : ContinuousOn (φ ()) X :=
    hcont.sub ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)
  have hinv : 0 < 1 / μ := by positivity
  set xStar := paramProxSol φ X (1 / μ) () ((1 / μ) • u)
  refine ⟨xStar, ⟨paramProxSol_mem hXne hXcl hφ_c hφ_t hinv _, fun x hx ↦ ?_⟩,
    fun x' ⟨hx', hmax'⟩ ↦
      (paramProxSol_eq_of_isMinOn hXne hXcl hφ_c hφ_t hinv hx' fun x hx ↦ ?_).symm⟩
  · have hmin := isMinOn_paramProxObj hXne hXcl hφ_c hφ_t hinv ((1 / μ) • u) hx
    change φ () xStar + _ ≤ φ () x + _ at hmin; simp only [φ] at hmin
    rw [paramFenchel_prox_id hμ u xStar y, paramFenchel_prox_id hμ u x y] at hmin
    change ⟪u, x⟫_ℝ - v x y ≤ ⟪u, xStar⟫_ℝ - v xStar y; linarith
  · change φ () x' + _ ≤ φ () x + _; simp only [φ]
    rw [paramFenchel_prox_id hμ u x' y, paramFenchel_prox_id hμ u x y]
    have hm : ⟪u, x⟫_ℝ - v x y ≤ ⟪u, x'⟫_ℝ - v x' y := hmax' hx; linarith

/-- Feasibility of `paramFenchelArgmax v X u y` in `X`. -/
theorem paramFenchelArgmax_mem (u : H₁) : paramFenchelArgmax v X u y ∈ X := by
  have hex : ∃ x ∈ X, IsMaxOn (fun z ↦ ⟪u, z⟫_ℝ - v z y) X x :=
    let ⟨x, hx, _⟩ := existsUnique_isMaxOn_paramFenchel hXne hXcl hμ hsc hcont u; ⟨x, hx⟩
  rw [paramFenchelArgmax_def]; classical simp only [hex, ↓reduceDIte]; exact hex.choose_spec.1

/-- Maximality of `paramFenchelArgmax v X u y` on `X`. -/
theorem isMaxOn_paramFenchelArgmax (u : H₁) :
    IsMaxOn (fun x ↦ ⟪u, x⟫_ℝ - v x y) X (paramFenchelArgmax v X u y) := by
  have hex : ∃ x ∈ X, IsMaxOn (fun z ↦ ⟪u, z⟫_ℝ - v z y) X x :=
    let ⟨x, hx, _⟩ := existsUnique_isMaxOn_paramFenchel hXne hXcl hμ hsc hcont u; ⟨x, hx⟩
  rw [paramFenchelArgmax_def]; classical simp only [hex, ↓reduceDIte]; exact hex.choose_spec.2

/-- Any maximizer `x ∈ X` of `z ↦ ⟪u, z⟫ - v z y` equals `paramFenchelArgmax v X u y`. -/
theorem paramFenchelArgmax_eq_of_isMaxOn {u x : H₁} (hx : x ∈ X)
    (hmax : IsMaxOn (fun z ↦ ⟪u, z⟫_ℝ - v z y) X x) : paramFenchelArgmax v X u y = x := by
  obtain ⟨_, -, huniq⟩ := existsUnique_isMaxOn_paramFenchel hXne hXcl hμ hsc hcont u
  exact (huniq _ ⟨paramFenchelArgmax_mem hXne hXcl hμ hsc hcont u,
    isMaxOn_paramFenchelArgmax hXne hXcl hμ hsc hcont u⟩).trans (huniq x ⟨hx, hmax⟩).symm

/-- Exact evaluation formula `paramFenchelConj v X u y = ⟪u, x*(u, y)⟫ - v (x*(u, y)) y`. -/
theorem paramFenchelConj_eq_eval (u : H₁) :
    paramFenchelConj v X u y =
      ⟪u, paramFenchelArgmax v X u y⟫_ℝ - v (paramFenchelArgmax v X u y) y := by
  have hgreat : IsGreatest ((fun x ↦ ⟪u, x⟫_ℝ - v x y) '' X)
      (⟪u, paramFenchelArgmax v X u y⟫_ℝ - v (paramFenchelArgmax v X u y) y) :=
    ⟨⟨paramFenchelArgmax v X u y, paramFenchelArgmax_mem hXne hXcl hμ hsc hcont u, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact isMaxOn_paramFenchelArgmax hXne hXcl hμ hsc hcont u hx⟩
  rw [paramFenchelConj_def, hgreat.csSup_eq]

/-- **Quadratic gap inequality** for `paramFenchelConj`. -/
theorem sub_add_quad_le_paramFenchelConj (u : H₁) {x : H₁} (hx : x ∈ X) :
    ⟪u, x⟫_ℝ - v x y + (μ / 2) * ‖x - paramFenchelArgmax v X u y‖ ^ 2 ≤
      paramFenchelConj v X u y := by
  let φ : Unit → H₁ → ℝ := fun _ z ↦ v z y - (μ / 2) * ‖z‖ ^ 2
  have hφ_c : ConvexOn ℝ X (φ ()) := strongConvexOn_iff_convex.1 hsc
  have hφ_t : ContinuousOn (φ ()) X :=
    hcont.sub ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)
  have hinv : 0 < 1 / μ := by positivity
  have hprox_eq : paramProxSol φ X (1 / μ) () ((1 / μ) • u) = paramFenchelArgmax v X u y := by
    refine paramProxSol_eq_of_isMinOn hXne hXcl hφ_c hφ_t hinv
      (paramFenchelArgmax_mem hXne hXcl hμ hsc hcont u) fun z hz ↦ ?_
    change φ () _ + _ ≤ φ () z + _; simp only [φ]
    rw [paramFenchel_prox_id hμ u _ y, paramFenchel_prox_id hμ u z y]
    have hm : ⟪u, z⟫_ℝ - v z y ≤ _ := isMaxOn_paramFenchelArgmax hXne hXcl hμ hsc hcont u hz
    linarith
  have hq := paramMoreauEnv_add_quad_le hXne hXcl hφ_c hφ_t hinv ((1 / μ) • u) hx
  rw [paramMoreauEnv_eq_eval hXne hXcl hφ_c hφ_t hinv ((1 / μ) • u), hprox_eq] at hq
  simp only [φ] at hq
  rw [paramFenchel_prox_id hμ u _ y, paramFenchel_prox_id hμ u x y,
    show 1 / (2 * (1 / μ)) = μ / 2 by field_simp] at hq
  rw [paramFenchelConj_eq_eval hXne hXcl hμ hsc hcont u]; linarith

/-- **Fenchel–Young inequality**: for every `x ∈ X`, `⟪u, x⟫ - v x y ≤ paramFenchelConj v X u y`. -/
theorem sub_le_paramFenchelConj (u : H₁) {x : H₁} (hx : x ∈ X) :
    ⟪u, x⟫_ℝ - v x y ≤ paramFenchelConj v X u y :=
  (le_add_of_nonneg_right (by positivity)).trans
    (sub_add_quad_le_paramFenchelConj hXne hXcl hμ hsc hcont u hx)

/-- **Subgradient attainment**: if `x ∈ X` and
`HasFDerivWithinAt (fun z ↦ v z y) (innerSL ℝ u) X x`, then `paramFenchelArgmax v X u y = x`. -/
theorem paramFenchelArgmax_eq_of_hasFDerivWithinAt {u x : H₁} (hx : x ∈ X)
    (hderiv : HasFDerivWithinAt (fun z ↦ v z y) (innerSL ℝ u) X x) :
    paramFenchelArgmax v X u y = x := by
  refine paramFenchelArgmax_eq_of_isMaxOn hXne hXcl hμ hsc hcont hx fun z hz ↦ ?_
  have hle := hsc.add_add_le_of_hasFDerivWithinAt hx hz hderiv
  simp only [innerSL_apply_apply, inner_sub_right] at hle
  change ⟪u, z⟫_ℝ - v z y ≤ ⟪u, x⟫_ℝ - v x y; nlinarith [sq_nonneg ‖z - x‖]

/-- **Subgradient value equality**: `paramFenchelConj v X u y = ⟪u, x⟫ - v x y`. -/
theorem paramFenchelConj_eq_of_hasFDerivWithinAt {u x : H₁} (hx : x ∈ X)
    (hderiv : HasFDerivWithinAt (fun z ↦ v z y) (innerSL ℝ u) X x) :
    paramFenchelConj v X u y = ⟪u, x⟫_ℝ - v x y := by
  rw [paramFenchelConj_eq_eval hXne hXcl hμ hsc hcont u,
    paramFenchelArgmax_eq_of_hasFDerivWithinAt hXne hXcl hμ hsc hcont hx hderiv]

end ParametricFenchelSingle

section ParametricFenchelJoint

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Global Lipschitz continuity of `paramFenchelArgmax`**:
`‖x*(u₁, y₁) - x*(u₂, y₂)‖ ≤ (1 / μ) * ‖u₁ - u₂‖ + (L_xy / μ) * ‖y₁ - y₂‖`. -/
theorem norm_paramFenchelArgmax_sub_le {v : H₁ → H₂ → ℝ} {g_y : H₁ → H₂ → H₂} {X : Set H₁}
    {μ L_xy : ℝ} (hXne : X.Nonempty) (hXcl : IsClosed X) (hμ : 0 < μ) (hLxy_nn : 0 ≤ L_xy)
    (hsc : ∀ y : H₂, StrongConvexOn X μ (fun x ↦ v x y))
    (hcont : ∀ y : H₂, ContinuousOn (fun x ↦ v x y) X)
    (hvy : ∀ x ∈ X, ∀ y : H₂, HasFDerivAt (fun z ↦ v x z) (innerSL ℝ (g_y x y)) y)
    (hLxy : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y : H₂, ‖g_y x₁ y - g_y x₂ y‖ ≤ L_xy * ‖x₁ - x₂‖)
    (u₁ u₂ : H₁) (y₁ y₂ : H₂) :
    ‖paramFenchelArgmax v X u₁ y₁ - paramFenchelArgmax v X u₂ y₂‖ ≤
      (1 / μ) * ‖u₁ - u₂‖ + (L_xy / μ) * ‖y₁ - y₂‖ := by
  set x₁ := paramFenchelArgmax v X u₁ y₁; set x₂ := paramFenchelArgmax v X u₂ y₂
  have hx₁ := paramFenchelArgmax_mem hXne hXcl hμ (hsc y₁) (hcont y₁) u₁
  have hx₂ := paramFenchelArgmax_mem hXne hXcl hμ (hsc y₂) (hcont y₂) u₂
  have hq₁ : ⟪u₁, x₂⟫_ℝ - v x₂ y₁ + (μ / 2) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪u₁, x₁⟫_ℝ - v x₁ y₁ := by
    have := sub_add_quad_le_paramFenchelConj hXne hXcl hμ (hsc y₁) (hcont y₁) u₁ hx₂
    rwa [paramFenchelConj_eq_eval hXne hXcl hμ (hsc y₁) (hcont y₁) u₁, norm_sub_rev x₂ x₁] at this
  have hq₂ : ⟪u₂, x₁⟫_ℝ - v x₁ y₂ + (μ / 2) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪u₂, x₂⟫_ℝ - v x₂ y₂ := by
    have := sub_add_quad_le_paramFenchelConj hXne hXcl hμ (hsc y₂) (hcont y₂) u₂ hx₁
    rwa [paramFenchelConj_eq_eval hXne hXcl hμ (hsc y₂) (hcont y₂) u₂] at this
  have hinner : ⟪u₁, x₁⟫_ℝ - ⟪u₁, x₂⟫_ℝ + (⟪u₂, x₂⟫_ℝ - ⟪u₂, x₁⟫_ℝ) = ⟪u₁ - u₂, x₁ - x₂⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hmix := (le_abs_self _).trans <| abs_mixed_diff_le_of_lip_on convex_univ
    (M := L_xy * ‖x₁ - x₂‖) (fun z _ ↦ hvy x₂ hx₂ z) (fun z _ ↦ hvy x₁ hx₁ z)
    (fun z _ ↦ by rw [← norm_sub_rev x₂ x₁]; exact hLxy x₂ hx₂ x₁ hx₁ z) (mem_univ y₁) (mem_univ y₂)
  have hsq : μ * ‖x₁ - x₂‖ ^ 2 ≤ (‖u₁ - u₂‖ + L_xy * ‖y₁ - y₂‖) * ‖x₁ - x₂‖ := by
    nlinarith [hq₁, hq₂, hinner, hmix, real_inner_le_norm (u₁ - u₂) (x₁ - x₂)]
  by_cases h0 : ‖x₁ - x₂‖ = 0
  · rw [h0]; positivity
  · have hle := le_of_mul_le_mul_right (by nlinarith :
        (μ * ‖x₁ - x₂‖) * ‖x₁ - x₂‖ ≤ (‖u₁ - u₂‖ + L_xy * ‖y₁ - y₂‖) * ‖x₁ - x₂‖)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    linarith [(le_div_iff₀' hμ).2 hle,
      show (‖u₁ - u₂‖ + L_xy * ‖y₁ - y₂‖) / μ =
        (1 / μ) * ‖u₁ - u₂‖ + (L_xy / μ) * ‖y₁ - y₂‖ by ring]

/-- **Global Fréchet differentiability of `paramFenchelConj`**: at every `p : WithLp 2 (H₁ × H₂)`,
`q ↦ paramFenchelConj v X q.fst q.snd` has exact Fréchet derivative
`(du, dy) ↦ ⟪x*(p), du⟫ + ⟪-g_y (x*(p)) p.snd, dy⟫`. -/
theorem hasFDerivAt_paramFenchelConj {v : H₁ → H₂ → ℝ} {g_y : H₁ → H₂ → H₂} {X : Set H₁}
    {μ L_xy L_yy : ℝ} (hXne : X.Nonempty) (hXcl : IsClosed X) (hμ : 0 < μ)
    (hsc : ∀ y : H₂, StrongConvexOn X μ (fun x ↦ v x y))
    (hcont : ∀ y : H₂, ContinuousOn (fun x ↦ v x y) X)
    (hvy : ∀ x ∈ X, ∀ y : H₂, HasFDerivAt (fun z ↦ v x z) (innerSL ℝ (g_y x y)) y)
    (hLxy : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y : H₂, ‖g_y x₁ y - g_y x₂ y‖ ≤ L_xy * ‖x₁ - x₂‖)
    (hLyy : ∀ x ∈ X, ∀ y₁ y₂ : H₂, ‖g_y x y₁ - g_y x y₂‖ ≤ L_yy * ‖y₁ - y₂‖)
    (p : WithLp 2 (H₁ × H₂)) :
    HasFDerivAt
      (fun q : WithLp 2 (H₁ × H₂) ↦ paramFenchelConj v X q.fst q.snd)
      (innerSL ℝ (WithLp.toLp 2
        (paramFenchelArgmax v X p.fst p.snd,
          -g_y (paramFenchelArgmax v X p.fst p.snd) p.snd))) p := by
  let Lxy := max L_xy 0; let Lyy := max L_yy 0
  have hLxy_nn : 0 ≤ Lxy := le_max_right _ _; have hLyy_nn : 0 ≤ Lyy := le_max_right _ _
  have hLxy' : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y : H₂, ‖g_y x₁ y - g_y x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ y ↦
      (hLxy x₁ hx₁ x₂ hx₂ y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hLyy' : ∀ x ∈ X, ∀ y₁ y₂ : H₂, ‖g_y x y₁ - g_y x y₂‖ ≤ Lyy * ‖y₁ - y₂‖ :=
    fun x hx y₁ y₂ ↦
      (hLyy x hx y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set u := p.fst; set y := p.snd; set xStar := paramFenchelArgmax v X u y
  have hxStar := paramFenchelArgmax_mem hXne hXcl hμ (hsc y) (hcont y) u
  set C : ℝ := Lyy / 2 + (1 + Lxy) * ((1 + Lxy) / μ) + 1
  rw [← hasFDerivWithinAt_univ]
  refine hasFDerivWithinAt_of_quad_err (C := C) (by positivity) fun q _ ↦ ?_
  set du := q.fst - u; set dy := q.snd - y
  have hdu_le : ‖du‖ ≤ ‖q - p‖ := norm_fst_le_prodLp (q - p)
  have hdy_le : ‖dy‖ ≤ ‖q - p‖ := norm_snd_le_prodLp (q - p)
  have hdy2 : ‖dy‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by nlinarith [norm_nonneg dy]
  have hLyy_dy2 : (Lyy / 2) * ‖dy‖ ^ 2 ≤ (Lyy / 2) * ‖q - p‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdy2 (by positivity)
  have hlin : (innerSL ℝ (WithLp.toLp 2 (xStar, -g_y xStar y))) (q - p) =
      ⟪xStar, du⟫_ℝ - ⟪g_y xStar y, dy⟫_ℝ := by
    simp [innerSL_apply_apply, WithLp.prod_inner_apply, du, dy, u, y, inner_neg_left,
      sub_eq_add_neg]
  rw [hlin]
  have hlow_c : ⟪q.fst, xStar⟫_ℝ - v xStar q.snd ≤ paramFenchelConj v X q.fst q.snd :=
    sub_le_paramFenchelConj hXne hXcl hμ (hsc q.snd) (hcont q.snd) q.fst hxStar
  have he_p : paramFenchelConj v X u y = ⟪u, xStar⟫_ℝ - v xStar y :=
    paramFenchelConj_eq_eval hXne hXcl hμ (hsc y) (hcont y) u
  have hsm_lo : v xStar q.snd - v xStar y - ⟪g_y xStar y, dy⟫_ℝ ≤ (Lyy / 2) * ‖dy‖ ^ 2 :=
    (abs_le.1 (abs_sub_sub_inner_le_of_lip_on convex_univ
      (fun z _ ↦ hvy xStar hxStar z) (fun y₁ _ y₂ _ ↦ hLyy' xStar hxStar y₁ y₂)
      (mem_univ y) (mem_univ q.snd))).2
  have hlower : -(C * ‖q - p‖ ^ 2) ≤ paramFenchelConj v X q.fst q.snd - paramFenchelConj v X u y -
      (⟪xStar, du⟫_ℝ - ⟪g_y xStar y, dy⟫_ℝ) := by
    have hu : ⟪q.fst, xStar⟫_ℝ - ⟪u, xStar⟫_ℝ = ⟪xStar, du⟫_ℝ := by
      rw [← inner_sub_left, real_inner_comm]
    have hC1 : (Lyy / 2) * ‖q - p‖ ^ 2 ≤ C * ‖q - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by
        dsimp only [C]; linarith [show 0 ≤ (1 + Lxy) * ((1 + Lxy) / μ) + 1 by positivity])
        (sq_nonneg _)
    linarith [hlow_c, he_p, hsm_lo, hu, hLyy_dy2, hC1]
  set x' := paramFenchelArgmax v X q.fst q.snd
  have hx' := paramFenchelArgmax_mem hXne hXcl hμ (hsc q.snd) (hcont q.snd) q.fst
  have hup_c : ⟪u, x'⟫_ℝ - v x' y ≤ paramFenchelConj v X u y :=
    sub_le_paramFenchelConj hXne hXcl hμ (hsc y) (hcont y) u hx'
  have he_q : paramFenchelConj v X q.fst q.snd = ⟪q.fst, x'⟫_ℝ - v x' q.snd :=
    paramFenchelConj_eq_eval hXne hXcl hμ (hsc q.snd) (hcont q.snd) q.fst
  have hsm_up : -((Lyy / 2) * ‖dy‖ ^ 2) ≤ v x' q.snd - v x' y - ⟪g_y x' y, dy⟫_ℝ :=
    (abs_le.1 (abs_sub_sub_inner_le_of_lip_on convex_univ
      (fun z _ ↦ hvy x' hx' z) (fun y₁ _ y₂ _ ↦ hLyy' x' hx' y₁ y₂)
      (mem_univ y) (mem_univ q.snd))).1
  have hx_le : ‖x' - xStar‖ ≤ ((1 + Lxy) / μ) * ‖q - p‖ := by
    have h1 : ‖x' - xStar‖ ≤ (1 / μ) * ‖q.fst - p.fst‖ + (Lxy / μ) * ‖q.snd - p.snd‖ :=
      norm_paramFenchelArgmax_sub_le hXne hXcl hμ hLxy_nn hsc hcont hvy hLxy' q.fst u q.snd y
    have h2 := norm_prodLp_comb_le (by positivity : 0 ≤ 1 / μ) (by positivity : 0 ≤ Lxy / μ) q p
    have hsum : (1 / μ + Lxy / μ) * ‖q - p‖ = ((1 + Lxy) / μ) * ‖q - p‖ := by ring
    linarith
  have hupper : paramFenchelConj v X q.fst q.snd - paramFenchelConj v X u y -
      (⟪xStar, du⟫_ℝ - ⟪g_y xStar y, dy⟫_ℝ) ≤ C * ‖q - p‖ ^ 2 := by
    have hu : ⟪q.fst, x'⟫_ℝ - ⟪u, x'⟫_ℝ = ⟪xStar, du⟫_ℝ + ⟪x' - xStar, du⟫_ℝ := by
      rw [← inner_sub_left, show q.fst - u = du from rfl, real_inner_comm x' du, ← inner_add_left,
        add_sub_cancel]
    have hg : ⟪g_y x' y, dy⟫_ℝ = ⟪g_y xStar y, dy⟫_ℝ + ⟪g_y x' y - g_y xStar y, dy⟫_ℝ := by
      rw [inner_sub_left]; ring
    have h1 : ⟪x' - xStar, du⟫_ℝ ≤ ‖x' - xStar‖ * ‖du‖ := real_inner_le_norm _ _
    have h2 : -(Lxy * (‖x' - xStar‖ * ‖dy‖)) ≤ ⟪g_y x' y - g_y xStar y, dy⟫_ℝ := by
      have ha := (abs_le.1 (abs_real_inner_le_norm (g_y x' y - g_y xStar y) dy)).1
      have hb := mul_le_mul_of_nonneg_right (hLxy' x' hx' xStar hxStar y) (norm_nonneg dy)
      linarith [ha, hb, show Lxy * (‖x' - xStar‖ * ‖dy‖) = Lxy * ‖x' - xStar‖ * ‖dy‖ by ring]
    have hp1 : ‖x' - xStar‖ * ‖du‖ ≤ ((1 + Lxy) / μ) * ‖q - p‖ ^ 2 := by
      have := mul_le_mul hx_le hdu_le (norm_nonneg _) (by positivity)
      linarith [this, show ((1 + Lxy) / μ) * ‖q - p‖ * ‖q - p‖ =
        ((1 + Lxy) / μ) * ‖q - p‖ ^ 2 by ring]
    have hp2 : Lxy * (‖x' - xStar‖ * ‖dy‖) ≤ Lxy * (((1 + Lxy) / μ) * ‖q - p‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul hx_le hdy_le (norm_nonneg _) (by positivity)) hLxy_nn
      linarith [this, show ((1 + Lxy) / μ) * ‖q - p‖ * ‖q - p‖ =
        ((1 + Lxy) / μ) * ‖q - p‖ ^ 2 by ring]
    have hC2 : (Lyy / 2 + (1 + Lxy) * ((1 + Lxy) / μ)) * ‖q - p‖ ^ 2 ≤ C * ‖q - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg _)
    linarith [hup_c, he_q, hsm_up, hu, hg, h1, h2, hp1, hp2, hLyy_dy2, hC2,
      show ((1 + Lxy) / μ) * ‖q - p‖ ^ 2 + Lxy * (((1 + Lxy) / μ) * ‖q - p‖ ^ 2) =
        ((1 + Lxy) * ((1 + Lxy) / μ)) * ‖q - p‖ ^ 2 by ring]
  exact abs_le.2 ⟨hlower, hupper⟩

/-- Global continuity of the gradient `(u, y) ↦ (x*(u, y), -g_y (x*(u, y)) y)` of
`paramFenchelConj`. -/
theorem continuous_paramFenchelConj_grad {v : H₁ → H₂ → ℝ} {g_y : H₁ → H₂ → H₂} {X : Set H₁}
    {μ L_xy L_yy : ℝ} (hXne : X.Nonempty) (hXcl : IsClosed X) (hμ : 0 < μ)
    (hsc : ∀ y : H₂, StrongConvexOn X μ (fun x ↦ v x y))
    (hcont : ∀ y : H₂, ContinuousOn (fun x ↦ v x y) X)
    (hvy : ∀ x ∈ X, ∀ y : H₂, HasFDerivAt (fun z ↦ v x z) (innerSL ℝ (g_y x y)) y)
    (hLxy : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y : H₂, ‖g_y x₁ y - g_y x₂ y‖ ≤ L_xy * ‖x₁ - x₂‖)
    (hLyy : ∀ x ∈ X, ∀ y₁ y₂ : H₂, ‖g_y x y₁ - g_y x y₂‖ ≤ L_yy * ‖y₁ - y₂‖) :
    Continuous (fun p : WithLp 2 (H₁ × H₂) ↦ WithLp.toLp 2
      (paramFenchelArgmax v X p.fst p.snd, -g_y (paramFenchelArgmax v X p.fst p.snd) p.snd)) := by
  let Lxy := max L_xy 0; let Lyy := max L_yy 0
  have hLxy' : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y : H₂, ‖g_y x₁ y - g_y x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ y ↦
      (hLxy x₁ hx₁ x₂ hx₂ y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hLyy' : ∀ x ∈ X, ∀ y₁ y₂ : H₂, ‖g_y x y₁ - g_y x y₂‖ ≤ Lyy * ‖y₁ - y₂‖ :=
    fun x hx y₁ y₂ ↦
      (hLyy x hx y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hfst : Continuous (fun p : WithLp 2 (H₁ × H₂) ↦ paramFenchelArgmax v X p.fst p.snd) := by
    rw [← continuousOn_univ]
    refine continuousOn_of_lip (K := (1 + Lxy) / μ + 1) (by positivity) fun q _ p _ ↦ ?_
    have h1 : ‖paramFenchelArgmax v X q.fst q.snd - paramFenchelArgmax v X p.fst p.snd‖ ≤
        (1 / μ) * ‖q.fst - p.fst‖ + (Lxy / μ) * ‖q.snd - p.snd‖ :=
      norm_paramFenchelArgmax_sub_le hXne hXcl hμ (le_max_right _ _) hsc hcont hvy
        hLxy' q.fst p.fst q.snd p.snd
    have h2 := norm_prodLp_comb_le (by positivity : 0 ≤ 1 / μ) (by positivity : 0 ≤ Lxy / μ) q p
    have hsum : (1 / μ + Lxy / μ) * ‖q - p‖ = ((1 + Lxy) / μ) * ‖q - p‖ := by ring
    linarith [norm_nonneg (q - p)]
  have hsnd : Continuous (fun p : WithLp 2 (H₁ × H₂) ↦
      -g_y (paramFenchelArgmax v X p.fst p.snd) p.snd) := by
    refine Continuous.neg ?_; rw [← continuousOn_univ]
    refine continuousOn_of_lip (K := Lxy * ((1 + Lxy) / μ) + Lyy + 1) (by positivity)
      fun q _ p _ ↦ ?_
    have hxq := paramFenchelArgmax_mem hXne hXcl hμ (hsc q.snd) (hcont q.snd) q.fst
    have hxp := paramFenchelArgmax_mem hXne hXcl hμ (hsc p.snd) (hcont p.snd) p.fst
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (g_y (paramFenchelArgmax v X q.fst q.snd) q.snd)
      (g_y (paramFenchelArgmax v X p.fst p.snd) q.snd)
      (g_y (paramFenchelArgmax v X p.fst p.snd) p.snd)
    have h1 := hLxy' _ hxq _ hxp q.snd; have h2 := hLyy' _ hxp q.snd p.snd
    have hdy : ‖q.snd - p.snd‖ ≤ ‖q - p‖ := norm_snd_le_prodLp (q - p)
    have hx_le : ‖paramFenchelArgmax v X q.fst q.snd - paramFenchelArgmax v X p.fst p.snd‖ ≤
        ((1 + Lxy) / μ) * ‖q - p‖ := by
      have ha : ‖paramFenchelArgmax v X q.fst q.snd - paramFenchelArgmax v X p.fst p.snd‖ ≤
          (1 / μ) * ‖q.fst - p.fst‖ + (Lxy / μ) * ‖q.snd - p.snd‖ :=
        norm_paramFenchelArgmax_sub_le hXne hXcl hμ (le_max_right _ _) hsc hcont hvy
          hLxy' q.fst p.fst q.snd p.snd
      have hb := norm_prodLp_comb_le (by positivity : 0 ≤ 1 / μ) (by positivity : 0 ≤ Lxy / μ) q p
      have hsum : (1 / μ + Lxy / μ) * ‖q - p‖ = ((1 + Lxy) / μ) * ‖q - p‖ := by ring
      linarith
    linarith [htri, h1, h2, mul_le_mul_of_nonneg_left hx_le (le_max_right L_xy 0),
      mul_le_mul_of_nonneg_left hdy (le_max_right L_yy 0), norm_nonneg (q - p)]
  exact (WithLp.prod_continuous_toLp 2 H₁ H₂).comp (hfst.prodMk hsnd)

end ParametricFenchelJoint

/-! ### Section 5: Sharpness and Non-Vacuity Examples -/

section Sharpness

/-- Sharpness example on `ℝ × ℝ`: `(x, y) ↦ x * |y|` is `(1, 1)`-weakly convex on
`[0, ∞) × ℝ`, yet fails `(0, 0)`-weak convexity (joint convexity). -/
theorem exists_bivariateWeaklyConvex_and_not :
    IsBivariateWeaklyConvexOn 1 1 (Set.Ici (0 : ℝ)) Set.univ (fun p : ℝ × ℝ ↦ p.1 * |p.2|) ∧
      ¬ IsBivariateWeaklyConvexOn 0 0 (Set.Ici (0 : ℝ)) Set.univ (fun p : ℝ × ℝ ↦ p.1 * |p.2|) := by
  refine ⟨isBivariateWeaklyConvexOn_mul_of_convexOn_lipschitz (L_P := 1) convexOn_univ_norm
    (fun y₁ _ y₂ _ ↦ by simpa using abs_abs_sub_abs_le y₁ y₂) zero_le_one zero_le_one
    (by norm_num), fun h0 ↦ ?_⟩
  have hsec := (isBivariateWeaklyConvexOn_iff_secant.1 h0).2
  specialize hsec (2 : ℝ) (by norm_num) (0 : ℝ) trivial (0 : ℝ) (by norm_num) (2 : ℝ) trivial
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hsec

example (x y : ℝ) :
    paramProxSol (fun a b : ℝ ↦ (1 / 2) * b ^ 2 + a * b) Set.univ 1 x y = (y - x) / 2 ∧
      paramMoreauEnv (fun a b : ℝ ↦ (1 / 2) * b ^ 2 + a * b) Set.univ 1 x y =
        (y ^ 2 + 2 * x * y - x ^ 2) / 4 := by
  have hconv : ConvexOn ℝ Set.univ (fun b : ℝ ↦ (1 / 2) * b ^ 2 + x * b) := by
    have h1 := (convexOn_norm_sq (E := ℝ) convex_univ).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : ConvexOn ℝ Set.univ (fun b : ℝ ↦ x * b) :=
      ⟨convex_univ, fun a _ b _ s t _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
    convert h1.add h2 using 1; ext b; simp [Pi.add_apply, Real.norm_eq_abs, sq_abs]
  have hprox : paramProxSol (fun a b : ℝ ↦ (1 / 2) * b ^ 2 + a * b) Set.univ 1 x y =
      (y - x) / 2 := by
    refine paramProxSol_eq_of_isMinOn ⟨0, trivial⟩ isClosed_univ hconv
      (by fun_prop) zero_lt_one trivial fun θ _ ↦ ?_
    change (1 / 2) * ((y - x) / 2) ^ 2 + x * ((y - x) / 2) +
      (1 / (2 * 1)) * ‖(y - x) / 2 - y‖ ^ 2 ≤ _
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (θ - (y - x) / 2)]
  refine ⟨hprox, ?_⟩
  rw [paramMoreauEnv_eq_eval ⟨0, trivial⟩ isClosed_univ hconv (by fun_prop) zero_lt_one y,
    hprox, Real.norm_eq_abs, sq_abs]; ring

example (u y : ℝ) :
    paramFenchelArgmax (fun a b : ℝ ↦ (1 / 2) * a ^ 2 + a * b) Set.univ u y = u - y ∧
      paramFenchelConj (fun a b : ℝ ↦ (1 / 2) * a ^ 2 + a * b) Set.univ u y =
        (1 / 2) * (u - y) ^ 2 := by
  have hsc : StrongConvexOn Set.univ 1 (fun a : ℝ ↦ (1 / 2) * a ^ 2 + a * y) := by
    rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun a _ b _ s t _ _ _ ↦ ?_⟩
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]; linarith
  have harg : paramFenchelArgmax (fun a b : ℝ ↦ (1 / 2) * a ^ 2 + a * b) Set.univ u y = u - y := by
    refine paramFenchelArgmax_eq_of_isMaxOn (H₂ := ℝ) ⟨0, trivial⟩ isClosed_univ zero_lt_one
      hsc (by fun_prop) trivial fun x _ ↦ ?_
    change ⟪u, x⟫_ℝ - ((1 / 2) * x ^ 2 + x * y) ≤
      ⟪u, u - y⟫_ℝ - ((1 / 2) * (u - y) ^ 2 + (u - y) * y)
    simp only [RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (x - (u - y))]
  refine ⟨harg, ?_⟩
  rw [paramFenchelConj_eq_eval (H₂ := ℝ) ⟨0, trivial⟩ isClosed_univ zero_lt_one
    hsc (by fun_prop) u, harg]
  simp only [RCLike.inner_apply, conj_trivial]; ring

end Sharpness

end PaperLib.Optimization.Bilevel
