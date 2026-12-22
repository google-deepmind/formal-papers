/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Geometry.Euclidean.MedialAxis

import PaperLib.Analysis.Variational.BrezisChainRule
import PaperLib.Analysis.Variational.InfimalConvolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.GradientFlow.MoreauYosida.Derivative

/-!
# Moreau Envelope Parameter Calculus, Nested Envelopes, and Tikhonov Regularization

On a real Hilbert space `H` (without finite-dimensionality restrictions), let `φ : H → EReal` be
proper, lower semicontinuous, and have convex real epigraph `{p : H × ℝ | φ p.1 ≤ p.2}`. This
module establishes the parameter sensitivity, nested semigroup composition, joint space-parameter
Fréchet differentiability, minimal-norm minimizer projection geometry, and quadratic Tikhonov
regularization of the Moreau–Yosida envelope `TauCeti.moreauEnvelope` and proximal operator
`TauCeti.proximalMap`:

1. **Resolvent parameter sensitivity and joint continuity**:
   `‖prox_{λ φ}(x) - prox_{μ φ}(x)‖ ≤ |λ - μ| ‖λ⁻¹ (x - prox_{λ φ}(x))‖`, pointwise parameter
   continuity on `(0, +∞)`, local Lipschitz continuity on compact intervals `[a, b] ⊆ (0, +∞)`,
   and
   joint continuity of `(r, x) ↦ prox_{r φ}(x)` on `{p : ℝ × H | 0 < p.1}`.
2. **Nested Moreau envelopes, proximal composition, and minimizer invariance**:
   `e_μ (e_λ φ) = e_{λ + μ} φ`, the convex-combination resolvent identity
   `prox_{μ (e_λ φ)}(x) = (λ / (λ + μ)) x + (μ / (λ + μ)) prox_{(λ + μ) φ}(x)`, preservation of
   global minimizers `IsMinOn (moreauEnvelope φ τ) univ x ↔ IsMinOn φ univ x`, and infimum
   preservation `(⨅ x, ((moreauEnvelope φ τ x : ℝ) : EReal)) = ⨅ x, φ x`.
3. **Parameter derivative and joint `(τ, x)` Fréchet differentiability**:
   `∂_r (e_r φ(x)) = -‖r⁻¹ (x - prox_{r φ}(x))‖² / 2`, joint Fréchet differentiability of
   `(r, x) ↦ e_r φ(x)` on `(0, +∞) × H` with derivative
   `(h_τ, h_x) ↦ -(‖g₀‖² / 2) h_τ + ⟪g₀, h_x⟫`, and the one-dimensional chain rule along curves
   `t ↦ (λ(t), x(t))`.
4. **Minimal-norm minimizers and quadratic Tikhonov perturbation**:
   projection `Metric.nearestPointProj {x : H | IsMinOn φ univ x} 0` onto the closed convex
   minimizer locus, together with the Tikhonov-perturbed envelope
   `moreauTikhonov φ λ ε x = moreauEnvelope φ λ x + (ε / 2) ‖x‖²` (`0 < λ`, `0 < ε`), its strong
   convexity gradient lower bound, first-order optimality characterization, and closed-form unique
   minimizer `(λ * ε + 1)⁻¹ • proximalMap φ (λ + ε⁻¹) 0`.
5. **Concrete witnesses and sharpness**:
   explicit evaluation on the quadratic energy `y ↦ ‖y‖² / 2` verifying exact equality in the
   resolvent sensitivity estimate, nested composition, parameter derivative, and Tikhonov
   minimizer
   formula, paired with sharpness witnesses for `r = 0` parameter non-differentiability and
   nonconvex proximal non-uniqueness.

## Main declarations

* `Optimization.norm_proximalMap_sub_proximalMap_le`,
  `Optimization.continuousAt_proximalMap_param`,
  `Optimization.lipschitzOnWith_proximalMap_param_Icc`,
  `Optimization.continuousOn_proximalMap_uncurry`.
* `Optimization.isProper_coe_moreauEnvelope`, `Optimization.convex_epigraph_coe_moreauEnvelope`,
  `Optimization.lowerSemicontinuous_coe_moreauEnvelope`,
  `Optimization.moreauEnvelope_moreauEnvelope`,
  `Optimization.proximalMap_moreauEnvelope`, `Optimization.isMinOn_moreauEnvelope_iff`,
  `Optimization.coe_iInf_moreauEnvelope_eq_iInf`.
* `Optimization.hasDerivAt_moreauEnvelope_param`,
  `Optimization.hasDerivAt_moreauEnvelope_comp_param`,
  `Optimization.hasFDerivAt_moreauEnvelope_prod`, `Optimization.hasDerivAt_moreauEnvelope_comp`.
* `Optimization.nearestPointProj_setOf_isMinOn_mem`,
  `Optimization.norm_nearestPointProj_setOf_isMinOn_le`,
  `Optimization.inner_sub_zero_sub_le_zero_of_isMinOn`.
* `Optimization.moreauTikhonov`, `Optimization.hasGradientAt_moreauTikhonov`,
  `Optimization.gradient_moreauTikhonov`,
  `Optimization.strong_convexity_moreauEnvelope_add_half_norm_sq`,
  `Optimization.isMinOn_moreauTikhonov_iff_gradient_eq_zero`,
  `Optimization.isMinOn_moreauTikhonov_smul_proximalMap`,
  `Optimization.existsUnique_isMinOn_moreauEnvelope_add_half_norm_sq`.
* `Optimization.moreauCalculus_half_norm_sq_witness`,
  `Optimization.not_differentiableAt_moreauEnvelope_param_zero_half_norm_sq`,
  `Optimization.exists_nonconvex_moreauYosidaResolvent_pair`.

## References

* Mikhail Karapetyants, *A fast continuous time approach for non-smooth convex optimization
  using Tikhonov regularization technique*, arXiv:2303.09980 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Optimization

/-! ### 1. Resolvent parameter sensitivity and joint continuity -/

section ParameterSensitivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-- **Resolvent parameter sensitivity.** For proper, lower semicontinuous `φ : H → EReal` with
convex real epigraph on a Hilbert space `H` and positive parameters `0 < lam`, `0 < mu`,
`‖proximalMap φ lam x - proximalMap φ mu x‖ ≤
  |(lam : ℝ) - mu| * ‖(lam : ℝ)⁻¹ • (x - proximalMap φ lam x)‖`. -/
theorem norm_proximalMap_sub_proximalMap_le (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam mu : ℝ≥0} (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    ‖proximalMap φ lam x - proximalMap φ mu x‖ ≤
      |(lam : ℝ) - mu| * ‖(lam : ℝ)⁻¹ • (x - proximalMap φ lam x)‖ := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hmu' : (0 : ℝ) < mu := NNReal.coe_pos.2 hmu
  set p_lam := proximalMap φ lam x
  set p_mu := proximalMap φ mu x
  set g_lam := (lam : ℝ)⁻¹ • (x - p_lam)
  set g_mu := (mu : ℝ)⁻¹ • (x - p_mu)
  have hmono := apply_le_apply_of_mem_subdifferential (innerₗ H)
    (smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hmu x)
    (smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hlam x)
  simp only [innerₗ_apply_apply] at hmono
  have hrel : (mu : ℝ) • (g_lam - g_mu) = ((mu : ℝ) - lam) • g_lam - (p_lam - p_mu) := by
    calc (mu : ℝ) • (g_lam - g_mu)
        = (mu : ℝ) • g_lam - (x - p_mu) := by rw [smul_sub, smul_inv_smul₀ hmu'.ne' (x - p_mu)]
      _ = ((mu : ℝ) - lam) • g_lam + (lam : ℝ) • g_lam - (x - p_mu) := by
          rw [sub_smul, sub_add_cancel]
      _ = ((mu : ℝ) - lam) • g_lam - (p_lam - p_mu) := by
          rw [smul_inv_smul₀ hlam'.ne' (x - p_lam)]; abel
  have h0 : 0 ≤ ⟪p_lam - p_mu, (mu : ℝ) • (g_lam - g_mu)⟫ := by
    rw [real_inner_smul_right, inner_sub_right]
    exact mul_nonneg hmu'.le (sub_nonneg.2 hmono)
  rw [hrel, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right] at h0
  have hsq : ‖p_lam - p_mu‖ ^ 2 ≤ (|(lam : ℝ) - mu| * ‖g_lam‖) * ‖p_lam - p_mu‖ :=
    calc ‖p_lam - p_mu‖ ^ 2
        ≤ ((mu : ℝ) - lam) * ⟪p_lam - p_mu, g_lam⟫ := by linarith
      _ ≤ |(mu : ℝ) - lam| * |⟪p_lam - p_mu, g_lam⟫| := by
          simpa only [abs_mul] using le_abs_self (((mu : ℝ) - lam) * ⟪p_lam - p_mu, g_lam⟫)
      _ ≤ |(mu : ℝ) - lam| * (‖p_lam - p_mu‖ * ‖g_lam‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = (|(lam : ℝ) - mu| * ‖g_lam‖) * ‖p_lam - p_mu‖ := by rw [abs_sub_comm]; ring
  rcases eq_or_lt_of_le (norm_nonneg (p_lam - p_mu)) with hzero | hpos
  · rw [← hzero]; positivity
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hpos

/-- Pointwise continuity of the proximal map `s ↦ proximalMap φ s.toNNReal x` at any positive
parameter `0 < r`. -/
theorem continuousAt_proximalMap_param (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (x : H) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun s : ℝ ↦ proximalMap φ s.toNNReal x) r := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hr_nn : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  set C := ‖r⁻¹ • (x - proximalMap φ r.toNNReal x)‖
  have hC : 0 ≤ C := norm_nonneg _
  refine ⟨min (r / 2) (ε / (C + 1)), lt_min (half_pos hr) (div_pos hε (by positivity)),
    fun {s} hs ↦ ?_⟩
  have hsr_lt1 : |s - r| < r / 2 := (Real.dist_eq s r ▸ hs).trans_le (min_le_left _ _)
  have hsr_lt2 : |s - r| < ε / (C + 1) := (Real.dist_eq s r ▸ hs).trans_le (min_le_right _ _)
  have hs_pos : 0 < s := by linarith [(abs_lt.1 hsr_lt1).1]
  have hbound := norm_proximalMap_sub_proximalMap_le hφ hconv hlsc hr_nn
    (Real.toNNReal_pos.2 hs_pos) x
  rw [Real.coe_toNNReal r hr.le, Real.coe_toNNReal s hs_pos.le, abs_sub_comm] at hbound
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖proximalMap φ r.toNNReal x - proximalMap φ s.toNNReal x‖
      ≤ |s - r| * C := hbound
    _ ≤ |s - r| * (C + 1) := by gcongr; linarith
    _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hsr_lt2 (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- On every compact positive parameter interval `[a, b]` (`0 < a`, `a ≤ b`), the parameter map
`s ↦ proximalMap φ s.toNNReal x` is Lipschitz. -/
theorem lipschitzOnWith_proximalMap_param_Icc (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (x : H) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun s : ℝ ↦ proximalMap φ s.toNNReal x) (Icc a b) := by
  have ha_nn : 0 < a.toNNReal := Real.toNNReal_pos.2 ha
  have hb_pos : 0 < b := ha.trans_le hab
  set K_real := (b / a ^ 2) * ‖x - proximalMap φ a.toNNReal x‖
  have hK_nonneg : 0 ≤ K_real := by positivity
  refine ⟨K_real.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  rw [Real.coe_toNNReal K_real hK_nonneg, dist_eq_norm, Real.dist_eq]
  have hs_pos : 0 < s := ha.trans_le hs.1
  have ht_pos : 0 < t := ha.trans_le ht.1
  have h_sa := norm_proximalMap_sub_proximalMap_le hφ hconv hlsc ha_nn
    (Real.toNNReal_pos.2 hs_pos) x
  rw [Real.coe_toNNReal a ha.le, Real.coe_toNNReal s hs_pos.le, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 ha.le), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hs.1)] at h_sa
  have h_xs : ‖x - proximalMap φ s.toNNReal x‖ ≤ (s / a) * ‖x - proximalMap φ a.toNNReal x‖ :=
    calc ‖x - proximalMap φ s.toNNReal x‖
        = ‖(x - proximalMap φ a.toNNReal x) +
            (proximalMap φ a.toNNReal x - proximalMap φ s.toNNReal x)‖ := by congr 1; abel
      _ ≤ ‖x - proximalMap φ a.toNNReal x‖ +
            ‖proximalMap φ a.toNNReal x - proximalMap φ s.toNNReal x‖ := norm_add_le _ _
      _ ≤ ‖x - proximalMap φ a.toNNReal x‖ +
            (s - a) * (a⁻¹ * ‖x - proximalMap φ a.toNNReal x‖) := by gcongr
      _ = (s / a) * ‖x - proximalMap φ a.toNNReal x‖ := by field_simp; ring
  have h_gs : ‖s⁻¹ • (x - proximalMap φ s.toNNReal x)‖ ≤ K_real := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le)]
    calc s⁻¹ * ‖x - proximalMap φ s.toNNReal x‖
        ≤ s⁻¹ * ((s / a) * ‖x - proximalMap φ a.toNNReal x‖) := by gcongr
      _ = a⁻¹ * ‖x - proximalMap φ a.toNNReal x‖ := by field_simp
      _ ≤ (b / a ^ 2) * ‖x - proximalMap φ a.toNNReal x‖ := by
          gcongr
          rw [inv_eq_one_div, div_le_div_iff₀ ha (sq_pos_of_pos ha)]
          nlinarith
  have h_st := norm_proximalMap_sub_proximalMap_le hφ hconv hlsc
    (Real.toNNReal_pos.2 hs_pos) (Real.toNNReal_pos.2 ht_pos) x
  rw [Real.coe_toNNReal s hs_pos.le, Real.coe_toNNReal t ht_pos.le] at h_st
  calc ‖proximalMap φ s.toNNReal x - proximalMap φ t.toNNReal x‖
      ≤ |s - t| * ‖s⁻¹ • (x - proximalMap φ s.toNNReal x)‖ := h_st
    _ ≤ |s - t| * K_real := mul_le_mul_of_nonneg_left h_gs (abs_nonneg _)
    _ = K_real * |s - t| := mul_comm _ _

/-- Joint continuity of `(p.1, p.2) ↦ proximalMap φ p.1.toNNReal p.2` on `{p : ℝ × H | 0 <
p.1}`. -/
theorem continuousOn_proximalMap_uncurry (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    ContinuousOn (fun p : ℝ × H ↦ proximalMap φ p.1.toNNReal p.2) {p : ℝ × H | 0 < p.1} := by
  rw [(isOpen_lt continuous_const continuous_fst).continuousOn_iff]
  rintro ⟨r, x⟩ (hr : 0 < r)
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.1 (continuousAt_proximalMap_param hφ hconv hlsc x hr) (ε / 2)
      (half_pos hε)
  set δ := min (r / 2) (min δ₁ (ε / 2))
  refine ⟨δ, lt_min (half_pos hr) (lt_min hδ₁_pos (half_pos hε)), fun {q} hq ↦ ?_⟩
  have hdist_prod : dist q (r, x) = max (dist q.1 r) (dist q.2 x) := Prod.dist_eq
  have hq1 : dist q.1 r < δ := (le_max_left (dist q.1 r) (dist q.2 x)).trans_lt (hdist_prod ▸ hq)
  have hq2 : dist q.2 x < δ := (le_max_right (dist q.1 r) (dist q.2 x)).trans_lt (hdist_prod ▸ hq)
  have hq1_pos : 0 < q.1 := by
    have habs : |q.1 - r| < r / 2 := (Real.dist_eq q.1 r ▸ hq1).trans_le (min_le_left _ _)
    linarith [(abs_lt.1 habs).1]
  have hlip := (lipschitzWith_proximalMap hφ hconv hlsc (Real.toNNReal_pos.2 hq1_pos)).dist_le_mul
    q.2 x
  simp only [NNReal.coe_one, one_mul] at hlip
  calc dist (proximalMap φ q.1.toNNReal q.2) (proximalMap φ r.toNNReal x)
      ≤ dist (proximalMap φ q.1.toNNReal q.2) (proximalMap φ q.1.toNNReal x) +
          dist (proximalMap φ q.1.toNNReal x) (proximalMap φ r.toNNReal x) := dist_triangle _ _ _
    _ ≤ dist q.2 x + dist (proximalMap φ q.1.toNNReal x) (proximalMap φ r.toNNReal x) := by gcongr
    _ < ε / 2 + ε / 2 := add_lt_add
        (hq2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        (hδ₁ (hq1.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    _ = ε := add_halves ε

end ParameterSensitivity

/-! ### 2. Nested Moreau envelope, proximal composition, and minimizer invariance -/

section ProperMoreauEnvelope

variable {H : Type*} [NormedAddCommGroup H] [Nonempty H]

/-- Coercing `moreauEnvelope φ lam` into `EReal` yields a proper functional. -/
theorem isProper_coe_moreauEnvelope (φ : H → EReal) (lam : ℝ≥0) :
    IsProper (fun y : H ↦ (moreauEnvelope φ lam y : EReal)) :=
  isProper_coe (moreauEnvelope φ lam)

end ProperMoreauEnvelope

section NestedMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-- For `0 < lam`, `y ↦ (moreauEnvelope φ lam y : EReal)` has convex real epigraph. -/
theorem convex_epigraph_coe_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ≥0} (hlam : 0 < lam) :
    Convex ℝ {p : H × ℝ | (moreauEnvelope φ lam p.1 : EReal) ≤ p.2} := by
  have hconv_env := convexOn_moreauEnvelope hφ hconv hlsc hlam
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  exact (hconv_env.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb))

/-- For `0 < lam`, `y ↦ (moreauEnvelope φ lam y : EReal)` is lower semicontinuous. -/
theorem lowerSemicontinuous_coe_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ≥0} (hlam : 0 < lam) :
    LowerSemicontinuous (fun y : H ↦ (moreauEnvelope φ lam y : EReal)) :=
  (continuous_coe_real_ereal.comp
    (differentiable_moreauEnvelope hφ hconv hlsc hlam).continuous).lowerSemicontinuous

private lemma combo_proximalMap_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {lam mu : ℝ} (hsum : lam + mu ≠ 0) (x p : E) :
    ((lam / (lam + mu)) • x + (mu / (lam + mu)) • p) - p =
      (lam / (lam + mu)) • (x - p) := by
  have h1 : lam / (lam + mu) + mu / (lam + mu) = 1 := by rw [← add_div, div_self hsum]
  calc ((lam / (lam + mu)) • x + (mu / (lam + mu)) • p) - p
      = ((lam / (lam + mu)) • x + (mu / (lam + mu)) • p) -
          (lam / (lam + mu) + mu / (lam + mu)) • p := by rw [h1, one_smul]
    _ = (lam / (lam + mu)) • (x - p) := by module

private lemma sub_combo_proximalMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    {lam mu : ℝ} (hsum : lam + mu ≠ 0) (x p : E) :
    x - ((lam / (lam + mu)) • x + (mu / (lam + mu)) • p) =
      (mu / (lam + mu)) • (x - p) := by
  have h1 : lam / (lam + mu) + mu / (lam + mu) = 1 := by rw [← add_div, div_self hsum]
  calc x - ((lam / (lam + mu)) • x + (mu / (lam + mu)) • p)
      = (lam / (lam + mu) + mu / (lam + mu)) • x -
          ((lam / (lam + mu)) • x + (mu / (lam + mu)) • p) := by rw [h1, one_smul]
    _ = (mu / (lam + mu)) • (x - p) := by module

/-- **Proximal composition for nested Moreau envelopes.** For `0 < lam` and `0 < mu`,
`proximalMap (fun y ↦ (moreauEnvelope φ lam y : EReal)) mu x =
  ((lam : ℝ) / (lam + mu)) • x + ((mu : ℝ) / (lam + mu)) • proximalMap φ (lam + mu) x`. -/
theorem proximalMap_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam mu : ℝ≥0} (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    proximalMap (fun y ↦ (moreauEnvelope φ lam y : EReal)) mu x =
      ((lam : ℝ) / ((lam : ℝ) + mu)) • x +
        ((mu : ℝ) / ((lam : ℝ) + mu)) • proximalMap φ (lam + mu) x := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hmu' : (0 : ℝ) < mu := NNReal.coe_pos.2 hmu
  have hsum : 0 < lam + mu := add_pos hlam hmu
  have hsum' : (0 : ℝ) < (lam : ℝ) + mu := by positivity
  set ψ : H → EReal := fun y ↦ (moreauEnvelope φ lam y : EReal)
  have hψ_prop := isProper_coe_moreauEnvelope φ lam
  have hψ_conv := convex_epigraph_coe_moreauEnvelope hφ hconv hlsc hlam
  have hψ_lsc := lowerSemicontinuous_coe_moreauEnvelope hφ hconv hlsc hlam
  set p := proximalMap φ (lam + mu) x
  set q := ((lam : ℝ) / ((lam : ℝ) + mu)) • x + ((mu : ℝ) / ((lam : ℝ) + mu)) • p
  have hqp : q - p = ((lam : ℝ) / ((lam : ℝ) + mu)) • (x - p) :=
    combo_proximalMap_sub_right hsum'.ne' x p
  have hxq : x - q = ((mu : ℝ) / ((lam : ℝ) + mu)) • (x - p) :=
    sub_combo_proximalMap hsum'.ne' x p
  have hqp_smul : (lam : ℝ)⁻¹ • (q - p) = ((lam + mu : ℝ≥0) : ℝ)⁻¹ • (x - p) := by
    rw [hqp, smul_smul, NNReal.coe_add]; congr 1; field_simp
  have hp_prox_q : p = proximalMap φ lam q := by
    rw [eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hlam,
      mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hlam, hqp_smul]
    exact smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hsum x
  have hgrad_q : ∇ (moreauEnvelope φ lam) q = (mu : ℝ)⁻¹ • (x - q) := by
    rw [gradient_moreauEnvelope hφ hconv hlsc hlam q, ← hp_prox_q, hqp, hxq, smul_smul, smul_smul]
    congr 1; field_simp
  have hsub_q : ((mu : ℝ)⁻¹ • (x - q)) ∈ subdifferential (innerₗ H) ψ q := by
    have hmem := gradient_toReal_mem_subdifferential hψ_conv hψ_prop.ne_bot
      (EReal.coe_ne_top _) ((differentiable_moreauEnvelope hφ hconv hlsc hlam) q)
    simpa only [ψ, EReal.toReal_coe, hgrad_q] using hmem
  exact ((eq_proximalMap_iff_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hmu).2
    ((mem_moreauYosidaResolvent_iff_mem_subdifferential hψ_prop hψ_conv hmu).2 hsub_q)).symm

/-- **Semigroup property for nested Moreau envelopes.** For `0 < lam` and `0 < mu`,
`moreauEnvelope (fun y ↦ (moreauEnvelope φ lam y : EReal)) mu x =
  moreauEnvelope φ (lam + mu) x`. -/
theorem moreauEnvelope_moreauEnvelope (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam mu : ℝ≥0} (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    moreauEnvelope (fun y ↦ (moreauEnvelope φ lam y : EReal)) mu x =
      moreauEnvelope φ (lam + mu) x := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hmu' : (0 : ℝ) < mu := NNReal.coe_pos.2 hmu
  have hsum : 0 < lam + mu := add_pos hlam hmu
  have hsum' : (0 : ℝ) < (lam : ℝ) + mu := by positivity
  set ψ : H → EReal := fun y ↦ (moreauEnvelope φ lam y : EReal)
  have hψ_prop := isProper_coe_moreauEnvelope φ lam
  have hψ_conv := convex_epigraph_coe_moreauEnvelope hφ hconv hlsc hlam
  have hψ_lsc := lowerSemicontinuous_coe_moreauEnvelope hφ hconv hlsc hlam
  set p := proximalMap φ (lam + mu) x
  set q := proximalMap ψ mu x
  have hq_eq : q = ((lam : ℝ) / ((lam : ℝ) + mu)) • x + ((mu : ℝ) / ((lam : ℝ) + mu)) • p :=
    proximalMap_moreauEnvelope hφ hconv hlsc hlam hmu x
  have hqp : q - p = ((lam : ℝ) / ((lam : ℝ) + mu)) • (x - p) := by
    rw [hq_eq]; exact combo_proximalMap_sub_right hsum'.ne' x p
  have hxq : x - q = ((mu : ℝ) / ((lam : ℝ) + mu)) • (x - p) := by
    rw [hq_eq]; exact sub_combo_proximalMap hsum'.ne' x p
  have hp_prox_q : proximalMap φ lam q = p := by
    symm
    rw [eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hlam,
      mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hlam]
    have hsmul : (lam : ℝ)⁻¹ • (q - p) = ((lam + mu : ℝ≥0) : ℝ)⁻¹ • (x - p) := by
      rw [hqp, smul_smul, NNReal.coe_add]; congr 1; field_simp
    rw [hsmul]
    exact smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hsum x
  rw [moreauEnvelope_eq_toReal_add_div hψ_prop hψ_conv hψ_lsc hmu x]
  change (ψ q).toReal + ‖x - q‖ ^ 2 / (2 * (mu : ℝ)) = moreauEnvelope φ (lam + mu) x
  simp only [ψ, EReal.toReal_coe]
  rw [moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hlam q,
    moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hsum x]
  change (φ (proximalMap φ lam q)).toReal + ‖q - proximalMap φ lam q‖ ^ 2 / (2 * (lam : ℝ)) +
      ‖x - q‖ ^ 2 / (2 * (mu : ℝ)) =
    (φ p).toReal + ‖x - p‖ ^ 2 / (2 * ((lam + mu : ℝ≥0) : ℝ))
  rw [hp_prox_q, hqp, hxq, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    mul_pow, mul_pow, NNReal.coe_add]
  field_simp; ring

/-- **Minimizer invariance of the Moreau–Yosida envelope.** For `0 < tau`, `x` globally minimizes
`moreauEnvelope φ tau` if and only if `x` globally minimizes `φ`. -/
theorem isMinOn_moreauEnvelope_iff (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {tau : ℝ≥0} (htau : 0 < tau) (x : H) :
    IsMinOn (moreauEnvelope φ tau) univ x ↔ IsMinOn φ univ x := by
  have htau' : (0 : ℝ) < tau := NNReal.coe_pos.2 htau
  constructor
  · intro hmin
    have hfderiv_zero : fderiv ℝ (moreauEnvelope φ tau) x = 0 :=
      (hmin.isLocalMin univ_mem).fderiv_eq_zero
    have hgrad_zero : ∇ (moreauEnvelope φ tau) x = 0 := by
      apply (InnerProductSpace.toDual ℝ H).injective
      rw [map_zero, toDual_gradient, hfderiv_zero]
    rw [gradient_moreauEnvelope hφ hconv hlsc htau x, smul_eq_zero,
      inv_eq_zero, sub_eq_zero] at hgrad_zero
    exact (proximalMap_eq_self_iff_isMinOn hφ hconv hlsc htau x).1
      (hgrad_zero.resolve_left htau'.ne').symm
  · intro hmin
    have hpx : proximalMap φ tau x = x :=
      (proximalMap_eq_self_iff_isMinOn hφ hconv hlsc htau x).2 hmin
    have hx_top : φ x ≠ ⊤ := hpx ▸ apply_proximalMap_ne_top hφ hconv hlsc htau x
    have hx_val : moreauEnvelope φ tau x = (φ x).toReal := by
      rw [moreauEnvelope_eq_toReal_add_div hφ hconv hlsc htau x, hpx, sub_self, norm_zero]
      simp
    rw [isMinOn_univ_iff] at hmin ⊢
    intro y
    rw [hx_val, moreauEnvelope_eq_toReal_add_div hφ hconv hlsc htau y]
    set py := proximalMap φ tau y
    have hle : (φ x).toReal ≤ (φ py).toReal := by
      have h := hmin py
      rwa [← EReal.coe_toReal hx_top (hφ.ne_bot x),
        ← EReal.coe_toReal (apply_proximalMap_ne_top hφ hconv hlsc htau y) (hφ.ne_bot py),
        EReal.coe_le_coe_iff] at h
    exact hle.trans (le_add_of_nonneg_right (by positivity))

/-- **Global infimum invariance of the Moreau–Yosida envelope.** For `0 < tau`,
`⨅ x : H, ((moreauEnvelope φ tau x : ℝ) : EReal) = ⨅ x : H, φ x`. -/
theorem coe_iInf_moreauEnvelope_eq_iInf (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {tau : ℝ≥0} (htau : 0 < tau) :
    (⨅ x : H, ((moreauEnvelope φ tau x : ℝ) : EReal)) = ⨅ x : H, φ x := by
  apply le_antisymm
  · refine le_iInf fun x ↦ ?_
    rcases eq_or_ne (φ x) ⊤ with hx | hx
    · rw [hx]; exact le_top
    · refine (iInf_le _ x).trans ?_
      rw [← EReal.coe_toReal hx (hφ.ne_bot x), EReal.coe_le_coe_iff]
      exact moreauEnvelope_le_toReal hφ hconv hlsc htau hx
  · refine le_iInf fun x ↦ ?_
    rw [coe_moreauEnvelope_eq_moreauYosida hφ hconv hlsc htau x, moreauYosida_eq_iInf]
    exact le_iInf fun y ↦ (iInf_le φ y).trans
      (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg (edist x y ^ 2 / (2 * (tau : ℝ≥0∞)))))

end NestedMoreau

/-! ### 3. Parameter derivative and joint `(τ, x)` Fréchet differentiability -/

section JointCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-- **Exact parameter derivative of `moreauEnvelope`.** At every positive parameter `0 < r` and
every `x : H`, `s ↦ moreauEnvelope φ s.toNNReal x` has derivative
`-(‖r⁻¹ • (x - proximalMap φ r.toNNReal x)‖ ^ 2) / 2` at `r`. -/
theorem hasDerivAt_moreauEnvelope_param (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (x : H) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ moreauEnvelope φ s.toNNReal x)
      (-(‖r⁻¹ • (x - proximalMap φ r.toNNReal x)‖ ^ 2) / 2) r := by
  have hr_nn : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have hy : ∀ᶠ s in 𝓝 r,
      proximalMap φ s.toNNReal x ∈ moreauYosidaResolvent φ s.toNNReal x := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc (Real.toNNReal_pos.2 hs) x
  have hc : ContinuousAt (fun s : ℝ ↦ (edist x (proximalMap φ s.toNNReal x)).toReal) r := by
    rw [show (fun s : ℝ ↦ (edist x (proximalMap φ s.toNNReal x)).toReal) =
        fun s : ℝ ↦ dist x (proximalMap φ s.toNNReal x) from funext fun _ ↦ (dist_edist x _).symm]
    exact continuousAt_const.dist (continuousAt_proximalMap_param hφ hconv hlsc x hr)
  have hd := TauCeti.hasDerivAt_toReal_moreauYosida hr hy
    (moreauYosida_ne_top_of_isProper hφ hr_nn x)
    (moreauYosida_ne_bot_of_isProper hφ hconv hlsc hr_nn x) hc
  have hfun : (fun s : ℝ ↦ (moreauYosida φ s.toNNReal x).toReal) =
      fun s : ℝ ↦ moreauEnvelope φ s.toNNReal x :=
    funext fun s ↦ (moreauEnvelope_def φ s.toNNReal x).symm
  have hval : -(edist x (proximalMap φ r.toNNReal x)).toReal ^ 2 / (2 * r ^ 2) =
      -(‖r⁻¹ • (x - proximalMap φ r.toNNReal x)‖ ^ 2) / 2 := by
    rw [← dist_edist, dist_eq_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_pow]
    field_simp
  rwa [hfun, hval] at hd

/-- Parameter chain rule for `s ↦ moreauEnvelope φ (lam s).toNNReal x` along a differentiable
positive parameter curve `lam : ℝ → ℝ`. -/
theorem hasDerivAt_moreauEnvelope_comp_param (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ → ℝ} {lam' t : ℝ} (hlam : HasDerivAt lam lam' t) (hpos : 0 < lam t) (x : H) :
    HasDerivAt (fun s : ℝ ↦ moreauEnvelope φ (lam s).toNNReal x)
      (-(lam' / 2) * ‖(lam t)⁻¹ • (x - proximalMap φ (lam t).toNNReal x)‖ ^ 2) t := by
  have hd := (hasDerivAt_moreauEnvelope_param hφ hconv hlsc x hpos).comp t hlam
  change HasDerivAt (fun s : ℝ ↦ moreauEnvelope φ (lam s).toNNReal x) _ t at hd
  exact (show -(‖(lam t)⁻¹ • (x - proximalMap φ (lam t).toNNReal x)‖ ^ 2) / 2 * lam' =
      -(lam' / 2) * ‖(lam t)⁻¹ • (x - proximalMap φ (lam t).toNNReal x)‖ ^ 2 by ring) ▸ hd

/-- **Joint `(τ, x)` Fréchet differentiability of `moreauEnvelope`.** At any `(r₀, x₀) : ℝ × H`
with `0 < r₀`, let `g₀ := r₀⁻¹ • (x₀ - proximalMap φ r₀.toNNReal x₀)`. Then
`p ↦ moreauEnvelope φ p.1.toNNReal p.2` is Fréchet differentiable at `(r₀, x₀)` with derivative
`(-(‖g₀‖ ^ 2 / 2)) • fst + (innerSL ℝ g₀).comp snd`. -/
theorem hasFDerivAt_moreauEnvelope_prod (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (x₀ : H) :
    HasFDerivAt (fun p : ℝ × H ↦ moreauEnvelope φ p.1.toNNReal p.2)
      ((-(‖r₀⁻¹ • (x₀ - proximalMap φ r₀.toNNReal x₀)‖ ^ 2 / 2)) •
          ContinuousLinearMap.fst ℝ ℝ H +
        (innerSL ℝ (r₀⁻¹ • (x₀ - proximalMap φ r₀.toNNReal x₀))).comp
          (ContinuousLinearMap.snd ℝ ℝ H))
      (r₀, x₀) := by
  set g₀ := r₀⁻¹ • (x₀ - proximalMap φ r₀.toNNReal x₀)
  set L : ℝ × H →L[ℝ] ℝ :=
    (-(‖g₀‖ ^ 2 / 2)) • ContinuousLinearMap.fst ℝ ℝ H +
      (innerSL ℝ g₀).comp (ContinuousLinearMap.snd ℝ ℝ H)
  have hL_apply (q : ℝ × H) : L q = -(‖g₀‖ ^ 2 / 2) * q.1 + ⟪g₀, q.2⟫ := by
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      smul_eq_mul]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hparam_o : (fun k : ℝ ↦ moreauEnvelope φ (r₀ + k).toNNReal x₀ -
      moreauEnvelope φ r₀.toNNReal x₀ - k * (-(‖g₀‖ ^ 2) / 2)) =o[𝓝 0] id :=
    hasDerivAt_iff_isLittleO_nhds_zero.1 (hasDerivAt_moreauEnvelope_param hφ hconv hlsc x₀ hr₀)
  obtain ⟨K_p, hlip_p⟩ :=
    lipschitzOnWith_proximalMap_param_Icc hφ hconv hlsc x₀ (a := r₀ / 2) (b := 3 * r₀ / 2)
      (half_pos hr₀) (by linarith)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.1
    ((Asymptotics.isLittleO_iff.1 hparam_o) (half_pos hc))
  set C_g := (2 / r₀) * (K_p : ℝ) + (2 / r₀ ^ 2) * ‖x₀ - proximalMap φ r₀.toNNReal x₀‖
  have hCg_nonneg : 0 ≤ C_g := by positivity
  set M := C_g + 1 / r₀ + 1
  have hM_pos : 0 < M := by positivity
  set δ := min (r₀ / 2) (min δ₀ (c / (2 * M)))
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀) (lt_min hδ₀_pos (div_pos hc (by positivity)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × H) hδ_pos] with h hh
  have hh_norm : ‖h‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hh1 : |h.1| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have hh2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have hh1_lt : |h.1| < r₀ / 2 := hh1.trans_lt (hh_norm.trans_le (min_le_left _ _))
  set r := r₀ + h.1
  have hr_mem : r ∈ Icc (r₀ / 2) (3 * r₀ / 2) :=
    ⟨by linarith [(abs_lt.1 hh1_lt).1], by linarith [(abs_lt.1 hh1_lt).2]⟩
  have hr₀_mem : r₀ ∈ Icc (r₀ / 2) (3 * r₀ / 2) := ⟨by linarith, by linarith⟩
  have hr_pos : 0 < r := by linarith [hr_mem.1]
  have hsand := moreauEnvelope_sub_sandwich hφ hconv hlsc (Real.toNNReal_pos.2 hr_pos) x₀ h.2
  rw [Real.coe_toNNReal r hr_pos.le] at hsand
  set g_r := r⁻¹ • (x₀ - proximalMap φ r.toNNReal x₀)
  set R_x := moreauEnvelope φ r.toNNReal (x₀ + h.2) - moreauEnvelope φ r.toNNReal x₀ - ⟪g_r, h.2⟫
  have hRx_abs : |R_x| ≤ (1 / r₀) * ‖h‖ ^ 2 := by
    rw [abs_of_nonneg (hsand.1.trans hsand.2.1)]
    calc R_x ≤ ‖h.2‖ ^ 2 / (2 * r) := hsand.2.2
      _ ≤ ‖h‖ ^ 2 / (2 * (r₀ / 2)) :=
          div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hh2 2)
            (by positivity) (mul_le_mul_of_nonneg_left hr_mem.1 zero_le_two)
      _ = (1 / r₀) * ‖h‖ ^ 2 := by field_simp
  have hg_diff : ‖g_r - g₀‖ ≤ C_g * |h.1| := by
    have hsplit : g_r - g₀ =
        r⁻¹ • (proximalMap φ r₀.toNNReal x₀ - proximalMap φ r.toNNReal x₀) +
          (r⁻¹ - r₀⁻¹) • (x₀ - proximalMap φ r₀.toNNReal x₀) := by
      simp only [g_r, g₀]; module
    have hp_dist : ‖proximalMap φ r₀.toNNReal x₀ - proximalMap φ r.toNNReal x₀‖ ≤
        (K_p : ℝ) * |h.1| := by
      have hd := hlip_p.dist_le_mul r₀ hr₀_mem r hr_mem
      rw [dist_eq_norm, Real.dist_eq] at hd
      have hsub_r : |r₀ - r| = |h.1| := by
        simp only [r]; rw [show r₀ - (r₀ + h.1) = -h.1 by ring, abs_neg]
      rwa [hsub_r] at hd
    have hinv_diff : |r⁻¹ - r₀⁻¹| ≤ (2 / r₀ ^ 2) * |h.1| := by
      have hid : r⁻¹ - r₀⁻¹ = -(h.1) / (r * r₀) := by
        rw [inv_sub_inv hr_pos.ne' hr₀.ne', show r₀ - r = -h.1 by simp only [r]; ring]
      rw [hid, abs_div, abs_neg, abs_mul, abs_of_pos hr_pos, abs_of_pos hr₀]
      calc |h.1| / (r * r₀)
          ≤ |h.1| / ((r₀ / 2) * r₀) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_right hr_mem.1 hr₀.le)
        _ = (2 / r₀ ^ 2) * |h.1| := by field_simp
    have hr_inv : r⁻¹ ≤ 2 / r₀ := by
      calc r⁻¹ = 1 / r := inv_eq_one_div r
        _ ≤ 1 / (r₀ / 2) := one_div_le_one_div_of_le (half_pos hr₀) hr_mem.1
        _ = 2 / r₀ := by field_simp
    calc ‖g_r - g₀‖
        ≤ ‖r⁻¹ • (proximalMap φ r₀.toNNReal x₀ - proximalMap φ r.toNNReal x₀)‖ +
            ‖(r⁻¹ - r₀⁻¹) • (x₀ - proximalMap φ r₀.toNNReal x₀)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = r⁻¹ * ‖proximalMap φ r₀.toNNReal x₀ - proximalMap φ r.toNNReal x₀‖ +
            |r⁻¹ - r₀⁻¹| * ‖x₀ - proximalMap φ r₀.toNNReal x₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
          Real.norm_eq_abs]
      _ ≤ (2 / r₀) * ((K_p : ℝ) * |h.1|) +
            ((2 / r₀ ^ 2) * |h.1|) * ‖x₀ - proximalMap φ r₀.toNNReal x₀‖ := by gcongr
      _ = C_g * |h.1| := by simp only [C_g]; ring
  have hinner_diff : |⟪g_r - g₀, h.2⟫| ≤ C_g * ‖h‖ ^ 2 :=
    calc |⟪g_r - g₀, h.2⟫|
        ≤ ‖g_r - g₀‖ * ‖h.2‖ := abs_real_inner_le_norm _ _
      _ ≤ (C_g * |h.1|) * ‖h.2‖ := by gcongr
      _ ≤ (C_g * ‖h‖) * ‖h‖ := by gcongr
      _ = C_g * ‖h‖ ^ 2 := by ring
  set R_r := moreauEnvelope φ r.toNNReal x₀ - moreauEnvelope φ r₀.toNNReal x₀ -
      h.1 * (-(‖g₀‖ ^ 2) / 2)
  have hRr_abs : |R_r| ≤ (c / 2) * ‖h‖ := by
    have hh1_δ₀ : dist h.1 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero]
      exact hh1.trans_lt (hh_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 := hδ₀ hh1_δ₀
    simp only [Real.norm_eq_abs, id_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hh1 (by positivity))
  have htotal : moreauEnvelope φ (r₀ + h.1).toNNReal (x₀ + h.2) -
      moreauEnvelope φ r₀.toNNReal x₀ - L h = R_x + ⟪g_r - g₀, h.2⟫ + R_r := by
    rw [hL_apply h]; simp only [R_x, R_r, r, inner_sub_left]; ring
  have hh_M : M * ‖h‖ ^ 2 ≤ (c / 2) * ‖h‖ := by
    have hle : ‖h‖ ≤ c / (2 * M) :=
      hh_norm.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : M * ‖h‖ ≤ c / 2 := by
      calc M * ‖h‖ ≤ M * (c / (2 * M)) := mul_le_mul_of_nonneg_left hle hM_pos.le
        _ = c / 2 := by field_simp
    calc M * ‖h‖ ^ 2 = (M * ‖h‖) * ‖h‖ := by ring
      _ ≤ (c / 2) * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  simp only [Prod.fst_add, Prod.snd_add, Real.norm_eq_abs]
  rw [htotal]
  calc |R_x + ⟪g_r - g₀, h.2⟫ + R_r|
      ≤ |R_x + ⟪g_r - g₀, h.2⟫| + |R_r| := abs_add_le _ _
    _ ≤ |R_x| + |⟪g_r - g₀, h.2⟫| + |R_r| := by linarith [abs_add_le R_x ⟪g_r - g₀, h.2⟫]
    _ ≤ (1 / r₀) * ‖h‖ ^ 2 + C_g * ‖h‖ ^ 2 + (c / 2) * ‖h‖ := by gcongr
    _ ≤ M * ‖h‖ ^ 2 + (c / 2) * ‖h‖ := by
        have : (1 / r₀) * ‖h‖ ^ 2 + C_g * ‖h‖ ^ 2 ≤ M * ‖h‖ ^ 2 := by
          simp only [M]; nlinarith [sq_nonneg ‖h‖]
        linarith
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by linarith
    _ = c * ‖h‖ := by ring

/-- **Joint chain rule for `moreauEnvelope` along `(λ(t), x(t))`.** If `lam : ℝ → ℝ` has
derivative `lam'` at `t` with `0 < lam t` and `x : ℝ → H` has derivative `x'` at `t`, then
`s ↦ moreauEnvelope φ (lam s).toNNReal (x s)` has derivative
`-(lam' / 2) * ‖g‖ ^ 2 + ⟪g, x'⟫` at `t`, where
`g := (lam t)⁻¹ • (x t - proximalMap φ (lam t).toNNReal (x t))`. -/
theorem hasDerivAt_moreauEnvelope_comp (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ → ℝ} {lam' t : ℝ} (hlam : HasDerivAt lam lam' t) (hpos : 0 < lam t)
    {x : ℝ → H} {x' : H} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s : ℝ ↦ moreauEnvelope φ (lam s).toNNReal (x s))
      (-(lam' / 2) * ‖(lam t)⁻¹ • (x t - proximalMap φ (lam t).toNNReal (x t))‖ ^ 2 +
        ⟪(lam t)⁻¹ • (x t - proximalMap φ (lam t).toNNReal (x t)), x'⟫) t := by
  have hprod : HasDerivAt (fun s : ℝ ↦ (lam s, x s)) (lam', x') t := hlam.prodMk hx
  have hf := (hasFDerivAt_moreauEnvelope_prod hφ hconv hlsc hpos (x t)).comp_hasDerivAt t hprod
  change HasDerivAt (fun s : ℝ ↦ moreauEnvelope φ (lam s).toNNReal (x s)) _ t at hf
  convert hf using 1
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    smul_eq_mul]
  ring

end JointCalculus

/-! ### 4. Minimal-norm minimizers and quadratic Tikhonov perturbation -/

section TikhonovDef

variable {H : Type*} [NormedAddCommGroup H]

/-- The *Tikhonov-regularized Moreau–Yosida envelope*
`moreauTikhonov φ lam eps x = moreauEnvelope φ lam x + (eps / 2) * ‖x‖ ^ 2` with Moreau step
`lam : ℝ≥0` and quadratic Tikhonov weight `eps : ℝ`. -/
def moreauTikhonov (φ : H → EReal) (lam : ℝ≥0) (eps : ℝ) (x : H) : ℝ :=
  moreauEnvelope φ lam x + (eps / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `Optimization.moreauTikhonov`. -/
theorem moreauTikhonov_def (φ : H → EReal) (lam : ℝ≥0) (eps : ℝ) (x : H) :
    moreauTikhonov φ lam eps x = moreauEnvelope φ lam x + (eps / 2) * ‖x‖ ^ 2 := (rfl)

@[simp, grind =]
theorem moreauTikhonov_apply (φ : H → EReal) (lam : ℝ≥0) (eps : ℝ) (x : H) :
    moreauTikhonov φ lam eps x = moreauEnvelope φ lam x + (eps / 2) * ‖x‖ ^ 2 := (rfl)

end TikhonovDef

section MinimalNormAndTikhonov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

private lemma metricProjSet_setOf_isMinOn_zero_nonempty
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hmin : {x : H | IsMinOn φ univ x}.Nonempty) :
    (Metric.metricProjSet {x : H | IsMinOn φ univ x} 0).Nonempty := by
  set M := {x : H | IsMinOn φ univ x}
  have hM_eq : M = {x ∈ (univ : Set H) | IsMinOn φ univ x} := by ext x; simp [M]
  have hM_closed : IsClosed M :=
    hM_eq ▸ isClosed_setOf_isMinOn isClosed_univ (hlsc.lowerSemicontinuousOn univ)
  have hM_conv : Convex ℝ M := hM_eq ▸ convex_setOf_isMinOn convex_univ hconv
  have hunp : (0 : H) ∈ Metric.unpSet M := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hmin hM_closed hM_conv]; exact mem_univ 0
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff] at hunp
  obtain ⟨p, hp, -⟩ := hunp
  exact ⟨p, hp⟩

/-- When `{x : H | IsMinOn φ univ x}` is nonempty, its nearest-point projection of `0`
(`Metric.nearestPointProj {x : H | IsMinOn φ univ x} 0`) is a global minimizer of `φ`. -/
theorem nearestPointProj_setOf_isMinOn_mem
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hmin : {x : H | IsMinOn φ univ x}.Nonempty) :
    IsMinOn φ univ (Metric.nearestPointProj {x : H | IsMinOn φ univ x} 0) :=
  Metric.nearestPointProj_mem (metricProjSet_setOf_isMinOn_zero_nonempty hconv hlsc hmin)

/-- The minimal-norm minimizer `Metric.nearestPointProj {x : H | IsMinOn φ univ x} 0` has norm at
most `‖z‖` for every global minimizer `z` of `φ`. -/
theorem norm_nearestPointProj_setOf_isMinOn_le
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hmin : {x : H | IsMinOn φ univ x}.Nonempty) {z : H} (hz : IsMinOn φ univ z) :
    ‖Metric.nearestPointProj {x : H | IsMinOn φ univ x} 0‖ ≤ ‖z‖ := by
  simpa only [dist_zero_left] using
    Metric.dist_nearestPointProj_le
      (metricProjSet_setOf_isMinOn_zero_nonempty hconv hlsc hmin) hz

/-- Variational inequality for the minimal-norm minimizer
`x* := Metric.nearestPointProj {x : H | IsMinOn φ univ x} 0`: for every global minimizer `z`,
`⟪z - x*, 0 - x*⟫ ≤ 0`. -/
theorem inner_sub_zero_sub_le_zero_of_isMinOn
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hmin : {x : H | IsMinOn φ univ x}.Nonempty) {z : H} (hz : IsMinOn φ univ z) :
    ⟪z - Metric.nearestPointProj {x : H | IsMinOn φ univ x} 0,
      0 - Metric.nearestPointProj {x : H | IsMinOn φ univ x} 0⟫ ≤ 0 := by
  set M := {x : H | IsMinOn φ univ x}
  set xStar := Metric.nearestPointProj M 0
  have hM_eq : M = {x ∈ (univ : Set H) | IsMinOn φ univ x} := by ext x; simp [M]
  have hM_conv : Convex ℝ M := hM_eq ▸ convex_setOf_isMinOn convex_univ hconv
  have hne := metricProjSet_setOf_isMinOn_zero_nonempty hconv hlsc hmin
  have hxStar_mem : xStar ∈ M := Metric.nearestPointProj_mem hne
  have : Nonempty M := hmin.to_subtype
  have hiInf : ‖(0 : H) - xStar‖ = ⨅ w : M, ‖(0 : H) - w‖ :=
    le_antisymm
      (le_ciInf fun w ↦ by
        simpa only [dist_eq_norm] using Metric.dist_nearestPointProj_le hne w.property)
      (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨xStar, hxStar_mem⟩ : M))
  rw [real_inner_comm]
  exact (norm_eq_iInf_iff_real_inner_le_zero hM_conv hxStar_mem).1 hiInf z hz

/-- Fréchet gradient of `moreauTikhonov φ lam eps` at `x`:
`∇ (moreauEnvelope φ lam) x + eps • x`. -/
theorem hasGradientAt_moreauTikhonov (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ≥0} (hlam : 0 < lam) (eps : ℝ) (x : H) :
    HasGradientAt (moreauTikhonov φ lam eps)
      (∇ (moreauEnvelope φ lam) x + eps • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  have h1 : HasFDerivAt (moreauEnvelope φ lam)
      (InnerProductSpace.toDual ℝ H (∇ (moreauEnvelope φ lam) x)) x := by
    rw [gradient_moreauEnvelope hφ hconv hlsc hlam x]
    exact (hasGradientAt_moreauEnvelope hφ hconv hlsc hlam x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : H ↦ (eps / 2) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ H (eps • x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (eps / 2) using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hsum := h1.add h2
  rwa [show (moreauEnvelope φ lam + fun y : H ↦ (eps / 2) * ‖y‖ ^ 2) =
      moreauTikhonov φ lam eps from funext fun _ ↦ rfl] at hsum

/-- Explicit gradient formula for `moreauTikhonov φ lam eps`. -/
theorem gradient_moreauTikhonov (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ≥0} (hlam : 0 < lam) (eps : ℝ) (x : H) :
    ∇ (moreauTikhonov φ lam eps) x = ∇ (moreauEnvelope φ lam) x + eps • x :=
  (hasGradientAt_moreauTikhonov hφ hconv hlsc hlam eps x).gradient

/-- **First-order strong convexity lower bound for the Tikhonov-perturbed Moreau envelope.**
For `0 < lam` and any `eps : ℝ`,
`moreauEnvelope φ lam x + (eps / 2) * ‖x‖ ^ 2 +
  ⟪∇ (moreauEnvelope φ lam) x + eps • x, y - x⟫ + (eps / 2) * ‖y - x‖ ^ 2 ≤
  moreauEnvelope φ lam y + (eps / 2) * ‖y‖ ^ 2`. -/
theorem strong_convexity_moreauEnvelope_add_half_norm_sq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ≥0} (hlam : 0 < lam) (eps : ℝ) (x y : H) :
    moreauEnvelope φ lam x + (eps / 2) * ‖x‖ ^ 2 +
        ⟪∇ (moreauEnvelope φ lam) x + eps • x, y - x⟫ + (eps / 2) * ‖y - x‖ ^ 2 ≤
      moreauEnvelope φ lam y + (eps / 2) * ‖y‖ ^ 2 := by
  have hsand := moreauEnvelope_sub_sandwich hφ hconv hlsc hlam x (y - x)
  have henv : 0 ≤ moreauEnvelope φ lam y - moreauEnvelope φ lam x -
      ⟪∇ (moreauEnvelope φ lam) x, y - x⟫ := by
    rw [gradient_moreauEnvelope hφ hconv hlsc hlam x]
    simpa only [add_sub_cancel] using hsand.1.trans hsand.2.1
  have hquad : (eps / 2) * ‖y‖ ^ 2 - (eps / 2) * ‖x‖ ^ 2 =
      ⟪eps • x, y - x⟫ + (eps / 2) * ‖y - x‖ ^ 2 := by
    conv_lhs => rw [show y = x + (y - x) by abel]
    rw [norm_add_sq_real, real_inner_smul_left]; ring
  rw [inner_add_left]
  linarith

/-- **First-order optimality equivalence for the Tikhonov-perturbed Moreau envelope.** For `0 <
lam`
and `0 ≤ eps`, `∇ (moreauEnvelope φ lam) x + eps • x = 0` iff `x` globally minimizes
`y ↦ moreauEnvelope φ lam y + (eps / 2) * ‖y‖ ^ 2`. -/
theorem isMinOn_moreauTikhonov_iff_gradient_eq_zero (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ≥0} (hlam : 0 < lam) {eps : ℝ} (heps : 0 ≤ eps) (x : H) :
    ∇ (moreauEnvelope φ lam) x + eps • x = 0 ↔
      IsMinOn (fun y ↦ moreauEnvelope φ lam y + (eps / 2) * ‖y‖ ^ 2) univ x := by
  constructor
  · intro hzero
    rw [isMinOn_univ_iff]
    intro y
    have hsc := strong_convexity_moreauEnvelope_add_half_norm_sq hφ hconv hlsc hlam eps x y
    rw [hzero, inner_zero_left, add_zero] at hsc
    linarith [(by positivity : 0 ≤ (eps / 2) * ‖y - x‖ ^ 2)]
  · intro hmin
    have hmin_tik : IsMinOn (moreauTikhonov φ lam eps) univ x := hmin
    have hfderiv_zero : fderiv ℝ (moreauTikhonov φ lam eps) x = 0 :=
      (hmin_tik.isLocalMin univ_mem).fderiv_eq_zero
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [map_zero, ← gradient_moreauTikhonov hφ hconv hlsc hlam eps x,
      toDual_gradient, hfderiv_zero]

/-- **Closed-form global minimizer of the Tikhonov-perturbed Moreau envelope.** For `0 < lam` and
`0 < eps`, the point `x_eps := ((lam : ℝ) * eps + 1)⁻¹ • proximalMap φ (lam + eps.toNNReal⁻¹) 0`
has vanishing gradient `∇ (moreauEnvelope φ lam) x_eps + eps • x_eps = 0` and globally minimizes
`y ↦ moreauEnvelope φ lam y + (eps / 2) * ‖y‖ ^ 2`. -/
theorem isMinOn_moreauTikhonov_smul_proximalMap (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ≥0} (hlam : 0 < lam) {eps : ℝ} (heps : 0 < eps) :
    let x_eps := ((lam : ℝ) * eps + 1)⁻¹ • proximalMap φ (lam + eps.toNNReal⁻¹) 0
    ∇ (moreauEnvelope φ lam) x_eps + eps • x_eps = 0 ∧
      IsMinOn (fun y ↦ moreauEnvelope φ lam y + (eps / 2) * ‖y‖ ^ 2) univ x_eps := by
  intro x_eps
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hmu_pos : 0 < eps.toNNReal⁻¹ := inv_pos.2 (Real.toNNReal_pos.2 heps)
  set mu : ℝ≥0 := eps.toNNReal⁻¹
  have hmu_coe : (mu : ℝ) = eps⁻¹ := by
    simp only [mu, NNReal.coe_inv, Real.coe_toNNReal eps heps.le]
  have hx_eq_q : x_eps = proximalMap (fun y ↦ (moreauEnvelope φ lam y : EReal)) mu 0 := by
    rw [proximalMap_moreauEnvelope hφ hconv hlsc hlam hmu_pos 0, smul_zero, zero_add, hmu_coe]
    simp only [x_eps, mu]; congr 1; field_simp
  set ψ : H → EReal := fun y ↦ (moreauEnvelope φ lam y : EReal)
  have hsub : ((mu : ℝ)⁻¹ • (0 - x_eps)) ∈ subdifferential (innerₗ H) ψ x_eps := by
    rw [hx_eq_q]
    exact smul_sub_proximalMap_mem_subdifferential (isProper_coe_moreauEnvelope φ lam)
      (convex_epigraph_coe_moreauEnvelope hφ hconv hlsc hlam)
      (lowerSemicontinuous_coe_moreauEnvelope hφ hconv hlsc hlam) hmu_pos 0
  have hgrad_eq : ∇ (moreauEnvelope φ lam) x_eps = (mu : ℝ)⁻¹ • (0 - x_eps) := by
    simpa only [ψ, EReal.toReal_coe] using gradient_toReal_eq_of_mem_subdifferential hsub
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
      ((differentiable_moreauEnvelope hφ hconv hlsc hlam) x_eps)
  have hgrad_zero : ∇ (moreauEnvelope φ lam) x_eps + eps • x_eps = 0 := by
    rw [hgrad_eq, hmu_coe, inv_inv, zero_sub, smul_neg, neg_add_cancel]
  exact ⟨hgrad_zero,
    (isMinOn_moreauTikhonov_iff_gradient_eq_zero hφ hconv hlsc hlam heps.le x_eps).1 hgrad_zero⟩

/-- **Existence, uniqueness, and closed-form formula for the Tikhonov-perturbed Moreau envelope.**
For `0 < lam` and `0 < eps`, `((lam : ℝ) * eps + 1)⁻¹ • proximalMap φ (lam + eps.toNNReal⁻¹) 0` is
the unique global minimizer of `y ↦ moreauEnvelope φ lam y + (eps / 2) * ‖y‖ ^ 2` on `H`. -/
theorem existsUnique_isMinOn_moreauEnvelope_add_half_norm_sq (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ≥0} (hlam : 0 < lam) {eps : ℝ} (heps : 0 < eps) :
    ∃! x : H, IsMinOn (fun y ↦ moreauEnvelope φ lam y + (eps / 2) * ‖y‖ ^ 2) univ x := by
  set x_eps := ((lam : ℝ) * eps + 1)⁻¹ • proximalMap φ (lam + eps.toNNReal⁻¹) 0
  obtain ⟨hgrad_zero, hmin⟩ := isMinOn_moreauTikhonov_smul_proximalMap hφ hconv hlsc hlam heps
  refine ⟨x_eps, hmin, fun y hy ↦ ?_⟩
  have hsc := strong_convexity_moreauEnvelope_add_half_norm_sq hφ hconv hlsc hlam eps x_eps y
  rw [hgrad_zero, inner_zero_left, add_zero] at hsc
  have hle : moreauEnvelope φ lam y + (eps / 2) * ‖y‖ ^ 2 ≤
      moreauEnvelope φ lam x_eps + (eps / 2) * ‖x_eps‖ ^ 2 := hy (mem_univ x_eps)
  have hsq0 : ‖y - x_eps‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) (half_pos heps)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))

end MinimalNormAndTikhonov

/-! ### 5. Concrete witnesses and hypothesis sharpness -/

section Witnesses

/-- **Active witness on the quadratic energy `φ y = ‖y‖ ^ 2 / 2`.** On any nontrivial Hilbert
space
`H`, for `lam = 1`, `mu = 2`, and `eps = 1`, the quadratic functional simultaneously inhabits all
hypotheses and verifies nontrivial values for resolvent parameter sensitivity, nested Moreau
composition, the parameter derivative at `r = 1`, and Tikhonov minimization. -/
theorem moreauCalculus_half_norm_sq_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (φ : H → EReal) (x : H),
      IsProper φ ∧ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} ∧ LowerSemicontinuous φ ∧
      x ≠ 0 ∧
      proximalMap φ 1 x = (2⁻¹ : ℝ) • x ∧
      proximalMap φ 2 x = (3⁻¹ : ℝ) • x ∧
      moreauEnvelope (fun y ↦ (moreauEnvelope φ 1 y : EReal)) 2 x = ‖x‖ ^ 2 / 8 ∧
      HasDerivAt (fun s : ℝ ↦ moreauEnvelope φ s.toNNReal x) (-(‖x‖ ^ 2) / 8) 1 ∧
      IsMinOn (fun y ↦ moreauEnvelope φ 1 y + (1 / 2 : ℝ) * ‖y‖ ^ 2) univ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let φ : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  have hφ : IsProper φ := isProper_half_norm_sq
  have hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := convex_epigraph_half_norm_sq
  have hlsc : LowerSemicontinuous φ := lowerSemicontinuous_half_norm_sq
  refine ⟨φ, x, hφ, hconv, hlsc, hx, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [φ, proximalMap_half_norm_sq, NNReal.coe_one]; norm_num
  · simp only [φ, proximalMap_half_norm_sq, NNReal.coe_ofNat]; norm_num
  · rw [moreauEnvelope_moreauEnvelope hφ hconv hlsc zero_lt_one two_pos x]
    simp only [φ, moreauEnvelope_half_norm_sq]; push_cast; ring
  · convert hasDerivAt_moreauEnvelope_param hφ hconv hlsc x zero_lt_one using 1
    rw [show (1 : ℝ).toNNReal = 1 by simp]
    simp only [φ, proximalMap_half_norm_sq, NNReal.coe_one, inv_one, one_smul]
    have hsub : x - (1 + (1 : ℝ))⁻¹ • x = (2⁻¹ : ℝ) • x := by
      calc x - (1 + (1 : ℝ))⁻¹ • x
          = (1 - (1 + (1 : ℝ))⁻¹) • x := by rw [sub_smul, one_smul]
        _ = (2⁻¹ : ℝ) • x := by congr 1; norm_num
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
  · simpa [φ] using
      (isMinOn_moreauTikhonov_smul_proximalMap hφ hconv hlsc zero_lt_one zero_lt_one).2

/-- **Sharpness of `0 < r` in `hasDerivAt_moreauEnvelope_param`.** For the smooth convex quadratic
energy `φ y = (y ^ 2 / 2 : EReal)` on `ℝ` at `x = 2`, the truncated parameter map
`s ↦ moreauEnvelope φ s.toNNReal 2` equals `2` for `s ≤ 0` and `2 / (1 + s)` for `s ≥ 0`, hence is
not differentiable at `r = 0`. -/
theorem not_differentiableAt_moreauEnvelope_param_zero_half_norm_sq :
    ¬ DifferentiableAt ℝ
      (fun s : ℝ ↦ moreauEnvelope (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) s.toNNReal 2) 0 := by
  set f : ℝ → ℝ :=
    fun s ↦ moreauEnvelope (fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) s.toNNReal 2
  have hf_val (s : ℝ) : f s = 2 / (1 + max s 0) := by
    simp only [f, moreauEnvelope_half_norm_sq, Real.coe_toNNReal', Real.norm_ofNat]
    have hpos : 0 < 1 + max s 0 := by positivity
    field_simp
  intro hdiff
  have hleft : HasDerivWithinAt f 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const 0 (Iic 0) 2).congr
      (fun s hs ↦ by rw [hf_val s, max_eq_right hs]; norm_num) (by simp [hf_val])
  have hright : HasDerivWithinAt f (-2) (Ici 0) 0 := by
    have hg : HasDerivAt (fun s : ℝ ↦ 2 / (1 + s)) (-2) 0 := by
      have h2 := ((hasDerivAt_id 0).const_add 1).inv (by norm_num : (1 : ℝ) + 0 ≠ 0)
      simpa [div_eq_mul_inv] using h2.const_mul (2 : ℝ)
    exact hg.hasDerivWithinAt.congr
      (fun s (hs : 0 ≤ s) ↦ by rw [hf_val s, max_eq_left hs]) (by simp [hf_val])
  have hd0 : deriv f 0 = 0 :=
    (uniqueDiffOn_Iic 0 0 Set.self_mem_Iic).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hleft
  have hd1 : deriv f 0 = -2 :=
    (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hright
  linarith

/-- **Sharpness of convexity for single-valuedness of the resolvent.** The proper lower
semicontinuous nonconvex indicator of `{-1, 1} ⊆ ℝ` has two distinct proximal minimizers
`moreauYosidaResolvent φ 1 0 = {-1, 1}` at `x = 0`. -/
theorem exists_nonconvex_moreauYosidaResolvent_pair :
    ∃ φ : ℝ → EReal, IsProper φ ∧ LowerSemicontinuous φ ∧
      (-1 : ℝ) ∈ moreauYosidaResolvent φ 1 0 ∧
      (1 : ℝ) ∈ moreauYosidaResolvent φ 1 0 := by
  let S : Set ℝ := {-1, 1}
  have hS_closed : IsClosed S := ((Set.finite_singleton (1 : ℝ)).insert (-1)).isClosed
  have hmem (u : ℝ) (hu : u ∈ S) (hu_sq : u ^ 2 = 1) :
      u ∈ moreauYosidaResolvent (erealIndicator S) 1 0 := by
    rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    simp only [coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, Real.dist_eq, zero_sub, sq_abs,
      NNReal.coe_one, mul_one]
    by_cases hz : z ∈ S
    · have hz_sq : z ^ 2 = 1 := by rcases hz with rfl | rfl <;> norm_num
      simp [erealIndicator_of_mem hu, erealIndicator_of_mem hz, hu_sq, hz_sq]
    · simp [erealIndicator_of_notMem hz]
  exact ⟨erealIndicator S, isProper_erealIndicator_iff.2 ⟨1, by simp [S]⟩,
    lowerSemicontinuous_erealIndicator_iff.2 hS_closed,
    hmem (-1) (by simp [S]) (by norm_num),
    hmem 1 (by simp [S]) (by norm_num)⟩

end Witnesses

end Optimization

end

end
