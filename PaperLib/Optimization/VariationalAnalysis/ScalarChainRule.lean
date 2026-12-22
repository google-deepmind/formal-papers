/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Function.Minimizer
import TauCeti.Analysis.Convex.MongeAmpere.Cone

/-!
# Smooth Outer Chain Rule, Quadratic Proximal Perturbations, and Squared Positive-Part Penalties

This module develops reusable variational and convex subdifferential calculus for quadratic proximal
perturbations, smooth scalar outer compositions, and augmented-Lagrangian squared positive-part
penalties:

1. **Quadratic proximal perturbations and constrained strongly convex minimizers**:
   `VariationalAnalysis.strongConvexOn_add_half_quad` establishes `(σ * lamMin)`-strong convexity
   under symmetric coercive quadratic perturbations on arbitrary real inner product spaces, and
   `VariationalAnalysis.existsUnique_isMinOn_add_half_quad` proves existence and uniqueness of
   constrained minimizers over nonempty closed convex sets in finite dimensions via
   `StrongConvexOn.existsUnique_isMinOn`.
2. **Clarke generalized gradient chain rule for smooth scalar outer maps**:
   `VariationalAnalysis.clarkeDirDeriv_comp_of_hasStrictDerivAt` and
   `VariationalAnalysis.clarkeSubdiff_comp_of_hasStrictDerivAt` prove the exact scalar multiplier
   chain rule on real seminormed spaces for strictly differentiable outer maps `F : ℝ → ℝ` without
   sign restrictions on `f'`; `VariationalAnalysis.clarkeGradSubdiff_comp_of_hasStrictDerivAt`,
   `VariationalAnalysis.clarkeGradSubdiff_comp_of_contDiff_of_continuousAt`, and
   `VariationalAnalysis.clarkeGradSubdiff_comp_of_contDiff` give the Riesz-identified Hilbert-space
   and finite-dimensional specializations.
3. **Convexity and exact subdifferential of shifted squared positive-part penalties**:
   `VariationalAnalysis.shiftedPosPartSq` defines `t ↦ (1 / (2 * ρ)) * (max 0 (u + ρ * t)) ^ 2`,
   with `C¹` derivative calculus (`VariationalAnalysis.hasDerivAt_shiftedPosPartSq`,
   `VariationalAnalysis.contDiff_shiftedPosPartSq`), composite convexity on general real modules
   (`VariationalAnalysis.convexOn_shiftedPosPartSq_comp`), and exact convex subdifferential formulas
   in Hilbert spaces and finite dimensions
   (`VariationalAnalysis.subdifferential_shiftedPosPartSq_comp_of_continuousAt`,
   `VariationalAnalysis.subdifferential_half_max_zero_sq_of_continuousAt`,
   `VariationalAnalysis.subdifferential_shiftedPosPartSq_comp`,
   `VariationalAnalysis.convexOn_and_subdifferential_half_div_max_zero_sq`,
   `VariationalAnalysis.subdifferential_half_max_zero_sq`).
4. **Nontrivial benchmarks and sharpness**:
   `VariationalAnalysis.exists_unique_minimizer_outside_origin_and_sharpness` and
   `VariationalAnalysis.subdifferential_shiftedPosPartSq_norm_zero_and_clarke_neg_norm`.

## Main declarations

- `VariationalAnalysis.strongConvexOn_add_half_quad`,
  `VariationalAnalysis.existsUnique_isMinOn_add_half_quad`.
- `VariationalAnalysis.clarkeDirDeriv_comp_of_hasStrictDerivAt`,
  `VariationalAnalysis.clarkeSubdiff_comp_of_hasStrictDerivAt`,
  `VariationalAnalysis.clarkeGradSubdiff_comp_of_hasStrictDerivAt`,
  `VariationalAnalysis.clarkeGradSubdiff_comp_of_contDiff_of_continuousAt`,
  `VariationalAnalysis.clarkeGradSubdiff_comp_of_contDiff`.
- `VariationalAnalysis.shiftedPosPartSq`,
  `VariationalAnalysis.hasDerivAt_shiftedPosPartSq`,
  `VariationalAnalysis.contDiff_shiftedPosPartSq`,
  `VariationalAnalysis.convexOn_shiftedPosPartSq_comp`,
  `VariationalAnalysis.subdifferential_shiftedPosPartSq_comp_of_continuousAt`,
  `VariationalAnalysis.subdifferential_half_max_zero_sq_of_continuousAt`,
  `VariationalAnalysis.subdifferential_shiftedPosPartSq_comp`,
  `VariationalAnalysis.convexOn_and_subdifferential_half_div_max_zero_sq`,
  `VariationalAnalysis.subdifferential_half_max_zero_sq`.
- `VariationalAnalysis.exists_unique_minimizer_outside_origin_and_sharpness`,
  `VariationalAnalysis.subdifferential_shiftedPosPartSq_norm_zero_and_clarke_neg_norm`.

## References

* Christian Kanzow, Tanja Neder, *An adaptive proximal safeguarded augmented Lagrangian method
  for nonsmooth DC problems with convex constraints*, arXiv:2505.15369 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Quadratic Proximal Perturbations and Strongly Convex Minimizers -/

section QuadraticStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Adding a symmetric coercive quadratic perturbation
`x ↦ (σ / 2) * ⟪x - x₀, Q (x - x₀)⟫_ℝ` (`σ > 0`, `⟪v, Q v⟫_ℝ ≥ lamMin * ‖v‖ ^ 2`) to a convex
function `φ : H → ℝ` on a real inner product space `H` produces a `(σ * lamMin)`-strongly convex
function on `Set.univ`. -/
theorem strongConvexOn_add_half_quad {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {Q : H →L[ℝ] H} (hQ_symm : ∀ u v : H, ⟪u, Q v⟫_ℝ = ⟪Q u, v⟫_ℝ)
    {lamMin : ℝ} (hQ_pd : ∀ v : H, lamMin * ‖v‖ ^ 2 ≤ ⟪v, Q v⟫_ℝ)
    {σ : ℝ} (hσ : 0 < σ) (x₀ : H) :
    StrongConvexOn Set.univ (σ * lamMin)
      (fun x ↦ φ x + (σ / 2) * ⟪x - x₀, Q (x - x₀)⟫_ℝ) := by
  rw [strongConvexOn_iff_convex]
  have hquad_conv : ConvexOn ℝ Set.univ
      (fun x ↦ (σ / 2) * ⟪x - x₀, Q (x - x₀)⟫_ℝ - (σ * lamMin / 2) * ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set u := x - x₀
    set v := y - x₀
    have huv : a • x + b • y - x₀ = a • u + b • v := by
      dsimp only [u, v]
      conv_lhs => rw [show x₀ = (a + b) • x₀ by rw [hab, one_smul]]
      rw [add_smul, smul_sub, smul_sub]
      abel
    have ha_sq : a ^ 2 = a - a * b := by nlinarith
    have hb_sq : b ^ 2 = b - a * b := by nlinarith
    have hQ_comb : ⟪a • u + b • v, Q (a • u + b • v)⟫_ℝ =
        a * ⟪u, Q u⟫_ℝ + b * ⟪v, Q v⟫_ℝ - a * b * ⟪u - v, Q (u - v)⟫_ℝ := by
      have h1 : ⟪a • u + b • v, Q (a • u + b • v)⟫_ℝ =
          a ^ 2 * ⟪u, Q u⟫_ℝ + 2 * a * b * ⟪u, Q v⟫_ℝ + b ^ 2 * ⟪v, Q v⟫_ℝ := by
        rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hQ_symm v u, real_inner_comm (Q v) u]
        ring
      have h2 : ⟪u - v, Q (u - v)⟫_ℝ = ⟪u, Q u⟫_ℝ - 2 * ⟪u, Q v⟫_ℝ + ⟪v, Q v⟫_ℝ := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hQ_symm v u,
          real_inner_comm (Q v) u]
        ring
      rw [h1, h2, ha_sq, hb_sq]
      ring
    have hnorm_comb : ‖a • x + b • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right,
        ha_sq, hb_sq]
      ring
    have hpd : lamMin * ‖x - y‖ ^ 2 ≤ ⟪u - v, Q (u - v)⟫_ℝ :=
      (show u - v = x - y by dsimp only [u, v]; abel) ▸ hQ_pd (x - y)
    rw [huv, hQ_comb, hnorm_comb]
    nlinarith [mul_le_mul_of_nonneg_left hpd (mul_nonneg (half_pos hσ).le (mul_nonneg ha hb))]
  have heq : (fun x ↦ φ x + (σ / 2) * ⟪x - x₀, Q (x - x₀)⟫_ℝ - (σ * lamMin / 2) * ‖x‖ ^ 2) =
      fun x ↦ φ x + ((σ / 2) * ⟪x - x₀, Q (x - x₀)⟫_ℝ - (σ * lamMin / 2) * ‖x‖ ^ 2) :=
    funext fun _ ↦ by ring
  exact heq ▸ hφ.add hquad_conv

end QuadraticStrongConvexity

section UniqueMinimizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- In a finite-dimensional real inner product space `H`, adding a positive-definite symmetric
quadratic proximal term `z ↦ (σ / 2) * ⟪z - x₀, Q (z - x₀)⟫_ℝ` (`lamMin > 0`, `σ > 0`) to a convex
function `φ : H → ℝ` yields a unique constrained minimizer over any nonempty closed convex set `C`.
-/
theorem existsUnique_isMinOn_add_half_quad {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {Q : H →L[ℝ] H} (hQ_symm : ∀ u v : H, ⟪u, Q v⟫_ℝ = ⟪Q u, v⟫_ℝ)
    {lamMin : ℝ} (hlam : 0 < lamMin) (hQ_pd : ∀ v : H, lamMin * ‖v‖ ^ 2 ≤ ⟪v, Q v⟫_ℝ)
    {σ : ℝ} (hσ : 0 < σ) (x₀ : H)
    {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) :
    ∃! x, x ∈ C ∧ IsMinOn (fun z ↦ φ z + (σ / 2) * ⟪z - x₀, Q (z - x₀)⟫_ℝ) C x := by
  have hsc := strongConvexOn_add_half_quad hφ hQ_symm hQ_pd hσ x₀
  have hμ : 0 < σ * lamMin := mul_pos hσ hlam
  have hsc_C : StrongConvexOn C (σ * lamMin)
      (fun z ↦ φ z + (σ / 2) * ⟪z - x₀, Q (z - x₀)⟫_ℝ) :=
    ⟨hC_conv, fun _ _ _ _ _ _ ha hb hab ↦ hsc.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hcont : Continuous (fun z ↦ φ z + (σ / 2) * ⟪z - x₀, Q (z - x₀)⟫_ℝ) :=
    (hsc.convexOn fun _ ↦ by positivity).locallyLipschitz.continuous
  exact hsc_C.existsUnique_isMinOn hμ hC_cl.isComplete hC_ne
    hcont.continuousOn.lowerSemicontinuousOn

end UniqueMinimizer

/-! ### Clarke Generalized Gradient Chain Rule for Smooth Scalar Outer Maps -/

section SeminormedChainRule

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma limsup_ereal_eq_of_sub_tendsto_zero {α : Type*} {l : Filter α}
    {u w : α → ℝ} (h0 : Tendsto (fun p ↦ u p - w p) l (𝓝 0)) :
    Filter.limsup (fun p ↦ (u p : EReal)) l = Filter.limsup (fun p ↦ (w p : EReal)) l := by
  have hle : ∀ (a b : α → ℝ), Tendsto (fun p ↦ a p - b p) l (𝓝 0) →
      Filter.limsup (fun p ↦ (a p : EReal)) l ≤ Filter.limsup (fun p ↦ (b p : EReal)) l := by
    intro a b hab
    have hdecomp : (fun p ↦ (a p : EReal)) =
        (fun p ↦ (b p : EReal)) + (fun p ↦ ((a p - b p : ℝ) : EReal)) := by
      ext p
      change (a p : EReal) = (b p : EReal) + ((a p - b p : ℝ) : EReal)
      rw [← EReal.coe_add, add_sub_cancel]
    rw [hdecomp]
    rcases eq_or_ne l ⊥ with rfl | hne
    · simp
    · have : l.NeBot := ⟨hne⟩
      have hlim0 : Filter.limsup (fun p ↦ ((a p - b p : ℝ) : EReal)) l = 0 :=
        ((continuous_coe_real_ereal.tendsto 0).comp hab).limsup_eq
      refine (EReal.limsup_add_le (.inr (by rw [hlim0]; exact EReal.zero_ne_top))
        (.inr (by rw [hlim0]; exact EReal.zero_ne_bot))).trans ?_
      rw [hlim0, add_zero]
  exact le_antisymm (hle u w h0) (hle w u (by simpa only [neg_sub, neg_zero] using h0.neg))

/-- **Clarke directional derivative chain rule for strictly differentiable scalar outer maps.** If
`φ : E → ℝ` is locally Lipschitz at `x` on a real seminormed space `E` and `F : ℝ → ℝ` has strict
derivative `f'` at `φ x`, then `clarkeDirDeriv (F ∘ φ) x v = clarkeDirDeriv (f' • φ) x v` for every
`v : E`. -/
theorem clarkeDirDeriv_comp_of_hasStrictDerivAt {F : ℝ → ℝ} {f' : ℝ} {φ : E → ℝ} {x : E}
    (hφ : IsLocallyLipschitzAt φ x) (hF : HasStrictDerivAt F f' (φ x)) (v : E) :
    clarkeDirDeriv (F ∘ φ) x v = clarkeDirDeriv (f' • φ) x v := by
  have hφ_cont : ContinuousAt φ x := hφ.continuousAt
  obtain ⟨K, hK_nn, U, hU, hK_lip⟩ := hφ
  have hdiff_tendsto : Tendsto
      (fun p : E × ℝ ↦
        (F (φ (p.1 + p.2 • v)) - F (φ p.1)) / p.2 -
          f' * ((φ (p.1 + p.2 • v) - φ p.1) / p.2))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (K * ‖v‖ + 1)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hstrict := (hasDerivAtFilter_iff_isLittleO.1 hF).bound hδ_pos
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.1 hstrict
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1 hφ_cont η hη_pos
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hr))
      (Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < 2 * (‖v‖ + 1))))] with p ⟨hy, ht₀, ht₁⟩
    have hy_r : p.1 ∈ Metric.ball x r := Metric.ball_subset_ball (half_le_self hr.le) hy
    have hyt_r : p.1 + p.2 • v ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, show p.1 + p.2 • v - x = p.2 • v + (p.1 - x) by abel]
      have hy' : ‖p.1 - x‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have htv : ‖p.2 • v‖ < r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht₀.le]
        calc p.2 * ‖v‖ ≤ p.2 * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
          _ < (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht₁ (by positivity)
          _ = r / 2 := by field_simp
      exact (norm_add_le _ _).trans_lt ((add_lt_add htv hy').trans_eq (add_halves r))
    have hlip_bd : |φ (p.1 + p.2 • v) - φ p.1| ≤ K * (p.2 * ‖v‖) := by
      have h := hK_lip (p.1 + p.2 • v)
        (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hyt_r))
        p.1 (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hy_r))
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le] at h
    have hφ1_lt : dist (φ p.1) (φ x) < η :=
      hball₂ (Metric.ball_subset_ball (min_le_right _ _) hy_r)
    have hφ2_lt : dist (φ (p.1 + p.2 • v)) (φ x) < η :=
      hball₂ (Metric.ball_subset_ball (min_le_right _ _) hyt_r)
    have hprod_mem : (φ (p.1 + p.2 • v), φ p.1) ∈ Metric.ball (φ x, φ x) η := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hφ2_lt hφ1_lt
    have hF_bd : |F (φ (p.1 + p.2 • v)) - F (φ p.1) -
        f' * (φ (p.1 + p.2 • v) - φ p.1)| ≤ δ * |φ (p.1 + p.2 • v) - φ p.1| := by
      have h := hη hprod_mem
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using h
    rw [Real.dist_eq, sub_zero,
      show (F (φ (p.1 + p.2 • v)) - F (φ p.1)) / p.2 -
          f' * ((φ (p.1 + p.2 • v) - φ p.1) / p.2) =
        (F (φ (p.1 + p.2 • v)) - F (φ p.1) - f' * (φ (p.1 + p.2 • v) - φ p.1)) / p.2 by ring,
      abs_div, abs_of_pos ht₀]
    have hq_le : |φ (p.1 + p.2 • v) - φ p.1| / p.2 ≤ K * ‖v‖ := by
      rw [div_le_iff₀ ht₀]
      linarith
    calc |F (φ (p.1 + p.2 • v)) - F (φ p.1) - f' * (φ (p.1 + p.2 • v) - φ p.1)| / p.2
        ≤ (δ * |φ (p.1 + p.2 • v) - φ p.1|) / p.2 := div_le_div_of_nonneg_right hF_bd ht₀.le
      _ = δ * (|φ (p.1 + p.2 • v) - φ p.1| / p.2) := mul_div_assoc δ _ _
      _ ≤ δ * (K * ‖v‖) := mul_le_mul_of_nonneg_left hq_le hδ_pos.le
      _ < δ * (K * ‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
      _ = ε := div_mul_cancel₀ ε (by positivity)
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  refine limsup_ereal_eq_of_sub_tendsto_zero (hdiff_tendsto.congr fun p ↦ ?_)
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Clarke generalized gradient chain rule for strictly differentiable scalar outer maps.** If
`φ : E → ℝ` is locally Lipschitz at `x` on a real seminormed space `E` and `F : ℝ → ℝ` has strict
derivative `f'` at `φ x`, then `clarkeSubdiff (F ∘ φ) x = f' • clarkeSubdiff φ x`. -/
theorem clarkeSubdiff_comp_of_hasStrictDerivAt {F : ℝ → ℝ} {f' : ℝ} {φ : E → ℝ} {x : E}
    (hφ : IsLocallyLipschitzAt φ x) (hF : HasStrictDerivAt F f' (φ x)) :
    clarkeSubdiff (F ∘ φ) x = f' • clarkeSubdiff φ x := by
  have heq : clarkeSubdiff (F ∘ φ) x = clarkeSubdiff (f' • φ) x := by
    ext ξ
    simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_comp_of_hasStrictDerivAt hφ hF]
  rw [heq, clarkeSubdiff_smul hφ f']

end SeminormedChainRule

private lemma clarkeGradSubdiff_eq_subdifferential_innerₗ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {x : H}
    (hφ : ConvexOn ℝ Set.univ φ) (hcont : ContinuousAt φ x) :
    clarkeGradSubdiff φ x =
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x := by
  rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hφ hcont]
  ext g
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [mem_ofPred_eq, innerₗ_apply_apply, real_inner_comm]

section HilbertChainRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Hilbert-space Clarke chain rule for strictly differentiable scalar outer maps.** On a real
Hilbert space `H`, if `φ : H → ℝ` is locally Lipschitz at `x` and `F : ℝ → ℝ` has strict derivative
`f'` at `φ x`, then `clarkeGradSubdiff (F ∘ φ) x = f' • clarkeGradSubdiff φ x`. -/
theorem clarkeGradSubdiff_comp_of_hasStrictDerivAt {F : ℝ → ℝ} {f' : ℝ} {φ : H → ℝ} {x : H}
    (hφ : IsLocallyLipschitzAt φ x) (hF : HasStrictDerivAt F f' (φ x)) :
    clarkeGradSubdiff (F ∘ φ) x = f' • clarkeGradSubdiff φ x := by
  have heq : clarkeGradSubdiff (F ∘ φ) x = clarkeGradSubdiff (f' • φ) x := by
    ext g
    simp only [mem_clarkeGradSubdiff_iff_forall_inner_le,
      clarkeDirDeriv_comp_of_hasStrictDerivAt hφ hF]
  rw [heq, clarkeGradSubdiff_smul hφ f']

/-- **Hilbert-space Clarke chain rule for `C¹` outer maps on convex inner functions.** On a real
Hilbert space `H`, if `F : ℝ → ℝ` is `C¹` (`ContDiff ℝ 1 F`) and `φ : H → ℝ` is convex on
`Set.univ` and continuous at `x`, then
`clarkeGradSubdiff (F ∘ φ) x = deriv F (φ x) • ∂φ(x)`. -/
theorem clarkeGradSubdiff_comp_of_contDiff_of_continuousAt {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {x : H} (hcont : ContinuousAt φ x) :
    clarkeGradSubdiff (F ∘ φ) x =
      deriv F (φ x) • TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x := by
  have hlip : IsLocallyLipschitzAt φ x :=
    isLocallyLipschitzAt_of_convexOn_of_continuousAt hφ hcont
  have hstrict : HasStrictDerivAt F (deriv F (φ x)) (φ x) :=
    hF.hasStrictDerivAt one_ne_zero
  rw [clarkeGradSubdiff_comp_of_hasStrictDerivAt hlip hstrict,
    clarkeGradSubdiff_eq_subdifferential_innerₗ hφ hcont]

end HilbertChainRule

section FiniteDimensionalChainRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Finite-dimensional Clarke chain rule for `C¹` outer maps on convex inner functions.** On a
finite-dimensional real inner product space `H`, if `F : ℝ → ℝ` is `C¹` and `φ : H → ℝ` is convex
on `Set.univ`, then `clarkeGradSubdiff (F ∘ φ) x = deriv F (φ x) • ∂φ(x)` for every `x : H`. -/
theorem clarkeGradSubdiff_comp_of_contDiff {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x : H) :
    clarkeGradSubdiff (F ∘ φ) x =
      deriv F (φ x) • TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x :=
  clarkeGradSubdiff_comp_of_contDiff_of_continuousAt hF hφ
    hφ.locallyLipschitz.continuous.continuousAt

end FiniteDimensionalChainRule

/-! ### Convexity and Exact Subdifferential of Squared Positive-Part Penalties -/

section ShiftedPosPartSqScalar

/-- The shifted squared positive-part penalty profile
`t ↦ (1 / (2 * ρ)) * (max 0 (u + ρ * t)) ^ 2` with penalty parameter `ρ : ℝ` and multiplier shift
`u : ℝ`. -/
noncomputable def shiftedPosPartSq (ρ u t : ℝ) : ℝ :=
  (1 / (2 * ρ)) * (max 0 (u + ρ * t)) ^ 2

/-- Definitional unfolding of `VariationalAnalysis.shiftedPosPartSq`. -/
theorem shiftedPosPartSq_def (ρ u : ℝ) :
    shiftedPosPartSq ρ u = fun t ↦ (1 / (2 * ρ)) * (max 0 (u + ρ * t)) ^ 2 := by rfl

/-- Pointwise evaluation of `VariationalAnalysis.shiftedPosPartSq`. -/
@[simp, grind =]
theorem shiftedPosPartSq_apply (ρ u t : ℝ) :
    shiftedPosPartSq ρ u t = (1 / (2 * ρ)) * (max 0 (u + ρ * t)) ^ 2 := by rfl

private lemma hasDerivAt_half_max_zero_sq (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (max 0 r) ^ 2) (max 0 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun r : ℝ ↦ (1 / 2 : ℝ) * (max 0 r) ^ 2) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with r hr
      rw [max_eq_left hr.le]
      ring
    rw [max_eq_left hs.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    have hmax : |max (0 : ℝ) h| ≤ |h| := by
      rw [abs_of_nonneg (le_max_left 0 h)]
      exact max_le (abs_nonneg h) (le_abs_self h)
    calc |(1 / 2 : ℝ) * (max 0 h * max 0 h)|
        = (1 / 2 : ℝ) * |max 0 h| * |max 0 h| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      _ ≤ (1 / 2 : ℝ) * |h| * |h| := by gcongr
      _ ≤ ε * |h| := by nlinarith [abs_nonneg h]
  · have hev : (fun r : ℝ ↦ (1 / 2 : ℝ) * (max 0 r) ^ 2) =ᶠ[𝓝 s]
        fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
      rw [max_eq_right hr.le]
    rw [max_eq_right hs.le]
    have hsq : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) s s := by
      convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1
      ring
    exact hsq.congr_of_eventuallyEq hev

/-- For `ρ > 0` and `u, t : ℝ`, `shiftedPosPartSq ρ u` has derivative `max 0 (u + ρ * t)` at `t`. -/
theorem hasDerivAt_shiftedPosPartSq {ρ : ℝ} (hρ : 0 < ρ) (u t : ℝ) :
    HasDerivAt (shiftedPosPartSq ρ u) (max 0 (u + ρ * t)) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ u + ρ * r) ρ t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul ρ).const_add u
  have hcomp := ((hasDerivAt_half_max_zero_sq (u + ρ * t)).comp t hlin).const_mul (1 / ρ)
  convert hcomp using 1
  · ext r
    simp only [shiftedPosPartSq_apply, Function.comp_apply]
    ring
  · field_simp [hρ.ne']

/-- For `ρ > 0` and `u : ℝ`, `shiftedPosPartSq ρ u` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_shiftedPosPartSq {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    ContDiff ℝ 1 (shiftedPosPartSq ρ u) :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_shiftedPosPartSq hρ u t).differentiableAt, by
    rw [show deriv (shiftedPosPartSq ρ u) = fun t ↦ max 0 (u + ρ * t) from
      funext fun t ↦ (hasDerivAt_shiftedPosPartSq hρ u t).deriv]
    exact continuous_const.max (continuous_const.add (continuous_const.mul continuous_id))⟩

private lemma monotone_shiftedPosPartSq {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    Monotone (shiftedPosPartSq ρ u) := fun a b hab ↦ by
  simp only [shiftedPosPartSq_apply]
  have hle := max_le_max_left 0 (add_le_add_right (mul_le_mul_of_nonneg_left hab hρ.le) u)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hle 2) (by positivity)

private lemma convexOn_shiftedPosPartSq {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    ConvexOn ℝ Set.univ (shiftedPosPartSq ρ u) :=
  MonotoneOn.convexOn_of_deriv convex_univ (contDiff_shiftedPosPartSq hρ u).continuous.continuousOn
    (fun t _ ↦ (hasDerivAt_shiftedPosPartSq hρ u t).differentiableAt.differentiableWithinAt)
    fun a _ b _ hab ↦ by
      rw [(hasDerivAt_shiftedPosPartSq hρ u a).deriv, (hasDerivAt_shiftedPosPartSq hρ u b).deriv]
      exact max_le_max_left 0 (add_le_add_right (mul_le_mul_of_nonneg_left hab hρ.le) u)

/-- Composing any convex function `c : E → ℝ` on a real module `E` with `shiftedPosPartSq ρ u`
(`ρ > 0`) yields a convex function on `Set.univ`. -/
theorem convexOn_shiftedPosPartSq_comp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) {c : E → ℝ} (hc : ConvexOn ℝ Set.univ c) :
    ConvexOn ℝ Set.univ (fun z ↦ shiftedPosPartSq ρ u (c z)) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab ↦
    (monotone_shiftedPosPartSq hρ u (hc.2 (mem_univ x) (mem_univ y) ha hb hab)).trans
      ((convexOn_shiftedPosPartSq hρ u).2 (mem_univ _) (mem_univ _) ha hb hab)⟩

end ShiftedPosPartSqScalar

section ShiftedPosPartSqHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space `H`, if `ρ > 0` and `c : H → ℝ` is convex on `Set.univ` and continuous
at `x`, then `∂(shiftedPosPartSq ρ u ∘ c)(x) = max 0 (u + ρ * c x) • ∂c(x)`. -/
theorem subdifferential_shiftedPosPartSq_comp_of_continuousAt {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ)
    {c : H → ℝ} (hc : ConvexOn ℝ Set.univ c) {x : H} (hcont : ContinuousAt c x) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (shiftedPosPartSq ρ u (c z) : EReal)) x =
      max 0 (u + ρ * c x) • TauCeti.subdifferential (innerₗ H) (fun z ↦ (c z : EReal)) x := by
  have hF_c1 : ContDiff ℝ 1 (shiftedPosPartSq ρ u) := contDiff_shiftedPosPartSq hρ u
  have hψ_conv : ConvexOn ℝ Set.univ (shiftedPosPartSq ρ u ∘ c) :=
    convexOn_shiftedPosPartSq_comp hρ u hc
  have hψ_cont : ContinuousAt (shiftedPosPartSq ρ u ∘ c) x :=
    hF_c1.continuous.continuousAt.comp hcont
  have hcl := clarkeGradSubdiff_comp_of_contDiff_of_continuousAt hF_c1 hc hcont
  rw [(hasDerivAt_shiftedPosPartSq hρ u (c x)).deriv,
    clarkeGradSubdiff_eq_subdifferential_innerₗ hψ_conv hψ_cont] at hcl
  exact hcl

/-- On a real Hilbert space `H`, if `c : H → ℝ` is convex on `Set.univ` and continuous at `x`, then
`∂(z ↦ (1 / 2) * (max 0 (c z)) ^ 2)(x) = max 0 (c x) • ∂c(x)`. -/
theorem subdifferential_half_max_zero_sq_of_continuousAt {c : H → ℝ}
    (hc : ConvexOn ℝ Set.univ c) {x : H} (hcont : ContinuousAt c x) :
    TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (((1 / 2 : ℝ) * (max 0 (c z)) ^ 2 : ℝ) : EReal)) x =
      max 0 (c x) • TauCeti.subdifferential (innerₗ H) (fun z ↦ (c z : EReal)) x := by
  simpa [shiftedPosPartSq_apply] using
    subdifferential_shiftedPosPartSq_comp_of_continuousAt zero_lt_one 0 hc hcont

end ShiftedPosPartSqHilbert

section ShiftedPosPartSqFiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- On a finite-dimensional real inner product space `H`, if `ρ > 0` and `c : H → ℝ` is convex on
`Set.univ`, then `∂(shiftedPosPartSq ρ u ∘ c)(x) = max 0 (u + ρ * c x) • ∂c(x)` for all `x : H`. -/
theorem subdifferential_shiftedPosPartSq_comp {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ)
    {c : H → ℝ} (hc : ConvexOn ℝ Set.univ c) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (shiftedPosPartSq ρ u (c z) : EReal)) x =
      max 0 (u + ρ * c x) • TauCeti.subdifferential (innerₗ H) (fun z ↦ (c z : EReal)) x :=
  subdifferential_shiftedPosPartSq_comp_of_continuousAt hρ u hc
    hc.locallyLipschitz.continuous.continuousAt

/-- Unfolded convexity and exact convex subdifferential formula for the shifted squared
positive-part penalty `z ↦ (1 / (2 * ρ)) * (max 0 (u + ρ * c z)) ^ 2` (`ρ > 0`) of a convex
function `c : H → ℝ` on a finite-dimensional real inner product space `H`. -/
theorem convexOn_and_subdifferential_half_div_max_zero_sq {c : H → ℝ} (hc : ConvexOn ℝ Set.univ c)
    {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ (1 / (2 * ρ)) * (max 0 (u + ρ * c z)) ^ 2) ∧
      ∀ x : H,
        TauCeti.subdifferential (innerₗ H)
            (fun z ↦ (((1 / (2 * ρ)) * (max 0 (u + ρ * c z)) ^ 2 : ℝ) : EReal)) x =
          max 0 (u + ρ * c x) •
            TauCeti.subdifferential (innerₗ H) (fun z ↦ (c z : EReal)) x :=
  ⟨convexOn_shiftedPosPartSq_comp hρ u hc, fun x ↦ subdifferential_shiftedPosPartSq_comp hρ u hc x⟩

/-- On a finite-dimensional real inner product space `H`, for any convex `c : H → ℝ` on `Set.univ`,
`∂(z ↦ (1 / 2) * (max 0 (c z)) ^ 2)(x) = max 0 (c x) • ∂c(x)` at every `x : H`. -/
theorem subdifferential_half_max_zero_sq {c : H → ℝ} (hc : ConvexOn ℝ Set.univ c) (x : H) :
    TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (((1 / 2 : ℝ) * (max 0 (c z)) ^ 2 : ℝ) : EReal)) x =
      max 0 (c x) • TauCeti.subdifferential (innerₗ H) (fun z ↦ (c z : EReal)) x :=
  subdifferential_half_max_zero_sq_of_continuousAt hc hc.locallyLipschitz.continuous.continuousAt

end ShiftedPosPartSqFiniteDimensional

/-! ### Nontrivial Benchmarks and Sharpness -/

section Witnesses

private lemma exists_unit_vector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] : ∃ e : H, ‖e‖ = 1 ∧ e ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ⟨‖v‖⁻¹ • v, ?_, smul_ne_zero (inv_ne_zero hvn) hv⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]

/-- On any nontrivial finite-dimensional real inner product space `H`:
1. There exist a nonempty closed convex halfspace `C = {z | 1 ≤ ⟪e, z⟫_ℝ}` excluding `0` and a
   nonzero vector `e ∈ C` that is the unique minimizer of `z ↦ (1 / 2) * ‖z‖ ^ 2` over `C`.
2. There exists a continuous `0`-strongly convex function `φ : H → ℝ` having no minimizer on
   `Set.univ`, showing sharpness of the hypothesis `0 < μ` in
   `StrongConvexOn.existsUnique_isMinOn`. -/
theorem exists_unique_minimizer_outside_origin_and_sharpness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] [FiniteDimensional ℝ H] :
    (∃ (C : Set H) (e : H),
      C = {z : H | 1 ≤ ⟪e, z⟫_ℝ} ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ (0 : H) ∉ C ∧
        e ≠ 0 ∧ ∀ y : H, (y ∈ C ∧ IsMinOn (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) C y) ↔ y = e) ∧
      (∃ φ : H → ℝ, Continuous φ ∧ StrongConvexOn Set.univ 0 φ ∧
        ¬ ∃ x : H, IsMinOn φ Set.univ x) := by
  obtain ⟨e, he_norm, he_ne⟩ := exists_unit_vector (H := H)
  refine ⟨?_, ?_⟩
  · let C : Set H := {z : H | 1 ≤ ⟪e, z⟫_ℝ}
    have heC : e ∈ C := by
      change 1 ≤ ⟪e, e⟫_ℝ
      rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
    have hC_ne : C.Nonempty := ⟨e, heC⟩
    have hC_cl : IsClosed C := isClosed_le continuous_const (continuous_const.inner continuous_id)
    have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb hab ↦ by
      change 1 ≤ ⟪e, a • x + b • y⟫_ℝ
      change 1 ≤ ⟪e, x⟫_ℝ at hx
      change 1 ≤ ⟪e, y⟫_ℝ at hy
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      nlinarith
    have h0_notMem : (0 : H) ∉ C := by
      change ¬ (1 ≤ ⟪e, (0 : H)⟫_ℝ)
      rw [inner_zero_right]
      norm_num
    have huniq := existsUnique_isMinOn_add_half_quad
      (convexOn_const (0 : ℝ) convex_univ)
      (Q := ContinuousLinearMap.id ℝ H) (fun u v ↦ rfl)
      (lamMin := 1) one_pos (fun v ↦ by simp)
      (σ := 1) one_pos (0 : H) hC_ne hC_cl hC_conv
    have hobj_eq :
        (fun z : H ↦ (0 : ℝ) + (1 / 2 : ℝ) * ⟪z - 0, ContinuousLinearMap.id ℝ H (z - 0)⟫_ℝ) =
          fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      ext z
      simp
    rw [hobj_eq] at huniq
    have he_min : IsMinOn (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) C e := fun z hz ↦ by
      change 1 ≤ ⟪e, z⟫_ℝ at hz
      have hnorm_ge : 1 ≤ ‖z‖ := by
        calc (1 : ℝ) ≤ ⟪e, z⟫_ℝ := hz
          _ ≤ ‖e‖ * ‖z‖ := real_inner_le_norm e z
          _ = ‖z‖ := by rw [he_norm, one_mul]
      change (1 / 2 : ℝ) * ‖e‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2
      rw [he_norm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hnorm_ge 2) (by norm_num)
    refine ⟨C, e, rfl, hC_ne, hC_cl, hC_conv, h0_notMem, he_ne, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
    · exact huniq.unique hy ⟨heC, he_min⟩
    · rintro rfl
      exact ⟨heC, he_min⟩
  · refine ⟨fun z ↦ ⟪e, z⟫_ℝ, continuous_const.inner continuous_id, ?_, ?_⟩
    · rw [strongConvexOn_iff_convex]
      simpa [zero_div, zero_mul, sub_zero] using ((innerSL ℝ e).toLinearMap.convexOn convex_univ)
    · rintro ⟨x, hx⟩
      have hle : ⟪e, x⟫_ℝ ≤ ⟪e, x - e⟫_ℝ := hx (mem_univ (x - e))
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he_norm, one_pow] at hle
      linarith

/-- On any nontrivial real Hilbert space `H`, for every `ρ > 0` and `u > 0`, the convex
subdifferential of `z ↦ shiftedPosPartSq ρ u ‖z‖` at `0` equals the closed ball
`Metric.closedBall 0 u` (which contains at least two distinct vectors), and the Clarke generalized
gradient of the concave map `z ↦ -‖z‖` at `0` equals `Metric.closedBall 0 1`. -/
theorem subdifferential_shiftedPosPartSq_norm_zero_and_clarke_neg_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] [CompleteSpace H]
    {ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 < u) :
    TauCeti.subdifferential (innerₗ H)
        (fun z : H ↦ (shiftedPosPartSq ρ u ‖z‖ : EReal)) 0 = Metric.closedBall (0 : H) u ∧
      (Metric.closedBall (0 : H) u).Nontrivial ∧
      clarkeGradSubdiff (fun z : H ↦ -‖z‖) 0 = Metric.closedBall (0 : H) 1 := by
  obtain ⟨e, he_norm, he_ne⟩ := exists_unit_vector (H := H)
  have hnorm0 : TauCeti.subdifferential (innerₗ H) (fun z : H ↦ (‖z‖ : EReal)) 0 =
      Metric.closedBall (0 : H) 1 := by
    simpa using TauCeti.subdifferential_mul_norm_sub_self (E := H) zero_le_one 0
  refine ⟨?_, ?_, ?_⟩
  · rw [subdifferential_shiftedPosPartSq_comp_of_continuousAt hρ u convexOn_univ_norm
      continuous_norm.continuousAt, norm_zero, mul_zero, add_zero, max_eq_right hu.le, hnorm0]
    ext g
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hu.ne', Metric.mem_closedBall, Metric.mem_closedBall,
      dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu,
      inv_mul_le_iff₀ hu, mul_one]
  · refine ⟨0, by simp [hu.le], u • e, ?_, (smul_ne_zero hu.ne' he_ne).symm⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hu.le, he_norm,
      mul_one]
  · have hcl := clarkeGradSubdiff_comp_of_contDiff_of_continuousAt (F := fun t : ℝ ↦ -t)
      contDiff_id.neg convexOn_univ_norm (x := (0 : H)) continuous_norm.continuousAt
    have hderiv : deriv (fun t : ℝ ↦ -t) ‖(0 : H)‖ = -1 := (hasDerivAt_id _).neg.deriv
    rw [show (fun t : ℝ ↦ -t) ∘ (fun z : H ↦ ‖z‖) = fun z : H ↦ -‖z‖ from rfl,
      hderiv, hnorm0] at hcl
    rw [hcl]
    ext g
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0), Metric.mem_closedBall,
      Metric.mem_closedBall, dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_neg, abs_one, inv_one, one_mul]

end Witnesses

end VariationalAnalysis
