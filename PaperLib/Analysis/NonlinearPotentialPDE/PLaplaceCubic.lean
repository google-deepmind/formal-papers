/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceSchauder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.MeasureTheory.Function.LocalRepresentative
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Interior `C³` Regularity for Nondegenerate Metric `p`-Laplace Equations

This module proves the interior `C³` bootstrap needed for the Tolksdorf--Lieberman theorem at
interior non-critical points where `v x₀ ≠ 0` or `2 ≤ p`:

* `exists_contDiffOn_one_holder_fderiv_signedPower_comp`: for `1 < p`, `v ∈ C^{1,α}(B_R(x₀))`, and
  `v x₀ ≠ 0 ∨ 2 ≤ p`, the composition `signedPower p ∘ v` is `C^{1,γ}` on a smaller ball.
* `contDiffAt_three_of_weakMetricPLaplace`: for a nondegenerate `C^{2,γ}` solution of
  `-div(ρ A_G(∇v)) = f` with `C³` metric coefficients `ρ, G` and `C^{1,γ}` forcing `f`, each
  coordinate derivative `w_k = ∂_k v` belongs to `H²_loc` by interior `H²` regularity for Lipschitz
  principal coefficients, its directional derivative `D_{km} = ∂_m w_k ∈ H¹_loc` solves a
  divergence-form elliptic equation with `γ`-Hölder coefficients and data, and interior Schauder
  regularity upgrades `∂_m ∂_k v` to `C¹`, yielding `ContDiffAt ℝ 3 v x₀`.
-/

public section

noncomputable section

open InnerProductSpace Filter LineDeriv MeasureTheory Metric Set Topology TopologicalSpace
open TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.PDE

variable {n : ℕ}

/-! ### 1. `C^{1,γ}` Regularity of `signedPower p ∘ v` -/

section SignedPowerHolder

private lemma holderOnWith_of_norm_sub_le' {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {S : Set E} {α : ℝ≥0} {C : ℝ} (hC : 0 ≤ C) {f : E → F}
    (hf : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * dist x y ^ (α : ℝ)) :
    HolderOnWith C.toNNReal α f S := by
  intro x hx y hy
  rw [edist_dist, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hf x hx y hy)

private lemma norm_sub_le_of_holderOnWith' {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {S : Set E} {K α : ℝ≥0} {f : E → F}
    (hf : HolderOnWith K α f S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f x - f y‖ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
  simpa only [dist_eq_norm] using hf.dist_le_of_le hx hy le_rfl

private lemma holderOnWith_of_le_exp_ball {F : Type*} [NormedAddCommGroup F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    {β γ K : ℝ≥0} (hγβ : γ ≤ β) {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hf : HolderOnWith K β f (ball x₀ r)) :
    ∃ K' : ℝ≥0, HolderOnWith K' γ f (ball x₀ r) := by
  let D : ℝ := (2 * r) ^ ((β : ℝ) - γ)
  have hD : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  refine ⟨((K : ℝ) * D).toNNReal, holderOnWith_of_norm_sub_le' (by positivity) fun x hx y hy ↦ ?_⟩
  have h1 := norm_sub_le_of_holderOnWith' hf hx hy
  by_cases hxy : dist x y = 0
  · have h0 : dist x y ^ (β : ℝ) ≤ D * dist x y ^ (γ : ℝ) := by
      rw [hxy]
      by_cases hβ : (β : ℝ) = 0
      · have hγ0 : (γ : ℝ) = 0 := le_antisymm
          ((NNReal.coe_le_coe.mpr hγβ).trans_eq hβ) γ.coe_nonneg
        simp [hβ, hγ0, D]
      · rw [Real.zero_rpow hβ]; positivity
    exact h1.trans ((mul_le_mul_of_nonneg_left h0 K.coe_nonneg).trans_eq (by ring))
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have hle : dist x y ≤ 2 * r := by
      have := (dist_triangle x x₀ y).trans_eq (by rw [dist_comm x₀ y])
      linarith [mem_ball.mp hx, mem_ball.mp hy]
    have hsub : (0 : ℝ) ≤ (β : ℝ) - γ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hγβ)
    have hrp : dist x y ^ (β : ℝ) ≤ D * dist x y ^ (γ : ℝ) := by
      rw [← sub_add_cancel (β : ℝ) γ, Real.rpow_add hpos]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hle hsub) (by positivity)
    exact h1.trans ((mul_le_mul_of_nonneg_left hrp K.coe_nonneg).trans_eq (by ring))

private lemma holderOnWith_of_lipschitz_ball {F : Type*} [NormedAddCommGroup F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {γ : ℝ≥0} (hγ1 : (γ : ℝ) ≤ 1) {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hlip : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ‖f x - f y‖ ≤ L * dist x y) :
    ∃ K : ℝ≥0, HolderOnWith K γ f (ball x₀ r) :=
  holderOnWith_of_le_exp_ball hr (by exact_mod_cast hγ1) <|
    holderOnWith_of_norm_sub_le' hL fun x hx y hy ↦ by
      simpa only [NNReal.coe_one, Real.rpow_one] using hlip x hx y hy

private lemma exists_lipschitz_of_contDiffOn_one_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r : ℝ} (hrR : r < R)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F} (hf : ContDiffOn ℝ 1 f (ball x₀ R)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ‖f x - f y‖ ≤ L * dist x y := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (closedBall_subset_ball hrR))
  refine ⟨max L 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm]
  exact (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le (C := max L 0)
    (fun z hz ↦ (hf.differentiableOn one_ne_zero z (ball_subset_ball hrR.le hz)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hrR.le hz)))
    (fun z hz ↦ (hL z (ball_subset_closedBall hz)).trans (le_max_left L 0)) hy hx

private lemma rpow_add_le_add_rpow {q x y : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ q ≤ x ^ q + y ^ q := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · simp [show x = 0 by linarith, show y = 0 by linarith, Real.zero_rpow hq.ne']
  · have hdiv : ∀ {a : ℝ}, 0 ≤ a → a ≤ x + y → a / (x + y) ≤ (a / (x + y)) ^ q := fun ha hale ↦ by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp [Real.zero_rpow hq.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (div_pos hapos hpos) ((div_le_one hpos).mpr hale) hq1
    have hsum : (1 : ℝ) ≤ (x / (x + y)) ^ q + (y / (x + y)) ^ q := by
      have h1 : x / (x + y) + y / (x + y) = 1 := by field_simp [hpos.ne']
      linarith [hdiv hx (le_add_of_nonneg_right hy), hdiv hy (le_add_of_nonneg_left hx)]
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hpos.le q)
    rw [one_mul, add_mul, Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos q).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos q).ne'] at hmul
    exact hmul

private lemma abs_abs_rpow_sub_rpow_le {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (a b : ℝ) :
    |(|a| ^ q - |b| ^ q)| ≤ |a - b| ^ q := by
  have h1 : |a| ^ q ≤ |b| ^ q + |(|a| - |b|)| ^ q :=
    (Real.rpow_le_rpow (abs_nonneg a) (by linarith [le_abs_self (|a| - |b|)]) hq.le).trans
      (rpow_add_le_add_rpow hq hq1 (abs_nonneg b) (abs_nonneg _))
  have h2 : |b| ^ q ≤ |a| ^ q + |(|a| - |b|)| ^ q :=
    (Real.rpow_le_rpow (abs_nonneg b) (by linarith [neg_le_abs (|a| - |b|)]) hq.le).trans
      (rpow_add_le_add_rpow hq hq1 (abs_nonneg a) (abs_nonneg _))
  exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans
    (Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub a b) hq.le)

private lemma hasDerivAt_signedPower_of_ne_zero {p s : ℝ} (hp : 1 < p) (hs : s ≠ 0) :
    HasDerivAt (TauCeti.Manifold.signedPower p) ((p - 1) * |s| ^ (p - 2)) s := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hev : TauCeti.Manifold.signedPower p =ᶠ[𝓝 s] fun t ↦ -((-t) ^ (p - 1)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦
        TauCeti.Manifold.signedPower_of_neg p ht
    have hr : HasDerivAt (fun u : ℝ ↦ u ^ (p - 1)) ((p - 1) * (-s) ^ (p - 1 - 1)) (-s) := by
      simpa [mul_comm] using Real.hasDerivAt_rpow_const (x := -s) (p := p - 1)
        (Or.inl (neg_pos.mpr hneg).ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ -((-t) ^ (p - 1))) ((p - 1) * |s| ^ (p - 2)) s := by
      have hneg' := (hr.comp s (hasDerivAt_neg s)).neg
      have hval : -((p - 1) * (-s) ^ (p - 1 - 1) * -1) = (p - 1) * |s| ^ (p - 2) := by
        rw [abs_of_neg hneg, show p - 1 - 1 = p - 2 by ring]; ring
      exact hval ▸ hneg'
    exact h2.congr_of_eventuallyEq hev
  · have hev : TauCeti.Manifold.signedPower p =ᶠ[𝓝 s] fun t ↦ t ^ (p - 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun t ht ↦
        TauCeti.Manifold.signedPower_of_nonneg hp (le_of_lt ht)
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * |s| ^ (p - 2)) s := by
      have hr := Real.hasDerivAt_rpow_const (x := s) (p := p - 1) (Or.inl hpos.ne')
      rw [abs_of_pos hpos]
      simpa [show p - 1 - 1 = p - 2 by ring, mul_comm] using hr
    exact h1.congr_of_eventuallyEq hev

private lemma hasDerivAt_signedPower_of_two_lt {p : ℝ} (hp : 2 < p) (s : ℝ) :
    HasDerivAt (TauCeti.Manifold.signedPower p) ((p - 1) * |s| ^ (p - 2)) s := by
  have hp1 : 1 < p := by linarith
  rcases eq_or_ne s 0 with rfl | hs
  · rw [abs_zero, Real.zero_rpow (sub_ne_zero.mpr hp.ne'), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 2)) 0 :=
        continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le)
      simpa [abs_zero, Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, TauCeti.Manifold.signedPower_zero, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, TauCeti.Manifold.abs_signedPower hp1]
    rw [← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr ht)]
    congr 1; ring
  · exact hasDerivAt_signedPower_of_ne_zero hp1 hs

private lemma hasDerivAt_abs_rpow_of_one_lt {q : ℝ} (hq : 1 < q) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ q) (q * TauCeti.Manifold.signedPower q s) s := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have hev : (fun t : ℝ ↦ |t| ^ q) =ᶠ[𝓝 s] fun t ↦ (-t) ^ q :=
      Filter.eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦ by dsimp only; rw [abs_of_neg ht]
    have hr : HasDerivAt (fun u : ℝ ↦ u ^ q) (q * (-s) ^ (q - 1)) (-s) := by
      simpa [mul_comm] using Real.hasDerivAt_rpow_const (x := -s) (p := q)
        (Or.inl (neg_pos.mpr hneg).ne')
    refine ((hr.comp s (hasDerivAt_neg s)).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [TauCeti.Manifold.signedPower_of_neg q hneg]; ring
  · rw [TauCeti.Manifold.signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero,
      tendsto_zero_iff_norm_tendsto_zero]
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (q - 1)) 0 :=
        continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hq).le)
      simpa [abs_zero, Real.zero_rpow (sub_ne_zero.mpr hq.ne')] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, abs_zero, Real.zero_rpow (zero_lt_one.trans hq).ne', sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) q),
      ← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr ht)]
    congr 1; ring
  · have hev : (fun t : ℝ ↦ |t| ^ q) =ᶠ[𝓝 s] fun t ↦ t ^ q :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun t ht ↦ by dsimp only; rw [abs_of_pos ht]
    have hr : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * s ^ (q - 1)) s := by
      simpa [mul_comm] using Real.hasDerivAt_rpow_const (x := s) (p := q) (Or.inl hpos.ne')
    refine (hr.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [TauCeti.Manifold.signedPower_of_nonneg hq hpos.le]

/-- For `1 < p`, `v ∈ C^{1,α}(B_R(x₀))`, and `v x₀ ≠ 0 ∨ 2 ≤ p`, the composition
`signedPower p ∘ v` is `C^{1,γ}` on a smaller ball `B_{r₀}(x₀)` for some `γ ∈ (0, 1)`. -/
theorem exists_contDiffOn_one_holder_fderiv_signedPower_comp
    {p : ℝ} (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv : ContDiffOn ℝ 1 v (ball x₀ R))
    {K_gv : ℝ≥0} (hgv : HolderOnWith K_gv α (∇ v) (ball x₀ R))
    (hreg : v x₀ ≠ 0 ∨ 2 ≤ p) :
    ∃ (r₀ : ℝ) (γ K : ℝ≥0), 0 < r₀ ∧ r₀ ≤ R ∧ 0 < γ ∧ γ < 1 ∧
      ContDiffOn ℝ 1 (fun x ↦ TauCeti.Manifold.signedPower p (v x)) (ball x₀ r₀) ∧
      HolderOnWith K γ (fderiv ℝ (fun x ↦ TauCeti.Manifold.signedPower p (v x))) (ball x₀ r₀) := by
  have hfd_eq : ∀ x ∈ ball x₀ R, fderiv ℝ v x = InnerProductSpace.toDual ℝ _ (∇ v x) := fun x hx ↦
    (hasGradientAt_iff_hasFDerivAt.mp ((hv.differentiableOn one_ne_zero x hx).differentiableAt
      (isOpen_ball.mem_nhds hx)).hasGradientAt).fderiv
  have hfd_hold : HolderOnWith K_gv α (fderiv ℝ v) (ball x₀ R) := by
    have h1 := holderOnWith_of_norm_sub_le' K_gv.coe_nonneg (f := fderiv ℝ v) (S := ball x₀ R)
      (α := α) fun x hx y hy ↦ by
        rw [hfd_eq x hx, hfd_eq y hy, ← map_sub, LinearIsometryEquiv.norm_map]
        exact norm_sub_le_of_holderOnWith' hgv hx hy
    simpa only [Real.toNNReal_coe] using h1
  have hcomb : ∀ (r₀ : ℝ) (γ : ℝ≥0), 0 < r₀ → r₀ < R → 0 < γ → γ ≤ α →
      (∀ x ∈ ball x₀ r₀,
        HasDerivAt (TauCeti.Manifold.signedPower p) ((p - 1) * |v x| ^ (p - 2)) (v x)) →
      (∃ Kc : ℝ≥0, HolderOnWith Kc γ (fun x ↦ (p - 1) * |v x| ^ (p - 2)) (ball x₀ r₀)) →
      ∃ K : ℝ≥0,
        ContDiffOn ℝ 1 (fun x ↦ TauCeti.Manifold.signedPower p (v x)) (ball x₀ r₀) ∧
        HolderOnWith K γ (fderiv ℝ (fun x ↦ TauCeti.Manifold.signedPower p (v x)))
          (ball x₀ r₀) := fun r₀ γ hr₀ hr₀R hγpos hγα hd ⟨Kc, hch⟩ ↦ by
    have hsub : ball x₀ r₀ ⊆ ball x₀ R := ball_subset_ball hr₀R.le
    have hfd_comp : ∀ x ∈ ball x₀ r₀,
        HasFDerivAt (fun y ↦ TauCeti.Manifold.signedPower p (v y))
          (((p - 1) * |v x| ^ (p - 2)) • fderiv ℝ v x) x := fun x hx ↦ by
      have hdv := ((hv.differentiableOn one_ne_zero x (hsub hx)).differentiableAt
        (isOpen_ball.mem_nhds (hsub hx))).hasFDerivAt
      simpa [Function.comp_def] using (hd x hx).comp_hasFDerivAt x hdv
    obtain ⟨Kfv, hfv_h⟩ := holderOnWith_of_le_exp_ball hr₀ hγα (hfd_hold.mono hsub)
    obtain ⟨Mfv, hMfv⟩ := (isCompact_closedBall x₀ r₀).exists_bound_of_continuousOn
      ((hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (closedBall_subset_ball hr₀R))
    let Mc : ℝ := |(p - 1) * |v x₀| ^ (p - 2)| + (Kc : ℝ) * r₀ ^ (γ : ℝ)
    have hMc0 : 0 ≤ Mc := by positivity
    have hMc_b : ∀ x ∈ ball x₀ r₀, |(p - 1) * |v x| ^ (p - 2)| ≤ Mc := fun x hx ↦ by
      have hdiff := norm_sub_le_of_holderOnWith' hch hx (mem_ball_self hr₀)
      rw [Real.norm_eq_abs] at hdiff
      have hle : |(p - 1) * |v x| ^ (p - 2)| - |(p - 1) * |v x₀| ^ (p - 2)| ≤
          (Kc : ℝ) * dist x x₀ ^ (γ : ℝ) := (abs_sub_abs_le_abs_sub _ _).trans hdiff
      have hdist : dist x x₀ ^ (γ : ℝ) ≤ r₀ ^ (γ : ℝ) :=
        Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le γ.coe_nonneg
      dsimp only [Mc]; nlinarith [Kc.coe_nonneg]
    have hprod_h : HolderOnWith ((Kc : ℝ) * max Mfv 0 + Mc * Kfv).toNNReal γ
        (fderiv ℝ (fun y ↦ TauCeti.Manifold.signedPower p (v y))) (ball x₀ r₀) := by
      refine holderOnWith_of_norm_sub_le' (by positivity) fun x hx y hy ↦ ?_
      rw [(hfd_comp x hx).fderiv, (hfd_comp y hy).fderiv]
      have h1 := norm_sub_le_of_holderOnWith' hch hx hy
      rw [Real.norm_eq_abs] at h1
      have h2 := norm_sub_le_of_holderOnWith' hfv_h hx hy
      have hfx : ‖fderiv ℝ v x‖ ≤ max Mfv 0 :=
        (hMfv x (ball_subset_closedBall hx)).trans (le_max_left _ _)
      calc ‖((p - 1) * |v x| ^ (p - 2)) • fderiv ℝ v x -
              ((p - 1) * |v y| ^ (p - 2)) • fderiv ℝ v y‖
          = ‖((p - 1) * |v x| ^ (p - 2) - (p - 1) * |v y| ^ (p - 2)) • fderiv ℝ v x +
              ((p - 1) * |v y| ^ (p - 2)) • (fderiv ℝ v x - fderiv ℝ v y)‖ := by
                rw [sub_smul, smul_sub]; abel_nf
        _ ≤ |(p - 1) * |v x| ^ (p - 2) - (p - 1) * |v y| ^ (p - 2)| * ‖fderiv ℝ v x‖ +
              |(p - 1) * |v y| ^ (p - 2)| * ‖fderiv ℝ v x - fderiv ℝ v y‖ :=
            (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])
        _ ≤ ((Kc : ℝ) * dist x y ^ (γ : ℝ)) * max Mfv 0 +
              Mc * ((Kfv : ℝ) * dist x y ^ (γ : ℝ)) :=
            add_le_add (mul_le_mul h1 hfx (norm_nonneg _) (by positivity))
              (mul_le_mul (hMc_b y hy) h2 (norm_nonneg _) hMc0)
        _ = ((Kc : ℝ) * max Mfv 0 + Mc * Kfv) * dist x y ^ (γ : ℝ) := by ring
    refine ⟨_, ?_, hprod_h⟩
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun x hx ↦ (hfd_comp x hx).differentiableAt.differentiableWithinAt, by simp,
      by rw [Nat.cast_zero, contDiffOn_zero]; exact hprod_h.continuousOn hγpos⟩
  rcases hreg with hv0 | hp2
  · have hne_ev : ∀ᶠ x in 𝓝 x₀, |v x₀| / 2 < |v x| :=
      (continuous_abs.continuousAt.comp (hv.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hR)))).eventually
        (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hv0)))
    obtain ⟨δ, hδ, hδ_ne⟩ := Metric.eventually_nhds_iff_ball.mp hne_ev
    let r₀ := min (R / 2) δ
    have hr₀ : 0 < r₀ := lt_min (half_pos hR) hδ
    have hr₀R : r₀ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
    obtain ⟨Mv, hMv⟩ := (isCompact_closedBall x₀ r₀).exists_bound_of_continuousOn
      (hv.continuousOn.mono (closedBall_subset_ball hr₀R))
    obtain ⟨Lv, hLv0, hv_lip⟩ := exists_lipschitz_of_contDiffOn_one_ball hr₀R hv
    have hpos_m : 0 < |v x₀| / 2 := half_pos (abs_pos.mpr hv0)
    let m := |v x₀| / 2
    let M := max Mv m
    let C_s := |p - 1| * |p - 2| * max (m ^ (p - 2 - 1)) (M ^ (p - 2 - 1))
    have hCs0 : 0 ≤ C_s := mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      ((Real.rpow_nonneg hpos_m.le _).trans (le_max_left _ _))
    have hlip_c : ∃ Kc : ℝ≥0,
        HolderOnWith Kc α (fun x ↦ (p - 1) * |v x| ^ (p - 2)) (ball x₀ r₀) := by
      refine holderOnWith_of_lipschitz_ball hr₀ (mul_nonneg hCs0 hLv0) hα1.le fun x hx y hy ↦ ?_
      have hax : |v x| ∈ Icc m M :=
        ⟨(hδ_ne x (ball_subset_ball (min_le_right _ _) hx)).le,
          (hMv x (ball_subset_closedBall hx)).trans (le_max_left _ _)⟩
      have hay : |v y| ∈ Icc m M :=
        ⟨(hδ_ne y (ball_subset_ball (min_le_right _ _) hy)).le,
          (hMv y (ball_subset_closedBall hy)).trans (le_max_left _ _)⟩
      have hmv := abs_rpow_sub_rpow_le hpos_m (le_max_right Mv m) hax hay (s := p - 2)
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      calc |p - 1| * |(|v x| ^ (p - 2) - |v y| ^ (p - 2))|
          ≤ |p - 1| * (|p - 2| * max (m ^ (p - 2 - 1)) (M ^ (p - 2 - 1)) * |(|v x| - |v y|)|) :=
              mul_le_mul_of_nonneg_left hmv (abs_nonneg _)
        _ ≤ C_s * |v x - v y| := by
              rw [show |p - 1| * (|p - 2| * max (m ^ (p - 2 - 1)) (M ^ (p - 2 - 1)) *
                |(|v x| - |v y|)|) = C_s * |(|v x| - |v y|)| by dsimp only [C_s]; ring]
              exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hCs0
        _ ≤ C_s * (Lv * dist x y) := by
              have hxy := hv_lip x hx y hy; rw [Real.norm_eq_abs] at hxy
              exact mul_le_mul_of_nonneg_left hxy hCs0
        _ = C_s * Lv * dist x y := by ring
    obtain ⟨K, hcd, hh⟩ := hcomb r₀ α hr₀ hr₀R hα le_rfl
      (fun x hx ↦ hasDerivAt_signedPower_of_ne_zero hp
        (abs_pos.mp (hpos_m.trans (hδ_ne x (ball_subset_ball (min_le_right _ _) hx))))) hlip_c
    exact ⟨r₀, α, K, hr₀, hr₀R.le, hα, hα1, hcd, hh⟩
  · rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
    · refine ⟨R, α, K_gv, hR, le_rfl, hα, hα1, ?_, ?_⟩
      · simpa only [TauCeti.Manifold.signedPower_two] using hv
      · simpa only [TauCeti.Manifold.signedPower_two] using hfd_hold
    · let r₀ := R / 2
      have hr₀ : 0 < r₀ := half_pos hR
      have hr₀R : r₀ < R := half_lt_self hR
      obtain ⟨Mv, hMv⟩ := (isCompact_closedBall x₀ r₀).exists_bound_of_continuousOn
        (hv.continuousOn.mono (closedBall_subset_ball hr₀R))
      obtain ⟨Lv, hLv0, hv_lip⟩ := exists_lipschitz_of_contDiffOn_one_ball hr₀R hv
      let q : ℝ := p - 2
      have hq : 0 < q := sub_pos.mpr hp2_lt
      by_cases hq1 : q ≤ 1
      · let γ : ℝ≥0 := min α q.toNNReal
        have hγpos : 0 < γ := lt_min hα (Real.toNNReal_pos.mpr hq)
        have hch_q : HolderOnWith ((p - 1) * Lv ^ q).toNNReal q.toNNReal
            (fun x ↦ (p - 1) * |v x| ^ q) (ball x₀ r₀) := by
          refine holderOnWith_of_norm_sub_le' (by positivity) fun x hx y hy ↦ ?_
          have hxy := hv_lip x hx y hy; rw [Real.norm_eq_abs] at hxy
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < p - 1),
            Real.coe_toNNReal q hq.le]
          calc (p - 1) * |(|v x| ^ q - |v y| ^ q)|
              ≤ (p - 1) * |v x - v y| ^ q :=
                  mul_le_mul_of_nonneg_left (abs_abs_rpow_sub_rpow_le hq hq1 _ _) (by linarith)
            _ ≤ (p - 1) * (Lv * dist x y) ^ q :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxy hq.le)
                    (by linarith)
            _ = (p - 1) * Lv ^ q * dist x y ^ q := by
                  rw [Real.mul_rpow hLv0 dist_nonneg]; ring
        obtain ⟨Kc, hKc⟩ := holderOnWith_of_le_exp_ball hr₀ (min_le_right _ _) hch_q
        obtain ⟨K, hcd, hh⟩ := hcomb r₀ γ hr₀ hr₀R hγpos (min_le_left _ _)
          (fun x _ ↦ hasDerivAt_signedPower_of_two_lt hp2_lt (v x)) ⟨Kc, hKc⟩
        exact ⟨r₀, γ, K, hr₀, hr₀R.le, hγpos, (min_le_left _ _).trans_lt hα1, hcd, hh⟩
      · push Not at hq1
        have hM0 : 0 ≤ max Mv 0 := le_max_right _ _
        let C_s := (p - 1) * q * (max Mv 0) ^ (q - 1)
        have hCs0 : 0 ≤ C_s := mul_nonneg (mul_nonneg (by linarith) hq.le) (Real.rpow_nonneg hM0 _)
        have hch : ∃ Kc : ℝ≥0, HolderOnWith Kc α (fun x ↦ (p - 1) * |v x| ^ q) (ball x₀ r₀) := by
          refine holderOnWith_of_lipschitz_ball hr₀ (mul_nonneg hCs0 hLv0) hα1.le fun x hx y hy ↦ ?_
          have hmv := (convex_Icc (-max Mv 0) (max Mv 0)).norm_image_sub_le_of_norm_deriv_le
            (f := fun s : ℝ ↦ |s| ^ q) (C := q * (max Mv 0) ^ (q - 1))
            (fun s _ ↦ (hasDerivAt_abs_rpow_of_one_lt hq1 s).differentiableAt)
            (fun s hs ↦ by
              rw [(hasDerivAt_abs_rpow_of_one_lt hq1 s).deriv, Real.norm_eq_abs, abs_mul,
                abs_of_pos hq, TauCeti.Manifold.abs_signedPower hq1]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (abs_nonneg s) (abs_le.mpr hs) (sub_pos.mpr hq1).le) hq.le)
            (abs_le.mp ((hMv y (ball_subset_closedBall hy)).trans (le_max_left _ _)))
            (abs_le.mp ((hMv x (ball_subset_closedBall hx)).trans (le_max_left _ _)))
          have hxy := hv_lip x hx y hy; rw [Real.norm_eq_abs] at hxy
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < p - 1)]
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          calc (p - 1) * |(|v x| ^ q - |v y| ^ q)|
              ≤ (p - 1) * (q * (max Mv 0) ^ (q - 1) * |v x - v y|) :=
                  mul_le_mul_of_nonneg_left hmv (by linarith)
            _ = C_s * |v x - v y| := by dsimp only [C_s]; ring
            _ ≤ C_s * (Lv * dist x y) := mul_le_mul_of_nonneg_left hxy hCs0
            _ = C_s * Lv * dist x y := by ring
        obtain ⟨K, hcd, hh⟩ := hcomb r₀ α hr₀ hr₀R hα le_rfl
          (fun x _ ↦ hasDerivAt_signedPower_of_two_lt hp2_lt (v x)) hch
        exact ⟨r₀, α, K, hr₀, hr₀R.le, hα, hα1, hcd, hh⟩

end SignedPowerHolder

/-! ### 2. `C¹`-Coefficient Differentiated Energy Form -/

section DifferentiatedEnergyC1

private theorem energyFormH1_ofTestFunctionₗ_eq_sum_sum_c1
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : ∀ i j, ContinuousOn (fun x ↦ a x i j) Ω) (w : W1p volume Ω 2) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) •
        (a x i j • innerSL ℝ (W1p.gradient w x) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) := by
  set b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hloc : ∀ i j, LocallyIntegrableOn
      (fun x ↦ a x i j • innerSL ℝ (W1p.gradient w x) (b j)) Ω volume := fun i j ↦
    ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv.continuousOn_smul
      Ω.isOpen.isLocallyClosed (ha i j)
  have hB : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (η ξ : EuclideanSpace ℝ (Fin (n + 1))), matrixBilinearForm A η ξ =
      ∑ i, ∑ j, ⟪η, b i⟫_ℝ * (A i j * innerSL ℝ ξ (b j)) := fun A η ξ ↦ by
    simp only [b, innerSL_apply_apply, EuclideanSpace.inner_basisFun_real, matrixBilinearForm_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in Ω, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient w x)
      = ∫ x in Ω, ∑ i, ∑ j, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (b j)) := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx, hB]
        simp only [smul_eq_mul, inner_gradient_left,
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    _ = ∑ i, ∑ j, ∫ x in Ω, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (b j)) := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict
    _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b i)

private theorem energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_contDiffOn_one
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Ω)
    {u d : W1p volume Ω 2} {e : EuclideanSpace ℝ (Fin (n + 1))}
    (hd : HasWeakLineDerivOn volume Ω (W1p.value u) (W1p.value d) e) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      -energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 (∂_{e} φ)) -
        energyFormH1 (fun x ↦ Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ a y i j) x e) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 φ) := by
  have hΩ : IsLocallyClosed (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.isLocallyClosed
  have hda : ∀ i j, ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x e) Ω := fun i j ↦
    ((ha i j).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  rw [energyFormH1_ofTestFunctionₗ_eq_sum_sum_c1 (fun i j ↦ (ha i j).continuousOn),
    energyFormH1_ofTestFunctionₗ_eq_sum_sum_c1 (fun i j ↦ (ha i j).continuousOn),
    energyFormH1_ofTestFunctionₗ_eq_sum_sum_c1 (fun i j ↦ by simpa using hda i j)]
  simp only [Matrix.of_apply, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  set b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hcomm : ∀ j, HasWeakLineDerivOn volume Ω (fun x ↦ innerSL ℝ (W1p.gradient u x) (b j))
      (fun x ↦ innerSL ℝ (W1p.gradient d x) (b j)) e := fun j ↦
    hd.comm ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn (b j))
      ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j))
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h := ((hcomm j).contDiffOn_smul_of_ne_zero (ha i j)
    one_ne_zero).integral_lineDeriv_smul_eq_neg_integral_smul (∂_{b i} φ)
  have hint₁ := TestFunction.integrable_smul (∂_{b i} φ)
    ((hcomm j).locallyIntegrableOn_deriv.continuousOn_smul hΩ (ha i j).continuousOn)
  have hint₂ := TestFunction.integrable_smul (∂_{b i} φ)
    ((hcomm j).locallyIntegrableOn.continuousOn_smul hΩ (hda i j))
  simp only [smul_add] at h
  rw [integral_add hint₁ hint₂] at h
  simp only [TestFunction.lineDerivOp_apply,
    TestFunction.lineDeriv_lineDerivOp_comm φ (b i) e] at h ⊢
  linear_combination h

end DifferentiatedEnergyC1

/-! ### 3. `C^{1,γ}` Algebra Helpers on Concentric Balls -/

section C1HolderAlgebra

private def IsC1Holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (R r₁ : ℝ) (γ : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → F) : Prop :=
  ContDiffOn ℝ 1 f (ball x₀ R) ∧ ∃ K : ℝ≥0, HolderOnWith K γ (fderiv ℝ f) (ball x₀ r₁)

private lemma isC1Holder_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} (hr₁R : r₁ < R) {γ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F} (hf : IsC1Holder x₀ R r₁ γ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ball x₀ r₁, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
    (hf.1.continuousOn.mono (closedBall_subset_ball hr₁R))
  exact ⟨max M 0, le_max_right _ _, fun x hx ↦
    (hM x (ball_subset_closedBall hx)).trans (le_max_left _ _)⟩

private lemma isC1Holder_fderiv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} (hr₁R : r₁ < R) {γ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F} (hf : IsC1Holder x₀ R r₁ γ f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ ball x₀ r₁, ‖fderiv ℝ f x‖ ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
    ((hf.1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (closedBall_subset_ball hr₁R))
  exact ⟨max L 0, le_max_right _ _, fun x hx ↦
    (hL x (ball_subset_closedBall hx)).trans (le_max_left _ _)⟩

private lemma isC1Holder_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    {γ : ℝ≥0} (hγ1 : γ < 1) {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hf : IsC1Holder x₀ R r₁ γ f) :
    ∃ K : ℝ≥0, HolderOnWith K γ f (ball x₀ r₁) := by
  obtain ⟨L, hL0, hlip⟩ := exists_lipschitz_of_contDiffOn_one_ball hr₁R hf.1
  exact holderOnWith_of_lipschitz_ball hr₁ hL0 hγ1.le hlip

private lemma isC1Holder_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} {γ : ℝ≥0} (c : F) :
    IsC1Holder x₀ R r₁ γ (fun _ ↦ c) :=
  ⟨contDiffOn_const, (0 : ℝ).toNNReal, holderOnWith_of_norm_sub_le' le_rfl fun _ _ _ _ ↦ by simp⟩

private lemma isC1Holder_of_contDiffOn_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    {γ : ℝ≥0} (hγ1 : γ < 1) {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hf : ContDiffOn ℝ 2 f (ball x₀ R)) :
    IsC1Holder x₀ R r₁ γ f := by
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ f) (ball x₀ R) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball] at hf
    exact hf.2.2
  obtain ⟨L, hL0, hlip⟩ := exists_lipschitz_of_contDiffOn_one_ball hr₁R hfd_cd
  exact ⟨hf.of_le (by norm_num), holderOnWith_of_lipschitz_ball hr₁ hL0 hγ1.le hlip⟩

private lemma isC1Holder_fderiv_apply_of_contDiffOn_three {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) {γ : ℝ≥0} (hγ1 : γ < 1)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F} (hf : ContDiffOn ℝ 3 f (ball x₀ R))
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    IsC1Holder x₀ R r₁ γ (fun x ↦ fderiv ℝ f x w) := by
  have hfd2 : ContDiffOn ℝ 2 (fderiv ℝ f) (ball x₀ R) := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball] at hf
    exact hf.2.2
  exact isC1Holder_of_contDiffOn_two hr₁ hr₁R hγ1 (hfd2.clm_apply contDiffOn_const)

private lemma isC1Holder_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} (hr₁R : r₁ < R) {γ : ℝ≥0}
    {f g : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hf : IsC1Holder x₀ R r₁ γ f) (hg : IsC1Holder x₀ R r₁ γ g) :
    IsC1Holder x₀ R r₁ γ (fun x ↦ f x + g x) := by
  obtain ⟨Kf, hKf⟩ := hf.2
  obtain ⟨Kg, hKg⟩ := hg.2
  have hfd : ∀ x ∈ ball x₀ r₁, fderiv ℝ (fun y ↦ f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    fun x hx ↦ (((hf.1.differentiableOn one_ne_zero x
      (ball_subset_ball hr₁R.le hx)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hx))).hasFDerivAt.add
      ((hg.1.differentiableOn one_ne_zero x (ball_subset_ball hr₁R.le hx)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hx))).hasFDerivAt).fderiv
  refine ⟨hf.1.add hg.1, ((Kf : ℝ) + Kg).toNNReal,
    holderOnWith_of_norm_sub_le' (by positivity) fun x hx y hy ↦ ?_⟩
  rw [hfd x hx, hfd y hy]
  calc ‖(fderiv ℝ f x + fderiv ℝ g x) - (fderiv ℝ f y + fderiv ℝ g y)‖
      = ‖(fderiv ℝ f x - fderiv ℝ f y) + (fderiv ℝ g x - fderiv ℝ g y)‖ := by abel_nf
    _ ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ + ‖fderiv ℝ g x - fderiv ℝ g y‖ := norm_add_le _ _
    _ ≤ (Kf : ℝ) * dist x y ^ (γ : ℝ) + Kg * dist x y ^ (γ : ℝ) :=
        add_le_add (norm_sub_le_of_holderOnWith' hKf hx hy) (norm_sub_le_of_holderOnWith' hKg hx hy)
    _ = ((Kf : ℝ) + Kg) * dist x y ^ (γ : ℝ) := by ring

private lemma isC1Holder_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} {γ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F} (hf : IsC1Holder x₀ R r₁ γ f) :
    IsC1Holder x₀ R r₁ γ (fun x ↦ -f x) := by
  obtain ⟨Kf, hKf⟩ := hf.2
  refine ⟨hf.1.neg, Kf, by
    simpa only [Real.toNNReal_coe] using
      holderOnWith_of_norm_sub_le' Kf.coe_nonneg (f := fderiv ℝ (fun x ↦ -f x))
        (S := ball x₀ r₁) (α := γ) fun x hx y hy ↦ by
          rw [fderiv_fun_neg, fderiv_fun_neg]
          calc ‖-fderiv ℝ f x - -fderiv ℝ f y‖ = ‖-(fderiv ℝ f x - fderiv ℝ f y)‖ := by abel_nf
            _ = ‖fderiv ℝ f x - fderiv ℝ f y‖ := norm_neg _
            _ ≤ (Kf : ℝ) * dist x y ^ (γ : ℝ) := norm_sub_le_of_holderOnWith' hKf hx hy⟩

private lemma isC1Holder_bilinear {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    {γ : ℝ≥0} (hγ1 : γ < 1) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    {f₁ : EuclideanSpace ℝ (Fin (n + 1)) → F₁} {f₂ : EuclideanSpace ℝ (Fin (n + 1)) → F₂}
    (h₁ : IsC1Holder x₀ R r₁ γ f₁) (h₂ : IsC1Holder x₀ R r₁ γ f₂) :
    IsC1Holder x₀ R r₁ γ (fun x ↦ B (f₁ x) (f₂ x)) := by
  have hcd : ContDiffOn ℝ 1 (fun x ↦ B (f₁ x) (f₂ x)) (ball x₀ R) :=
    (B.contDiff.comp_contDiffOn h₁.1).clm_apply h₂.1
  obtain ⟨M₁, hM₁0, hM₁⟩ := isC1Holder_bound hr₁R h₁
  obtain ⟨M₂, hM₂0, hM₂⟩ := isC1Holder_bound hr₁R h₂
  obtain ⟨L₁, hL₁0, hL₁⟩ := isC1Holder_fderiv_bound hr₁R h₁
  obtain ⟨L₂, hL₂0, hL₂⟩ := isC1Holder_fderiv_bound hr₁R h₂
  obtain ⟨K₁, hK₁⟩ := isC1Holder_holder hr₁ hr₁R hγ1 h₁
  obtain ⟨K₂, hK₂⟩ := isC1Holder_holder hr₁ hr₁R hγ1 h₂
  obtain ⟨Kd₁, hKd₁⟩ := h₁.2
  obtain ⟨Kd₂, hKd₂⟩ := h₂.2
  have hfd : ∀ x ∈ ball x₀ r₁, ∀ w,
      fderiv ℝ (fun y ↦ B (f₁ y) (f₂ y)) x w =
        B (f₁ x) (fderiv ℝ f₂ x w) + B (fderiv ℝ f₁ x w) (f₂ x) := fun x hx w ↦ by
    have hd₁ := ((h₁.1.differentiableOn one_ne_zero x
      (ball_subset_ball hr₁R.le hx)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hx))).hasFDerivAt
    have hd₂ := ((h₂.1.differentiableOn one_ne_zero x
      (ball_subset_ball hr₁R.le hx)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hx))).hasFDerivAt
    have hcomp := (B.hasFDerivAt.comp x hd₁).clm_apply hd₂
    change fderiv ℝ (fun y ↦ (B ∘ f₁) y (f₂ y)) x w = _
    rw [hcomp.fderiv]; simp
  let C : ℝ := ‖B‖ * ((K₁ : ℝ) * L₂ + M₁ * Kd₂ + Kd₁ * M₂ + L₁ * K₂)
  refine ⟨hcd, C.toNNReal, holderOnWith_of_norm_sub_le' (by positivity) fun x hx y hy ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [sub_apply, hfd x hx w, hfd y hy w]
  have hsplit : (B (f₁ x) (fderiv ℝ f₂ x w) + B (fderiv ℝ f₁ x w) (f₂ x)) -
      (B (f₁ y) (fderiv ℝ f₂ y w) + B (fderiv ℝ f₁ y w) (f₂ y)) =
      (B (f₁ x - f₁ y) (fderiv ℝ f₂ x w) + B (f₁ y) ((fderiv ℝ f₂ x - fderiv ℝ f₂ y) w)) +
      (B ((fderiv ℝ f₁ x - fderiv ℝ f₁ y) w) (f₂ x) + B (fderiv ℝ f₁ y w) (f₂ x - f₂ y)) := by
    simp only [map_sub, sub_apply]; abel
  rw [hsplit]
  have hb1 : ‖B (f₁ x - f₁ y) (fderiv ℝ f₂ x w)‖ ≤
      ‖B‖ * ((K₁ : ℝ) * L₂ * dist x y ^ (γ : ℝ)) * ‖w‖ :=
    (B.le_opNorm₂ _ _).trans <| by
      have h1 := norm_sub_le_of_holderOnWith' hK₁ hx hy
      have h2 := ((fderiv ℝ f₂ x).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hL₂ x hx) (norm_nonneg w))
      nlinarith [norm_nonneg B, norm_nonneg (f₁ x - f₁ y), norm_nonneg (fderiv ℝ f₂ x w),
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)]
  have hb2 : ‖B (f₁ y) ((fderiv ℝ f₂ x - fderiv ℝ f₂ y) w)‖ ≤
      ‖B‖ * (M₁ * Kd₂ * dist x y ^ (γ : ℝ)) * ‖w‖ :=
    (B.le_opNorm₂ _ _).trans <| by
      have h2 := ((fderiv ℝ f₂ x - fderiv ℝ f₂ y).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (norm_sub_le_of_holderOnWith' hKd₂ hx hy) (norm_nonneg w))
      nlinarith [norm_nonneg B, norm_nonneg (f₁ y),
        norm_nonneg ((fderiv ℝ f₂ x - fderiv ℝ f₂ y) w),
        mul_le_mul (hM₁ y hy) h2 (norm_nonneg _) hM₁0]
  have hb3 : ‖B ((fderiv ℝ f₁ x - fderiv ℝ f₁ y) w) (f₂ x)‖ ≤
      ‖B‖ * ((Kd₁ : ℝ) * M₂ * dist x y ^ (γ : ℝ)) * ‖w‖ :=
    (B.le_opNorm₂ _ _).trans <| by
      have h1 := ((fderiv ℝ f₁ x - fderiv ℝ f₁ y).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (norm_sub_le_of_holderOnWith' hKd₁ hx hy) (norm_nonneg w))
      nlinarith [norm_nonneg B, norm_nonneg ((fderiv ℝ f₁ x - fderiv ℝ f₁ y) w),
        norm_nonneg (f₂ x), mul_le_mul h1 (hM₂ x hx) (norm_nonneg _) (by positivity)]
  have hb4 : ‖B (fderiv ℝ f₁ y w) (f₂ x - f₂ y)‖ ≤
      ‖B‖ * (L₁ * K₂ * dist x y ^ (γ : ℝ)) * ‖w‖ :=
    (B.le_opNorm₂ _ _).trans <| by
      have h1 := ((fderiv ℝ f₁ y).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hL₁ y hy) (norm_nonneg w))
      nlinarith [norm_nonneg B, norm_nonneg (fderiv ℝ f₁ y w), norm_nonneg (f₂ x - f₂ y),
        mul_le_mul h1 (norm_sub_le_of_holderOnWith' hK₂ hx hy) (norm_nonneg _) (by positivity)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  exact (add_le_add (add_le_add hb1 hb2) (add_le_add hb3 hb4)).trans_eq (by dsimp only [C]; ring)

private lemma isC1Holder_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R) {γ : ℝ≥0}
    (hγ1 : γ < 1) {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {v : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hc : IsC1Holder x₀ R r₁ γ c) (hv : IsC1Holder x₀ R r₁ γ v) :
    IsC1Holder x₀ R r₁ γ (fun x ↦ c x • v x) :=
  isC1Holder_bilinear hr₁ hr₁R hγ1 (ContinuousLinearMap.lsmul ℝ ℝ) hc hv

private lemma isC1Holder_clm_apply {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) {γ : ℝ≥0} (hγ1 : γ < 1)
    {T : EuclideanSpace ℝ (Fin (n + 1)) → (F₁ →L[ℝ] F₂)} {v : EuclideanSpace ℝ (Fin (n + 1)) → F₁}
    (hT : IsC1Holder x₀ R r₁ γ T) (hv : IsC1Holder x₀ R r₁ γ v) :
    IsC1Holder x₀ R r₁ γ (fun x ↦ T x (v x)) :=
  isC1Holder_bilinear hr₁ hr₁R hγ1 (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) hT hv

private lemma isC1Holder_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R) {γ : ℝ≥0}
    (hγ1 : γ < 1) {u v : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hu : IsC1Holder x₀ R r₁ γ u) (hv : IsC1Holder x₀ R r₁ γ v) :
    IsC1Holder x₀ R r₁ γ (fun x ↦ ⟪u x, v x⟫_ℝ) :=
  isC1Holder_bilinear hr₁ hr₁R hγ1 (innerSL ℝ) hu hv

private lemma isC1Holder_rpow_const {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) {γ : ℝ≥0} (hγ1 : γ < 1)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hq : IsC1Holder x₀ R r₁ γ q)
    {m : ℝ} (hm : 0 < m) (hqb : ∀ x ∈ ball x₀ R, m ≤ q x) (s : ℝ) :
    IsC1Holder x₀ R r₁ γ (fun x ↦ q x ^ s) := by
  have hq_ne : ∀ x ∈ ball x₀ R, q x ≠ 0 := fun x hx ↦ (hm.trans_le (hqb x hx)).ne'
  obtain ⟨Mq, hMq⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
    (hq.1.continuousOn.mono (closedBall_subset_ball hr₁R))
  obtain ⟨Lq, hLq0, hLqb⟩ := isC1Holder_fderiv_bound hr₁R hq
  obtain ⟨Kq, hKq⟩ := isC1Holder_holder hr₁ hr₁R hγ1 hq
  obtain ⟨Kdq, hKdq⟩ := hq.2
  let M := max Mq m
  have hqM : ∀ x ∈ ball x₀ r₁, q x ∈ Icc m M := fun x hx ↦
    ⟨hqb x (ball_subset_ball hr₁R.le hx),
      (le_abs_self (q x)).trans ((hMq x (ball_subset_closedBall hx)).trans (le_max_left _ _))⟩
  let A₁ : ℝ := |s| * max (m ^ (s - 1)) (M ^ (s - 1))
  let A₂ : ℝ := |s| * |s - 1| * max (m ^ (s - 1 - 1)) (M ^ (s - 1 - 1))
  have hA₁0 : 0 ≤ A₁ :=
    mul_nonneg (abs_nonneg _) ((Real.rpow_nonneg hm.le _).trans (le_max_left _ _))
  have hA₂0 : 0 ≤ A₂ := mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    ((Real.rpow_nonneg hm.le _).trans (le_max_left _ _))
  have hcoef_b : ∀ x ∈ ball x₀ r₁, |s * q x ^ (s - 1)| ≤ A₁ := fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hm.trans_le (hqM x hx).1).le _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_or_gt (s - 1) 0 with hle | hgt
    · exact (Real.rpow_le_rpow_of_nonpos hm (hqM x hx).1 hle).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (hm.trans_le (hqM x hx).1).le (hqM x hx).2 hgt.le).trans
        (le_max_right _ _)
  have hcoef_h : ∀ x ∈ ball x₀ r₁, ∀ y ∈ ball x₀ r₁,
      |s * q x ^ (s - 1) - s * q y ^ (s - 1)| ≤ A₂ * (Kq : ℝ) * dist x y ^ (γ : ℝ) :=
    fun x hx y hy ↦ by
      have hmv := abs_rpow_sub_rpow_le hm (le_max_right Mq m) (hqM x hx) (hqM y hy) (s := s - 1)
      have hqk := norm_sub_le_of_holderOnWith' hKq hx hy
      rw [Real.norm_eq_abs] at hqk; rw [← mul_sub, abs_mul]
      have h1 : |s| * |q x ^ (s - 1) - q y ^ (s - 1)| ≤ A₂ * |q x - q y| :=
        (mul_le_mul_of_nonneg_left hmv (abs_nonneg s)).trans_eq (by dsimp only [A₂]; ring)
      exact h1.trans ((mul_le_mul_of_nonneg_left hqk hA₂0).trans_eq (by ring))
  have hfd : ∀ x ∈ ball x₀ r₁, fderiv ℝ (fun y ↦ q y ^ s) x = (s * q x ^ (s - 1)) • fderiv ℝ q x :=
    fun x hx ↦ by
      have hdq := ((hq.1.differentiableOn one_ne_zero x
        (ball_subset_ball hr₁R.le hx)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hx))).hasFDerivAt
      have hr : HasDerivAt (fun t : ℝ ↦ t ^ s) (s * q x ^ (s - 1)) (q x) := by
        simpa [mul_comm] using Real.hasDerivAt_rpow_const (x := q x) (p := s)
          (Or.inl (hq_ne x (ball_subset_ball hr₁R.le hx)))
      exact (hr.comp_hasFDerivAt x hdq).fderiv
  refine ⟨hq.1.rpow_const_of_ne hq_ne, (A₂ * Kq * Lq + A₁ * Kdq).toNNReal,
    holderOnWith_of_norm_sub_le' (by positivity) fun x hx y hy ↦ ?_⟩
  rw [hfd x hx, hfd y hy]
  have htr : ‖(s * q x ^ (s - 1)) • fderiv ℝ q x - (s * q y ^ (s - 1)) • fderiv ℝ q y‖ ≤
      |s * q x ^ (s - 1) - s * q y ^ (s - 1)| * ‖fderiv ℝ q x‖ +
        |s * q y ^ (s - 1)| * ‖fderiv ℝ q x - fderiv ℝ q y‖ := by
    rw [show (s * q x ^ (s - 1)) • fderiv ℝ q x - (s * q y ^ (s - 1)) • fderiv ℝ q y =
      (s * q x ^ (s - 1) - s * q y ^ (s - 1)) • fderiv ℝ q x +
        (s * q y ^ (s - 1)) • (fderiv ℝ q x - fderiv ℝ q y) by rw [sub_smul, smul_sub]; abel]
    exact (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])
  exact htr.trans ((add_le_add (mul_le_mul (hcoef_h x hx y hy) (hLqb x hx) (norm_nonneg _)
    (by positivity)) (mul_le_mul (hcoef_b y hy) (norm_sub_le_of_holderOnWith' hKdq hx hy)
    (norm_nonneg _) hA₁0)).trans_eq (by ring))

private lemma isC1Holder_fderiv_apply_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} {γ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F} (hf : IsC1Holder x₀ R r₁ γ f)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ K : ℝ≥0, HolderOnWith K γ (fun x ↦ fderiv ℝ f x w) (ball x₀ r₁) := by
  obtain ⟨K, hK⟩ := hf.2
  refine ⟨((K : ℝ) * ‖w‖).toNNReal, holderOnWith_of_norm_sub_le' (by positivity) fun x hx y hy ↦ ?_⟩
  calc ‖fderiv ℝ f x w - fderiv ℝ f y w‖ = ‖(fderiv ℝ f x - fderiv ℝ f y) w‖ := rfl
    _ ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ * ‖w‖ := (fderiv ℝ f x - fderiv ℝ f y).le_opNorm w
    _ ≤ (K : ℝ) * dist x y ^ (γ : ℝ) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_le_of_holderOnWith' hK hx hy) (norm_nonneg w)
    _ = (K : ℝ) * ‖w‖ * dist x y ^ (γ : ℝ) := by ring

end C1HolderAlgebra

/-! ### 4. Interior `C³` Bootstrap -/

section InteriorCubic

private lemma euclideanSpace_sum_single' (w : EuclideanSpace ℝ (Fin (n + 1))) :
    w = ∑ k : Fin (n + 1), ⟪w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ •
      EuclideanSpace.single k (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right] using
    ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr w).symm

private lemma ibp_test_lineDeriv_inner {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r : ℝ}
    (hrR : r ≤ R) {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : ContDiffOn ℝ 1 F (ball x₀ R)) (w : EuclideanSpace ℝ (Fin (n + 1)))
    (φ : 𝓓(⟨ball x₀ r, isOpen_ball⟩, ℝ)) :
    ∫ x in ball x₀ r, ⟪F x, ∇ ((∂_{w} φ : 𝓓(⟨ball x₀ r, isOpen_ball⟩, ℝ)) :
        EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ =
      -∫ x in ball x₀ r, ⟪fderiv ℝ F x w,
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r, isOpen_ball⟩
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hF_r : ContDiffOn ℝ 1 F Ω := hF.mono (ball_subset_ball hrR)
  have hFi_ibp : ∀ i : Fin (n + 1),
      ∫ x, lineDeriv ℝ ((∂_{e i} φ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x w *
          ⟪F x, e i⟫_ℝ =
      -∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (e i) *
          ⟪fderiv ℝ F x w, e i⟫_ℝ := fun i ↦ by
    have hFi : ContDiffOn ℝ 1 (fun y ↦ ⟪F y, e i⟫_ℝ) Ω := hF_r.inner ℝ contDiffOn_const
    have hfd_i : ∀ x ∈ ball x₀ r,
        fderiv ℝ (fun y ↦ ⟪F y, e i⟫_ℝ) x w = ⟪fderiv ℝ F x w, e i⟫_ℝ := fun x hx ↦ by
      have hd := ((hF_r.differentiableOn one_ne_zero x hx).differentiableAt
        (isOpen_ball.mem_nhds hx)).hasFDerivAt
      have h1 := congrArg (fun L ↦ L w) (hd.inner ℝ (hasFDerivAt_const (e i) x)).fderiv
      simpa [real_inner_comm] using h1
    have hw := ((hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
      hFi).hasWeakLineDerivOn w).integral_lineDeriv_smul_eq_neg_integral_smul (∂_{e i} φ)
    simp only [smul_eq_mul, innerSL_apply_apply, inner_gradient_left] at hw
    rw [hw]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TestFunction.lineDerivOp_apply]
    by_cases hx : x ∈ ball x₀ r
    · rw [hfd_i x hx]
    · have h0 : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (e i) = 0 := by
        have hts : x ∉ tsupport ((∂_{e i} φ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
          fun hm ↦ hx ((∂_{e i} φ).tsupport_subset hm)
        simpa only [TestFunction.lineDerivOp_apply] using image_eq_zero_of_notMem_tsupport hts
      rw [h0, zero_mul, zero_mul]
  have hint_l : ∀ i : Fin (n + 1),
      Integrable (fun x ↦
        lineDeriv ℝ ((∂_{e i} φ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x w *
          ⟪F x, e i⟫_ℝ) volume := fun i ↦ by
    have hci : ContinuousOn (fun y ↦ ⟪F y, e i⟫_ℝ) Ω := (hF_r.inner ℝ contDiffOn_const).continuousOn
    simpa only [smul_eq_mul] using integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hci.locallyIntegrableOn (μ := volume) measurableSet_ball) (∂_{e i} φ) w
  have hint_r : ∀ i : Fin (n + 1),
      Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (e i) *
        ⟪fderiv ℝ F x w, e i⟫_ℝ) volume := fun i ↦ by
    have hci : ContinuousOn (fun x ↦ ⟪fderiv ℝ F x w, e i⟫_ℝ) Ω :=
      ((hF_r.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
        continuousOn_const).inner continuousOn_const
    simpa only [smul_eq_mul] using integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hci.locallyIntegrableOn (μ := volume) measurableSet_ball) φ (e i)
  have hpt_l : ∀ x, ⟪F x, ∇ ((∂_{w} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x⟫_ℝ =
      ∑ i : Fin (n + 1),
        lineDeriv ℝ ((∂_{e i} φ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x w *
          ⟪F x, e i⟫_ℝ := fun x ↦ by
    conv_lhs => rw [euclideanSpace_sum_single' (∇ ((∂_{w} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x)]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_gradient_left,
      ← ((∂_{w} φ : 𝓓(Ω, ℝ)).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    congr 1
    exact (TestFunction.lineDeriv_lineDerivOp_comm φ (e i) w x).symm
  have hpt_r : ∀ x, ⟪fderiv ℝ F x w, ∇ (φ : _ → ℝ) x⟫_ℝ =
      ∑ i : Fin (n + 1),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (e i) *
          ⟪fderiv ℝ F x w, e i⟫_ℝ := fun x ↦ by
    conv_lhs => rw [euclideanSpace_sum_single' (∇ (φ : _ → ℝ) x)]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_gradient_left,
      ← (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [gradient_of_notMem_tsupport (fun hm ↦ hx ((∂_{w} φ).tsupport_subset hm)),
        inner_zero_right],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [gradient_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), inner_zero_right]]
  simp_rw [hpt_l, hpt_r]
  rw [integral_finsetSum _ fun i _ ↦ hint_l i, integral_finsetSum _ fun i _ ↦ hint_r i]
  simp_rw [hFi_ibp, Finset.sum_neg_distrib]

private lemma contDiffOn_one_deriv_of_weak_div_holder
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₂ r₃ : ℝ} (hr₃ : 0 < r₃) (h32 : 2 * r₃ ≤ r₂)
    {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {Ka KH : ℝ≥0}
    (ha_ell : UniformlyEllipticOn (ball x₀ r₃) a lam Lam)
    (ha_h : HolderOnWith Ka γ (fun x ↦ matrixBilinearForm (a x)) (ball x₀ r₂))
    (hH_h : HolderOnWith KH γ H (ball x₀ r₂))
    {D : W1p volume ⟨ball x₀ r₂, isOpen_ball⟩ 2}
    (hD_sol : ∀ φ : 𝓓(⟨ball x₀ r₂, isOpen_ball⟩, ℝ),
      energyFormH1 a 0 0 D (W1p.ofTestFunctionₗ volume ⟨ball x₀ r₂, isOpen_ball⟩ 2 φ) =
        ∫ x in ball x₀ r₂, ⟪H x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_cont : ContinuousOn g (ball x₀ r₃))
    (hg_ae : W1p.value D =ᵐ[volume.restrict (ball x₀ r₂)] g) :
    ContDiffOn ℝ 1 g (ball x₀ r₃) := by
  let Ω₂ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₂, isOpen_ball⟩
  let Ω₃ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₃, isOpen_ball⟩
  let Rth : ℝ := r₃ / 2
  have hRth : 0 < Rth := half_pos hr₃
  have hth_sub : thickening Rth (ball x₀ r₃) ⊆ ball x₀ r₂ := fun x hx ↦ by
    rw [Metric.mem_thickening_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [mem_ball] at hy ⊢
    have hsum : Rth + r₃ ≤ r₂ := by dsimp only [Rth]; linarith
    calc dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
      _ < Rth + r₃ := add_lt_add hxy hy
      _ ≤ r₂ := hsum
  obtain ⟨C, -, hsch⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) hγ hγ1 (lam := lam) (Lam := Lam) (M := (Ka : ℝ) * Rth ^ (γ : ℝ))
  have hgrad_h := hsch (Omega := Ω₂) (u := D) (a := a) (G := H)
    ha_ell (ha_h.mono hth_sub) (hH_h.mono hth_sub) le_rfl hD_sol hRth hth_sub
  let P : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    preciseRepresentative volume (W1p.gradient D)
  have h3sub2 : (Ω₃ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω₂ :=
    ball_subset_ball (by linarith)
  have hP_ae : (W1p.gradient D : _ → _) =ᵐ[volume.restrict Ω₃] P :=
    ae_restrict_of_ae_restrict_of_subset h3sub2
      (ae_eq_restrict_preciseRepresentative Ω₂.isOpen (W1p.locallyIntegrableOn_gradient D))
  have hwf : HasWeakFDerivOn volume Ω₃ (W1p.value D) (fun x ↦ innerSL ℝ (P x)) :=
    ((W1p.hasWeakFDerivOn D).mono h3sub2).congr_ae_deriv
      (hP_ae.mono fun x hx ↦ by simp [hx])
  have hL_cont : ContinuousOn (fun x ↦ innerSL ℝ (P x)) Ω₃ :=
    (InnerProductSpace.toDual ℝ _).continuous.comp_continuousOn (hgrad_h.continuousOn hγ)
  obtain ⟨u', hu'_cd, hu'_ae, -⟩ := hwf.exists_contDiffOn_one_ae_eq hL_cont
  have heq_ae : u' =ᵐ[volume.restrict Ω₃] g :=
    hu'_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset h3sub2 hg_ae)
  exact hu'_cd.congr fun x hx ↦
    (Measure.eqOn_open_of_ae_eq heq_ae isOpen_ball hu'_cd.continuousOn hg_cont hx).symm

private lemma contDiffOn_one_snd_partial_of_div
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ r₂ r₃ : ℝ}
    (hr₃ : 0 < r₃) (h32 : 2 * r₃ ≤ r₂) (hr₂₁ : r₂ < r₁) (hr₁R : r₁ < R)
    {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) {lam Lam : ℝ} {Ka : ℝ≥0}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_c1h : ∀ i j : Fin (n + 1), IsC1Holder x₀ R r₁ γ (fun x ↦ a x i j))
    (ha_bilin_ll : LocallyLipschitzOn (ball x₀ r₁) (fun x ↦ matrixBilinearForm (a x)))
    (hKa : HolderOnWith Ka γ (fun x ↦ matrixBilinearForm (a x)) (ball x₀ r₁))
    (ha_ell : UniformlyEllipticOn (ball x₀ R) a lam Lam)
    (hmemLp_a : MemLp (fun x ↦ energyIntegrand (a x) (0 : EuclideanSpace ℝ (Fin (n + 1))) (0 : ℝ))
      ⊤ (volume.restrict (ball x₀ r₁)))
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hw_cd : ContDiffOn ℝ 1 w (ball x₀ R))
    {Kdw : ℝ≥0}
    (hdw_h : ∀ j : Fin (n + 1), HolderOnWith Kdw γ
      (fun x ↦ ⟪∇ w x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) (ball x₀ r₂))
    {Gk : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hGk_c1h : IsC1Holder x₀ R r₁ γ Gk)
    {W : W1p volume ⟨ball x₀ r₁, isOpen_ball⟩ 2}
    (hW_val : W1p.value W =ᵐ[volume.restrict (ball x₀ r₁)] w)
    (hW_grad : (W1p.gradient W : _ → _) =ᵐ[volume.restrict (ball x₀ r₁)] ∇ w)
    (hW_div : ∀ φ : 𝓓(⟨ball x₀ r₁, isOpen_ball⟩, ℝ),
      energyFormH1 a 0 0 W (W1p.ofTestFunctionₗ volume ⟨ball x₀ r₁, isOpen_ball⟩ 2 φ) =
        ∫ x in ball x₀ r₁, ⟪Gk x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    (m : Fin (n + 1)) :
    ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ w x (EuclideanSpace.single m (1 : ℝ))) (ball x₀ r₃) := by
  have hr₂ : 0 < r₂ := by linarith
  have hr₁ : 0 < r₁ := hr₂.trans hr₂₁
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
  let Ω₂ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₂, isOpen_ball⟩
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hcl_comp2 : IsCompact (closure (Ω₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    change IsCompact (closure (ball x₀ r₂))
    rw [closure_ball x₀ hr₂.ne']; exact isCompact_closedBall x₀ r₂
  let hk : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
    -∑ i : Fin (n + 1), fderiv ℝ (fun y ↦ ⟪Gk y, e i⟫_ℝ) x (e i)
  have hhk_cont : ContinuousOn hk (ball x₀ R) :=
    (continuousOn_finsetSum _ fun i _ ↦
      ((hGk_c1h.1.inner ℝ contDiffOn_const).continuousOn_fderiv_of_isOpen
        isOpen_ball le_rfl).clm_apply continuousOn_const).neg
  have hhk_lp : MemLp hk 2 (volume.restrict Ω₁) :=
    (hhk_cont.mono (closedBall_subset_ball hr₁R)).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall x₀ r₁) measurableSet_ball ball_subset_closedBall 2
  have hW_test_hk : ∀ φ : 𝓓(Ω₁, ℝ),
      energyFormH1 a 0 0 W (W1p.ofTestFunctionₗ volume Ω₁ 2 φ) =
        ∫ x in Ω₁, hhk_lp.toLp hk x * φ x := fun φ ↦ by
    rw [hW_div φ]
    have hGki : ∀ i : Fin (n + 1),
        ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (e i) * ⟪Gk x, e i⟫_ℝ =
        -∫ x, (φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪Gk y, e i⟫_ℝ) x (e i) := fun i ↦ by
      have hGi : ContDiffOn ℝ 1 (fun y ↦ ⟪Gk y, e i⟫_ℝ) Ω₁ :=
        (hGk_c1h.1.mono (ball_subset_ball hr₁R.le)).inner ℝ contDiffOn_const
      have h1 := ((hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω₁)
        hGi).hasWeakLineDerivOn (e i)).integral_lineDeriv_smul_eq_neg_integral_smul φ
      simpa only [smul_eq_mul, innerSL_apply_apply, inner_gradient_left] using h1
    have hint_l : ∀ i : Fin (n + 1),
        Integrable (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (e i) * ⟪Gk x, e i⟫_ℝ) volume := fun i ↦ by
      have hci : ContinuousOn (fun y ↦ ⟪Gk y, e i⟫_ℝ) Ω₁ :=
        ((hGk_c1h.1.mono (ball_subset_ball hr₁R.le)).inner ℝ contDiffOn_const).continuousOn
      simpa only [smul_eq_mul] using integrable_lineDeriv_smul_of_locallyIntegrableOn
        (hci.locallyIntegrableOn (μ := volume) measurableSet_ball) φ (e i)
    have hint_r : ∀ i : Fin (n + 1),
        Integrable (fun x ↦ (φ : _ → ℝ) x * fderiv ℝ (fun y ↦ ⟪Gk y, e i⟫_ℝ) x (e i)) volume :=
      fun i ↦ by
      have hci : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ ⟪Gk y, e i⟫_ℝ) x (e i)) Ω₁ :=
        (((hGk_c1h.1.mono (ball_subset_ball hr₁R.le)).inner ℝ
          contDiffOn_const).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
          continuousOn_const
      simpa only [smul_eq_mul] using φ.integrable_smul
        (hci.locallyIntegrableOn (μ := volume) measurableSet_ball)
    have hG_ibp : ∫ x in ball x₀ r₁, ⟪Gk x, ∇ (φ : _ → ℝ) x⟫_ℝ =
        ∫ x in ball x₀ r₁, hk x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [gradient_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), inner_zero_right],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), mul_zero]]
      have hpt : ∀ x, ⟪Gk x, ∇ (φ : _ → ℝ) x⟫_ℝ =
          ∑ i : Fin (n + 1), lineDeriv ℝ (φ : _ → ℝ) x (e i) * ⟪Gk x, e i⟫_ℝ := fun x ↦ by
        conv_lhs => rw [euclideanSpace_sum_single' (∇ (φ : _ → ℝ) x)]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, inner_gradient_left,
          ← (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      simp_rw [hpt]
      rw [integral_finsetSum _ fun i _ ↦ hint_l i]
      simp_rw [hGki, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint_r i,
        ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [hk, neg_mul, Finset.sum_mul]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    rw [hG_ibp]
    exact integral_congr_ae (hhk_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hW_w1p0 := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction (mu := volume)
    (Omega := Ω₁) hmemLp_a (hhk_lp.toLp hk) W).mpr hW_test_hk
  have hcl21 : closure (Ω₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω₁ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hr₂₁)
  have hzb : MemLp (0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) ⊤
      (volume.restrict Ω₁) := MemLp.zero
  have hzc : MemLp (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ⊤ (volume.restrict Ω₁) := MemLp.zero
  obtain ⟨U, hU⟩ := (ha_ell.mono_set (ball_subset_ball
      hr₁R.le)).exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn
    ha_bilin_ll hzb hzc hW_w1p0 hcl_comp2 hcl21
  obtain ⟨D, hD_wk⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 U (e m)
  have h21 : Ω₂ ≤ Ω₁ := SetLike.coe_subset_coe.mp (subset_closure.trans hcl21)
  let W₂ : W1p volume Ω₂ 2 := W1p.restrictL h21 W
  have hD_wd : HasWeakLineDerivOn volume Ω₂ (W1p.value W₂) (W1p.value D) (e m) := by
    rw [Wkp.value_succ 1 U, hU, Wkp.value_one (u := D), Wkp.value_one (u := W₂)] at hD_wk
    exact hD_wk
  have hW₂_val : W1p.value W₂ =ᵐ[volume.restrict Ω₂] w :=
    (W1p.value_restrictL_ae h21 W).trans (ae_restrict_of_ae_restrict_of_subset h21 hW_val)
  have hW₂_grad : (W1p.gradient W₂ : _ → _) =ᵐ[volume.restrict Ω₂] ∇ w :=
    (W1p.gradient_restrictL_ae h21 W).trans (ae_restrict_of_ae_restrict_of_subset h21 hW_grad)
  have hD_ae_deriv : W1p.value D =ᵐ[volume.restrict Ω₂] (fun x ↦ fderiv ℝ w x (e m)) := by
    have hw_ld := (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω₂)
      (hw_cd.mono (ball_subset_ball (hr₂₁.trans hr₁R).le))).hasWeakLineDerivOn (e m)
    exact ((hD_wd.congr_ae hW₂_val).ae_eq hw_ld).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, innerSL_apply_apply, inner_gradient_left]
  let dam : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ a y i j) x (e m)
  have hmv_eq : ∀ z, WithLp.toLp 2 ((dam z).mulVec (∇ w z).ofLp) =
      ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), dam z i j * ⟪∇ w z, e j⟫_ℝ) • e i := fun z ↦ by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [sum_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, e, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, one_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let Hkm : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦
    fderiv ℝ Gk x (e m) - WithLp.toLp 2 ((dam x).mulVec (∇ w x).ofLp)
  have hD_sol : ∀ φ : 𝓓(Ω₂, ℝ),
      energyFormH1 a 0 0 D (W1p.ofTestFunctionₗ volume Ω₂ 2 φ) =
        ∫ x in ball x₀ r₂, ⟪Hkm x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := fun φ ↦ by
    rw [energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_contDiffOn_one
      (fun i j ↦ (ha_c1h i j).1.mono (ball_subset_ball (hr₂₁.trans hr₁R).le)) hD_wd φ]
    have hW₂_eq_W : ∀ ψ : 𝓓(Ω₂, ℝ),
        energyFormH1 a 0 0 W₂ (W1p.ofTestFunctionₗ volume Ω₂ 2 ψ) =
          ∫ x in ball x₀ r₂, ⟪Gk x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := fun ψ ↦ by
      let ψ₁ : 𝓓(Ω₁, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans h21⟩
      have hψ₁ : (ψ₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = ψ := TestFunction.coe_mk
      have h1 := hW_div ψ₁
      rw [energyFormH1_zero_zero_eq_setIntegral] at h1 ⊢
      have h2 : ∫ x in Ω₂, matrixBilinearForm (a x)
          (W1p.gradient (W1p.ofTestFunctionₗ volume Ω₂ 2 ψ) x) (W1p.gradient W₂ x) =
          ∫ x in Ω₂, matrixBilinearForm (a x) (∇ (ψ : _ → ℝ) x) (∇ w x) :=
        integral_congr_ae <| by
          filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ, hW₂_grad]
            with x hx1 hx2; rw [W1p.gradient_ofTestFunctionₗ, hx1, hx2]
      have h3 : ∫ x in Ω₁, matrixBilinearForm (a x)
          (W1p.gradient (W1p.ofTestFunctionₗ volume Ω₁ 2 ψ₁) x) (W1p.gradient W x) =
          ∫ x in Ω₁, matrixBilinearForm (a x) (∇ (ψ : _ → ℝ) x) (∇ w x) :=
        integral_congr_ae <| by
          filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ₁, hW_grad]
            with x hx1 hx2; rw [W1p.gradient_ofTestFunctionₗ, hx1, hψ₁, hx2]
      have hL_eq : ∫ x in Ω₂, matrixBilinearForm (a x) (∇ (ψ : _ → ℝ) x) (∇ w x) =
          ∫ x in Ω₁, matrixBilinearForm (a x) (∇ (ψ : _ → ℝ) x) (∇ w x) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [gradient_of_notMem_tsupport (fun hm ↦ hx (ψ.tsupport_subset hm)), map_zero,
              zero_apply],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [gradient_of_notMem_tsupport (fun hm ↦ hx (h21 (ψ.tsupport_subset hm))), map_zero,
              zero_apply]]
      rw [h2, hL_eq, ← h3, h1, hψ₁, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [gradient_of_notMem_tsupport (fun hm ↦ hx (h21 (ψ.tsupport_subset hm))),
            inner_zero_right],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [gradient_of_notMem_tsupport (fun hm ↦ hx (ψ.tsupport_subset hm)), inner_zero_right]]
    have hterm1 : -energyFormH1 a 0 0 W₂ (W1p.ofTestFunctionₗ volume Ω₂ 2 (∂_{e m} φ)) =
        ∫ x in ball x₀ r₂, ⟪fderiv ℝ Gk x (e m), ∇ (φ : _ → ℝ) x⟫_ℝ := by
      rw [hW₂_eq_W (∂_{e m} φ), ibp_test_lineDeriv_inner (hr₂₁.trans hr₁R).le hGk_c1h.1 (e m) φ,
        neg_neg]
    have hterm2 : energyFormH1 dam 0 0 W₂ (W1p.ofTestFunctionₗ volume Ω₂ 2 φ) =
        ∫ x in ball x₀ r₂, ⟪WithLp.toLp 2 ((dam x).mulVec (∇ w x).ofLp),
          ∇ (φ : _ → ℝ) x⟫_ℝ := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hW₂_grad]
        with x hx1 hx2
      rw [W1p.gradient_ofTestFunctionₗ, hx1, hx2, matrixBilinearForm_apply,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    rw [hterm1, hterm2]
    have hsub2 : closedBall x₀ r₂ ⊆ ball x₀ R := closedBall_subset_ball (hr₂₁.trans hr₁R)
    have hgφ_c : ContinuousOn (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) (closedBall x₀ r₂) :=
      (φ.contDiff.continuous_gradient (by simp)).continuousOn
    have hint1 : IntegrableOn (fun x ↦ ⟪fderiv ℝ Gk x (e m), ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₂) :=
      ((((hGk_c1h.1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
          continuousOn_const).mono hsub2).inner hgφ_c).integrableOn_compact
        (isCompact_closedBall x₀ r₂) |>.mono_set ball_subset_closedBall
    have hint2 : IntegrableOn (fun x ↦ ⟪WithLp.toLp 2 ((dam x).mulVec (∇ w x).ofLp),
        ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₂) := by
      have hdw_c : ContinuousOn (∇ w) (closedBall x₀ r₂) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
          ((hw_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub2)
      have hmv_c : ContinuousOn (fun x ↦ WithLp.toLp 2 ((dam x).mulVec (∇ w x).ofLp))
          (closedBall x₀ r₂) :=
        (continuousOn_finsetSum _ fun i _ ↦ (continuousOn_finsetSum _ fun j _ ↦
          ((((ha_c1h i j).1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
            continuousOn_const).mono hsub2).mul (hdw_c.inner continuousOn_const)).smul
          continuousOn_const).congr fun x _ ↦ hmv_eq x
      exact ((hmv_c.inner hgφ_c).integrableOn_compact
        (isCompact_closedBall x₀ r₂)).mono_set ball_subset_closedBall
    rw [← integral_sub hint1 hint2]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ (inner_sub_left _ _ _).symm
  have hHkm_h : ∃ KH : ℝ≥0, HolderOnWith KH γ Hkm (ball x₀ r₂) := by
    obtain ⟨K1, hK1⟩ := isC1Holder_fderiv_apply_holder hGk_c1h (e m)
    have h2_c : ∀ i : Fin (n + 1), ∃ Ki : ℝ≥0,
        HolderOnWith Ki γ (fun x ↦ ∑ j : Fin (n + 1), dam x i j * ⟪∇ w x, e j⟫_ℝ)
          (ball x₀ r₂) := fun i ↦ by
      have hterm : ∀ j : Fin (n + 1), ∃ Kij : ℝ≥0,
          HolderOnWith Kij γ (fun x ↦ dam x i j * ⟪∇ w x, e j⟫_ℝ) (ball x₀ r₂) := fun j ↦ by
        obtain ⟨Kda, hKda⟩ := isC1Holder_fderiv_apply_holder (ha_c1h i j) (e m)
        have hsub2 : closedBall x₀ r₂ ⊆ ball x₀ R := closedBall_subset_ball (hr₂₁.trans hr₁R)
        obtain ⟨Mda, hMda⟩ := (isCompact_closedBall x₀ r₂).exists_bound_of_continuousOn
          (f := fun x ↦ dam x i j)
          ((((ha_c1h i j).1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
            (continuousOn_const (c := e m))).mono hsub2)
        obtain ⟨Mdw, hMdw⟩ := (isCompact_closedBall x₀ r₂).exists_bound_of_continuousOn
          (f := fun x ↦ ⟪∇ w x, e j⟫_ℝ)
          (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
            ((hw_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub2)).inner
            (continuousOn_const (c := e j)))
        refine ⟨((Kda : ℝ) * max Mdw 0 + max Mda 0 * Kdw).toNNReal,
          holderOnWith_of_norm_sub_le' (by positivity) fun x hx y hy ↦ ?_⟩
        have h1 : |dam x i j - dam y i j| ≤ (Kda : ℝ) * dist x y ^ (γ : ℝ) := by
          simpa only [Real.norm_eq_abs, dam, Matrix.of_apply] using
            norm_sub_le_of_holderOnWith' (hKda.mono (ball_subset_ball hr₂₁.le)) hx hy
        have h2 : |⟪∇ w x, e j⟫_ℝ - ⟪∇ w y, e j⟫_ℝ| ≤ (Kdw : ℝ) * dist x y ^ (γ : ℝ) := by
          simpa only [Real.norm_eq_abs] using norm_sub_le_of_holderOnWith' (hdw_h j) hx hy
        have hMdw_x : |⟪∇ w x, e j⟫_ℝ| ≤ max Mdw 0 := by
          simpa only [Real.norm_eq_abs] using
            (hMdw x (ball_subset_closedBall hx)).trans (le_max_left _ _)
        have hMda_y : |dam y i j| ≤ max Mda 0 := by
          simpa only [Real.norm_eq_abs] using
            (hMda y (ball_subset_closedBall hy)).trans (le_max_left _ _)
        rw [Real.norm_eq_abs]
        have htr : |dam x i j * ⟪∇ w x, e j⟫_ℝ - dam y i j * ⟪∇ w y, e j⟫_ℝ| ≤
            |dam x i j - dam y i j| * |⟪∇ w x, e j⟫_ℝ| +
              |dam y i j| * |⟪∇ w x, e j⟫_ℝ - ⟪∇ w y, e j⟫_ℝ| := by
          rw [show dam x i j * ⟪∇ w x, e j⟫_ℝ - dam y i j * ⟪∇ w y, e j⟫_ℝ =
            (dam x i j - dam y i j) * ⟪∇ w x, e j⟫_ℝ +
              dam y i j * (⟪∇ w x, e j⟫_ℝ - ⟪∇ w y, e j⟫_ℝ) by ring]
          exact (abs_add_le _ _).trans_eq (by simp only [abs_mul])
        exact htr.trans ((add_le_add (mul_le_mul h1 hMdw_x (abs_nonneg _) (by positivity))
          (mul_le_mul hMda_y h2 (abs_nonneg _) (le_max_right _ _))).trans_eq (by ring))
      choose Kij hKij using hterm
      refine ⟨(∑ j : Fin (n + 1), (Kij j : ℝ)).toNNReal,
        holderOnWith_of_norm_sub_le' (Finset.sum_nonneg fun j _ ↦ (Kij j).coe_nonneg)
          fun x hx y hy ↦ ?_⟩
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        norm_sub_le_of_holderOnWith' (hKij j) hx hy)
    choose Ki hKi using h2_c
    let C_mv : ℝ := ∑ i : Fin (n + 1), (Ki i : ℝ)
    refine ⟨((K1 : ℝ) + C_mv).toNNReal,
      holderOnWith_of_norm_sub_le' (by positivity) fun x hx y hy ↦ ?_⟩
    have hmv_sub : ‖WithLp.toLp 2 ((dam x).mulVec (∇ w x).ofLp) -
        WithLp.toLp 2 ((dam y).mulVec (∇ w y).ofLp)‖ ≤ C_mv * dist x y ^ (γ : ℝ) := by
      rw [hmv_eq x, hmv_eq y, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← sub_smul, norm_smul, show ‖e i‖ = 1 by simp [e], mul_one]
      exact norm_sub_le_of_holderOnWith' (hKi i) hx hy
    have htr : ‖Hkm x - Hkm y‖ ≤ ‖fderiv ℝ Gk x (e m) - fderiv ℝ Gk y (e m)‖ +
        ‖WithLp.toLp 2 ((dam x).mulVec (∇ w x).ofLp) -
          WithLp.toLp 2 ((dam y).mulVec (∇ w y).ofLp)‖ := by
      rw [show Hkm x - Hkm y = (fderiv ℝ Gk x (e m) - fderiv ℝ Gk y (e m)) -
        (WithLp.toLp 2 ((dam x).mulVec (∇ w x).ofLp) -
          WithLp.toLp 2 ((dam y).mulVec (∇ w y).ofLp)) by dsimp only [Hkm]; abel]
      exact norm_sub_le _ _
    exact htr.trans ((add_le_add (norm_sub_le_of_holderOnWith'
      (hK1.mono (ball_subset_ball hr₂₁.le)) hx hy) hmv_sub).trans_eq (by ring))
  obtain ⟨KH, hKH⟩ := hHkm_h
  have hg_cont : ContinuousOn (fun x ↦ fderiv ℝ w x (e m)) (ball x₀ r₃) :=
    ((hw_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const).mono
      (ball_subset_ball (by linarith : r₃ ≤ R))
  exact contDiffOn_one_deriv_of_weak_div_holder hr₃ h32 hγ hγ1
    (ha_ell.mono_set (ball_subset_ball (by linarith : r₃ ≤ R)))
    (hKa.mono (ball_subset_ball hr₂₁.le)) hKH hD_sol hg_cont hD_ae_deriv

/-- **Interior `C³` regularity for nondegenerate metric `p`-Laplace equations**: if `v ∈ C^{2,γ}`
has uniformly nonvanishing gradient on `B_R(x₀)`, solves `-div(ρ A_G(∇v)) = f` weakly with `C³`
metric data `ρ, G` and `C^{1,γ}` forcing `f`, then `v` is `C³` at `x₀`. -/
theorem contDiffAt_three_of_weakMetricPLaplace
    {p : ℝ} (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1)
    {m_ρ M_ρ m_G M_G c₀ M_v : ℝ}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v)
    {ρ f v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {K_df K_Hv : ℝ≥0}
    (hρcd : ContDiffOn ℝ 3 ρ (ball x₀ R))
    (hGcd : ContDiffOn ℝ 3 G (ball x₀ R))
    (hρb : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ ball x₀ R, ∀ ξ,
      m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hfcd : ContDiffOn ℝ 1 f (ball x₀ R))
    (hfdh : HolderOnWith K_df γ (fderiv ℝ f) (ball x₀ R))
    (hv2 : ContDiffOn ℝ 2 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, c₀ ≤ ‖∇ v x‖ ∧ ‖∇ v x‖ ≤ M_v)
    (hHv_h : HolderOnWith K_Hv γ (fderiv ℝ (∇ v)) (ball x₀ R))
    (hv_sol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪ρ x • metricPLaplaceVec p (G x) (∇ v x),
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) :
    ContDiffAt ℝ 3 v x₀ := by
  let r₁ : ℝ := 3 * R / 4
  let r₂ : ℝ := R / 2
  let r₃ : ℝ := R / 4
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; positivity
  have hr₃ : 0 < r₃ := by dsimp only [r₃]; positivity
  have hr₁R : r₁ < R := by dsimp only [r₁]; linarith
  have hr₂₁ : r₂ < r₁ := by dsimp only [r₁, r₂]; linarith
  have hr₃₂ : 2 * r₃ ≤ r₂ := by dsimp only [r₂, r₃]; linarith
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hgv_cd : ContDiffOn ℝ 1 (∇ v) (ball x₀ R) := by
    have h2 : ContDiffOn ℝ 2 v (ball x₀ R) := hv2
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball] at h2
    exact ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp_contDiffOn h2.2.2).congr fun _ _ ↦ rfl
  have hρ_c1h : IsC1Holder x₀ R r₁ γ ρ :=
    isC1Holder_of_contDiffOn_two hr₁ hr₁R hγ1 (hρcd.of_le (by norm_num))
  have hG_c1h : IsC1Holder x₀ R r₁ γ G :=
    isC1Holder_of_contDiffOn_two hr₁ hr₁R hγ1 (hGcd.of_le (by norm_num))
  have hgv_c1h : IsC1Holder x₀ R r₁ γ (∇ v) :=
    ⟨hgv_cd, K_Hv, hHv_h.mono (ball_subset_ball hr₁R.le)⟩
  have hf_c1h : IsC1Holder x₀ R r₁ γ f :=
    ⟨hfcd, K_df, hfdh.mono (ball_subset_ball hr₁R.le)⟩
  have hGg_c1h := isC1Holder_clm_apply hr₁ hr₁R hγ1 hG_c1h hgv_c1h
  have hq_c1h := isC1Holder_inner hr₁ hr₁R hγ1 hGg_c1h hgv_c1h
  have hq_lb : ∀ x ∈ ball x₀ R, m_G * c₀ ^ 2 ≤ ⟪G x (∇ v x), ∇ v x⟫_ℝ := fun x hx ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgv_b x hx).1 2) hmG.le).trans
      (hGe x hx _).1
  have hq_pos : 0 < m_G * c₀ ^ 2 := mul_pos hmG (sq_pos_of_pos hc₀)
  have hq2_c1h := isC1Holder_rpow_const hr₁ hr₁R hγ1 hq_c1h hq_pos hq_lb ((p - 2) / 2)
  have hq4_c1h := isC1Holder_rpow_const hr₁ hr₁R hγ1 hq_c1h hq_pos hq_lb ((p - 4) / 2)
  have hvec_c1h : IsC1Holder x₀ R r₁ γ (fun x ↦ metricPLaplaceVec p (G x) (∇ v x)) := by
    simpa only [metricPLaplaceVec_def] using isC1Holder_smul hr₁ hr₁R hγ1 hq2_c1h hGg_c1h
  let F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ ρ x • metricPLaplaceVec p (G x) (∇ v x)
  have hF_c1h : IsC1Holder x₀ R r₁ γ F := isC1Holder_smul hr₁ hr₁R hγ1 hρ_c1h hvec_c1h
  let a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ metricPLaplaceMatrix p (ρ x) (G x) (∇ v x)
  have ha_c1h : ∀ i j : Fin (n + 1), IsC1Holder x₀ R r₁ γ (fun x ↦ a x i j) := fun i j ↦ by
    have hGej := isC1Holder_clm_apply hr₁ hr₁R hγ1 hG_c1h (isC1Holder_const (e j))
    have hderiv : IsC1Holder x₀ R r₁ γ (fun x ↦ metricPLaplaceDeriv p (G x) (∇ v x) (e j)) := by
      have hsum := isC1Holder_add hr₁R (isC1Holder_smul hr₁ hr₁R hγ1 hq2_c1h hGej)
        (isC1Holder_smul hr₁ hr₁R hγ1
          (isC1Holder_smul hr₁ hr₁R hγ1
            (isC1Holder_smul hr₁ hr₁R hγ1 (isC1Holder_const (p - 2)) hq4_c1h)
            (isC1Holder_inner hr₁ hr₁R hγ1 hGg_c1h (isC1Holder_const (e j))))
          hGg_c1h)
      simpa only [metricPLaplaceDeriv_apply, smul_eq_mul] using hsum
    have hsm := isC1Holder_inner hr₁ hr₁R hγ1 (isC1Holder_smul hr₁ hr₁R hγ1 hρ_c1h hderiv)
      (isC1Holder_const (e i))
    simpa only [a, e, metricPLaplaceMatrix_apply, real_inner_smul_left] using hsm
  have ha_bilin_cd : ContDiffOn ℝ 1 (fun x ↦ matrixBilinearForm (a x)) (ball x₀ R) := by
    have hsum : ContDiffOn ℝ 1 (fun x ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a x i j • ((innerSL ℝ (e i)).smulRight (innerSL ℝ (e j)))) (ball x₀ R) :=
      ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (ha_c1h i j).1.smul contDiffOn_const
    refine hsum.congr fun x _ ↦ ?_
    ext η ξ
    simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_eq_mul, e, EuclideanSpace.inner_single_left, map_one]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have ha_bilin_ll : LocallyLipschitzOn (ball x₀ r₁) (fun x ↦ matrixBilinearForm (a x)) :=
    fun x hx ↦ by
    obtain ⟨K, t, ht, hK⟩ := (ha_bilin_cd.contDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hx))).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  obtain ⟨La, hLa0, hLa_lip⟩ := exists_lipschitz_of_contDiffOn_one_ball hr₁R ha_bilin_cd
  obtain ⟨Ka, hKa⟩ := holderOnWith_of_lipschitz_ball hr₁ hLa0 hγ1.le hLa_lip
  have ha_ell_all :=
    uniformlyEllipticOn_metricPLaplaceMatrix hp hmρ hMρ hmG hMG hc₀ hcM hρb hGs hGe hgv_b
  have hcl_comp1 : IsCompact (closure (Ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    change IsCompact (closure (ball x₀ r₁))
    rw [closure_ball x₀ hr₁.ne']; exact isCompact_closedBall x₀ r₁
  have ha_cont_cl : ContinuousOn a (closure (Ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (ha_c1h i j).1.continuousOn.mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr₁R))
  have hmemLp_a := memLp_energyIntegrand_of_continuousOn (mu := volume) (Omega := Ω₁)
    (b := 0) (c := 0) hcl_comp1 ha_cont_cl continuousOn_const continuousOn_const
  have hgrad_wk_eq : ∀ k : Fin (n + 1), ∀ x ∈ ball x₀ R,
      ∇ (fun y ↦ ⟪∇ v y, e k⟫_ℝ) x = fderiv ℝ (∇ v) x (e k) := fun k x hx ↦ by
    have hsym := (hv2.contDiffAt (isOpen_ball.mem_nhds hx)).isSymmSndFDerivAt (by simp)
    have hfd_v : ∀ᶠ y in 𝓝 x, fderiv ℝ v y = InnerProductSpace.toDual ℝ _ (∇ v y) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
        (hasGradientAt_iff_hasFDerivAt.mp ((hv2.differentiableOn (by norm_num) y
          hy).differentiableAt (isOpen_ball.mem_nhds hy)).hasGradientAt).fderiv
    have h2v : HasFDerivAt (fderiv ℝ v) ((InnerProductSpace.toDual ℝ _).toContinuousLinearMap.comp
        (fderiv ℝ (∇ v) x)) x :=
      ((InnerProductSpace.toDual ℝ _).toContinuousLinearMap.hasFDerivAt.comp x
        ((hgv_cd.differentiableOn one_ne_zero x hx).differentiableAt
          (isOpen_ball.mem_nhds hx)).hasFDerivAt).congr_of_eventuallyEq hfd_v
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_gradient_left]
    have hdk : HasFDerivAt (fun y ↦ ⟪∇ v y, e k⟫_ℝ)
        ((innerSL ℝ (e k)).comp (fderiv ℝ (∇ v) x)) x := by
      have hd := ((hgv_cd.differentiableOn one_ne_zero x hx).differentiableAt
        (isOpen_ball.mem_nhds hx)).hasFDerivAt
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (e k)).hasFDerivAt.comp x hd
    rw [hdk.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    have hsym_apply := hsym.eq (e k) u
    rw [h2v.fderiv] at hsym_apply
    simpa [real_inner_comm] using hsym_apply.symm
  -- Step 2: For every `k, m : Fin (n + 1)`, show `∂_m ∂_k v` is `C¹` on `ball x₀ r₃`.
  have hkm_c1 : ∀ k m : Fin (n + 1),
      ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ (fun y ↦ ⟪∇ v y, e k⟫_ℝ) x (e m)) (ball x₀ r₃) :=
    fun k m ↦ by
    let w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ ⟪∇ v x, e k⟫_ℝ
    have hw_cd : ContDiffOn ℝ 1 w (ball x₀ R) := hgv_cd.inner ℝ contDiffOn_const
    have hw_lp : MemLp w 2 (volume.restrict Ω₁) :=
      (hw_cd.continuousOn.mono (closedBall_subset_ball hr₁R)).memLp_restrict_of_subset_isCompact
        (isCompact_closedBall x₀ r₁) measurableSet_ball ball_subset_closedBall 2
    have hdw_lp : MemLp (fderiv ℝ w) 2 (volume.restrict Ω₁) :=
      ((hw_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        (closedBall_subset_ball hr₁R)).memLp_restrict_of_subset_isCompact
        (isCompact_closedBall x₀ r₁) measurableSet_ball ball_subset_closedBall 2
    obtain ⟨W, hW_val, hW_grad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (mu := volume) (Omega := Ω₁) hw_lp hdw_lp
      ((hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω₁)
        (hw_cd.mono (ball_subset_ball hr₁R.le))).congr_ae_deriv
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
          (hasGradientAt_iff_hasFDerivAt.mp
            ((hw_cd.differentiableOn one_ne_zero x (ball_subset_ball hr₁R.le hx)).differentiableAt
              (isOpen_ball.mem_nhds (ball_subset_ball hr₁R.le hx))).hasGradientAt).fderiv.symm))
    have hW_grad_eq : (W1p.gradient W : _ → _) =ᵐ[volume.restrict Ω₁] ∇ w :=
      hW_grad.mono fun x hx ↦ by rw [hx]; rfl
    let Gk : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦
      -(fderiv ℝ ρ x (e k) • metricPLaplaceVec p (G x) (∇ v x) +
        ρ x • metricPLaplaceMetricDeriv p (G x) (fderiv ℝ G x (e k)) (∇ v x) + f x • e k)
    have hGk_c1h : IsC1Holder x₀ R r₁ γ Gk := by
      have hdρk := isC1Holder_fderiv_apply_of_contDiffOn_three hr₁ hr₁R hγ1 hρcd (e k)
      have hdGk := isC1Holder_fderiv_apply_of_contDiffOn_three hr₁ hr₁R hγ1 hGcd (e k)
      have hdGkg := isC1Holder_clm_apply hr₁ hr₁R hγ1 hdGk hgv_c1h
      have hmd : IsC1Holder x₀ R r₁ γ
          (fun x ↦ metricPLaplaceMetricDeriv p (G x) (fderiv ℝ G x (e k)) (∇ v x)) := by
        have hsum := isC1Holder_add hr₁R
          (isC1Holder_smul hr₁ hr₁R hγ1
            (isC1Holder_smul hr₁ hr₁R hγ1
              (isC1Holder_smul hr₁ hr₁R hγ1 (isC1Holder_const ((p - 2) / 2)) hq4_c1h)
              (isC1Holder_inner hr₁ hr₁R hγ1 hdGkg hgv_c1h))
            hGg_c1h)
          (isC1Holder_smul hr₁ hr₁R hγ1 hq2_c1h hdGkg)
        simpa only [metricPLaplaceMetricDeriv_def, smul_eq_mul] using hsum
      exact isC1Holder_neg (isC1Holder_add hr₁R
        (isC1Holder_add hr₁R (isC1Holder_smul hr₁ hr₁R hγ1 hdρk hvec_c1h)
          (isC1Holder_smul hr₁ hr₁R hγ1 hρ_c1h hmd))
        (isC1Holder_smul hr₁ hr₁R hγ1 hf_c1h (isC1Holder_const (e k))))
    have hW_div : ∀ φ : 𝓓(Ω₁, ℝ),
        energyFormH1 a 0 0 W (W1p.ofTestFunctionₗ volume Ω₁ 2 φ) =
          ∫ x in ball x₀ r₁, ⟪Gk x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := fun φ ↦ by
      let ψk : 𝓓(Ω₁, ℝ) := ∂_{e k} φ
      let ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ) :=
        ⟨ψk, ψk.contDiff, ψk.hasCompactSupport, ψk.tsupport_subset.trans (ball_subset_ball hr₁R.le)⟩
      have hsol := hv_sol ψ
      have hψ_coe : (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = ψk := TestFunction.coe_mk
      rw [hψ_coe] at hsol
      have hL_R : ∫ x in ball x₀ R, ⟪F x, ∇ (ψk : _ → ℝ) x⟫_ℝ =
          ∫ x in ball x₀ r₁, ⟪F x, ∇ (ψk : _ → ℝ) x⟫_ℝ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [gradient_of_notMem_tsupport
              (fun hm ↦ hx (ball_subset_ball hr₁R.le (ψk.tsupport_subset hm))), inner_zero_right],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [gradient_of_notMem_tsupport (fun hm ↦ hx (ψk.tsupport_subset hm)),
              inner_zero_right]]
      have hR_R : ∫ x in ball x₀ R, f x * (ψk : _ → ℝ) x =
          ∫ x in ball x₀ r₁, ⟪f x • e k, ∇ (φ : _ → ℝ) x⟫_ℝ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport
              (fun hm ↦ hx (ball_subset_ball hr₁R.le (ψk.tsupport_subset hm))), mul_zero],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [gradient_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), inner_zero_right]]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [TestFunction.lineDerivOp_apply, real_inner_smul_left, real_inner_comm,
          inner_gradient_left, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      rw [hL_R, ibp_test_lineDeriv_inner hr₁R.le hF_c1h.1 (e k) φ, hR_R] at hsol
      have hfdF : ∀ x ∈ ball x₀ r₁,
          fderiv ℝ F x (e k) =
            fderiv ℝ ρ x (e k) • metricPLaplaceVec p (G x) (∇ v x) +
            ρ x • metricPLaplaceMetricDeriv p (G x) (fderiv ℝ G x (e k)) (∇ v x) +
            ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (∇ w x) := fun x hx ↦ by
        have hxR : x ∈ ball x₀ R := ball_subset_ball hr₁R.le hx
        have hdF := ((hF_c1h.1.differentiableOn one_ne_zero x hxR).differentiableAt
          (isOpen_ball.mem_nhds hxR)).hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ ↦ x + t • e k) (e k) (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e k)).const_add x
        have hd1 : HasDerivAt (fun t : ℝ ↦ F (x + t • e k)) (fderiv ℝ F x (e k)) (0 : ℝ) := by
          have h0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • e k) := by simpa using hdF
          simpa [Function.comp_def] using h0.comp_hasDerivAt (0 : ℝ) hline
        have hd2 := hasDerivAt_smul_metricPLaplaceVec (p := p) (w := e k)
          ((hρ_c1h.1.differentiableOn one_ne_zero x hxR).differentiableAt
            (isOpen_ball.mem_nhds hxR)).hasFDerivAt
          ((hG_c1h.1.differentiableOn one_ne_zero x hxR).differentiableAt
            (isOpen_ball.mem_nhds hxR)).hasFDerivAt
          ((hgv_cd.differentiableOn one_ne_zero x hxR).differentiableAt
            (isOpen_ball.mem_nhds hxR)).hasFDerivAt
          (hGs x hxR) (hq_pos.trans_le (hq_lb x hxR))
        rw [hd1.unique hd2, smul_add, hgrad_wk_eq k x hxR, add_assoc]
      have hE_eq : energyFormH1 a 0 0 W (W1p.ofTestFunctionₗ volume Ω₁ 2 φ) =
          ∫ x in ball x₀ r₁, ⟪ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (∇ w x),
            ∇ (φ : _ → ℝ) x⟫_ℝ := by
        rw [energyFormH1_zero_zero_eq_setIntegral]
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hW_grad_eq]
          with x hφx hWx
        rw [W1p.gradient_ofTestFunctionₗ, hφx, hWx]
        exact matrixBilinearForm_metricPLaplaceMatrix p (ρ x) (G x) (∇ v x) _ _
      have hgφ_c : ContinuousOn (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) (closedBall x₀ r₁) :=
        (φ.contDiff.continuous_gradient (by simp)).continuousOn
      have hint_main : IntegrableOn (fun x ↦
          ⟪ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (∇ w x), ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₁) := by
        have hsub : closedBall x₀ r₁ ⊆ ball x₀ R := closedBall_subset_ball hr₁R
        have hdw_c : ContinuousOn (∇ w) (closedBall x₀ r₁) :=
          (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
            ((hw_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub)
        have hcont : ContinuousOn (fun x ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a x i j * ⟪∇ w x, e j⟫_ℝ * ⟪∇ (φ : _ → ℝ) x, e i⟫_ℝ) (closedBall x₀ r₁) :=
          continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
            (((ha_c1h i j).1.continuousOn.mono hsub).mul (hdw_c.inner continuousOn_const)).mul
              (hgφ_c.inner continuousOn_const)
        refine ((hcont.congr fun x _ ↦ ?_).integrableOn_compact
          (isCompact_closedBall x₀ r₁)).mono_set ball_subset_closedBall
        rw [← matrixBilinearForm_metricPLaplaceMatrix p (ρ x) (G x) (∇ v x),
          matrixBilinearForm_apply]
        simp only [a, dotProduct, Matrix.mulVec, Finset.mul_sum, e,
          EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hint_Gk : IntegrableOn (fun x ↦ ⟪Gk x, ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₁) :=
        (((hGk_c1h.1.continuousOn.mono (closedBall_subset_ball hr₁R)).inner
          hgφ_c).integrableOn_compact (isCompact_closedBall x₀ r₁)).mono_set ball_subset_closedBall
      have hint_f : IntegrableOn (fun x ↦ ⟪f x • e k, ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₁) :=
        ((((hfcd.continuousOn.mono (closedBall_subset_ball hr₁R)).smul continuousOn_const).inner
          hgφ_c).integrableOn_compact (isCompact_closedBall x₀ r₁)).mono_set ball_subset_closedBall
      have h12 : IntegrableOn (fun x ↦
          ⟪ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (∇ w x), ∇ (φ : _ → ℝ) x⟫_ℝ -
            ⟪Gk x, ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₁) := hint_main.sub hint_Gk
      have hsplit_int : ∫ x in ball x₀ r₁, ⟪fderiv ℝ F x (e k), ∇ (φ : _ → ℝ) x⟫_ℝ =
          (∫ x in ball x₀ r₁, ⟪ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (∇ w x),
              ∇ (φ : _ → ℝ) x⟫_ℝ) -
          (∫ x in ball x₀ r₁, ⟪Gk x, ∇ (φ : _ → ℝ) x⟫_ℝ) -
          (∫ x in ball x₀ r₁, ⟪f x • e k, ∇ (φ : _ → ℝ) x⟫_ℝ) := by
        rw [← integral_sub hint_main hint_Gk, ← integral_sub h12 hint_f]
        refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
        rw [hfdF x hx, ← inner_sub_left, ← inner_sub_left]; congr 1; dsimp only [Gk]; abel
      rw [hsplit_int] at hsol; rw [hE_eq]; linarith
    have hdw_h : ∀ j : Fin (n + 1), HolderOnWith K_Hv γ
        (fun x ↦ ⟪∇ w x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) (ball x₀ r₂) := fun j ↦ by
      simpa only [Real.toNNReal_coe] using holderOnWith_of_norm_sub_le' K_Hv.coe_nonneg
        (f := fun x ↦ ⟪∇ w x, e j⟫_ℝ) (S := ball x₀ r₂) (α := γ) fun x hx y hy ↦ by
          have hxR := ball_subset_ball (hr₂₁.trans hr₁R).le hx
          have hyR := ball_subset_ball (hr₂₁.trans hr₁R).le hy
          rw [hgrad_wk_eq k x hxR, hgrad_wk_eq k y hyR, Real.norm_eq_abs, ← inner_sub_left]
          refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
            ((fderiv ℝ (∇ v) x - fderiv ℝ (∇ v) y).le_opNorm _) (norm_nonneg _)).trans ?_)
          rw [show ‖e k‖ = 1 by simp [e], show ‖e j‖ = 1 by simp [e], mul_one, mul_one]
          exact norm_sub_le_of_holderOnWith' hHv_h hxR hyR
    exact contDiffOn_one_snd_partial_of_div hr₃ hr₃₂ hr₂₁ hr₁R hγ hγ1 ha_c1h ha_bilin_ll hKa
      ha_ell_all hmemLp_a hw_cd hdw_h hGk_c1h hW_val hW_grad_eq hW_div m
  have hsub3 : ball x₀ r₃ ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hwk_c2 : ∀ k : Fin (n + 1),
      ContDiffOn ℝ 2 (fun x ↦ ⟪∇ v x, e k⟫_ℝ) (ball x₀ r₃) := fun k ↦ by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨((hgv_cd.inner ℝ contDiffOn_const).mono hsub3).differentiableOn one_ne_zero,
      by simp, ?_⟩
    have hsum : ContDiffOn ℝ 1 (fun x ↦ ∑ m : Fin (n + 1),
        (fderiv ℝ (fun y ↦ ⟪∇ v y, e k⟫_ℝ) x (e m)) • innerSL ℝ (e m)) (ball x₀ r₃) :=
      ContDiffOn.sum fun m _ ↦ (hkm_c1 k m).smul contDiffOn_const
    refine hsum.congr fun x _ ↦ ?_
    ext u; conv_lhs => rw [euclideanSpace_sum_single' u]
    rw [map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      map_smul, real_inner_comm]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hgv_c2 : ContDiffOn ℝ 2 (∇ v) (ball x₀ r₃) :=
    (ContDiffOn.sum fun k _ ↦ (hwk_c2 k).smul contDiffOn_const).congr fun x _ ↦
      euclideanSpace_sum_single' (∇ v x)
  have hv3 : ContDiffOn ℝ 3 v (ball x₀ r₃) := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨(hv2.mono hsub3).differentiableOn (by norm_num), by simp, ?_⟩
    refine ((InnerProductSpace.toDual ℝ _).contDiff.comp_contDiffOn hgv_c2).congr fun x hx ↦ ?_
    exact (hasGradientAt_iff_hasFDerivAt.mp ((hv2.differentiableOn (by norm_num) x
      (hsub3 hx)).differentiableAt (isOpen_ball.mem_nhds (hsub3 hx))).hasGradientAt).fderiv
  exact hv3.contDiffAt (ball_mem_nhds x₀ hr₃)

end InteriorCubic

end TauCeti.PDE
