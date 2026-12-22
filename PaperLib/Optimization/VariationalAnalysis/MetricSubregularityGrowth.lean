/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.QuasiFejer.MetricSubregularity
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.ForwardBackwardEnvelope
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Metric Subregularity, Artacho–Geoffroy Quadratic Growth, and FBE KL Transfer

This module develops four foundational bridges connecting metric subregularity, local quadratic
growth, and Kurdyka–Łojasiewicz (`KL`) exponents of forward-backward envelopes:

1. **Metric subregularity API (`IsMetricallySubregularAt`)**: derived lemmas for pointwise metric
   subregularity of a set-valued map `F : X → Set Y` at `(xBar, yBar)` (defined in
   `PaperLib.Optimization.QuasiFejer.MetricSubregularity`), including graph membership,
   preimage nonemptiness, open-ball equivalence, neighborhood congruence, single-valued
   specializations, and implication from `IsStronglyMetricallySubregularAt`.
2. **Invariance under uniformly invertible linear pre-composition
   (`isMetricallySubregularAt_comp_clm_iff`)**: for `R : E → E` with `R xBar = 0` and a family
   `Q : E → (E →L[ℝ] E)` uniformly bounded above and bounded below in a neighborhood of `xBar`,
   metric subregularity of `R` at `(xBar, 0)` is equivalent to that of `x ↦ Q x (R x)`.
3. **Artacho–Geoffroy local quadratic growth
   (`isLocalQuadGrowth_of_isMetricallySubregularAt_fderiv`)**:
   on any real Hilbert space, if `h` is differentiable on a ball around a local minimizer `xBar`
   with gradient field `g` that is metrically subregular at `(xBar, 0)`, then Ekeland's variational
   principle yields local quadratic growth `κ₀ * Metric.infDist x {z | g z = 0} ^ 2 ≤ h x - h xBar`.
4. **Forward-Backward Envelope KL exponent transfer
   (`hasSubdiffLojasiewiczAt_forwardBackwardEnvelope`)**: on a finite-dimensional real inner product
   space, for a `C²` function `f` with `L`-Lipschitz gradient on an open set `O` containing the
   effective domain `{x | g x ≠ ⊤}` of a proper lower semicontinuous `g`, `γ * L < 1`,
   `0 < γ < highOrderProxThreshold g 2`, and a proximal fixed point `xBar ∈ O`, the
   subdifferential Łojasiewicz property of `f + g` at `xBar` with exponent `θ ∈ [1 / 2, 1)`
   transfers to `forwardBackwardEnvelope f g γ` at `xBar` with the same exponent `θ`.
5. **Non-vacuity and sharpness witnesses**: `h(x) = x ^ 2` at `0` on `ℝ` witnesses metric
   subregularity and local quadratic growth (and `x ^ 2 / 2` witnesses FBE KL exponent `1 / 2`),
   whereas `h(x) = x ^ 4` at `0` fails both metric subregularity of `deriv h` and quadratic growth,
   and `(f, g) = (0, |·|)` shows sharpness of the threshold `θ ≥ 1 / 2` for FBE KL transfer.

## Main declarations

- `VariationalAnalysis.IsMetricallySubregularAt.mem`,
  `VariationalAnalysis.IsMetricallySubregularAt.nonempty_preimage`,
  `VariationalAnalysis.isMetricallySubregularAt_iff_ball`,
  `VariationalAnalysis.isMetricallySubregularAt_congr_nhds`,
  `VariationalAnalysis.isMetricallySubregularAt_singleton_iff`,
  `VariationalAnalysis.isMetricallySubregularAt_singleton_zero_iff`,
  `VariationalAnalysis.IsStronglyMetricallySubregularAt.isMetricallySubregularAt`.
- `VariationalAnalysis.isMetricallySubregularAt_comp_clm_iff`.
- `VariationalAnalysis.isLocalQuadGrowth_of_isMetricallySubregularAt_fderiv`,
  `VariationalAnalysis.isLocalQuadGrowth_of_isMetricallySubregularAt_gradient`.
- `VariationalAnalysis.hasSubdiffLojasiewiczAt_forwardBackwardEnvelope`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_forwardBackwardEnvelope_of_contDiff`.
- `VariationalAnalysis.exists_nontrivial_subregular_quadGrowth_real`,
  `VariationalAnalysis.exists_nontrivial_not_subregular_quadGrowth_real`,
  `VariationalAnalysis.exists_nontrivial_not_hasSubdiffLojasiewiczAt_fbe_lt_half`.

## Source clarifications

None.

## References

* Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan, Xiaoqi Yang, *A Globalized Semismooth Newton
  Method for Prox-regular Optimization Problems*, arXiv:2509.05765 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

section PrivateHelpers

private lemma infDist_eq_of_inter_ball {X : Type*} [PseudoMetricSpace X] {xBar x : X}
    {S₁ S₂ : Set X} {r δ : ℝ} (h2δ : 2 * δ < r) (hxBar : xBar ∈ S₁ ∩ S₂)
    (hx : x ∈ Metric.closedBall xBar δ)
    (hEq : S₁ ∩ Metric.ball xBar r = S₂ ∩ Metric.ball xBar r) :
    Metric.infDist x S₁ = Metric.infDist x S₂ := by
  suffices hsub : ∀ A B : Set X, xBar ∈ B → A ∩ Metric.ball xBar r = B ∩ Metric.ball xBar r →
      Metric.infDist x B ≤ Metric.infDist x A from
    le_antisymm (hsub S₂ S₁ hxBar.1 hEq.symm) (hsub S₁ S₂ hxBar.2 hEq)
  intro A B hxB hAB
  have hxA : xBar ∈ A := by
    have hmem : xBar ∈ B ∩ Metric.ball xBar r := ⟨hxB,
      Metric.mem_ball_self
        (by linarith [Metric.mem_closedBall.1 hx, dist_nonneg (x := x) (y := xBar)])⟩
    rw [← hAB] at hmem
    exact hmem.1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hinf_le : Metric.infDist x A ≤ δ :=
    (Metric.infDist_le_dist_of_mem hxA).trans (Metric.mem_closedBall.1 hx)
  let α : ℝ := min (Metric.infDist x A + ε) (r - δ)
  have hlt : Metric.infDist x A < α := lt_min (by linarith) (by linarith)
  obtain ⟨z, hzA, hzx⟩ := (Metric.infDist_lt_iff ⟨xBar, hxA⟩).1 hlt
  have hz_ball : z ∈ Metric.ball xBar r := Metric.mem_ball.2 <| by
    have hzx' : dist z x < r - δ := by rw [dist_comm]; exact hzx.trans_le (min_le_right _ _)
    linarith [dist_triangle z x xBar, Metric.mem_closedBall.1 hx]
  have hzB : z ∈ B := by
    have hmem : z ∈ A ∩ Metric.ball xBar r := ⟨hzA, hz_ball⟩
    rw [hAB] at hmem
    exact hmem.1
  have hle_inf : Metric.infDist x B ≤ dist x z := Metric.infDist_le_dist_of_mem hzB
  have hle_α : dist x z < Metric.infDist x A + ε := hzx.trans_le (min_le_left _ _)
  linarith

private lemma infDist_sub_dist_le_infDist {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) (x y : X) : Metric.infDist x S - dist x y ≤ Metric.infDist y S := by
  have hle : ∀ s ∈ S, Metric.infDist x S - dist x y ≤ dist y s := fun s hs ↦ by
    have h1 := Metric.infDist_le_dist_of_mem (x := x) hs
    have h2 := dist_triangle x y s
    linarith
  exact (Metric.le_infDist hS).2 hle

private lemma norm_grad_le_of_ekeland_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {h : H → ℝ} {g : H → H} {xBar y₀ : H} {r₁ lam : ℝ}
    (hy₀_ball : y₀ ∈ Metric.ball xBar r₁)
    (hh_y₀ : HasFDerivAt h (innerSL ℝ (g y₀)) y₀)
    (hmin : ∀ z ∈ Metric.closedBall xBar r₁, h y₀ ≤ h z + lam * ‖z - y₀‖) (hlam : 0 < lam) :
    ‖g y₀‖ ≤ lam := by
  by_cases hg0 : g y₀ = 0
  · rw [hg0, norm_zero]
    exact hlam.le
  · have hg_pos : 0 < ‖g y₀‖ := norm_pos_iff.2 hg0
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hy₀_ball)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1 (hh_y₀.isLittleO.bound hε)
    let t : ℝ := min (ρ / 2) (δ₁ / 2)
    have ht : 0 < t := lt_min (half_pos hρ) (half_pos hδ₁)
    let u : H := -(‖g y₀‖⁻¹ • g y₀)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le),
        inv_mul_cancel₀ hg_pos.ne']
    let z : H := y₀ + t • u
    have hzy_norm : ‖z - y₀‖ = t := by
      rw [show z - y₀ = t • u by simp [z], norm_smul, Real.norm_of_nonneg ht.le, hu_norm, mul_one]
    have hz_cb : z ∈ Metric.closedBall xBar r₁ :=
      Metric.ball_subset_closedBall <| hρ_sub <| Metric.mem_ball.2 <| by
        rw [dist_eq_norm, hzy_norm]
        exact (min_le_left _ _).trans_lt (half_lt_self hρ)
    have hz_δ₁ : z ∈ Metric.ball y₀ δ₁ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm, hzy_norm]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₁)
    have h1 : h y₀ ≤ h z + lam * t := by simpa [hzy_norm] using hmin z hz_cb
    have h2 : ‖h z - h y₀ - (innerSL ℝ (g y₀)) (z - y₀)‖ ≤ ε * ‖z - y₀‖ := hball hz_δ₁
    rw [Real.norm_eq_abs, innerSL_apply_apply] at h2
    have hinner : ⟪g y₀, z - y₀⟫ = -t * ‖g y₀‖ := by
      rw [show z - y₀ = t • u by simp [z], inner_smul_right]
      simp only [u, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    have h3 : h z - h y₀ - (-t * ‖g y₀‖) ≤ ε * t := by
      rw [← hinner, ← hzy_norm]
      exact (abs_le.1 h2).2
    have h4 : 0 ≤ (-‖g y₀‖ + lam + ε) * t := by linarith
    have h5 : 0 ≤ -‖g y₀‖ + lam + ε := nonneg_of_mul_nonneg_left h4 ht
    linarith

private lemma apply_le_add_inner_add_div_norm_sq_on {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS : Convex ℝ S) {f : H → ℝ} {G : H → H} {L : ℝ}
    (hf : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hG : ∀ x ∈ S, ∀ y ∈ S, ‖G x - G y‖ ≤ L * ‖x - y‖)
    {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    f y ≤ f x + ⟪G x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪G x, y - x⟫ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hseg := hS.mapsTo_lineMap hx hy
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪G (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ t := fun t ht ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H) (E := ℝ) t
      (hf _ (hseg ht)) AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (⟪G x, y - x⟫ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪G x, y - x⟫
    rw [one_mul] at hid
    have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const 2).const_mul
      (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪G (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ ≤ ⟪G x, y - x⟫ + L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (G (AffineMap.lineMap (k := ℝ) x y t) - G x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip := hG (AffineMap.lineMap (k := ℝ) x y t) (hseg (Ico_subset_Icc_self ht)) x hx
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + ⟪G x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  linarith

private lemma abs_sub_sub_inner_le_of_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS : Convex ℝ S) {f : H → ℝ} {G : H → H} {L : ℝ}
    (hf : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hG : ∀ x ∈ S, ∀ y ∈ S, ‖G x - G y‖ ≤ L * ‖x - y‖)
    {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    |f y - f x - ⟪G x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  refine abs_le.2 ⟨?_, by linarith [apply_le_add_inner_add_div_norm_sq_on hS hf hG hx hy]⟩
  have hneg := apply_le_add_inner_add_div_norm_sq_on hS (f := -f) (G := -G) (L := L)
    (fun z hz ↦ by simpa only [Pi.neg_apply, map_neg] using (hf z hz).neg)
    (fun u hu v hv ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hG u hu v hv)
    hx hy
  simp only [Pi.neg_apply, inner_neg_left] at hneg
  linarith

private lemma norm_fderiv_gradient_apply_le_of_isOpen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {O : Set H} (hO : IsOpen O) {f : H → ℝ} {L : ℝ}
    (hL : ∀ x ∈ O, ∀ y ∈ O, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {x : H} (hx : x ∈ O) (hf : ContDiffAt ℝ 2 f x) (d : H) :
    ‖fderiv ℝ (gradient f) x d‖ ≤ L * ‖d‖ := by
  have hH_diff : DifferentiableAt ℝ (gradient f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / (‖d‖ + 1) := div_pos hε (by positivity)
  have hbo := hH_diff.hasFDerivAt.isLittleO.bound hε'
  have htend : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| by
      simpa using (tendsto_const_nhds (x := x)).add ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const d)
  have hO_nhds : O ∈ 𝓝 x := hO.mem_nhds hx
  have hIoi : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, ⟨htb, htO⟩, ht0⟩ := (((htend.eventually hbo).and (htend.eventually hO_nhds)).and
    hIoi).exists
  change 0 < t at ht0
  rw [add_sub_cancel_left, map_smul] at htb
  have hlip := hL (x + t • d) htO x hx
  rw [add_sub_cancel_left] at hlip
  have ht_norm : ‖t • d‖ = t * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
  have htri : ‖t • fderiv ℝ (gradient f) x d‖ ≤
      ‖gradient f (x + t • d) - gradient f x - t • fderiv ℝ (gradient f) x d‖ +
        ‖gradient f (x + t • d) - gradient f x‖ := by
    have heq : t • fderiv ℝ (gradient f) x d =
        -(gradient f (x + t • d) - gradient f x - t • fderiv ℝ (gradient f) x d) +
          (gradient f (x + t • d) - gradient f x) := by abel
    calc ‖t • fderiv ℝ (gradient f) x d‖
        = ‖-(gradient f (x + t • d) - gradient f x - t • fderiv ℝ (gradient f) x d) +
            (gradient f (x + t • d) - gradient f x)‖ := congrArg norm heq
      _ ≤ ‖-(gradient f (x + t • d) - gradient f x - t • fderiv ℝ (gradient f) x d)‖ +
            ‖gradient f (x + t • d) - gradient f x‖ := norm_add_le _ _
      _ = _ := by rw [norm_neg]
  rw [norm_smul, Real.norm_of_nonneg ht0.le] at htri
  have hcomb : t * ‖fderiv ℝ (gradient f) x d‖ ≤ t * (L * ‖d‖ + ε) := by
    calc t * ‖fderiv ℝ (gradient f) x d‖
        ≤ (ε / (‖d‖ + 1)) * (t * ‖d‖) + L * (t * ‖d‖) := by
          nlinarith [ht_norm ▸ htb, ht_norm ▸ hlip]
      _ = t * (ε * (‖d‖ / (‖d‖ + 1)) + L * ‖d‖) := by ring
      _ ≤ t * (ε * 1 + L * ‖d‖) := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = t * (L * ‖d‖ + ε) := by ring
  exact le_of_mul_le_mul_left hcomb ht0

private lemma frechetSubdiff_congr_of_eventuallyEq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → EReal} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) :
    frechetSubdiff f x = frechetSubdiff g x := by
  ext ξ
  have hx : f x = g x := hfg.eq_of_nhds
  simp only [mem_frechetSubdiff_iff, hx]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  exact eventually_congr (hfg.mono fun y hy ↦ by rw [hy])

private lemma limitingSubdiff_subset_of_eventuallyEq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → EReal} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) :
    limitingSubdiff f x ⊆ limitingSubdiff g x := by
  obtain ⟨s, hs_eq, hs_open, hxs⟩ := eventually_nhds_iff.1 hfg
  intro ξ hξ
  rcases hξ with ⟨hb, ht, u, η, hη_mem, hu, hval, hη⟩
  have hxg : f x = g x := hs_eq x hxs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hs_open.mem_nhds hxs))
  refine ⟨hxg ▸ hb, hxg ▸ ht, fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
  · have hus : u (n + N) ∈ s := hN (n + N) (Nat.le_add_left N n)
    have hnhds : f =ᶠ[𝓝 (u (n + N))] g :=
      eventually_nhds_iff.2 ⟨s, hs_eq, hs_open, hus⟩
    exact (frechetSubdiff_congr_of_eventuallyEq hnhds) ▸ (hη_mem (n + N))
  · have hval' := hval.comp (tendsto_add_atTop_nat N)
    rw [hxg] at hval'
    exact hval'.congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [hs_eq (u (n + N)) (hN (n + N) (Nat.le_add_left N n))]

private lemma limitingSubdiff_congr_of_eventuallyEq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → EReal} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) :
    limitingSubdiff f x = limitingSubdiff g x :=
  Subset.antisymm (limitingSubdiff_subset_of_eventuallyEq hfg)
    (limitingSubdiff_subset_of_eventuallyEq hfg.symm)

end PrivateHelpers

/-! ### Metric Subregularity and Uniformly Invertible Operator Invariance -/

section MetricSubregularity

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Graph membership `yBar ∈ F xBar` extracted from `IsMetricallySubregularAt F xBar yBar`. -/
theorem IsMetricallySubregularAt.mem {F : X → Set Y} {xBar : X} {yBar : Y}
    (h : IsMetricallySubregularAt F xBar yBar) : yBar ∈ F xBar :=
  h.elim fun _ hκ ↦ hκ.1

/-- Nonemptiness of the fiber `{z | yBar ∈ F z}` extracted from `IsMetricallySubregularAt`. -/
theorem IsMetricallySubregularAt.nonempty_preimage {F : X → Set Y} {xBar : X} {yBar : Y}
    (h : IsMetricallySubregularAt F xBar yBar) : {z | yBar ∈ F z}.Nonempty := ⟨xBar, h.mem⟩

/-- Open-ball equivalence for `IsMetricallySubregularAt`. -/
theorem isMetricallySubregularAt_iff_ball {F : X → Set Y} {xBar : X} {yBar : Y} :
    IsMetricallySubregularAt F xBar yBar ↔
      yBar ∈ F xBar ∧ ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.ball xBar δ, (F x).Nonempty →
          Metric.infDist x {z | yBar ∈ F z} ≤ κ * Metric.infDist yBar (F x) := by
  rw [isMetricallySubregularAt_iff_exists_pos_closedBall, SetValuedMap.inv_def]
  refine and_congr_right fun _ ↦ exists_congr fun κ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx ↦ h x (Metric.ball_subset_closedBall hx)⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ / 2, half_pos hδ, fun x hx ↦
      h x (Metric.closedBall_subset_ball (half_lt_self hδ) hx)⟩

/-- Neighborhood congruence for `IsMetricallySubregularAt`: if `F₁ =ᶠ[𝓝 xBar] F₂`, then
`IsMetricallySubregularAt F₁ xBar yBar ↔ IsMetricallySubregularAt F₂ xBar yBar`. -/
theorem isMetricallySubregularAt_congr_nhds {F₁ F₂ : X → Set Y} {xBar : X} {yBar : Y}
    (hEq : F₁ =ᶠ[𝓝 xBar] F₂) :
    IsMetricallySubregularAt F₁ xBar yBar ↔ IsMetricallySubregularAt F₂ xBar yBar := by
  suffices hsub : ∀ {A B : X → Set Y}, A =ᶠ[𝓝 xBar] B →
      IsMetricallySubregularAt A xBar yBar → IsMetricallySubregularAt B xBar yBar from
    ⟨hsub hEq, hsub hEq.symm⟩
  intro A B hAB hA
  obtain ⟨hyA, κ, hκ, δ, hδ, hbound⟩ := isMetricallySubregularAt_iff_exists_pos_closedBall.1 hA
  obtain ⟨r, hr, hr_eq⟩ := Metric.mem_nhds_iff.1 hAB
  have hyB : yBar ∈ B xBar := (hr_eq (Metric.mem_ball_self hr)) ▸ hyA
  let δ' : ℝ := min δ (r / 3)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  refine isMetricallySubregularAt_iff_exists_pos_closedBall.2
    ⟨hyB, κ, hκ, δ', hδ', fun x hx hBx ↦ ?_⟩
  have hx_ball : x ∈ Metric.ball xBar r :=
    Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith)) hx
  have hAx_eq : A x = B x := hr_eq hx_ball
  have hS_eq : {z | yBar ∈ A z} ∩ Metric.ball xBar r =
      {z | yBar ∈ B z} ∩ Metric.ball xBar r := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact and_congr_left fun hz ↦ by rw [hr_eq hz]
  have hinf : Metric.infDist x {z | yBar ∈ B z} = Metric.infDist x {z | yBar ∈ A z} :=
    (infDist_eq_of_inter_ball (X := X) (xBar := xBar) (x := x)
      (S₁ := {z | yBar ∈ A z}) (S₂ := {z | yBar ∈ B z}) (r := r) (δ := δ')
      (by linarith [min_le_right δ (r / 3)]) ⟨hyA, hyB⟩ hx hS_eq).symm
  rw [SetValuedMap.inv_def] at hbound ⊢
  rw [hinf, ← hAx_eq]
  exact hbound x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx) (hAx_eq ▸ hBx)

/-- Single-valued specialization of `IsMetricallySubregularAt`. -/
theorem isMetricallySubregularAt_singleton_iff {f : X → Y} {xBar : X} {yBar : Y} :
    IsMetricallySubregularAt (fun x ↦ {f x}) xBar yBar ↔
      f xBar = yBar ∧ ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar δ,
          Metric.infDist x {z | f z = yBar} ≤ κ * dist yBar (f x) := by
  simp only [isMetricallySubregularAt_iff_exists_pos_closedBall, SetValuedMap.inv_def,
    mem_singleton_iff, singleton_nonempty, true_implies, Metric.infDist_singleton,
    eq_comm (a := yBar)]

end PseudoMetric

section NormedGroup

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Single-valued specialization of `IsMetricallySubregularAt` at `yBar = 0` on normed groups. -/
theorem isMetricallySubregularAt_singleton_zero_iff {f : X → Y} {xBar : X} :
    IsMetricallySubregularAt (fun x ↦ {f x}) xBar 0 ↔
      f xBar = 0 ∧ ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xBar δ,
          Metric.infDist x {z | f z = 0} ≤ κ * ‖f x‖ := by
  rw [isMetricallySubregularAt_singleton_iff]
  simp only [dist_zero_left]

/-- Strong metric subregularity implies metric subregularity at the same reference pair. -/
theorem IsStronglyMetricallySubregularAt.isMetricallySubregularAt {F : X → Set Y}
    {xBar : X} {yBar : Y} (h : IsStronglyMetricallySubregularAt F xBar yBar) :
    IsMetricallySubregularAt F xBar yBar := by
  rcases h with ⟨hyBar, κ, hκ, ε, hε, hstrong⟩
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let κ' : ℝ := max κ (1 / 2)
  have hκ' : 0 < κ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine isMetricallySubregularAt_iff_exists_pos_closedBall.2
    ⟨hyBar, κ', hκ', δ, hδ, fun x hx hFx ↦ ?_⟩
  rw [SetValuedMap.inv_def]
  have hx_norm : ‖x - xBar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hx_lt_ε : ‖x - xBar‖ < ε := hx_norm.trans_lt (half_lt_self hε)
  have hinf_le : Metric.infDist x {z | yBar ∈ F z} ≤ ‖x - xBar‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) (s := {z | yBar ∈ F z}) hyBar
  by_cases hdist : Metric.infDist yBar (F x) < ε
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨y, hyFx, hy_dist⟩ := (Metric.infDist_lt_iff hFx).1
      (lt_min (lt_add_of_pos_right _ (div_pos hη hκ')) hdist)
    have hy_lt_ε : ‖y - yBar‖ < ε := by
      rw [← dist_eq_norm, dist_comm]
      exact hy_dist.trans_le (min_le_right _ _)
    have hxy : ‖x - xBar‖ ≤ κ * ‖y - yBar‖ := hstrong x y hyFx hx_lt_ε hy_lt_ε
    have hy_norm : ‖y - yBar‖ < Metric.infDist yBar (F x) + η / κ' := by
      rw [← dist_eq_norm, dist_comm]
      exact hy_dist.trans_le (min_le_left _ _)
    calc Metric.infDist x {z | yBar ∈ F z}
        ≤ ‖x - xBar‖ := hinf_le
      _ ≤ κ * ‖y - yBar‖ := hxy
      _ ≤ κ' * ‖y - yBar‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ κ' * (Metric.infDist yBar (F x) + η / κ') :=
          mul_le_mul_of_nonneg_left hy_norm.le hκ'.le
      _ = κ' * Metric.infDist yBar (F x) + η := by
          rw [mul_add, mul_div_cancel₀ _ hκ'.ne']
  · push Not at hdist
    calc Metric.infDist x {z | yBar ∈ F z}
        ≤ ‖x - xBar‖ := hinf_le
      _ ≤ ε / 2 := hx_norm
      _ ≤ (1 / 2) * Metric.infDist yBar (F x) := by linarith
      _ ≤ κ' * Metric.infDist yBar (F x) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) Metric.infDist_nonneg

end NormedGroup

section OperatorInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Invariance of metric subregularity under uniformly invertible linear operator
pre-composition**: if `R xBar = 0` and `Q : E → (E →L[ℝ] E)` is uniformly bounded above by `c₂`
and bounded below by `c₁ > 0` on a neighborhood `U ∈ 𝓝 xBar`, then
`IsMetricallySubregularAt (fun x ↦ {R x}) xBar 0 ↔
  IsMetricallySubregularAt (fun x ↦ {Q x (R x)}) xBar 0`. -/
theorem isMetricallySubregularAt_comp_clm_iff {R : E → E} {Q : E → (E →L[ℝ] E)} {xBar : E}
    {U : Set E} {c₁ c₂ : ℝ} (hxBar : R xBar = 0) (hU : U ∈ 𝓝 xBar) (hc₁ : 0 < c₁)
    (hlower : ∀ x ∈ U, ∀ v : E, c₁ * ‖v‖ ≤ ‖Q x v‖) (hupper : ∀ x ∈ U, ‖Q x‖ ≤ c₂) :
    IsMetricallySubregularAt (fun x ↦ {R x}) xBar 0 ↔
      IsMetricallySubregularAt (fun x ↦ {Q x (R x)}) xBar 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hc₂_nn : 0 ≤ c₂ := (norm_nonneg (Q xBar)).trans (hupper xBar (mem_of_mem_nhds hU))
  have hQ_inj : ∀ x ∈ Metric.ball xBar r, ∀ v : E, Q x v = 0 ↔ v = 0 := fun x hx v ↦ by
    refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
    have hle : c₁ * ‖v‖ ≤ 0 := by simpa [hv] using hlower x (hball hx) v
    have hv_le : ‖v‖ ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (le_antisymm hv_le (norm_nonneg v))
  have hS_eq : {z | R z = 0} ∩ Metric.ball xBar r =
      {z | Q z (R z) = 0} ∩ Metric.ball xBar r := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact and_congr_left fun hz ↦ (hQ_inj z hz (R z)).symm
  have hQR0 : Q xBar (R xBar) = 0 := by simp [hxBar]
  rw [isMetricallySubregularAt_singleton_zero_iff, isMetricallySubregularAt_singleton_zero_iff]
  constructor
  · rintro ⟨_, κ, hκ, δ, hδ, hsub⟩
    refine ⟨hQR0, κ / c₁, div_pos hκ hc₁, min δ (r / 3), lt_min hδ (by positivity), fun x hx ↦ ?_⟩
    have hx_ball : x ∈ Metric.ball xBar r :=
      Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith)) hx
    have hinf : Metric.infDist x {z | Q z (R z) = 0} = Metric.infDist x {z | R z = 0} :=
      (infDist_eq_of_inter_ball (by linarith [min_le_right δ (r / 3)]) ⟨hxBar, hQR0⟩ hx hS_eq).symm
    rw [hinf]
    have h1 := hsub x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
    have h2 : ‖R x‖ ≤ c₁⁻¹ * ‖Q x (R x)‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' hc₁]
      exact hlower x (hball hx_ball) (R x)
    calc Metric.infDist x {z | R z = 0}
        ≤ κ * ‖R x‖ := h1
      _ ≤ κ * (c₁⁻¹ * ‖Q x (R x)‖) := mul_le_mul_of_nonneg_left h2 hκ.le
      _ = (κ / c₁) * ‖Q x (R x)‖ := by ring
  · rintro ⟨_, κ, hκ, δ, hδ, hsub⟩
    refine ⟨hxBar, κ * (c₂ + 1), by positivity, min δ (r / 3), lt_min hδ (by positivity),
      fun x hx ↦ ?_⟩
    have hx_ball : x ∈ Metric.ball xBar r :=
      Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith)) hx
    have hinf : Metric.infDist x {z | R z = 0} = Metric.infDist x {z | Q z (R z) = 0} :=
      infDist_eq_of_inter_ball (by linarith [min_le_right δ (r / 3)]) ⟨hxBar, hQR0⟩ hx hS_eq
    rw [hinf]
    have h1 := hsub x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
    have h2 : ‖Q x (R x)‖ ≤ (c₂ + 1) * ‖R x‖ :=
      ((Q x).le_opNorm (R x)).trans
        (mul_le_mul_of_nonneg_right ((hupper x (hball hx_ball)).trans (by linarith))
          (norm_nonneg _))
    calc Metric.infDist x {z | Q z (R z) = 0}
        ≤ κ * ‖Q x (R x)‖ := h1
      _ ≤ κ * ((c₂ + 1) * ‖R x‖) := mul_le_mul_of_nonneg_left h2 hκ.le
      _ = (κ * (c₂ + 1)) * ‖R x‖ := by ring

end OperatorInvariance

end MetricSubregularity

/-! ### Artacho–Geoffroy Local Quadratic Growth from Metric Subregularity -/

section ArtachoGeoffroy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Artacho–Geoffroy local quadratic growth theorem**: on a real Hilbert space `H`, if `h : H → ℝ`
is Fréchet differentiable on `Metric.ball xBar r₀` (`0 < r₀`) with gradient field `g : H → H`,
`xBar` is a local minimizer of `h`, and `fun x ↦ {g x}` is metrically subregular at `(xBar, 0)`,
then there exist `δ > 0` and `κ₀ > 0` such that
`κ₀ * Metric.infDist x {z | g z = 0} ^ 2 ≤ h x - h xBar` for all `x ∈ Metric.closedBall xBar δ`. -/
theorem isLocalQuadGrowth_of_isMetricallySubregularAt_fderiv {h : H → ℝ} {g : H → H} {xBar : H}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hh : ∀ x ∈ Metric.ball xBar r₀, HasFDerivAt h (innerSL ℝ (g x)) x)
    (hmin : IsLocalMin h xBar) (hsub : IsMetricallySubregularAt (fun x ↦ {g x}) xBar 0) :
    ∃ δ > (0 : ℝ), ∃ κ₀ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        κ₀ * Metric.infDist x {z | g z = 0} ^ 2 ≤ h x - h xBar := by
  obtain ⟨hg0, κ, hκ, δ₀, hδ₀, hreg⟩ := isMetricallySubregularAt_singleton_zero_iff.1 hsub
  obtain ⟨r_min, hr_min, hmin_ball⟩ := Metric.mem_nhds_iff.1 hmin
  let r₁ : ℝ := min (r₀ / 2) (min (r_min / 2) δ₀)
  have hr₁ : 0 < r₁ := lt_min (half_pos hr₀) (lt_min (half_pos hr_min) hδ₀)
  have hcb_r₀ : Metric.closedBall xBar r₁ ⊆ Metric.ball xBar r₀ :=
    Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hcb_min : ∀ z ∈ Metric.closedBall xBar r₁, h xBar ≤ h z := fun z hz ↦
    hmin_ball <| Metric.closedBall_subset_ball
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_min))) hz
  have hcb_δ₀ : Metric.closedBall xBar r₁ ⊆ Metric.closedBall xBar δ₀ :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
  let B : Type _ := Metric.closedBall xBar r₁
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let φ : B → ℝ := fun z ↦ h z.val
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuousOn_iff_continuous_domRestrict.1 fun z hz ↦
      (hh z (hcb_r₀ hz)).continuousAt.continuousWithinAt).lowerSemicontinuous
  have hφ_bdd : BddBelow (range φ) := ⟨h xBar, by rintro _ ⟨z, rfl⟩; exact hcb_min z.val z.property⟩
  let S : Set H := {z | g z = 0}
  have hSne : S.Nonempty := ⟨xBar, hg0⟩
  refine ⟨r₁ / 2, half_pos hr₁, (4 * κ)⁻¹, by positivity, fun x hx ↦ ?_⟩
  have hx_cb : x ∈ Metric.closedBall xBar r₁ :=
    Metric.closedBall_subset_closedBall (half_le_self hr₁.le) hx
  have hx_ge : h xBar ≤ h x := hcb_min x hx_cb
  set d : ℝ := Metric.infDist x S
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := S)) with hd0 | hd_pos
  · rw [show d = 0 from hd0.symm, sq, mul_zero, mul_zero]
    linarith
  · have hε_pos : 0 < h x - h xBar := by
      rcases eq_or_lt_of_le (sub_nonneg.2 hx_ge) with heq | hpos
      · exfalso
        have hx_ball : x ∈ Metric.ball xBar r₁ :=
          Metric.closedBall_subset_ball (half_lt_self hr₁) hx
        have hx_loc : IsLocalMin h x := by
          refine Filter.eventually_of_mem
            (Metric.ball_mem_nhds x (sub_pos.2 (Metric.mem_ball.1 hx_ball))) fun z hz ↦ ?_
          have hz_cb : z ∈ Metric.closedBall xBar r₁ := Metric.ball_subset_closedBall <|
            Metric.mem_ball.2 <| by linarith [dist_triangle z x xBar, Metric.mem_ball.1 hz]
          have hzx := hcb_min z hz_cb
          linarith
        have hfd0 := IsLocalMin.hasFDerivAt_eq_zero hx_loc (hh x (hcb_r₀ hx_cb))
        have hgx0 : g x = 0 := by
          have h0 : ⟪g x, g x⟫ = 0 := by
            have := DFunLike.congr_fun hfd0 (g x)
            simpa [innerSL_apply_apply] using this
          exact inner_self_eq_zero.1 h0
        have hd_zero : d = 0 := Metric.infDist_zero_of_mem hgx0
        linarith
      · exact hpos
    let ε : ℝ := h x - h xBar
    let lam : ℝ := (2 * ε) / d
    have hlam : 0 < lam := div_pos (mul_pos two_pos hε_pos) hd_pos
    obtain ⟨y, hy_le, hy_min⟩ :=
      hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hlam ⟨x, hx_cb⟩
    have hyx_le : dist y.val x ≤ d / 2 := by
      have h1 : lam * dist y.val x ≤ ε := by
        have hle : h y.val + lam * dist y.val x ≤ h x := hy_le
        have hy_ge : h xBar ≤ h y.val := hcb_min y.val y.property
        linarith
      have h2 : lam * (d / 2) = ε := by
        dsimp only [lam]
        have hd_ne : d ≠ 0 := hd_pos.ne'
        field_simp [hd_ne]
      exact (mul_le_mul_iff_right₀ hlam).1 (by linarith)
    have hd_le_r1 : d ≤ r₁ / 2 :=
      (Metric.infDist_le_dist_of_mem (x := x) (s := S) hg0).trans (Metric.mem_closedBall.1 hx)
    have hy_ball : y.val ∈ Metric.ball xBar r₁ := Metric.mem_ball.2 <| by
      calc dist y.val xBar ≤ dist y.val x + dist x xBar := dist_triangle _ _ _
        _ ≤ d / 2 + r₁ / 2 := add_le_add hyx_le (Metric.mem_closedBall.1 hx)
        _ ≤ (r₁ / 2) / 2 + r₁ / 2 := by linarith
        _ < r₁ := by linarith
    have hy_min_H : ∀ z ∈ Metric.closedBall xBar r₁, h y.val ≤ h z + lam * ‖z - y.val‖ := by
      intro z hz
      by_cases hzy : (⟨z, hz⟩ : B) = y
      · have heq : z = y.val := congrArg Subtype.val hzy
        subst heq
        simp
      · exact (hy_min ⟨z, hz⟩ hzy).le.trans_eq (by
          change h z + lam * dist (⟨z, hz⟩ : B) y = h z + lam * ‖z - y.val‖
          rw [Subtype.dist_eq, dist_eq_norm])
    have hgy_norm : ‖g y.val‖ ≤ lam :=
      norm_grad_le_of_ekeland_ball hy_ball (hh y.val (hcb_r₀ y.property)) hy_min_H hlam
    have hy_inf : d / 2 ≤ Metric.infDist y.val S := by
      have hsub_d := infDist_sub_dist_le_infDist hSne x y.val
      rw [dist_comm] at hsub_d
      linarith
    have hsub_y := hreg y.val (hcb_δ₀ y.property)
    have hcomb : d / 2 ≤ κ * ((2 * ε) / d) :=
      hy_inf.trans (hsub_y.trans (mul_le_mul_of_nonneg_left hgy_norm hκ.le))
    have hmul : d ^ 2 / 2 ≤ 2 * κ * ε := by
      have h1 := mul_le_mul_of_nonneg_right hcomb hd_pos.le
      have hl : d / 2 * d = d ^ 2 / 2 := by ring
      have hr : κ * ((2 * ε) / d) * d = 2 * κ * ε := by
        have hd_ne : d ≠ 0 := hd_pos.ne'
        field_simp [hd_ne]
      linarith
    calc (4 * κ)⁻¹ * d ^ 2 = (d ^ 2 / 2) / (2 * κ) := by field_simp [hκ.ne']; ring
      _ ≤ (2 * κ * ε) / (2 * κ) := div_le_div_of_nonneg_right hmul (by positivity)
      _ = ε := by field_simp [hκ.ne']

/-- Corollary of `isLocalQuadGrowth_of_isMetricallySubregularAt_fderiv` expressed directly in
terms of `gradient h`. -/
theorem isLocalQuadGrowth_of_isMetricallySubregularAt_gradient {h : H → ℝ} {xBar : H} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hh : ∀ x ∈ Metric.ball xBar r₀, DifferentiableAt ℝ h x)
    (hmin : IsLocalMin h xBar)
    (hsub : IsMetricallySubregularAt (fun x ↦ {gradient h x}) xBar 0) :
    ∃ δ > (0 : ℝ), ∃ κ₀ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall xBar δ,
        κ₀ * Metric.infDist x {z | gradient h z = 0} ^ 2 ≤ h x - h xBar :=
  isLocalQuadGrowth_of_isMetricallySubregularAt_fderiv hr₀
    (fun x hx ↦ (hasGradientAt_iff_hasFDerivAt.1 (hh x hx).hasGradientAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl))
    hmin hsub

end ArtachoGeoffroy

/-! ### Forward-Backward Envelope KL Exponent Transfer -/

section ForwardBackwardKL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Forward-Backward Envelope KL exponent transfer**: on a finite-dimensional real inner product
space `H`, suppose `O` is open, `g : H → EReal` is proper and lower semicontinuous with
`{x | g x ≠ ⊤} ⊆ O`, `f : H → ℝ` is `C²` on `O` with `L`-Lipschitz gradient on `O` (`0 ≤ L`),
`0 < γ`, `ENNReal.ofReal γ < highOrderProxThreshold g 2`, `γ * L < 1`, and `xBar ∈ O` satisfies
`xBar ∈ highOrderProxOp g 2 γ (xBar - γ • gradient f xBar)`. If
`F := fun x ↦ (f x : EReal) + g x` satisfies `HasSubdiffLojasiewiczAt F xBar θ` with
`θ ∈ Set.Ico (1 / 2 : ℝ) 1`, then `forwardBackwardEnvelope f g γ` satisfies
`HasSubdiffLojasiewiczAt` at `xBar` with exponent `θ`. -/
theorem hasSubdiffLojasiewiczAt_forwardBackwardEnvelope {O : Set H} (hO : IsOpen O)
    {f : H → ℝ} {g : H → EReal} (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hdom : {x | g x ≠ ⊤} ⊆ O) {L γ θ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2) (hγL : γ * L < 1)
    (hf_c2 : ContDiffOn ℝ 2 f O)
    (hf_lip : ∀ x ∈ O, ∀ y ∈ O, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {xBar : H} (hxBar : xBar ∈ O)
    (hxBar_prox : xBar ∈ highOrderProxOp g 2 γ (xBar - γ • gradient f xBar))
    (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hkl : HasSubdiffLojasiewiczAt (fun x ↦ (f x : EReal) + g x) xBar θ) :
    HasSubdiffLojasiewiczAt (forwardBackwardEnvelope f g γ) xBar θ := by
  have hθ_Ioo : θ ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le (by norm_num) hθ.1, hθ.2⟩
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm] at hkl ⊢
  rcases hkl with ⟨_, _, _, U, hU, η, hη, c, hc, hkl_ineq⟩
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hO.mem_nhds hxBar))
  let r₁ : ℝ := min r₀ 1
  have hr₁ : 0 < r₁ := lt_min hr₀ zero_lt_one
  let c₀ : ℝ := γ⁻¹ * (1 - γ * L)
  have hc₀ : 0 < c₀ := mul_pos (inv_pos.2 hγ) (sub_pos.2 hγL)
  let c₂ : ℝ := L / 2 + 1 / (2 * γ)
  have hc₂ : 0 < c₂ := by positivity
  let M_near : ℝ := c⁻¹ * (γ⁻¹ + L) * c₀⁻¹ + c₂ ^ θ * c₀⁻¹
  let M_far : ℝ := η ^ θ / (c₀ * (r₁ / 4))
  let M : ℝ := max M_near M_far
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hxBar_fbe_toReal :
      (forwardBackwardEnvelope f g γ xBar).toReal = f xBar + (g xBar).toReal := by
    have hbot_e := highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp hxBar_prox
    have htop_e := highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp hxBar_prox
    rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hγ.ne' xBar,
      ← EReal.coe_toReal htop_e hbot_e, ← EReal.coe_add, EReal.toReal_coe,
      toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hxBar_prox]
    rw [show (xBar - γ • gradient f xBar) - xBar = -(γ • gradient f xBar) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, Real.rpow_two, mul_pow]
    field_simp [hγ.ne']
    ring
  have hxBar_F_toReal :
      ((f xBar : EReal) + g xBar).toReal = f xBar + (g xBar).toReal := by
    have hg_bot := apply_ne_bot_of_mem_highOrderProxOp hxBar_prox
    have hg_top := apply_ne_top_of_mem_highOrderProxOp hxBar_prox
    conv_lhs => rw [← EReal.coe_toReal hg_top hg_bot, ← EReal.coe_add, EReal.toReal_coe]
  refine ⟨hθ_Ioo, forwardBackwardEnvelope_ne_bot f hg_prop hγ hγ_lt xBar,
    forwardBackwardEnvelope_ne_top f hg_prop hγ xBar,
    Metric.ball xBar (r₁ / 4), Metric.ball_mem_nhds xBar (by positivity),
    η, hη, M⁻¹, inv_pos.2 hM, fun x hx _ _ hxval ξ hξ ↦ ?_⟩
  rw [hxBar_fbe_toReal, ← hxBar_F_toReal] at hxval ⊢
  have hx_ball_r₁ : x ∈ Metric.ball xBar r₁ :=
    Metric.ball_subset_ball (by linarith) hx
  have hx_O : x ∈ O := (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hx_ball_r₁)).2
  have hf_x_c2 : ContDiffAt ℝ 2 f x := hf_c2.contDiffAt (hO.mem_nhds hx_O)
  let v : H := (InnerProductSpace.toDual ℝ H).symm ξ
  have hv_mem : v ∈ innerLimitingSubdiff (forwardBackwardEnvelope f g γ) x := by
    rw [mem_innerLimitingSubdiff_iff]
    have hinner_eq : innerSL ℝ v = ξ := by
      ext w
      simp [v]
    rwa [hinner_eq]
  have hv_norm : ‖v‖ = ‖ξ‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map ξ
  obtain ⟨z, hz_prox, hv_eq⟩ :=
    innerLimitingSubdiff_forwardBackwardEnvelope_subset hf_x_c2 hg_prop hg_lsc hγ hγ_lt hv_mem
  have hv_lb : c₀ * ‖x - z‖ ≤ ‖v‖ := by
    let Hx : H →L[ℝ] H := fderiv ℝ (gradient f) x
    have hHx_bd : ‖Hx (x - z)‖ ≤ L * ‖x - z‖ :=
      norm_fderiv_gradient_apply_le_of_isOpen hO hf_lip hx_O hf_x_c2 (x - z)
    have htri : ‖x - z‖ - γ * (L * ‖x - z‖) ≤
        ‖(ContinuousLinearMap.id ℝ H - γ • Hx) (x - z)‖ := by
      have h1 : ‖x - z‖ - ‖(γ • Hx) (x - z)‖ ≤
          ‖(x - z) - (γ • Hx) (x - z)‖ := norm_sub_norm_le (x - z) ((γ • Hx) (x - z))
      have h2 : ‖(γ • Hx) (x - z)‖ ≤ γ * (L * ‖x - z‖) := by
        rw [smul_apply, norm_smul, Real.norm_of_nonneg hγ.le]
        exact mul_le_mul_of_nonneg_left hHx_bd hγ.le
      rw [sub_apply, ContinuousLinearMap.id_apply]
      linarith
    rw [← hv_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
    calc c₀ * ‖x - z‖ = γ⁻¹ * ((1 - γ * L) * ‖x - z‖) := by dsimp only [c₀]; ring
      _ = γ⁻¹ * (‖x - z‖ - γ * (L * ‖x - z‖)) := by ring
      _ ≤ γ⁻¹ * ‖(ContinuousLinearMap.id ℝ H - γ • Hx) (x - z)‖ :=
          mul_le_mul_of_nonneg_left htri (inv_pos.2 hγ).le
  have hz_bot : g z ≠ ⊥ := apply_ne_bot_of_mem_highOrderProxOp hz_prox
  have hz_top : g z ≠ ⊤ := apply_ne_top_of_mem_highOrderProxOp hz_prox
  have hz_O : z ∈ O := hdom hz_top
  have hpow_le :
      ((forwardBackwardEnvelope f g γ x).toReal - ((f xBar : EReal) + g xBar).toReal) ^ θ ≤
        M * ‖ξ‖ := by
    by_cases hz_ball : z ∈ Metric.ball xBar (r₁ / 2)
    · have hz_ball_r₁ : z ∈ Metric.ball xBar r₁ := Metric.ball_subset_ball (by linarith) hz_ball
      have hball_sub : Metric.ball xBar r₁ ⊆ O := fun w hw ↦
        (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hw)).2
      have hball_U : z ∈ U :=
        (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hz_ball_r₁)).1
      have hxz_le1 : ‖x - z‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hx hz_ball
        have htri : ‖x - z‖ ≤ ‖x - xBar‖ + ‖z - xBar‖ := by
          simpa [sub_sub_sub_cancel_right] using norm_sub_le (x - xBar) (z - xBar)
        linarith [min_le_right r₀ 1]
      have hx_fbe_toReal :
          (forwardBackwardEnvelope f g γ x).toReal =
            f x + ⟪gradient f x, z - x⟫ + ‖z - x‖ ^ 2 / (2 * γ) + (g z).toReal := by
        have hbot_e := highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp hz_prox
        have htop_e := highOrderMoreauEnv_ne_top_of_mem_highOrderProxOp hz_prox
        rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hγ.ne' x,
          ← EReal.coe_toReal htop_e hbot_e, ← EReal.coe_add, EReal.toReal_coe,
          toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hz_prox]
        have hnorm : ‖(x - γ • gradient f x) - z‖ ^ (2 : ℝ) =
            ‖z - x‖ ^ 2 + 2 * γ * ⟪gradient f x, z - x⟫ + γ ^ 2 * ‖gradient f x‖ ^ 2 := by
          rw [Real.rpow_two, show (x - γ • gradient f x) - z = -(z - x + γ • gradient f x) by abel,
            norm_neg, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le,
            mul_pow, real_inner_comm]
          ring
        rw [hnorm]
        field_simp [hγ.ne']
        ring
      have hF_z_toReal : ((f z : EReal) + g z).toReal = f z + (g z).toReal := by
        conv_lhs => rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_add, EReal.toReal_coe]
      have hf_diff_ball : ∀ w ∈ Metric.ball xBar r₁,
          HasFDerivAt f (innerSL ℝ (gradient f w)) w := fun w hw ↦
        (hasGradientAt_iff_hasFDerivAt.1
          ((hf_c2.contDiffAt (hO.mem_nhds (hball_sub hw))).differentiableAt
            (by norm_num)).hasGradientAt).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
      have hsand := abs_sub_sub_inner_le_of_convex (convex_ball xBar r₁) hf_diff_ball
        (fun a ha b hb ↦ hf_lip a (hball_sub ha) b (hball_sub hb)) hx_ball_r₁ hz_ball_r₁
      have hdiff_nn :
          0 ≤ (forwardBackwardEnvelope f g γ x).toReal - ((f z : EReal) + g z).toReal := by
        rw [hx_fbe_toReal, hF_z_toReal]
        have h1 := (abs_le.1 hsand).2
        have h2 : 0 ≤ (1 / (2 * γ) - L / 2) * ‖x - z‖ ^ 2 := by
          have hcoef : 0 ≤ 1 / (2 * γ) - L / 2 := by
            rw [sub_nonneg, div_le_div_iff₀ two_pos (by positivity)]
            linarith
          exact mul_nonneg hcoef (sq_nonneg _)
        rw [norm_sub_rev z x] at h1
        have hdiv : ‖z - x‖ ^ 2 / (2 * γ) - L / 2 * ‖x - z‖ ^ 2 =
            (1 / (2 * γ) - L / 2) * ‖x - z‖ ^ 2 := by rw [norm_sub_rev z x]; ring
        linarith
      have hdiff_ub : (forwardBackwardEnvelope f g γ x).toReal - ((f z : EReal) + g z).toReal ≤
          c₂ * ‖x - z‖ ^ 2 := by
        rw [hx_fbe_toReal, hF_z_toReal]
        have h1 := (abs_le.1 hsand).1
        rw [norm_sub_rev z x] at h1
        dsimp only [c₂]
        have hrew : (L / 2 + 1 / (2 * γ)) * ‖x - z‖ ^ 2 =
            L / 2 * ‖x - z‖ ^ 2 + ‖z - x‖ ^ 2 / (2 * γ) := by rw [norm_sub_rev z x]; ring
        linarith
      have hterm2 :
          ((forwardBackwardEnvelope f g γ x).toReal - ((f z : EReal) + g z).toReal) ^ θ ≤
            (c₂ ^ θ * c₀⁻¹) * ‖ξ‖ := by
        have hpow_xz : (‖x - z‖ ^ 2) ^ θ ≤ ‖x - z‖ := by
          rw [← Real.rpow_natCast ‖x - z‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
          rcases eq_or_lt_of_le (norm_nonneg (x - z)) with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith [hθ.1])]
          · have h2θ : (1 : ℝ) ≤ 2 * θ := by linarith [hθ.1]
            simpa using Real.rpow_le_rpow_of_exponent_ge hpos hxz_le1 h2θ
        have hxz_norm : ‖x - z‖ ≤ c₀⁻¹ * ‖ξ‖ := by
          rw [← hv_norm, inv_mul_eq_div, le_div_iff₀' hc₀]
          exact hv_lb
        calc ((forwardBackwardEnvelope f g γ x).toReal - ((f z : EReal) + g z).toReal) ^ θ
            ≤ (c₂ * ‖x - z‖ ^ 2) ^ θ := Real.rpow_le_rpow hdiff_nn hdiff_ub hθ_Ioo.1.le
          _ = c₂ ^ θ * (‖x - z‖ ^ 2) ^ θ := Real.mul_rpow hc₂.le (sq_nonneg _)
          _ ≤ c₂ ^ θ * ‖x - z‖ := mul_le_mul_of_nonneg_left hpow_xz (Real.rpow_nonneg hc₂.le _)
          _ ≤ c₂ ^ θ * (c₀⁻¹ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left hxz_norm (Real.rpow_nonneg hc₂.le _)
          _ = (c₂ ^ θ * c₀⁻¹) * ‖ξ‖ := by ring
      by_cases hFz_le : ((f z : EReal) + g z).toReal ≤ ((f xBar : EReal) + g xBar).toReal
      · have hle_diff :
            (forwardBackwardEnvelope f g γ x).toReal - ((f xBar : EReal) + g xBar).toReal ≤
              (forwardBackwardEnvelope f g γ x).toReal - ((f z : EReal) + g z).toReal := by
          linarith
        calc ((forwardBackwardEnvelope f g γ x).toReal - ((f xBar : EReal) + g xBar).toReal) ^ θ
            ≤ ((forwardBackwardEnvelope f g γ x).toReal - ((f z : EReal) + g z).toReal) ^ θ :=
              Real.rpow_le_rpow (sub_pos.2 hxval.1).le hle_diff hθ_Ioo.1.le
          _ ≤ (c₂ ^ θ * c₀⁻¹) * ‖ξ‖ := hterm2
          _ ≤ M_near * ‖ξ‖ := by
              dsimp only [M_near]
              have hnn : 0 ≤ c⁻¹ * (γ⁻¹ + L) * c₀⁻¹ := by positivity
              nlinarith [norm_nonneg ξ]
          _ ≤ M * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · push Not at hFz_le
        have hFz_lt : ((f z : EReal) + g z).toReal < ((f xBar : EReal) + g xBar).toReal + η := by
          linarith [hxval.2]
        let uF : H := γ⁻¹ • (x - z) + (gradient f z - gradient f x)
        let ζF : H →L[ℝ] ℝ := innerSL ℝ uF
        have hζF_mem : ζF ∈ limitingSubdiff (fun w ↦ (f w : EReal) + g w) z := by
          have hfun : (fun w ↦ (f w : EReal) + g w) = fun w ↦ g w + (f w : EReal) := by
            ext w; exact add_comm _ _
          have hf_z_c1 : ContDiffAt ℝ 1 f z :=
            (hf_c2.contDiffAt (hO.mem_nhds hz_O)).of_le one_le_two
          rw [hfun, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf_z_c1]
          have hf_z_fd : fderiv ℝ f z = innerSL ℝ (gradient f z) :=
            ((hasGradientAt_iff_hasFDerivAt.1
              (hf_z_c1.differentiableAt one_ne_zero).hasGradientAt).congr_fderiv
              (ContinuousLinearMap.ext fun _ ↦ rfl)).fderiv
          have hsub_eq : ζF - fderiv ℝ f z =
              ((1 / γ) * ‖(x - γ • gradient f x) - z‖ ^ ((2 : ℝ) - 2)) •
                innerSL ℝ ((x - γ • gradient f x) - z) := by
            rw [sub_self, Real.rpow_zero, mul_one, one_div, hf_z_fd, ← map_smul, ← map_sub]
            congr 1
            simp only [uF, smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
            abel
          rw [hsub_eq]
          exact mem_limitingSubdiff_of_mem_highOrderProxOp one_lt_two hγ hz_prox
        have hFz_bot : (f z : EReal) + g z ≠ ⊥ :=
          EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hz_bot⟩
        have hFz_top : (f z : EReal) + g z ≠ ⊤ := EReal.add_ne_top (EReal.coe_ne_top _) hz_top
        have hkl_z := hkl_ineq z hball_U hFz_bot hFz_top ⟨hFz_le, hFz_lt⟩ ζF hζF_mem
        have hζF_norm : ‖ζF‖ ≤ (γ⁻¹ + L) * c₀⁻¹ * ‖ξ‖ := by
          have h1 : ‖ζF‖ = ‖uF‖ := by simp [ζF]
          have h2 : ‖uF‖ ≤ (γ⁻¹ + L) * ‖x - z‖ := by
            calc ‖uF‖ ≤ ‖γ⁻¹ • (x - z)‖ + ‖gradient f z - gradient f x‖ := norm_add_le _ _
              _ ≤ γ⁻¹ * ‖x - z‖ + L * ‖z - x‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
                  exact add_le_add (le_rfl) (hf_lip z hz_O x hx_O)
              _ = (γ⁻¹ + L) * ‖x - z‖ := by rw [norm_sub_rev z x]; ring
          have hxz_norm : ‖x - z‖ ≤ c₀⁻¹ * ‖ξ‖ := by
            rw [← hv_norm, inv_mul_eq_div, le_div_iff₀' hc₀]
            exact hv_lb
          calc ‖ζF‖ = ‖uF‖ := h1
            _ ≤ (γ⁻¹ + L) * ‖x - z‖ := h2
            _ ≤ (γ⁻¹ + L) * (c₀⁻¹ * ‖ξ‖) := mul_le_mul_of_nonneg_left hxz_norm (by positivity)
            _ = (γ⁻¹ + L) * c₀⁻¹ * ‖ξ‖ := by ring
        have hterm1 : (((f z : EReal) + g z).toReal - ((f xBar : EReal) + g xBar).toReal) ^ θ ≤
            (c⁻¹ * (γ⁻¹ + L) * c₀⁻¹) * ‖ξ‖ := by
          have hmul := mul_le_mul_of_nonneg_left hkl_z (inv_pos.2 hc).le
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
          exact hmul.trans
            ((mul_le_mul_of_nonneg_left hζF_norm (inv_pos.2 hc).le).trans_eq (by ring))
        have hpow_add := Real.rpow_add_le_add_rpow (sub_pos.2 hFz_le).le hdiff_nn
          hθ_Ioo.1.le hθ_Ioo.2.le
        calc ((forwardBackwardEnvelope f g γ x).toReal - ((f xBar : EReal) + g xBar).toReal) ^ θ
            = ((((f z : EReal) + g z).toReal - ((f xBar : EReal) + g xBar).toReal) +
                ((forwardBackwardEnvelope f g γ x).toReal - ((f z : EReal) + g z).toReal)) ^ θ := by
              ring_nf
          _ ≤ (((f z : EReal) + g z).toReal - ((f xBar : EReal) + g xBar).toReal) ^ θ +
                ((forwardBackwardEnvelope f g γ x).toReal - ((f z : EReal) + g z).toReal) ^ θ :=
              hpow_add
          _ ≤ (c⁻¹ * (γ⁻¹ + L) * c₀⁻¹) * ‖ξ‖ + (c₂ ^ θ * c₀⁻¹) * ‖ξ‖ :=
              add_le_add hterm1 hterm2
          _ = M_near * ‖ξ‖ := by dsimp only [M_near]; ring
          _ ≤ M * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [Metric.mem_ball, not_lt, dist_eq_norm] at hz_ball
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hxz_ge : r₁ / 4 ≤ ‖x - z‖ := by
        have htri : ‖z - xBar‖ ≤ ‖x - z‖ + ‖x - xBar‖ := by
          calc ‖z - xBar‖ = ‖(x - xBar) - (x - z)‖ := by rw [sub_sub_sub_cancel_left]
            _ ≤ ‖x - xBar‖ + ‖x - z‖ := norm_sub_le _ _
            _ = ‖x - z‖ + ‖x - xBar‖ := add_comm _ _
        linarith
      have hm_far_pos : 0 < c₀ * (r₁ / 4) := by positivity
      have hξ_ge : c₀ * (r₁ / 4) ≤ ‖ξ‖ := by
        rw [← hv_norm]
        exact (mul_le_mul_of_nonneg_left hxz_ge hc₀.le).trans hv_lb
      have hval_pow :
          ((forwardBackwardEnvelope f g γ x).toReal - ((f xBar : EReal) + g xBar).toReal) ^ θ ≤
            η ^ θ :=
        Real.rpow_le_rpow (sub_pos.2 hxval.1).le (by linarith [hxval.2]) hθ_Ioo.1.le
      calc ((forwardBackwardEnvelope f g γ x).toReal - ((f xBar : EReal) + g xBar).toReal) ^ θ
          ≤ η ^ θ := hval_pow
        _ = M_far * (c₀ * (r₁ / 4)) := by dsimp only [M_far]; field_simp [hm_far_pos.ne']
        _ ≤ M_far * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ_ge (by positivity)
        _ ≤ M * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hpow_le (inv_pos.2 hM).le
  rwa [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] at hmul

/-- Global `ContDiff ℝ 2 f` and `TauCeti.HasLipschitzGrad L f (gradient f)` specialization of
`hasSubdiffLojasiewiczAt_forwardBackwardEnvelope`. -/
theorem hasSubdiffLojasiewiczAt_forwardBackwardEnvelope_of_contDiff
    {f : H → ℝ} {g : H → EReal} (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    {L γ θ : ℝ} (hL : TauCeti.HasLipschitzGrad L f (gradient f)) (hγ : 0 < γ)
    (hγ_lt : ENNReal.ofReal γ < highOrderProxThreshold g 2) (hγL : γ * L < 1)
    (hf_c2 : ContDiff ℝ 2 f) {xBar : H}
    (hxBar_prox : xBar ∈ highOrderProxOp g 2 γ (xBar - γ • gradient f xBar))
    (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hkl : HasSubdiffLojasiewiczAt (fun x ↦ (f x : EReal) + g x) xBar θ) :
    HasSubdiffLojasiewiczAt (forwardBackwardEnvelope f g γ) xBar θ :=
  hasSubdiffLojasiewiczAt_forwardBackwardEnvelope isOpen_univ hg_prop hg_lsc
    (subset_univ _) hL.nonneg hγ hγ_lt hγL hf_c2.contDiffOn
    (fun x _ y _ ↦ hL.lipschitz x y) (mem_univ xBar) hxBar_prox hθ hkl

end ForwardBackwardKL

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `ℝ`: `h(x) = x ^ 2` at `0` has `deriv h` metrically
subregular at `(0, 0)`, satisfies explicit quadratic growth
`(1 / 2 : ℝ) * Metric.infDist x {z | deriv h z = 0} ^ 2 ≤ h x - h 0`, and
`forwardBackwardEnvelope (fun x ↦ x ^ 2 / 2) 0 (1 / 2)` satisfies `HasSubdiffLojasiewiczAt` at
`0` with exponent `1 / 2`. -/
theorem exists_nontrivial_subregular_quadGrowth_real :
    let h : ℝ → ℝ := fun x ↦ x ^ 2
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    IsMetricallySubregularAt (fun x : ℝ ↦ {deriv h x}) 0 0 ∧
      (∀ x : ℝ, (1 / 2 : ℝ) * Metric.infDist x {z | deriv h z = 0} ^ 2 ≤ h x - h 0) ∧
      HasSubdiffLojasiewiczAt (forwardBackwardEnvelope f (0 : ℝ → EReal) (1 / 2)) 0 (1 / 2) := by
  let h : ℝ → ℝ := fun x ↦ x ^ 2
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hderiv : ∀ x : ℝ, deriv h x = 2 * x := fun x ↦ by
    simp [h, (hasDerivAt_pow 2 x).deriv]
  have hzero : {z : ℝ | deriv h z = 0} = {0} := by
    ext z
    simp [hderiv z]
  have hsub : IsMetricallySubregularAt (fun x : ℝ ↦ {deriv h x}) 0 0 := by
    rw [isMetricallySubregularAt_singleton_zero_iff]
    refine ⟨by simp [hderiv], 1 / 2, by norm_num, 1, zero_lt_one, fun x _ ↦ ?_⟩
    rw [hzero, Metric.infDist_singleton, dist_zero_right, hderiv, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hquad : ∀ x : ℝ, (1 / 2 : ℝ) * Metric.infDist x {z | deriv h z = 0} ^ 2 ≤ h x - h 0 :=
    fun x ↦ by
      rw [hzero, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, sq_abs]
      dsimp only [h]
      nlinarith [sq_nonneg x]
  have hgrad_f : ∀ x : ℝ, gradient f x = x := fun x ↦ by
    have hd : HasDerivAt f x x := by
      simpa [f] using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ ℝ x) x :=
      hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  have hf_lip : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    have hf_eq : f = fun x : ℝ ↦ ‖x‖ ^ 2 / 2 := funext fun x ↦ by simp [f]
    rw [show gradient f = id from funext hgrad_f, hf_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_c2 : ContDiff ℝ 2 f := (contDiff_id.pow 2).div_const 2
  have hg_prop : IsProperPotential (0 : ℝ → EReal) := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, by simp⟩
  have hg_lsc : LowerSemicontinuous (0 : ℝ → EReal) := lowerSemicontinuous_const
  have hg_thresh : ENNReal.ofReal (1 / 2 : ℝ) < highOrderProxThreshold (0 : ℝ → EReal) 2 := by
    rw [highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos (fun _ ↦ by simp)]
    exact ENNReal.ofReal_lt_top
  have hx0_prox :
      (0 : ℝ) ∈ highOrderProxOp (0 : ℝ → EReal) 2 (1 / 2) (0 - (1 / 2 : ℝ) • gradient f 0) := by
    rw [hgrad_f 0, smul_zero, sub_zero]
    refine mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply]; exact EReal.coe_ne_bot _)
      (by rw [highOrderProxObj_apply]; exact EReal.coe_ne_top _)
      (isMinOn_univ_iff.2 fun y ↦ ?_)
    simp only [highOrderProxObj_apply, Pi.zero_apply, zero_sub, norm_neg, Real.norm_eq_abs,
      Real.rpow_two, sq_abs, zero_pow two_ne_zero, zero_div, EReal.coe_zero, zero_add]
    positivity
  have hkl_f :
      HasSubdiffLojasiewiczAt (fun x : ℝ ↦ (f x : EReal) + (0 : ℝ → EReal) x) 0 (1 / 2) := by
    rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, Real.sqrt 2, Real.sqrt_pos.2 two_pos,
      fun y _ _ _ _ ξ hξ ↦ ?_⟩
    have hfun : (fun x : ℝ ↦ (f x : EReal) + (0 : ℝ → EReal) x) = fun x ↦ (f x : EReal) := by
      ext x; simp
    have hf_cd : ContDiffAt ℝ 1 f y := (hf_c2.contDiffAt (x := y)).of_le one_le_two
    rw [hfun, limitingSubdiff_coe_eq_singleton_of_contDiffAt hf_cd, Set.mem_singleton_iff] at hξ
    have hd : HasDerivAt f y y := by
      simpa [f] using ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
    have hξ1 : ξ 1 = y := by rw [hξ, hd.hasFDerivAt.fderiv]; simp
    have hnorm : |y| ≤ ‖ξ‖ := by
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      simpa [hξ1] using h1
    have hrpow : (((f y : EReal) + (0 : ℝ → EReal) y).toReal -
        ((f 0 : EReal) + (0 : ℝ → EReal) 0).toReal) ^ (1 / 2 : ℝ) = |y| / Real.sqrt 2 := by
      simp only [f, Pi.zero_apply, add_zero, EReal.toReal_coe, zero_pow two_ne_zero, zero_div,
        sub_zero, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg y), Real.sqrt_sq_eq_abs]
    rw [hrpow, mul_div_cancel₀ _ (Real.sqrt_pos.2 two_pos).ne']
    exact hnorm
  exact ⟨hsub, hquad, hasSubdiffLojasiewiczAt_forwardBackwardEnvelope_of_contDiff hg_prop hg_lsc
    hf_lip (by norm_num) hg_thresh (by norm_num) hf_c2 hx0_prox ⟨le_rfl, by norm_num⟩ hkl_f⟩

/-- Negative `[Nontrivial]` sharpness witness on `ℝ`: `h(x) = x ^ 4` at `0` fails metric
subregularity of `deriv h` at `(0, 0)` and fails local quadratic growth around `0`. -/
theorem exists_nontrivial_not_subregular_quadGrowth_real :
    let h : ℝ → ℝ := fun x ↦ x ^ 4
    ¬ IsMetricallySubregularAt (fun x : ℝ ↦ {deriv h x}) 0 0 ∧
      ¬ (∃ δ > (0 : ℝ), ∃ κ₀ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall (0 : ℝ) δ,
          κ₀ * Metric.infDist x {z | deriv h z = 0} ^ 2 ≤ h x - h 0) := by
  let h : ℝ → ℝ := fun x ↦ x ^ 4
  have hderiv : ∀ x : ℝ, deriv h x = 4 * x ^ 3 := fun x ↦ by
    exact (hasDerivAt_pow 4 x).deriv
  have hzero : {z : ℝ | deriv h z = 0} = {0} := by
    ext z
    simp [hderiv z]
  refine ⟨?_, ?_⟩
  · rw [isMetricallySubregularAt_singleton_zero_iff]
    rintro ⟨_, κ, hκ, δ, hδ, hbound⟩
    let x : ℝ := min (δ / 2) (Real.sqrt (1 / (8 * κ)))
    have hx_pos : 0 < x := lt_min (half_pos hδ) (Real.sqrt_pos.2 (by positivity))
    have hx_cb : x ∈ Metric.closedBall (0 : ℝ) δ := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans (half_lt_self hδ).le
    have hx_sq : x ^ 2 ≤ 1 / (8 * κ) := by
      have h1 : x ≤ Real.sqrt (1 / (8 * κ)) := min_le_right _ _
      have h2 : x ^ 2 ≤ (Real.sqrt (1 / (8 * κ))) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by positivity)] at h2
    have h1 := hbound x hx_cb
    rw [hzero, Metric.infDist_singleton, dist_zero_right, hderiv, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hx_pos, abs_of_pos (by positivity)] at h1
    have h2 : 1 ≤ 4 * κ * x ^ 2 := by
      have h1' : x * 1 ≤ x * (4 * κ * x ^ 2) := by linarith
      exact le_of_mul_le_mul_left h1' hx_pos
    have h3 : 4 * κ * x ^ 2 ≤ 1 / 2 := by
      calc 4 * κ * x ^ 2 ≤ 4 * κ * (1 / (8 * κ)) := mul_le_mul_of_nonneg_left hx_sq (by positivity)
        _ = 1 / 2 := by field_simp [hκ.ne']; norm_num
    linarith
  · rintro ⟨δ, hδ, κ₀, hκ₀, hquad⟩
    let x : ℝ := min (δ / 2) (Real.sqrt (κ₀ / 2))
    have hx_pos : 0 < x := lt_min (half_pos hδ) (Real.sqrt_pos.2 (half_pos hκ₀))
    have hx_cb : x ∈ Metric.closedBall (0 : ℝ) δ := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans (half_lt_self hδ).le
    have hx_sq : x ^ 2 ≤ κ₀ / 2 := by
      have h1 : x ≤ Real.sqrt (κ₀ / 2) := min_le_right _ _
      have h2 : x ^ 2 ≤ (Real.sqrt (κ₀ / 2)) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (half_pos hκ₀).le] at h2
    have h1 := hquad x hx_cb
    rw [hzero, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, sq_abs] at h1
    dsimp only [h] at h1
    have h2 : κ₀ ≤ x ^ 2 := by
      have h1' : x ^ 2 * κ₀ ≤ x ^ 2 * x ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h1' (sq_pos_of_pos hx_pos)
    linarith

/-- Sharpness witness for the exponent threshold `θ ≥ 1 / 2` in
`hasSubdiffLojasiewiczAt_forwardBackwardEnvelope`: for `f = 0`, `g x = |x|`, and `γ = 1` on `ℝ`,
`f + g` satisfies `HasSubdiffLojasiewiczAt` at `0` for every exponent `θ ∈ Set.Ioo 0 (1 / 2)`, yet
`forwardBackwardEnvelope f g 1` fails `HasSubdiffLojasiewiczAt` at `0` for every
`θ ∈ Set.Ioo 0 (1 / 2)` (showing `θ ≥ 1 / 2` cannot be relaxed). -/
theorem exists_nontrivial_not_hasSubdiffLojasiewiczAt_fbe_lt_half {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    let f : ℝ → ℝ := 0
    let g : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    HasSubdiffLojasiewiczAt (fun x ↦ (f x : EReal) + g x) 0 θ ∧
      ¬ HasSubdiffLojasiewiczAt (forwardBackwardEnvelope f g 1) 0 θ := by
  let f : ℝ → ℝ := 0
  let g : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  have hfun_fg : (fun x : ℝ ↦ (f x : EReal) + g x) = g := by
    ext x
    simp [f]
  have hkl_g : HasSubdiffLojasiewiczAt (fun x ↦ (f x : EReal) + g x) 0 θ := by
    rw [hfun_fg, hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨hθ.1, hθ.2.trans (by norm_num)⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 1, zero_lt_one,
      fun y _ _ _ hyval ξ hξ ↦ ?_⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [g] at hyval
    have hrpow_le : ((g y).toReal - (g 0).toReal) ^ θ ≤ 1 := by
      simp only [g, EReal.toReal_coe, abs_zero, sub_zero] at hyval ⊢
      exact Real.rpow_le_one (abs_nonneg y) (by linarith [hyval.2]) hθ.1.le
    have hnorm_ge : 1 ≤ ‖ξ‖ := by
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · have hev : g =ᶠ[𝓝 y] fun t : ℝ ↦ ((-t : ℝ) : EReal) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by simp [g, abs_of_neg ht]
        have hsub : limitingSubdiff g y = {fderiv ℝ (fun t : ℝ ↦ -t) y} := by
          rw [limitingSubdiff_congr_of_eventuallyEq hev]
          exact limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiff_id.neg.contDiffAt
        rw [hsub, Set.mem_singleton_iff] at hξ
        have hξ1 : ξ 1 = -1 := by rw [hξ, (hasDerivAt_neg y).hasFDerivAt.fderiv]; simp
        simpa [hξ1] using ξ.le_opNorm 1
      · have hev : g =ᶠ[𝓝 y] fun t : ℝ ↦ (t : EReal) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by simp [g, abs_of_pos ht]
        have hsub : limitingSubdiff g y = {fderiv ℝ (fun t : ℝ ↦ t) y} := by
          rw [limitingSubdiff_congr_of_eventuallyEq hev]
          exact limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiff_id.contDiffAt
        rw [hsub, Set.mem_singleton_iff] at hξ
        have hξ1 : ξ 1 = 1 := by rw [hξ, (hasDerivAt_id' y).hasFDerivAt.fderiv]; simp
        simpa [hξ1] using ξ.le_opNorm 1
    linarith
  have hnot_fbe : ¬ HasSubdiffLojasiewiczAt (forwardBackwardEnvelope f g 1) 0 θ := by
    have hf_grad : ∀ x : ℝ, gradient f x = 0 := fun x ↦ by
      have h0 : f = 0 := rfl
      simp [h0]
    have hfbe_eq : forwardBackwardEnvelope f g 1 = highOrderMoreauEnv g 2 1 := by
      ext x
      rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g one_ne_zero x,
        hf_grad x]
      simp [f]
    have henv_eq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        highOrderMoreauEnv g 2 1 x = ((x ^ 2 / 2 : ℝ) : EReal) := by
      intro x hx
      refine le_antisymm ?_ (le_highOrderMoreauEnv_iff.2 fun y ↦ ?_)
      · simpa [g, highOrderProxObj_apply] using highOrderMoreauEnv_le g 2 1 x 0
      · rw [highOrderProxObj_apply]
        dsimp only [g]
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, Real.rpow_two, sq_abs]
        have hx_abs : |x| ≤ 1 := abs_le.2 ⟨hx.1.le, hx.2.le⟩
        have hxy : x * y ≤ |y| := calc
          x * y ≤ |x * y| := le_abs_self _
          _ = |x| * |y| := abs_mul x y
          _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right hx_abs (abs_nonneg y)
          _ = |y| := one_mul _
        nlinarith [sq_nonneg y]
    have henv0 : highOrderMoreauEnv g 2 1 0 = (0 : EReal) := by
      simpa using henv_eq 0 ⟨by norm_num, by norm_num⟩
    rw [hfbe_eq, hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    rintro ⟨_, _, _, U, hU, η, hη, c, hc, hkl_ineq⟩
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    have hexp_pos : 0 < 1 - 2 * θ := by linarith [hθ.2]
    let B : ℝ := min (r / 2) (min (1 / 2) (Real.sqrt η / 2))
    have hB : 0 < B := lt_min (half_pos hr) (lt_min (by norm_num) (half_pos (Real.sqrt_pos.2 hη)))
    let x : ℝ := min B ((c / (2 * 2 ^ θ)) ^ (1 / (1 - 2 * θ)))
    have hx_pos : 0 < x := lt_min hB (Real.rpow_pos_of_pos (by positivity) _)
    have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by
      have : x ≤ 1 / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith⟩
    have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
      have : x ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hx_sq_lt : x ^ 2 / 2 < η := by
      have hx_le : x ≤ Real.sqrt η / 2 :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hsq : x ^ 2 ≤ (Real.sqrt η / 2) ^ 2 := by nlinarith
      rw [div_pow, Real.sq_sqrt hη.le] at hsq
      linarith
    have hx_val : highOrderMoreauEnv g 2 1 x = ((x ^ 2 / 2 : ℝ) : EReal) := henv_eq x hx_Ioo
    have hxval : (highOrderMoreauEnv g 2 1 x).toReal ∈
        Set.Ioo (highOrderMoreauEnv g 2 1 0).toReal
          ((highOrderMoreauEnv g 2 1 0).toReal + η) := by
      rw [hx_val, henv0, EReal.toReal_coe, EReal.toReal_zero, zero_add]
      exact ⟨by positivity, hx_sq_lt⟩
    have hev : highOrderMoreauEnv g 2 1 =ᶠ[𝓝 x] fun t : ℝ ↦ ((t ^ 2 / 2 : ℝ) : EReal) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2) henv_eq
    have hcd : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ 2 / 2) x :=
      ((contDiff_id.pow 2).div_const 2).contDiffAt
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    let ξ : ℝ →L[ℝ] ℝ := x • ContinuousLinearMap.id ℝ ℝ
    have hξ_mem : ξ ∈ limitingSubdiff (highOrderMoreauEnv g 2 1) x := by
      rw [limitingSubdiff_congr_of_eventuallyEq hev,
        limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd, Set.mem_singleton_iff,
        hd.hasFDerivAt.fderiv]
      ext; simp [ξ, smul_eq_mul]
    have hbound := hkl_ineq x (hrU hx_ball) (by rw [hx_val]; exact EReal.coe_ne_bot _)
      (by rw [hx_val]; exact EReal.coe_ne_top _) hxval ξ hξ_mem
    have hξ_norm : ‖ξ‖ = x := by
      dsimp only [ξ]
      rw [norm_smul, Real.norm_of_nonneg hx_pos.le, ContinuousLinearMap.norm_id, mul_one]
    have hlhs : ((highOrderMoreauEnv g 2 1 x).toReal - (highOrderMoreauEnv g 2 1 0).toReal) ^ θ =
        x ^ (2 * θ) / 2 ^ θ := by
      rw [hx_val, henv0, EReal.toReal_coe, EReal.toReal_zero, sub_zero,
        Real.div_rpow (sq_nonneg x) zero_le_two, ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat]
    rw [hlhs, hξ_norm] at hbound
    have hx_le_pow : x ^ (1 - 2 * θ) ≤ c / (2 * 2 ^ θ) := by
      have h1 : x ≤ (c / (2 * 2 ^ θ)) ^ (1 / (1 - 2 * θ)) := min_le_right _ _
      have h2 := Real.rpow_le_rpow hx_pos.le h1 hexp_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h2
    have hx_split : x = x ^ (2 * θ) * x ^ (1 - 2 * θ) := by
      rw [← Real.rpow_add hx_pos, show 2 * θ + (1 - 2 * θ) = 1 by ring, Real.rpow_one]
    have hx_lt_lhs : x < c * (x ^ (2 * θ) / 2 ^ θ) := by
      calc x = x ^ (2 * θ) * x ^ (1 - 2 * θ) := hx_split
        _ ≤ x ^ (2 * θ) * (c / (2 * 2 ^ θ)) :=
            mul_le_mul_of_nonneg_left hx_le_pow (Real.rpow_nonneg hx_pos.le _)
        _ = (1 / 2 : ℝ) * (c * (x ^ (2 * θ) / 2 ^ θ)) := by ring
        _ < c * (x ^ (2 * θ) / 2 ^ θ) := by
            have hpos : 0 < c * (x ^ (2 * θ) / 2 ^ θ) :=
              mul_pos hc (div_pos (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_pos_of_pos two_pos _))
            linarith
    linarith
  exact ⟨hkl_g, hnot_fbe⟩

end Witnesses

end VariationalAnalysis
