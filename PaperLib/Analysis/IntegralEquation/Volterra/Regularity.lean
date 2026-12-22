/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Regularity of Scalar Volterra Resolvents and $C^1$ Operator Preservation

This module proves $C^1$ and $C^2$ regularity propagation for
`MeasureTheory.scalarVolterraResolvent` and $C^1([a, b])$ regularity preservation for
`MeasureTheory.volterraLowerIntegral` and `MeasureTheory.volterraUpperIntegral` on
`MeasureTheory.triangleIcc a b` (`a < b`):

* **$C^1$ and $C^2$ resolvent regularity**: `ContDiffOn ℝ 1` and `ContDiffOn ℝ 2` propagation from
  the kernel `k` to `scalarVolterraResolvent k` on `triangleIcc a b`, with explicit `fderivWithin`
  formulas along `(1, 0)` and `(0, 1)`.
* **$C^1([a, b])$ operator preservation**: `ContDiffOn ℝ 1` preservation for
  `volterraLowerIntegral k a u` and `volterraUpperIntegral l b u` with explicit `derivWithin`
  formulas.

## Main declarations

* `MeasureTheory.hasFDerivWithinAt_scalarVolterraResolvent`,
  `MeasureTheory.contDiffOn_one_scalarVolterraResolvent`,
  `MeasureTheory.fderivWithin_scalarVolterraResolvent_fst`,
  `MeasureTheory.fderivWithin_scalarVolterraResolvent_snd`,
  `MeasureTheory.contDiffOn_two_scalarVolterraResolvent`.
* `MeasureTheory.hasDerivWithinAt_volterraLowerIntegral`,
  `MeasureTheory.contDiffOn_one_volterraLowerIntegral`,
  `MeasureTheory.derivWithin_volterraLowerIntegral`,
  `MeasureTheory.hasDerivWithinAt_volterraUpperIntegral`,
  `MeasureTheory.contDiffOn_one_volterraUpperIntegral`,
  `MeasureTheory.derivWithin_volterraUpperIntegral`.

## References

* Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings,
  *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*, arXiv:2401.02516 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set intervalIntegral
open scoped ContDiff Interval Topology

namespace MeasureTheory

/-! ### 1. Planar Integral Continuity and Parametric Partial Derivatives -/

section ResolventRegularity

private lemma abs_sub_le_of_mem_uIcc {s x t : ℝ} (hs : s ∈ uIcc x t) : |s - x| ≤ |t - x| := by
  rcases le_total x t with hxt | htx
  · rw [uIcc_of_le hxt] at hs
    rw [abs_of_nonneg (sub_nonneg.2 hs.1), abs_of_nonneg (sub_nonneg.2 hxt)]
    exact sub_le_sub_right hs.2 x
  · rw [uIcc_of_ge htx] at hs
    rw [abs_sub_comm s x, abs_sub_comm t x,
      abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg (sub_nonneg.2 htx)]
    exact sub_le_sub_left hs.1 x

private lemma continuousOn_squareTriangleIntegral {a b : ℝ} {F G : ℝ → ℝ → ℝ}
    (hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc a b))
    (hG : ContinuousOn G.uncurry (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ η in p.2..p.1, F p.1 η * G η p.2)
      (Icc a b ×ˢ Icc a b) := by
  have hK : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨MF0, hMF0⟩ := hK.exists_bound_of_continuousOn hF
  obtain ⟨MG0, hMG0⟩ := hK.exists_bound_of_continuousOn hG
  obtain ⟨MF, hMF_pos, hMF⟩ : ∃ MF : ℝ, 0 < MF ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |F u v| ≤ MF :=
    ⟨max MF0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1),
      fun u hu v hv ↦ (hMF0 (u, v) ⟨hu, hv⟩).trans (le_max_left _ 1)⟩
  obtain ⟨MG, hMG_pos, hMG⟩ : ∃ MG : ℝ, 0 < MG ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |G u v| ≤ MG :=
    ⟨max MG0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1),
      fun u hu v hv ↦ (hMG0 (u, v) ⟨hu, hv⟩).trans (le_max_left _ 1)⟩
  have hF_uc := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hF)
  have hG_uc := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hG)
  rw [Metric.continuousOn_iff]
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ε hε
  obtain ⟨L, hL_pos, hL⟩ : ∃ L : ℝ, 0 < L ∧ b - a ≤ L :=
    ⟨max (b - a) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), le_max_left _ 1⟩
  obtain ⟨δF, hδF, hF_dist⟩ := hF_uc (ε / (6 * MG * L)) (by positivity)
  obtain ⟨δG, hδG, hG_dist⟩ := hG_uc (ε / (6 * MF * L)) (by positivity)
  obtain ⟨δM, hδM, hδM_eq⟩ : ∃ δM : ℝ, 0 < δM ∧ MF * MG * δM = ε / 3 :=
    ⟨ε / (3 * (MF * MG)), by positivity, by
      rw [mul_comm, ← div_div, div_mul_cancel₀ _ (mul_pos hMF_pos hMG_pos).ne']⟩
  refine ⟨min δF (min δG δM), lt_min hδF (lt_min hδG hδM), ?_⟩
  rintro ⟨x', y'⟩ ⟨hx', hy'⟩ hdist
  have h_int : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ c ∈ Icc a b, ∀ d ∈ Icc a b,
      IntervalIntegrable (fun η ↦ F u η * G η v) volume c d :=
    fun u hu v hv c hc d hd ↦ ContinuousOn.intervalIntegrable
      ((hF.comp ((continuousOn_const (c := u)).prodMk continuousOn_id)
        fun _ hη ↦ ⟨hu, uIcc_subset_Icc hc hd hη⟩).mul
        (hG.comp (continuousOn_id.prodMk (continuousOn_const (c := v)))
          fun _ hη ↦ ⟨uIcc_subset_Icc hc hd hη, hv⟩))
  have h_split_end : (∫ η in y'..x', F x η * G η y) - (∫ η in y..x, F x η * G η y) =
      (∫ η in y'..y, F x η * G η y) + ∫ η in x..x', F x η * G η y := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (h_int x hx y hy y' hy' y hy) (h_int x hx y hy y hy x hx)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (h_int x hx y hy y' hy' x hx) (h_int x hx y hy x hx x' hx')
    linarith
  have h_diff_eq : (∫ η in y'..x', F x' η * G η y') - (∫ η in y..x, F x η * G η y) =
      (∫ η in y'..x', (F x' η * G η y' - F x η * G η y)) +
        ((∫ η in y'..y, F x η * G η y) + ∫ η in x..x', F x η * G η y) := by
    rw [← h_split_end,
      intervalIntegral.integral_sub (h_int x' hx' y' hy' y' hy' x' hx')
        (h_int x hx y hy y' hy' x' hx')]
    ring
  have hdx_lt : dist x' x < min δF (min δG δM) :=
    (le_max_left (dist x' x) (dist y' y)).trans_lt hdist
  have hdy_lt : dist y' y < min δF (min δG δM) :=
    (le_max_right (dist x' x) (dist y' y)).trans_lt hdist
  have ht1 : |∫ η in y'..x', (F x' η * G η y' - F x η * G η y)| ≤ ε / 3 := by
    have hC : ∀ η ∈ uIoc y' x', ‖F x' η * G η y' - F x η * G η y‖ ≤ ε / (3 * L) := fun η hη ↦ by
      have hηI : η ∈ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hy' hx') hη
      have hdF : dist (x', η) (x, η) < δF := by
        simpa [Prod.dist_eq, dist_self] using hdx_lt.trans_le (min_le_left _ _)
      have hdG : dist (η, y') (η, y) < δG := by
        simpa [Prod.dist_eq, dist_self] using
          hdy_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h1F := (hF_dist (x', η) ⟨hx', hηI⟩ (x, η) ⟨hx, hηI⟩ hdF).le
      have h1G := (hG_dist (η, y') ⟨hηI, hy'⟩ (η, y) ⟨hηI, hy⟩ hdG).le
      rw [Real.dist_eq] at h1F h1G
      have hid : F x' η * G η y' - F x η * G η y =
          (F x' η - F x η) * G η y' + F x η * (G η y' - G η y) := by ring
      rw [Real.norm_eq_abs, hid]
      have b1 : |(F x' η - F x η) * G η y'| ≤ ε / (6 * L) := by
        rw [abs_mul]
        refine (mul_le_mul h1F (hMG η hηI y' hy') (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [show (6 : ℝ) * MG * L = (6 * L) * MG by ring, ← div_div, div_mul_cancel₀ _ hMG_pos.ne']
      have b2 : |F x η * (G η y' - G η y)| ≤ ε / (6 * L) := by
        rw [abs_mul]
        refine (mul_le_mul (hMF x hx η hηI) h1G (abs_nonneg _) hMF_pos.le).trans_eq ?_
        rw [mul_comm MF _, show (6 : ℝ) * MF * L = (6 * L) * MF by ring, ← div_div,
          div_mul_cancel₀ _ hMF_pos.ne']
      exact (abs_add_le _ _).trans ((add_le_add b1 b2).trans_eq (by ring))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hC
    rw [Real.norm_eq_abs] at h1
    have hlen : |x' - y'| ≤ L := (abs_sub_le_iff.2
      ⟨by linarith [hx'.2, hy'.1], by linarith [hx'.1, hy'.2]⟩).trans hL
    exact (h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity))).trans_eq
      (by rw [← div_div, div_mul_cancel₀ _ hL_pos.ne'])
  have h_end_bound : ∀ c ∈ Icc a b, ∀ d ∈ Icc a b, |d - c| < δM →
      |∫ η in c..d, F x η * G η y| < ε / 3 := fun c hc d hd hdc ↦ by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
      (f := fun η ↦ F x η * G η y) (C := MF * MG) fun η hη ↦ by
        have hηI : η ∈ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hd) hη
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMF x hx η hηI) (hMG η hηI y hy) (abs_nonneg _) hMF_pos.le
    rw [Real.norm_eq_abs] at h1
    exact (h1.trans_lt (mul_lt_mul_of_pos_left hdc (mul_pos hMF_pos hMG_pos))).trans_eq hδM_eq
  have ht2 := h_end_bound y' hy' y hy (by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact hdy_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have ht3 := h_end_bound x hx x' hx' (by
    rw [← Real.dist_eq]
    exact hdx_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq, h_diff_eq]
  exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans_lt
    ((add_lt_add_of_le_of_lt ht1 (add_lt_add ht2 ht3)).trans_eq (by ring))

private lemma continuousOn_symTriangleKernel' {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hk : ContinuousOn k.uncurry (triangleIcc a b)) :
    ContinuousOn (fun s t ↦ k (max s t) (min s t)).uncurry (Icc a b ×ˢ Icc a b) :=
  hk.comp ((continuous_fst.max continuous_snd).prodMk
    (continuous_fst.min continuous_snd)).continuousOn fun _ hp ↦
    mem_triangleIcc.2 ⟨le_min hp.1.1 hp.2.1, min_le_max, max_le hp.1.2 hp.2.2⟩

private lemma symTriangleKernel_eq_of_le' {k : ℝ → ℝ → ℝ} {x y : ℝ} (hyx : y ≤ x) :
    k (max x y) (min x y) = k x y := by
  simp [max_eq_left hyx, min_eq_right hyx]

private lemma continuousOn_triangleIntegral {a b : ℝ} {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (triangleIcc a b)) (hG : ContinuousOn G (triangleIcc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ η in p.2..p.1, F (p.1, η) * G (η, p.2)) (triangleIcc a b) := by
  have hsq := continuousOn_squareTriangleIntegral (a := a) (b := b)
    (F := fun s t ↦ F (max s t, min s t)) (G := fun s t ↦ G (max s t, min s t))
    (continuousOn_symTriangleKernel' (k := Function.curry F) hF)
    (continuousOn_symTriangleKernel' (k := Function.curry G) hG)
  refine (hsq.mono (triangleIcc_subset_prod a b)).congr fun p hp ↦ ?_
  rw [mem_triangleIcc] at hp
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  rw [uIcc_of_le hp.2.1] at hη
  have h1 : F (p.1, η) = F (max p.1 η, min p.1 η) :=
    (symTriangleKernel_eq_of_le' (k := Function.curry F) hη.2).symm
  have h2 : G (η, p.2) = G (max η p.2, min η p.2) :=
    (symTriangleKernel_eq_of_le' (k := Function.curry G) hη.1).symm
  rw [h1, h2]

private lemma hasDerivWithinAt_triangleIntegral_right {a b : ℝ} {A B Ax : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (triangleIcc a b))
    (hAx : ContinuousOn Ax (triangleIcc a b))
    (hdA : ∀ p ∈ triangleIcc a b,
      HasDerivWithinAt (fun t ↦ A (t, p.2)) (Ax p) (Icc p.2 b) p.1)
    (hB : ContinuousOn B (triangleIcc a b))
    {x y : ℝ} (hxy : (x, y) ∈ triangleIcc a b) :
    HasDerivWithinAt (fun t ↦ ∫ η in y..t, A (t, η) * B (η, y))
      (A (x, x) * B (x, y) + ∫ η in y..x, Ax (x, η) * B (η, y)) (Icc y b) x := by
  have hxy_tri := hxy
  rw [mem_triangleIcc] at hxy
  obtain ⟨M_B0, hM_B0⟩ := (isCompact_triangleIcc a b).exists_bound_of_continuousOn hB
  obtain ⟨M_Ax0, hM_Ax0⟩ := (isCompact_triangleIcc a b).exists_bound_of_continuousOn hAx
  obtain ⟨M_B, hM_B_pos, hM_B⟩ : ∃ M_B : ℝ, 0 < M_B ∧ ∀ p ∈ triangleIcc a b, |B p| ≤ M_B :=
    ⟨max M_B0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1),
      fun p hp ↦ (hM_B0 p hp).trans (le_max_left _ 1)⟩
  obtain ⟨M_Ax, hM_Ax_pos, hM_Ax⟩ : ∃ M_Ax : ℝ, 0 < M_Ax ∧ ∀ p ∈ triangleIcc a b, |Ax p| ≤ M_Ax :=
    ⟨max M_Ax0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1),
      fun p hp ↦ (hM_Ax0 p hp).trans (le_max_left _ 1)⟩
  obtain ⟨L₁, hL₁_pos, hL₁⟩ : ∃ L₁ : ℝ, 0 < L₁ ∧ b - a ≤ L₁ :=
    ⟨max (b - a) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), le_max_left _ 1⟩
  have hAx_uc := Metric.uniformContinuousOn_iff.1
    ((isCompact_triangleIcc a b).uniformContinuousOn_of_continuous hAx)
  have hAB_cont : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ A q.1 * B q.2)
      (triangleIcc a b ×ˢ triangleIcc a b) :=
    (hA.comp (continuousOn_fst (s := triangleIcc a b ×ˢ triangleIcc a b)) fun _ hq ↦ hq.1).mul
      (hB.comp (continuousOn_snd (s := triangleIcc a b ×ˢ triangleIcc a b)) fun _ hq ↦ hq.2)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hAx_dist⟩ := hAx_uc (ε / (3 * M_B * L₁)) (by positivity)
  obtain ⟨δ₂, hδ₂, hAB_dist⟩ := Metric.continuousOn_iff.1 hAB_cont ((x, x), (x, y))
    ⟨mem_triangleIcc.2 ⟨hxy.1.trans hxy.2.1, le_rfl, hxy.2.2⟩, hxy_tri⟩ (ε / 3) (by positivity)
  obtain ⟨δ₃, hδ₃, hδ₃_eq⟩ : ∃ δ₃ : ℝ, 0 < δ₃ ∧ M_Ax * M_B * δ₃ = ε / 3 :=
    ⟨ε / (3 * (M_Ax * M_B)), by positivity, by
      rw [mul_comm, ← div_div, div_mul_cancel₀ _ (mul_pos hM_Ax_pos hM_B_pos).ne']⟩
  refine Metric.mem_nhdsWithin_iff.2 ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro t ⟨ht_dist, ht_Icc⟩
  rw [Metric.mem_ball, Real.dist_eq] at ht_dist
  have htx_δ₁ : |t - x| < δ₁ := ht_dist.trans_le (min_le_left _ _)
  have htx_δ₂ : |t - x| < δ₂ := ht_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htx_δ₃ : |t - x| < δ₃ := ht_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h_slice_int : ∀ s ∈ Icc y b, ∀ c d : ℝ, c ∈ Icc y s → d ∈ Icc y s →
      IntervalIntegrable (fun η ↦ A (s, η) * B (η, y)) volume c d := fun s hs c d hc hd ↦
    ContinuousOn.intervalIntegrable
      ((hA.comp ((continuousOn_const (c := s)).prodMk continuousOn_id) fun _ hη ↦
        mem_triangleIcc.2
          ⟨hxy.1.trans (uIcc_subset_Icc hc hd hη).1, (uIcc_subset_Icc hc hd hη).2, hs.2⟩).mul
        (hB.comp (continuousOn_id.prodMk (continuousOn_const (c := y))) fun _ hη ↦
          mem_triangleIcc.2
            ⟨hxy.1, (uIcc_subset_Icc hc hd hη).1, (uIcc_subset_Icc hc hd hη).2.trans hs.2⟩))
  have h_ax_int : ∀ c d : ℝ, c ∈ Icc y x → d ∈ Icc y x →
      IntervalIntegrable (fun η ↦ Ax (x, η) * B (η, y)) volume c d := fun c d hc hd ↦
    ContinuousOn.intervalIntegrable
      ((hAx.comp ((continuousOn_const (c := x)).prodMk continuousOn_id) fun _ hη ↦
        mem_triangleIcc.2
          ⟨hxy.1.trans (uIcc_subset_Icc hc hd hη).1, (uIcc_subset_Icc hc hd hη).2, hxy.2.2⟩).mul
        (hB.comp (continuousOn_id.prodMk (continuousOn_const (c := y))) fun _ hη ↦
          mem_triangleIcc.2
            ⟨hxy.1, (uIcc_subset_Icc hc hd hη).1,
              (uIcc_subset_Icc hc hd hη).2.trans hxy.2.2⟩))
  have h_mvt : ∀ m : ℝ, m ∈ Icc y (min x t) →
      |∫ η in y..m, (A (t, η) - A (x, η) - (t - x) * Ax (x, η)) * B (η, y)| ≤
        (ε / 3) * |t - x| := fun m hm ↦ by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := m)
      (f := fun η ↦ (A (t, η) - A (x, η) - (t - x) * Ax (x, η)) * B (η, y))
      (C := ((ε / (3 * M_B * L₁)) * |t - x|) * M_B) fun η hη ↦ by
        rw [uIoc_of_le hm.1] at hη
        have hη_tri : (η, y) ∈ triangleIcc a b :=
          mem_triangleIcc.2
            ⟨hxy.1, hη.1.le, (hη.2.trans (hm.2.trans (min_le_left _ _))).trans hxy.2.2⟩
        have h_uIcc_sub : uIcc x t ⊆ Icc η b := uIcc_subset_Icc
          ⟨hη.2.trans (hm.2.trans (min_le_left _ _)), hxy.2.2⟩
          ⟨hη.2.trans (hm.2.trans (min_le_right _ _)), ht_Icc.2⟩
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s ↦ A (s, η) - s * Ax (x, η)) (f' := fun s ↦ Ax (s, η) - Ax (x, η))
          (s := uIcc x t) (C := ε / (3 * M_B * L₁))
          (fun s hs ↦ ((hdA (s, η) (mem_triangleIcc.2 ⟨hxy.1.trans hη.1.le, (h_uIcc_sub hs).1,
            (h_uIcc_sub hs).2⟩)).mono h_uIcc_sub).sub
            (((hasDerivAt_id' s).hasDerivWithinAt.mul_const (Ax (x, η))).congr_deriv (one_mul _)))
          (fun s hs ↦ by
            have hds : dist (s, η) (x, η) < δ₁ := by
              simpa [Prod.dist_eq, Real.dist_eq, dist_self] using
                (abs_sub_le_of_mem_uIcc hs).trans_lt htx_δ₁
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            exact (hAx_dist (s, η) (mem_triangleIcc.2 ⟨hxy.1.trans hη.1.le, (h_uIcc_sub hs).1,
                (h_uIcc_sub hs).2⟩)
              (x, η) (mem_triangleIcc.2 ⟨hxy.1.trans hη.1.le,
                hη.2.trans (hm.2.trans (min_le_left _ _)), hxy.2.2⟩)
              hds).le)
          (convex_uIcc x t) left_mem_uIcc right_mem_uIcc
        rw [Real.norm_eq_abs, show (A (t, η) - t * Ax (x, η)) - (A (x, η) - x * Ax (x, η)) =
          A (t, η) - A (x, η) - (t - x) * Ax (x, η) by ring] at hmvt
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hmvt (hM_B (η, y) hη_tri) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs] at h1
    have hlen : |m - y| ≤ L₁ := by
      rw [abs_of_nonneg (sub_nonneg.2 hm.1)]
      exact (sub_le_sub ((hm.2.trans (min_le_left _ _)).trans hxy.2.2) hxy.1).trans hL₁
    exact (h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity))).trans_eq (by
      calc (ε / (3 * M_B * L₁) * |t - x| * M_B) * L₁
          = (((ε / 3) / M_B * M_B) / L₁ * L₁) * |t - x| := by ring
        _ = (ε / 3) * |t - x| := by
            rw [div_mul_cancel₀ _ hM_B_pos.ne', div_mul_cancel₀ _ hL₁_pos.ne'])
  change ‖(∫ η in y..t, A (t, η) * B (η, y)) - (∫ η in y..x, A (x, η) * B (η, y)) -
    (t - x) • (A (x, x) * B (x, y) + ∫ η in y..x, Ax (x, η) * B (η, y))‖ ≤ ε * ‖t - x‖
  rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs]
  have hc : (t - x) * (A (x, x) * B (x, y)) = ∫ _ in x..t, A (x, x) * B (x, y) := by
    simp [smul_eq_mul]; ring
  rcases le_total x t with hxt | htx
  · have h_split : (∫ η in y..t, A (t, η) * B (η, y)) - (∫ η in y..x, A (x, η) * B (η, y)) -
        (t - x) * (A (x, x) * B (x, y) + ∫ η in y..x, Ax (x, η) * B (η, y)) =
        (∫ η in y..x, (A (t, η) - A (x, η) - (t - x) * Ax (x, η)) * B (η, y)) +
          ∫ η in x..t, (A (t, η) * B (η, y) - A (x, x) * B (x, y)) := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (h_slice_int t ht_Icc y x ⟨le_rfl, ht_Icc.1⟩ ⟨hxy.2.1, hxt⟩)
        (h_slice_int t ht_Icc x t ⟨hxy.2.1, hxt⟩ ⟨ht_Icc.1, le_rfl⟩)
      have hsub := intervalIntegral.integral_sub
        (h_slice_int t ht_Icc y x ⟨le_rfl, ht_Icc.1⟩ ⟨hxy.2.1, hxt⟩)
        (h_slice_int x ⟨hxy.2.1, hxy.2.2⟩ y x ⟨le_rfl, hxy.2.1⟩ ⟨hxy.2.1, le_rfl⟩)
      have hsub2 := intervalIntegral.integral_sub
        ((h_slice_int t ht_Icc y x ⟨le_rfl, ht_Icc.1⟩ ⟨hxy.2.1, hxt⟩).sub
          (h_slice_int x ⟨hxy.2.1, hxy.2.2⟩ y x ⟨le_rfl, hxy.2.1⟩ ⟨hxy.2.1, le_rfl⟩))
        ((h_ax_int y x ⟨le_rfl, hxy.2.1⟩ ⟨hxy.2.1, le_rfl⟩).const_mul (t - x))
      have hsub3 := intervalIntegral.integral_sub
        (h_slice_int t ht_Icc x t ⟨hxy.2.1, hxt⟩ ⟨ht_Icc.1, le_rfl⟩)
        (intervalIntegrable_const (c := A (x, x) * B (x, y)))
      have h_lin1 : ∫ η in y..x, (A (t, η) - A (x, η) - (t - x) * Ax (x, η)) * B (η, y) =
          (∫ η in y..x, A (t, η) * B (η, y)) - (∫ η in y..x, A (x, η) * B (η, y)) -
            (t - x) * ∫ η in y..x, Ax (x, η) * B (η, y) := by
        rw [← intervalIntegral.integral_const_mul, ← hsub, ← hsub2]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [← ha, h_lin1, hsub3, mul_add, hc]
      ring
    have hm1 := h_mvt x ⟨hxy.2.1, le_min le_rfl hxt⟩
    have hm2 : |∫ η in x..t, (A (t, η) * B (η, y) - A (x, x) * B (x, y))| ≤ (ε / 3) * |t - x| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := t)
        (f := fun η ↦ A (t, η) * B (η, y) - A (x, x) * B (x, y)) (C := ε / 3) fun η hη ↦ by
          rw [uIoc_of_le hxt] at hη
          have hη_u : η ∈ uIcc x t := uIoc_subset_uIcc (uIoc_of_le hxt ▸ hη)
          have hd : dist ((t, η), (η, y)) ((x, x), (x, y)) < δ₂ := by
            have hηx : |η - x| ≤ |t - x| := abs_sub_le_of_mem_uIcc hη_u
            simpa [Prod.dist_eq, Real.dist_eq, dist_self] using max_lt htx_δ₂ (hηx.trans_lt htx_δ₂)
          exact (hAB_dist ((t, η), (η, y))
            ⟨mem_triangleIcc.2 ⟨hxy.1.trans (hxy.2.1.trans hη.1.le), hη.2, ht_Icc.2⟩,
              mem_triangleIcc.2 ⟨hxy.1, hxy.2.1.trans hη.1.le, hη.2.trans ht_Icc.2⟩⟩ hd).le
      simpa [Real.norm_eq_abs] using h1
    rw [h_split]
    exact ((abs_add_le _ _).trans (add_le_add hm1 hm2)).trans (by nlinarith [abs_nonneg (t - x)])
  · have h_split : (∫ η in y..t, A (t, η) * B (η, y)) - (∫ η in y..x, A (x, η) * B (η, y)) -
        (t - x) * (A (x, x) * B (x, y) + ∫ η in y..x, Ax (x, η) * B (η, y)) =
        ((∫ η in y..t, (A (t, η) - A (x, η) - (t - x) * Ax (x, η)) * B (η, y)) +
          ∫ η in x..t, (A (x, η) * B (η, y) - A (x, x) * B (x, y))) -
          (t - x) * ∫ η in t..x, Ax (x, η) * B (η, y) := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (h_slice_int x ⟨hxy.2.1, hxy.2.2⟩ y t ⟨le_rfl, hxy.2.1⟩ ⟨ht_Icc.1, htx⟩)
        (h_slice_int x ⟨hxy.2.1, hxy.2.2⟩ t x ⟨ht_Icc.1, htx⟩ ⟨hxy.2.1, le_rfl⟩)
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (h_ax_int y t ⟨le_rfl, hxy.2.1⟩ ⟨ht_Icc.1, htx⟩)
        (h_ax_int t x ⟨ht_Icc.1, htx⟩ ⟨hxy.2.1, le_rfl⟩)
      have hsub := intervalIntegral.integral_sub
        (h_slice_int t ht_Icc y t ⟨le_rfl, ht_Icc.1⟩ ⟨ht_Icc.1, le_rfl⟩)
        (h_slice_int x ⟨hxy.2.1, hxy.2.2⟩ y t ⟨le_rfl, hxy.2.1⟩ ⟨ht_Icc.1, htx⟩)
      have hsub2 := intervalIntegral.integral_sub
        ((h_slice_int t ht_Icc y t ⟨le_rfl, ht_Icc.1⟩ ⟨ht_Icc.1, le_rfl⟩).sub
          (h_slice_int x ⟨hxy.2.1, hxy.2.2⟩ y t ⟨le_rfl, hxy.2.1⟩ ⟨ht_Icc.1, htx⟩))
        ((h_ax_int y t ⟨le_rfl, hxy.2.1⟩ ⟨ht_Icc.1, htx⟩).const_mul (t - x))
      have hsub3 := intervalIntegral.integral_sub
        (h_slice_int x ⟨hxy.2.1, hxy.2.2⟩ x t ⟨hxy.2.1, le_rfl⟩ ⟨ht_Icc.1, htx⟩)
        (intervalIntegrable_const (c := A (x, x) * B (x, y)))
      have h_lin1 : ∫ η in y..t, (A (t, η) - A (x, η) - (t - x) * Ax (x, η)) * B (η, y) =
          (∫ η in y..t, A (t, η) * B (η, y)) - (∫ η in y..t, A (x, η) * B (η, y)) -
            (t - x) * ∫ η in y..t, Ax (x, η) * B (η, y) := by
        rw [← intervalIntegral.integral_const_mul, ← hsub, ← hsub2]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [h_lin1, hsub3, mul_add, hc, ← ha1, ← ha2, intervalIntegral.integral_symm x t]
      ring
    have hm1 := h_mvt t ⟨ht_Icc.1, le_min htx le_rfl⟩
    have hm2 : |∫ η in x..t, (A (x, η) * B (η, y) - A (x, x) * B (x, y))| ≤ (ε / 3) * |t - x| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := t)
        (f := fun η ↦ A (x, η) * B (η, y) - A (x, x) * B (x, y)) (C := ε / 3) fun η hη ↦ by
          rw [uIoc_of_ge htx] at hη
          have hη_u : η ∈ uIcc x t := uIoc_subset_uIcc (uIoc_of_ge htx ▸ hη)
          have hd : dist ((x, η), (η, y)) ((x, x), (x, y)) < δ₂ := by
            have hηx : |η - x| ≤ |t - x| := abs_sub_le_of_mem_uIcc hη_u
            simpa [Prod.dist_eq, Real.dist_eq, dist_self] using hηx.trans_lt htx_δ₂
          exact (hAB_dist ((x, η), (η, y))
            ⟨mem_triangleIcc.2 ⟨hxy.1.trans (ht_Icc.1.trans hη.1.le), hη.2, hxy.2.2⟩,
              mem_triangleIcc.2 ⟨hxy.1, ht_Icc.1.trans hη.1.le, hη.2.trans hxy.2.2⟩⟩ hd).le
      simpa [Real.norm_eq_abs] using h1
    have hm3 : |(t - x) * ∫ η in t..x, Ax (x, η) * B (η, y)| ≤ (ε / 3) * |t - x| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := x)
        (f := fun η ↦ Ax (x, η) * B (η, y)) (C := M_Ax * M_B) fun η hη ↦ by
          rw [uIoc_of_le htx] at hη
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul
            (hM_Ax _ (mem_triangleIcc.2 ⟨hxy.1.trans (ht_Icc.1.trans hη.1.le), hη.2, hxy.2.2⟩))
            (hM_B _ (mem_triangleIcc.2 ⟨hxy.1, ht_Icc.1.trans hη.1.le, hη.2.trans hxy.2.2⟩))
            (abs_nonneg _) hM_Ax_pos.le
      rw [Real.norm_eq_abs, abs_sub_comm x t] at h1
      rw [abs_mul, mul_comm |t - x|]
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (t - x))
      have h3 : (M_Ax * M_B * |t - x|) * |t - x| ≤ (M_Ax * M_B * δ₃) * |t - x| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htx_δ₃.le (mul_pos hM_Ax_pos hM_B_pos).le) (abs_nonneg _)
      exact (h2.trans h3).trans_eq (by rw [hδ₃_eq])
    rw [h_split, sub_eq_add_neg]
    exact (((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_neg _).le)).trans
      (add_le_add (add_le_add hm1 hm2) hm3)).trans_eq (by ring)

private lemma hasDerivWithinAt_triangleIntegral_left {a b : ℝ} {A B By : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (triangleIcc a b))
    (hB : ContinuousOn B (triangleIcc a b))
    (hBy : ContinuousOn By (triangleIcc a b))
    (hdB : ∀ p ∈ triangleIcc a b,
      HasDerivWithinAt (fun s ↦ B (p.1, s)) (By p) (Icc a p.1) p.2)
    {x y : ℝ} (hxy : (x, y) ∈ triangleIcc a b) :
    HasDerivWithinAt (fun s ↦ ∫ η in s..x, A (x, η) * B (η, s))
      (-(A (x, y) * B (y, y)) + ∫ η in y..x, A (x, η) * By (η, y)) (Icc a x) y := by
  let A' : ℝ × ℝ → ℝ := fun p ↦ B (-p.2, -p.1)
  let Ax' : ℝ × ℝ → ℝ := fun p ↦ -By (-p.2, -p.1)
  let B' : ℝ × ℝ → ℝ := fun p ↦ A (-p.2, -p.1)
  have hmap : ∀ p ∈ triangleIcc (-b) (-a), (-p.2, -p.1) ∈ triangleIcc a b := by
    intro ⟨s, t⟩ hp
    have hst := mem_triangleIcc.1 hp
    exact mem_triangleIcc.2 ⟨by linarith, by linarith, by linarith⟩
  have hA' : ContinuousOn A' (triangleIcc (-b) (-a)) :=
    hB.comp (continuous_snd.neg.prodMk continuous_fst.neg).continuousOn hmap
  have hAx' : ContinuousOn Ax' (triangleIcc (-b) (-a)) :=
    (hBy.comp (continuous_snd.neg.prodMk continuous_fst.neg).continuousOn hmap).neg
  have hB' : ContinuousOn B' (triangleIcc (-b) (-a)) :=
    hA.comp (continuous_snd.neg.prodMk continuous_fst.neg).continuousOn hmap
  have hdA' : ∀ p ∈ triangleIcc (-b) (-a),
      HasDerivWithinAt (fun t ↦ A' (t, p.2)) (Ax' p) (Icc p.2 (-a)) p.1 := by
    intro ⟨s, t⟩ hp
    have hcomp := (hdB (-t, -s) (hmap (s, t) hp)).comp s (hasDerivWithinAt_id s _).neg
      fun (τ : ℝ) (hτ : τ ∈ Icc t (-a)) ↦
        show -τ ∈ Icc a (-t, -s).1 from ⟨le_neg.2 hτ.2, neg_le_neg hτ.1⟩
    exact hcomp.congr_deriv (by simp [Ax'])
  have hneg_xy : (-y, -x) ∈ triangleIcc (-b) (-a) := by
    rw [mem_triangleIcc] at hxy ⊢
    exact ⟨by linarith [hxy.2.2], by linarith [hxy.2.1], by linarith [hxy.1]⟩
  have hc := (hasDerivWithinAt_triangleIntegral_right hA' hAx' hdA' hB' hneg_xy).comp y
    (hasDerivWithinAt_id y _).neg
    fun (s : ℝ) (hs : s ∈ Icc a x) ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have heq_fun : (fun s ↦ ∫ ξ in (-x)..(-s), A' (-s, ξ) * B' (ξ, -x)) =
      fun s ↦ ∫ η in s..x, A (x, η) * B (η, s) := by
    ext s
    have hcomp := intervalIntegral.integral_comp_neg (a := -x) (b := -s)
      (f := fun η ↦ A (x, η) * B (η, s))
    simp only [neg_neg] at hcomp
    simpa [A', B', mul_comm] using hcomp
  have hval : -(A' (-y, -y) * B' (-y, -x) + ∫ ξ in (-x)..(-y), Ax' (-y, ξ) * B' (ξ, -x)) =
      -(A (x, y) * B (y, y)) + ∫ η in y..x, A (x, η) * By (η, y) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -x) (b := -y)
      (f := fun η ↦ -(A (x, η) * By (η, y)))
    simp only [neg_neg] at hcomp
    have heq2 : (∫ ξ in (-x)..(-y), Ax' (-y, ξ) * B' (ξ, -x)) =
        ∫ ξ in (-x)..(-y), -(A (x, -ξ) * By (-ξ, y)) :=
      intervalIntegral.integral_congr fun ξ _ ↦ by simp [Ax', B', mul_comm]
    rw [heq2, hcomp, intervalIntegral.integral_neg]
    simp [A', B', mul_comm]; ring
  rw [← hval]
  simpa only [Function.comp_def, heq_fun, mul_neg, mul_one] using hc

private lemma hasFDerivWithinAt_triangleIcc_of_partials {a b : ℝ} {F Fx Fy : ℝ × ℝ → ℝ}
    (hFx : ContinuousOn Fx (triangleIcc a b))
    (hFy : ContinuousOn Fy (triangleIcc a b))
    (hd1 : ∀ p ∈ triangleIcc a b,
      HasDerivWithinAt (fun t ↦ F (t, p.2)) (Fx p) (Icc p.2 b) p.1)
    (hd2 : ∀ p ∈ triangleIcc a b,
      HasDerivWithinAt (fun s ↦ F (p.1, s)) (Fy p) (Icc a p.1) p.2)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ triangleIcc a b) :
    HasFDerivWithinAt F
      (Fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Fy p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (triangleIcc a b) p₀ := by
  rcases p₀ with ⟨x₀, y₀⟩
  have hp₀_tri := hp₀
  rw [mem_triangleIcc] at hp₀
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hFx_d⟩ :=
    Metric.continuousOn_iff.1 hFx (x₀, y₀) hp₀_tri (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hFy_d⟩ :=
    Metric.continuousOn_iff.1 hFy (x₀, y₀) hp₀_tri (ε / 2) (half_pos hε)
  refine Metric.mem_nhdsWithin_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨x, y⟩ ⟨hp_dist, hxy⟩
  change ‖F (x, y) - F (x₀, y₀) -
    (Fx (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Fy (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((x, y) - (x₀, y₀))‖ ≤ ε * ‖(x, y) - (x₀, y₀)‖
  rw [mem_triangleIcc] at hxy
  rw [Metric.mem_ball] at hp_dist
  have hnorm_p : ‖(x, y) - (x₀, y₀)‖ < min δ₁ δ₂ := by simpa [dist_eq_norm] using hp_dist
  have hL : (Fx (x₀, y₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Fy (x₀, y₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((x, y) - (x₀, y₀)) =
      Fx (x₀, y₀) * (x - x₀) + Fy (x₀, y₀) * (y - y₀) := by simp [smul_eq_mul]
  rw [Real.norm_eq_abs, hL]
  have hmvt_x : ∀ y' ∈ Icc a b, y' ≤ x₀ → y' ≤ x → |y' - y₀| ≤ |y - y₀| →
      |F (x, y') - F (x₀, y') - Fx (x₀, y₀) * (x - x₀)| ≤ (ε / 2) * |x - x₀| := by
    intro y' hy' hy'x₀ hy'x hy'₀
    have hsub : uIcc x₀ x ⊆ Icc y' b := uIcc_subset_Icc ⟨hy'x₀, hp₀.2.2⟩ ⟨hy'x, hxy.2.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ F (t, y') - Fx (x₀, y₀) * t) (f' := fun t ↦ Fx (t, y') - Fx (x₀, y₀))
      (s := uIcc x₀ x) (C := ε / 2)
      (fun t ht ↦ ((hd1 (t, y') (mem_triangleIcc.2 ⟨hy'.1, (hsub ht).1, (hsub ht).2⟩)).mono
        hsub).sub
        (((hasDerivAt_id' t).hasDerivWithinAt.const_mul (Fx (x₀, y₀))).congr_deriv (mul_one _)))
      (fun t ht ↦ by
        have hn : ‖(x, y) - (x₀, y₀)‖ < δ₁ := hnorm_p.trans_le (min_le_left _ _)
        rw [Prod.norm_def] at hn
        have hd : dist (t, y') (x₀, y₀) < δ₁ := by
          simpa [Prod.dist_eq, Real.dist_eq] using max_lt
            ((abs_sub_le_of_mem_uIcc ht).trans_lt ((le_max_left _ _).trans_lt hn))
            (hy'₀.trans_lt ((le_max_right _ _).trans_lt hn))
        simpa [Real.norm_eq_abs, Real.dist_eq] using
          (hFx_d (t, y') (mem_triangleIcc.2 ⟨hy'.1, (hsub ht).1, (hsub ht).2⟩) hd).le)
      (convex_uIcc x₀ x) left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, show (F (x, y') - Fx (x₀, y₀) * x) - (F (x₀, y') - Fx (x₀, y₀) * x₀) =
      F (x, y') - F (x₀, y') - Fx (x₀, y₀) * (x - x₀) by ring] using hmvt
  have hmvt_y : ∀ x' ∈ Icc a b, y₀ ≤ x' → y ≤ x' → |x' - x₀| ≤ |x - x₀| →
      |F (x', y) - F (x', y₀) - Fy (x₀, y₀) * (y - y₀)| ≤ (ε / 2) * |y - y₀| := by
    intro x' hx' hy₀x' hyx' hx'₀
    have hsub : uIcc y₀ y ⊆ Icc a x' := uIcc_subset_Icc ⟨hp₀.1, hy₀x'⟩ ⟨hxy.1, hyx'⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ F (x', s) - Fy (x₀, y₀) * s) (f' := fun s ↦ Fy (x', s) - Fy (x₀, y₀))
      (s := uIcc y₀ y) (C := ε / 2)
      (fun s hs ↦ ((hd2 (x', s) (mem_triangleIcc.2 ⟨(hsub hs).1, (hsub hs).2, hx'.2⟩)).mono
        hsub).sub
        (((hasDerivAt_id' s).hasDerivWithinAt.const_mul (Fy (x₀, y₀))).congr_deriv (mul_one _)))
      (fun s hs ↦ by
        have hn : ‖(x, y) - (x₀, y₀)‖ < δ₂ := hnorm_p.trans_le (min_le_right _ _)
        rw [Prod.norm_def] at hn
        have hd : dist (x', s) (x₀, y₀) < δ₂ := by
          simpa [Prod.dist_eq, Real.dist_eq] using max_lt
            (hx'₀.trans_lt ((le_max_left _ _).trans_lt hn))
            ((abs_sub_le_of_mem_uIcc hs).trans_lt ((le_max_right _ _).trans_lt hn))
        simpa [Real.norm_eq_abs, Real.dist_eq] using
          (hFy_d (x', s) (mem_triangleIcc.2 ⟨(hsub hs).1, (hsub hs).2, hx'.2⟩) hd).le)
      (convex_uIcc y₀ y) left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs, show (F (x', y) - Fy (x₀, y₀) * y) - (F (x', y₀) - Fy (x₀, y₀) * y₀) =
      F (x', y) - F (x', y₀) - Fy (x₀, y₀) * (y - y₀) by ring] using hmvt
  have hxy_norm : |x - x₀| ≤ ‖(x, y) - (x₀, y₀)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hyy_norm : |y - y₀| ≤ ‖(x, y) - (x₀, y₀)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  by_cases hy₀x : y₀ ≤ x
  · have h1 := hmvt_x y₀ ⟨hp₀.1, hp₀.2.1.trans hp₀.2.2⟩ hp₀.2.1 hy₀x (by simp)
    have h2 := hmvt_y x ⟨hxy.1.trans hxy.2.1, hxy.2.2⟩ hy₀x hxy.2.1 le_rfl
    have hsplit : F (x, y) - F (x₀, y₀) - (Fx (x₀, y₀) * (x - x₀) + Fy (x₀, y₀) * (y - y₀)) =
        (F (x, y₀) - F (x₀, y₀) - Fx (x₀, y₀) * (x - x₀)) +
        (F (x, y) - F (x, y₀) - Fy (x₀, y₀) * (y - y₀)) := by ring
    rw [hsplit]
    calc |(F (x, y₀) - F (x₀, y₀) - Fx (x₀, y₀) * (x - x₀)) +
            (F (x, y) - F (x, y₀) - Fy (x₀, y₀) * (y - y₀))|
        ≤ (ε / 2) * |x - x₀| + (ε / 2) * |y - y₀| := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (ε / 2) * ‖(x, y) - (x₀, y₀)‖ + (ε / 2) * ‖(x, y) - (x₀, y₀)‖ := by gcongr
      _ = ε * ‖(x, y) - (x₀, y₀)‖ := by ring
  · have hyx₀ : y ≤ x₀ := by linarith [hxy.2.1]
    have h1 := hmvt_y x₀ ⟨hp₀.1.trans hp₀.2.1, hp₀.2.2⟩ hp₀.2.1 hyx₀ (by simp)
    have h2 := hmvt_x y ⟨hxy.1, hxy.2.1.trans hxy.2.2⟩ hyx₀ hxy.2.1 le_rfl
    have hsplit : F (x, y) - F (x₀, y₀) - (Fx (x₀, y₀) * (x - x₀) + Fy (x₀, y₀) * (y - y₀)) =
        (F (x₀, y) - F (x₀, y₀) - Fy (x₀, y₀) * (y - y₀)) +
        (F (x, y) - F (x₀, y) - Fx (x₀, y₀) * (x - x₀)) := by ring
    rw [hsplit]
    calc |(F (x₀, y) - F (x₀, y₀) - Fy (x₀, y₀) * (y - y₀)) +
            (F (x, y) - F (x₀, y) - Fx (x₀, y₀) * (x - x₀))|
        ≤ (ε / 2) * |y - y₀| + (ε / 2) * |x - x₀| := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (ε / 2) * ‖(x, y) - (x₀, y₀)‖ + (ε / 2) * ‖(x, y) - (x₀, y₀)‖ := by gcongr
      _ = ε * ‖(x, y) - (x₀, y₀)‖ := by ring

private lemma hasDerivWithinAt_fst_of_contDiffOn {a b : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (triangleIcc a b)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc a b) :
    HasDerivWithinAt (fun t ↦ F (t, p.2))
      (fderivWithin ℝ F (triangleIcc a b) p (1, 0)) (Icc p.2 b) p.1 :=
  (hF.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.1
    ((hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ p.2))
    fun (t : ℝ) (ht : t ∈ Icc p.2 b) ↦ mem_triangleIcc.2 ⟨(mem_triangleIcc.1 hp).1, ht.1, ht.2⟩

private lemma hasDerivWithinAt_snd_of_contDiffOn {a b : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (triangleIcc a b)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc a b) :
    HasDerivWithinAt (fun s ↦ F (p.1, s))
      (fderivWithin ℝ F (triangleIcc a b) p (0, 1)) (Icc a p.1) p.2 :=
  (hF.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
    ((hasDerivWithinAt_const p.2 _ p.1).prodMk (hasDerivWithinAt_id p.2 _))
    fun (s : ℝ) (hs : s ∈ Icc a p.1) ↦
      mem_triangleIcc.2 ⟨hs.1, hs.2, (mem_triangleIcc.1 hp).2.2⟩

private lemma continuousOn_fderivWithin_eval {a b : ℝ} (hab : a < b) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (triangleIcc a b)) (v : ℝ × ℝ) :
    ContinuousOn (fun p ↦ fderivWithin ℝ F (triangleIcc a b) p v) (triangleIcc a b) :=
  (hF.continuousOn_fderivWithin (uniqueDiffOn_triangleIcc hab) le_rfl).clm_apply continuousOn_const

private lemma contDiffOn_one_triangleIntegral {a b : ℝ} (hab : a < b) {A B : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ 1 A (triangleIcc a b)) (hB : ContDiffOn ℝ 1 B (triangleIcc a b)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ∫ η in p.2..p.1, A (p.1, η) * B (η, p.2))
      (triangleIcc a b) := by
  let T : ℝ × ℝ → ℝ := fun p ↦ ∫ η in p.2..p.1, A (p.1, η) * B (η, p.2)
  let Ax : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ A (triangleIcc a b) p (1, 0)
  let By : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ B (triangleIcc a b) p (0, 1)
  let Tx : ℝ × ℝ → ℝ := fun p ↦ A (p.1, p.1) * B p + ∫ η in p.2..p.1, Ax (p.1, η) * B (η, p.2)
  let Ty : ℝ × ℝ → ℝ := fun p ↦ -(A p * B (p.2, p.2)) + ∫ η in p.2..p.1, A (p.1, η) * By (η, p.2)
  have hAx := continuousOn_fderivWithin_eval hab hA (1, 0)
  have hBy := continuousOn_fderivWithin_eval hab hB (0, 1)
  have hTx : ContinuousOn Tx (triangleIcc a b) :=
    ((hA.continuousOn.comp (continuous_fst.prodMk continuous_fst).continuousOn
      fun _ hp ↦ mem_triangleIcc.2
        ⟨(mem_triangleIcc.1 hp).1.trans (mem_triangleIcc.1 hp).2.1, le_rfl,
          (mem_triangleIcc.1 hp).2.2⟩).mul
      hB.continuousOn).add (continuousOn_triangleIntegral hAx hB.continuousOn)
  have hTy : ContinuousOn Ty (triangleIcc a b) :=
    ((hA.continuousOn.mul (hB.continuousOn.comp (continuous_snd.prodMk continuous_snd).continuousOn
      fun _ hp ↦ mem_triangleIcc.2
        ⟨(mem_triangleIcc.1 hp).1, le_rfl,
          (mem_triangleIcc.1 hp).2.1.trans (mem_triangleIcc.1 hp).2.2⟩)).neg).add
      (continuousOn_triangleIntegral hA.continuousOn hBy)
  have hfd : ∀ p ∈ triangleIcc a b, HasFDerivWithinAt T
      (Tx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Ty p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (triangleIcc a b) p := fun p hp ↦
    hasFDerivWithinAt_triangleIcc_of_partials hTx hTy
      (fun q hq ↦ hasDerivWithinAt_triangleIntegral_right hA.continuousOn hAx
        (fun r hr ↦ hasDerivWithinAt_fst_of_contDiffOn hA hr) hB.continuousOn hq)
      (fun q hq ↦ hasDerivWithinAt_triangleIntegral_left hA.continuousOn hB.continuousOn hBy
        (fun r hr ↦ hasDerivWithinAt_snd_of_contDiffOn hB hr) hq) hp
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num]
  refine contDiffOn_succ_of_fderivWithin (fun p hp ↦ (hfd p hp).differentiableWithinAt)
    (fun h ↦ by simp at h) ?_
  rw [contDiffOn_zero]
  refine ((hTx.smul (continuousOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
    (hTy.smul (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr fun p hp ↦ ?_
  rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply']
  exact (hfd p hp).fderivWithin (uniqueDiffOn_triangleIcc hab p hp)

private lemma continuousOn_scalarVolterraResolvent_partials {k : ℝ → ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b)) :
    ContinuousOn (fun q : ℝ × ℝ ↦
        fderivWithin ℝ k.uncurry (triangleIcc a b) q (1, 0) +
          k q.1 q.1 * scalarVolterraResolvent k q.1 q.2 +
          ∫ η in q.2..q.1,
            fderivWithin ℝ k.uncurry (triangleIcc a b) (q.1, η) (1, 0) *
              scalarVolterraResolvent k η q.2) (triangleIcc a b) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦
        fderivWithin ℝ k.uncurry (triangleIcc a b) q (0, 1) -
          scalarVolterraResolvent k q.1 q.2 * k q.2 q.2 +
          ∫ η in q.2..q.1,
            scalarVolterraResolvent k q.1 η *
              fderivWithin ℝ k.uncurry (triangleIcc a b) (η, q.2) (0, 1)) (triangleIcc a b) := by
  have hl := continuousOn_scalarVolterraResolvent hk.continuousOn
  have hkx := continuousOn_fderivWithin_eval hab hk (1, 0)
  have hky := continuousOn_fderivWithin_eval hab hk (0, 1)
  refine ⟨?_, ?_⟩
  · exact ((hkx.add ((hk.continuousOn.comp (continuous_fst.prodMk continuous_fst).continuousOn
      fun _ hq ↦ mem_triangleIcc.2
        ⟨(mem_triangleIcc.1 hq).1.trans (mem_triangleIcc.1 hq).2.1, le_rfl,
          (mem_triangleIcc.1 hq).2.2⟩).mul hl)).add
      (continuousOn_triangleIntegral hkx hl))
  · exact ((hky.sub (hl.mul (hk.continuousOn.comp
      (continuous_snd.prodMk continuous_snd).continuousOn
      fun _ hq ↦ mem_triangleIcc.2
        ⟨(mem_triangleIcc.1 hq).1, le_rfl,
          (mem_triangleIcc.1 hq).2.1.trans (mem_triangleIcc.1 hq).2.2⟩))).add
      (continuousOn_triangleIntegral hl hky))

/-- Fréchet derivative within `triangleIcc a b` of `scalarVolterraResolvent k` when `k` is `C¹`
on `triangleIcc a b` (`a < b`). -/
theorem hasFDerivWithinAt_scalarVolterraResolvent {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b)) {p : ℝ × ℝ} (hp : p ∈ triangleIcc a b) :
    HasFDerivWithinAt (scalarVolterraResolvent k).uncurry
      ((fderivWithin ℝ k.uncurry (triangleIcc a b) p (1, 0) +
          k p.1 p.1 * scalarVolterraResolvent k p.1 p.2 +
          ∫ η in p.2..p.1,
            fderivWithin ℝ k.uncurry (triangleIcc a b) (p.1, η) (1, 0) *
              scalarVolterraResolvent k η p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (fderivWithin ℝ k.uncurry (triangleIcc a b) p (0, 1) -
          scalarVolterraResolvent k p.1 p.2 * k p.2 p.2 +
          ∫ η in p.2..p.1,
            scalarVolterraResolvent k p.1 η *
              fderivWithin ℝ k.uncurry (triangleIcc a b) (η, p.2) (0, 1)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (triangleIcc a b) p := by
  have hl := continuousOn_scalarVolterraResolvent hk.continuousOn
  have hkx := continuousOn_fderivWithin_eval hab hk (1, 0)
  have hky := continuousOn_fderivWithin_eval hab hk (0, 1)
  obtain ⟨hlx, hly⟩ := continuousOn_scalarVolterraResolvent_partials hab hk
  refine hasFDerivWithinAt_triangleIcc_of_partials hlx hly (fun q hq ↦ ?_) (fun q hq ↦ ?_) hp
  · have hq_tri := mem_triangleIcc.1 hq
    have hk1 := hasDerivWithinAt_fst_of_contDiffOn hk hq
    have hi1 := hasDerivWithinAt_triangleIntegral_right hk.continuousOn hkx
      (fun r hr ↦ hasDerivWithinAt_fst_of_contDiffOn hk hr) hl hq
    have heq : EqOn (fun t ↦ scalarVolterraResolvent k t q.2)
        (fun t ↦ k t q.2 + ∫ η in q.2..t, k t η * scalarVolterraResolvent k η q.2)
        (Icc q.2 b) := fun t ht ↦
      (eq_add_of_sub_eq (scalarVolterraResolvent_sub_eq_right hk.continuousOn
        (x := t) (y := q.2) (mem_triangleIcc.2 ⟨hq_tri.1, ht.1, ht.2⟩))).trans (add_comm _ _)
    have hsum := (hk1.add hi1).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq)
      (heq ⟨hq_tri.2.1, hq_tri.2.2⟩)
    rw [← add_assoc] at hsum; exact hsum
  · have hq_tri := mem_triangleIcc.1 hq
    have hk2 := hasDerivWithinAt_snd_of_contDiffOn hk hq
    have hi2 := hasDerivWithinAt_triangleIntegral_left hl hk.continuousOn hky
      (fun r hr ↦ hasDerivWithinAt_snd_of_contDiffOn hk hr) hq
    have heq : EqOn (fun s ↦ scalarVolterraResolvent k q.1 s)
        (fun s ↦ k q.1 s + ∫ η in s..q.1, scalarVolterraResolvent k q.1 η * k η s)
        (Icc a q.1) := fun s hs ↦
      (eq_add_of_sub_eq (scalarVolterraResolvent_sub_eq_left hk.continuousOn
        (x := q.1) (y := s) (mem_triangleIcc.2 ⟨hs.1, hs.2, hq_tri.2.2⟩))).trans (add_comm _ _)
    have hsum := (hk2.add hi2).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq)
      (heq ⟨hq_tri.1, hq_tri.2.1⟩)
    rw [← add_assoc, ← sub_eq_add_neg] at hsum; exact hsum

/-- `C^1` regularity propagation: if `a < b` and `k` is `C^1` on `triangleIcc a b`, then
`scalarVolterraResolvent k` is `C^1` on `triangleIcc a b`. -/
theorem contDiffOn_one_scalarVolterraResolvent {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b)) :
    ContDiffOn ℝ 1 (scalarVolterraResolvent k).uncurry (triangleIcc a b) := by
  obtain ⟨hlx, hly⟩ := continuousOn_scalarVolterraResolvent_partials hab hk
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num]
  refine contDiffOn_succ_of_fderivWithin
    (fun p hp ↦ (hasFDerivWithinAt_scalarVolterraResolvent hab hk hp).differentiableWithinAt)
    (fun h ↦ by simp at h) ?_
  rw [contDiffOn_zero]
  refine ((hlx.smul (continuousOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
    (hly.smul (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr fun p hp ↦ ?_
  rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply']
  exact (hasFDerivWithinAt_scalarVolterraResolvent hab hk hp).fderivWithin
    (uniqueDiffOn_triangleIcc hab p hp)

/-- Explicit first partial derivative formula for `scalarVolterraResolvent k` along `(1, 0)` on
`triangleIcc a b` (`a < b`). -/
theorem fderivWithin_scalarVolterraResolvent_fst {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b)) {x y : ℝ}
    (hxy : (x, y) ∈ triangleIcc a b) :
    fderivWithin ℝ (scalarVolterraResolvent k).uncurry (triangleIcc a b) (x, y) (1, 0) =
      fderivWithin ℝ k.uncurry (triangleIcc a b) (x, y) (1, 0) +
        k x x * scalarVolterraResolvent k x y +
        ∫ η in y..x,
          fderivWithin ℝ k.uncurry (triangleIcc a b) (x, η) (1, 0) *
            scalarVolterraResolvent k η y := by
  have hfd := (hasFDerivWithinAt_scalarVolterraResolvent hab hk hxy).fderivWithin
    (uniqueDiffOn_triangleIcc hab (x, y) hxy)
  rw [hfd]
  simp [smul_eq_mul]

/-- Explicit second partial derivative formula for `scalarVolterraResolvent k` along `(0, 1)` on
`triangleIcc a b` (`a < b`). -/
theorem fderivWithin_scalarVolterraResolvent_snd {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b)) {x y : ℝ}
    (hxy : (x, y) ∈ triangleIcc a b) :
    fderivWithin ℝ (scalarVolterraResolvent k).uncurry (triangleIcc a b) (x, y) (0, 1) =
      fderivWithin ℝ k.uncurry (triangleIcc a b) (x, y) (0, 1) -
        scalarVolterraResolvent k x y * k y y +
        ∫ η in y..x,
          scalarVolterraResolvent k x η *
            fderivWithin ℝ k.uncurry (triangleIcc a b) (η, y) (0, 1) := by
  have hfd := (hasFDerivWithinAt_scalarVolterraResolvent hab hk hxy).fderivWithin
    (uniqueDiffOn_triangleIcc hab (x, y) hxy)
  rw [hfd]
  simp [smul_eq_mul]

/-- `C^2` regularity propagation: if `a < b` and `k` is `C^2` on `triangleIcc a b`, then
`scalarVolterraResolvent k` is `C^2` on `triangleIcc a b`. -/
theorem contDiffOn_two_scalarVolterraResolvent {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 2 k.uncurry (triangleIcc a b)) :
    ContDiffOn ℝ 2 (scalarVolterraResolvent k).uncurry (triangleIcc a b) := by
  have hk1 : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b) := hk.of_le one_le_two
  have hl1 : ContDiffOn ℝ 1 (scalarVolterraResolvent k).uncurry (triangleIcc a b) :=
    contDiffOn_one_scalarVolterraResolvent hab hk1
  have hk_fd : ContDiffOn ℝ 1 (fderivWithin ℝ k.uncurry (triangleIcc a b)) (triangleIcc a b) :=
    hk.fderivWithin (uniqueDiffOn_triangleIcc hab) (by norm_num)
  have hkx : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (1, 0))
      (triangleIcc a b) := hk_fd.clm_apply contDiffOn_const
  have hky : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderivWithin ℝ k.uncurry (triangleIcc a b) p (0, 1))
      (triangleIcc a b) := hk_fd.clm_apply contDiffOn_const
  have hkxx : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ k p.1 p.1) (triangleIcc a b) :=
    hk1.comp (contDiffOn_fst.prodMk contDiffOn_fst) fun _ hp ↦
      mem_triangleIcc.2 ⟨(mem_triangleIcc.1 hp).1.trans (mem_triangleIcc.1 hp).2.1, le_rfl,
        (mem_triangleIcc.1 hp).2.2⟩
  have hkyy : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ k p.2 p.2) (triangleIcc a b) :=
    hk1.comp (contDiffOn_snd.prodMk contDiffOn_snd) fun _ hp ↦
      mem_triangleIcc.2 ⟨(mem_triangleIcc.1 hp).1, le_rfl,
        (mem_triangleIcc.1 hp).2.1.trans (mem_triangleIcc.1 hp).2.2⟩
  have hlx : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      fderivWithin ℝ (scalarVolterraResolvent k).uncurry (triangleIcc a b) p (1, 0))
      (triangleIcc a b) :=
    (ContDiffOn.add (ContDiffOn.add hkx (hkxx.mul hl1))
      (contDiffOn_one_triangleIntegral hab hkx hl1)).congr fun p hp ↦
      fderivWithin_scalarVolterraResolvent_fst hab hk1 hp
  have hly : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      fderivWithin ℝ (scalarVolterraResolvent k).uncurry (triangleIcc a b) p (0, 1))
      (triangleIcc a b) :=
    (ContDiffOn.add (ContDiffOn.sub hky (hl1.mul hkyy))
      (contDiffOn_one_triangleIntegral hab hl1 hky)).congr fun p hp ↦
      fderivWithin_scalarVolterraResolvent_snd hab hk1 hp
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num]
  refine contDiffOn_succ_of_fderivWithin (hl1.differentiableOn one_ne_zero)
    (fun h ↦ by simp at h) ?_
  refine ((hlx.smul (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
    (hly.smul (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr fun p hp ↦ ?_
  rw [Pi.smul_apply', Pi.smul_apply',
    fderivWithin_scalarVolterraResolvent_fst hab hk1 hp,
    fderivWithin_scalarVolterraResolvent_snd hab hk1 hp]
  exact (hasFDerivWithinAt_scalarVolterraResolvent hab hk1 hp).fderivWithin
    (uniqueDiffOn_triangleIcc hab p hp)

end ResolventRegularity

/-! ### 2. `C^1([a, b])` Regularity Preservation by Triangular Volterra Operators -/

section OperatorRegularity

private lemma contDiffOn_one_of_hasDerivWithinAt {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) :
    ContDiffOn ℝ 1 f (Icc a b) := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  refine ⟨fun x hx ↦ (hd x hx).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact hf'.congr fun x hx ↦ (hd x hx).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Explicit `HasDerivWithinAt` formula for `volterraLowerIntegral k a u` on `[a, b]` (`a < b`)
when `k ∈ C¹(triangleIcc a b)` and `u ∈ C([a, b])`. -/
theorem hasDerivWithinAt_volterraLowerIntegral {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (volterraLowerIntegral k a u)
      (k x x * u x +
        ∫ y in a..x, fderivWithin ℝ k.uncurry (triangleIcc a b) (x, y) (1, 0) * u y)
      (Icc a b) x := by
  have hB : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1) (triangleIcc a b) :=
    hu.comp continuousOn_fst fun _ hq ↦
      ⟨(mem_triangleIcc.1 hq).1.trans (mem_triangleIcc.1 hq).2.1, (mem_triangleIcc.1 hq).2.2⟩
  have hkx := continuousOn_fderivWithin_eval hab hk (1, 0)
  have hd := hasDerivWithinAt_triangleIntegral_right hk.continuousOn hkx
    (fun r hr ↦ hasDerivWithinAt_fst_of_contDiffOn hk hr) hB
    (mem_triangleIcc.2 ⟨le_rfl, hx.1, hx.2⟩)
  dsimp only [Function.uncurry] at hd
  exact hd.congr (fun s _ ↦ volterraLowerIntegral_apply k a u s)
    (volterraLowerIntegral_apply k a u x)

private lemma continuousOn_volterraLowerIntegral_deriv {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun x ↦ k x x * u x +
      ∫ y in a..x, fderivWithin ℝ k.uncurry (triangleIcc a b) (x, y) (1, 0) * u y) (Icc a b) := by
  have hkx := continuousOn_fderivWithin_eval hab hk (1, 0)
  have hB : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1) (triangleIcc a b) :=
    hu.comp continuousOn_fst fun _ hq ↦
      ⟨(mem_triangleIcc.1 hq).1.trans (mem_triangleIcc.1 hq).2.1, (mem_triangleIcc.1 hq).2.2⟩
  have hdiag : ContinuousOn (fun x ↦ k x x * u x) (Icc a b) :=
    (hk.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc a b) ↦ mem_triangleIcc.2 ⟨hx.1, le_rfl, hx.2⟩).mul hu
  have hint : ContinuousOn (fun x ↦
      ∫ y in a..x, fderivWithin ℝ k.uncurry (triangleIcc a b) (x, y) (1, 0) * u y) (Icc a b) :=
    (continuousOn_triangleIntegral hkx hB).comp (continuous_id.prodMk continuous_const).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc a b) ↦ mem_triangleIcc.2 ⟨le_rfl, hx.1, hx.2⟩
  exact hdiag.add hint

/-- `C¹([a, b])` preservation for `volterraLowerIntegral`: if `a < b`, `k ∈ C¹(triangleIcc a b)`,
and `u` is continuous on `[a, b]`, then `volterraLowerIntegral k a u` is `C¹` on `[a, b]`. -/
theorem contDiffOn_one_volterraLowerIntegral {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) :
    ContDiffOn ℝ 1 (volterraLowerIntegral k a u) (Icc a b) :=
  contDiffOn_one_of_hasDerivWithinAt hab (continuousOn_volterraLowerIntegral_deriv hab hk hu)
    fun _ hx ↦ hasDerivWithinAt_volterraLowerIntegral hab hk hu hx

/-- Explicit `derivWithin` formula for `volterraLowerIntegral k a u` on `[a, b]` (`a < b`). -/
theorem derivWithin_volterraLowerIntegral {k : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : ContDiffOn ℝ 1 k.uncurry (triangleIcc a b))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (volterraLowerIntegral k a u) (Icc a b) x =
      k x x * u x +
        ∫ y in a..x, fderivWithin ℝ k.uncurry (triangleIcc a b) (x, y) (1, 0) * u y :=
  (hasDerivWithinAt_volterraLowerIntegral hab hk hu hx).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Explicit `HasDerivWithinAt` formula for `volterraUpperIntegral l b u` on `[a, b]` (`a < b`)
when `l ∈ C¹(triangleIcc a b)` and `u ∈ C([a, b])`. -/
theorem hasDerivWithinAt_volterraUpperIntegral {l : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hl : ContDiffOn ℝ 1 l.uncurry (triangleIcc a b))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (volterraUpperIntegral l b u)
      (-(l x x * u x) +
        ∫ y in x..b, fderivWithin ℝ l.uncurry (triangleIcc a b) (y, x) (0, 1) * u y)
      (Icc a b) x := by
  have hA : ContinuousOn (fun q : ℝ × ℝ ↦ u q.2) (triangleIcc a b) :=
    hu.comp continuousOn_snd fun _ hq ↦
      ⟨(mem_triangleIcc.1 hq).1, (mem_triangleIcc.1 hq).2.1.trans (mem_triangleIcc.1 hq).2.2⟩
  have hly := continuousOn_fderivWithin_eval hab hl (0, 1)
  have hd := hasDerivWithinAt_triangleIntegral_left hA hl.continuousOn hly
    (fun r hr ↦ hasDerivWithinAt_snd_of_contDiffOn hl hr)
    (mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩)
  dsimp only [Function.uncurry] at hd
  have heq : (fun s ↦ ∫ η in s..b, u η * l η s) = volterraUpperIntegral l b u := by
    ext s; rw [volterraUpperIntegral_apply]
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hval : -(u x * l x x) +
      ∫ η in x..b, u η * fderivWithin ℝ l.uncurry (triangleIcc a b) (η, x) (0, 1) =
      -(l x x * u x) +
      ∫ y in x..b, fderivWithin ℝ l.uncurry (triangleIcc a b) (y, x) (0, 1) * u y := by
    rw [mul_comm (u x) (l x x)]
    congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [heq, hval] at hd
  exact hd

private lemma continuousOn_volterraUpperIntegral_deriv {l : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hl : ContDiffOn ℝ 1 l.uncurry (triangleIcc a b))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun x ↦ -(l x x * u x) +
      ∫ y in x..b, fderivWithin ℝ l.uncurry (triangleIcc a b) (y, x) (0, 1) * u y) (Icc a b) := by
  have hly := continuousOn_fderivWithin_eval hab hl (0, 1)
  have hA : ContinuousOn (fun q : ℝ × ℝ ↦ u q.2) (triangleIcc a b) :=
    hu.comp continuousOn_snd fun _ hq ↦
      ⟨(mem_triangleIcc.1 hq).1, (mem_triangleIcc.1 hq).2.1.trans (mem_triangleIcc.1 hq).2.2⟩
  have hdiag : ContinuousOn (fun x ↦ -(l x x * u x)) (Icc a b) :=
    ((hl.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc a b) ↦ mem_triangleIcc.2 ⟨hx.1, le_rfl, hx.2⟩).mul hu).neg
  have hint : ContinuousOn (fun x ↦
      ∫ y in x..b, fderivWithin ℝ l.uncurry (triangleIcc a b) (y, x) (0, 1) * u y) (Icc a b) := by
    refine ((continuousOn_triangleIntegral hA hly).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun (x : ℝ) (hx : x ∈ Icc a b) ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩).congr fun x _ ↦ ?_
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  exact hdiag.add hint

/-- `C¹([a, b])` preservation for `volterraUpperIntegral`: if `a < b`, `l ∈ C¹(triangleIcc a b)`,
and `u` is continuous on `[a, b]`, then `volterraUpperIntegral l b u` is `C¹` on `[a, b]`. -/
theorem contDiffOn_one_volterraUpperIntegral {l : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hl : ContDiffOn ℝ 1 l.uncurry (triangleIcc a b))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) :
    ContDiffOn ℝ 1 (volterraUpperIntegral l b u) (Icc a b) :=
  contDiffOn_one_of_hasDerivWithinAt hab (continuousOn_volterraUpperIntegral_deriv hab hl hu)
    fun _ hx ↦ hasDerivWithinAt_volterraUpperIntegral hab hl hu hx

/-- Explicit `derivWithin` formula for `volterraUpperIntegral l b u` on `[a, b]` (`a < b`). -/
theorem derivWithin_volterraUpperIntegral {l : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hl : ContDiffOn ℝ 1 l.uncurry (triangleIcc a b))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (volterraUpperIntegral l b u) (Icc a b) x =
      -(l x x * u x) +
        ∫ y in x..b, fderivWithin ℝ l.uncurry (triangleIcc a b) (y, x) (0, 1) * u y :=
  (hasDerivWithinAt_volterraUpperIntegral hab hl hu hx).derivWithin (uniqueDiffOn_Icc hab x hx)

end OperatorRegularity

end MeasureTheory

end
