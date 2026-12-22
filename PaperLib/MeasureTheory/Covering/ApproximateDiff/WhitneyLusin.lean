/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Covering.ApproximateDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Analysis.Calculus.SmoothSeries

/-!
# Whitney's $C^1$ Approximation Theorem and Lusin Metric Completeness

This module proves:
1. **Whitney's $C^1$ Extension Theorem** (`MeasureTheory.exists_contDiff_eqOn_of_whitneyJet`) on
   compact subsets of `EuclideanSpace ℝ (Fin n)` via a Whitney dyadic decomposition and smooth
   lattice partition of unity (`TauCeti.latticeBump`).
2. **Whitney's $C^1$ Approximation Theorem** under standard Lean axioms
   (`MeasureTheory.ae_hasApproxDiffAtOn_iff_forall_exists_contDiff_measure_lt`): an a.e. strongly
   measurable map `f : EuclideanSpace ℝ (Fin n) → F` on an open set `U` is approximately
   differentiable a.e. on `U` iff for every `ε > 0` there exists `g ∈ C¹` agreeing with `f` off
   a subset of `U` of measure `< ε`.
3. **Lusin Metric Completeness**: the Lusin distance `MeasureTheory.lusinDist` on a
   measurable set of finite measure is complete, and every Cauchy sequence admits a subsequence
   eventually constant outside a null set.

## Main declarations

* `MeasureTheory.exists_contDiff_eqOn_of_whitneyJet`
* `MeasureTheory.exists_isCompact_contDiff_eqOn_of_ae_hasApproxDiffAtOn`
* `MeasureTheory.ae_hasApproxDiffAtOn_iff_forall_exists_contDiff_measure_lt`
* `MeasureTheory.lusinDist`, `MeasureTheory.tendsto_lusinDist_of_cauchy`
-/

@[expose] public section

open Filter Function Metric Set Topology MeasureTheory.Measure
open scoped ENNReal NNReal

namespace MeasureTheory

section WhitneyApproximation

private lemma whitney_fderiv_continuousAt_K {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → F}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    (hL : ContinuousOn L K)
    (hjet : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖x - y‖ < δ → ‖f y - f x - L x (y - x)‖ ≤ ε * ‖y - x‖)
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hπ_mem : ∀ x, π x ∈ K) (hπ_dist : ∀ x, Metric.infDist x K = dist x (π x))
    {R M₀ : ℝ} (hR : 0 < R) (hsqrt_lt : Real.sqrt n < R / 4) (hM₀_nonneg : 0 ≤ M₀)
    {s : ℤ → ℝ} (hs_pos : ∀ m, 0 < s m) (hs_def : ∀ m, s m = (2 : ℝ) ^ m)
    (hdyadic : ∀ t : ℝ, 0 < t → ∃ m : ℤ, s m ≤ t ∧ t < 2 * s m)
    {c : ℤ → (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)}
    (hc_def : ∀ m j, c m j = s m • TauCeti.latticePoint j)
    {w : ℤ → (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_supp : ∀ {m j x}, w m j x ≠ 0 → dist x (c m j) ≤ s m * Real.sqrt n)
    (hw_cd : ∀ m j, ContDiff ℝ (⊤ : ℕ∞) (w m j))
    (hw_fderiv_le : ∀ m j z, ‖fderiv ℝ (w m j) z‖ ≤ M₀ * (s m)⁻¹)
    (hw_abs_lt : ∀ {m : ℤ} {j : Fin n → ℤ} {y : EuclideanSpace ℝ (Fin n)},
      w m j y ≠ 0 → ∀ i : Fin n, |(s m)⁻¹ * y i - (j i : ℝ)| < 1)
    {inWhit : ℤ → (Fin n → ℤ) → Prop}
    (hinWhit_lo : ∀ {m j}, inWhit m j → s m * R ≤ Metric.infDist (c m j) K)
    (hinWhit_hi : ∀ {m j}, inWhit m j → Metric.infDist (c m j) K ≤ s m * (3 * R))
    {wEff : ℤ × (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hwEff_pos : ∀ {m j x}, inWhit m j → wEff (m, j) x = w m j x)
    (hwEff_neg : ∀ {m j x}, ¬inWhit m j → wEff (m, j) x = 0)
    (hwEff_nonneg : ∀ p x, 0 ≤ wEff p x)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW_ge_one : ∀ x ∉ K, 1 ≤ W x)
    {φ : ℤ × (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_def : ∀ p x, φ p x = wEff p x / W x) (hφ_nonneg : ∀ p x, 0 ≤ φ p x)
    {b : ℤ × (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)} (hb_mem : ∀ p, b p ∈ K)
    (hb_def : ∀ p, b p = π (c p.1 p.2))
    {P : ℤ × (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → F}
    (hP_def : ∀ p x, P p x = f (b p) + L (b p) (x - b p))
    (hP_fderiv : ∀ p x, HasFDerivAt (P p) (L (b p)) x)
    {g : EuclideanSpace ℝ (Fin n) → F}
    (hφ_cdOn : ∀ x ∉ K, ∃ Fₓ : Finset (ℤ × (Fin n → ℤ)),
      (∀ z ∈ ball x (Metric.infDist x K / 2), ∀ p ∉ Fₓ, wEff p z = 0) ∧
      (∀ z ∈ ball x (Metric.infDist x K / 2), W z = ∑ p ∈ Fₓ, wEff p z) ∧
      (∀ z ∈ ball x (Metric.infDist x K / 2), ∑ p ∈ Fₓ, φ p z = 1) ∧
      (∀ z ∈ ball x (Metric.infDist x K / 2), g z = ∑ p ∈ Fₓ, φ p z • P p z) ∧
      (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (φ p) (ball x (Metric.infDist x K / 2))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g (ball x (Metric.infDist x K / 2)))
    (hgeom_active : ∀ z ∉ K, ∀ p : ℤ × (Fin n → ℤ),
      inWhit p.1 p.2 → w p.1 p.2 z ≠ 0 → ‖z - b p‖ < 2 * Metric.infDist z K)
    (hg_fderiv_K : ∀ a ∈ K, HasFDerivAt g (L a) a)
    {a : EuclideanSpace ℝ (Fin n)} (haK : a ∈ K) :
    ContinuousAt (fderiv ℝ g) a := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let d : E → ℝ := fun x ↦ Metric.infDist x K
  let I := ℤ × (Fin n → ℤ)
  rw [Metric.continuousAt_iff]; intro ε hε
  have hfderiv_a : fderiv ℝ g a = L a := (hg_fderiv_K a haK).fderiv
  obtain ⟨N₀, hN₀_eq⟩ : ∃ N₀ : ℕ, N₀ = 4 * 4 ^ n := ⟨_, rfl⟩
  obtain ⟨Cₙ, hCₙ_eq⟩ : ∃ Cₙ : ℝ, Cₙ = N₀ * ((1 + N₀) * (8 * M₀ * R)) := ⟨_, rfl⟩
  obtain ⟨ε', hε'_eq⟩ : ∃ ε' : ℝ, ε' = ε / (2 * (Cₙ * 43 + 1)) := ⟨_, rfl⟩
  have hε'_pos : 0 < ε' := by rw [hε'_eq, hCₙ_eq, hN₀_eq]; positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hjet ε' hε'_pos
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
    Metric.continuousOn_iff.1 hL a haK (min (ε / 4) ε') (lt_min (by positivity) hε'_pos)
  let δ := min (δ₁ / 16) (δ₂ / 16)
  refine ⟨δ, by positivity, fun {z} hz ↦ ?_⟩
  rw [dist_eq_norm] at hz
  have hza_15 : 15 * ‖z - a‖ < δ₁ := by
    have := hz.trans_le (min_le_left _ _); linarith
  have hza_15' : 15 * ‖z - a‖ < δ₂ := by
    have := hz.trans_le (min_le_right _ _); linarith
  by_cases hzK : z ∈ K
  · rw [hfderiv_a, (hg_fderiv_K z hzK).fderiv]
    have hdist := hδ₂_spec z hzK (by rw [dist_eq_norm]; linarith)
    exact hdist.trans_le ((min_le_left _ _).trans (by linarith))
  obtain ⟨F_z, hF_z, hW_z, hsum1_z, hg_z, hφ_cd_z, _⟩ := hφ_cdOn z hzK
  have hdz_pos : 0 < d z := (hK.isClosed.notMem_iff_infDist_pos hK_ne).1 hzK
  have hzB : z ∈ ball z (d z / 2) := mem_ball_self (half_pos hdz_pos)
  have hball_nhds : ball z (d z / 2) ∈ 𝓝 z := isOpen_ball.mem_nhds hzB
  obtain ⟨m_z, hm_z_le, hm_z_lt⟩ := hdyadic (d z / R) (by positivity)
  let J_z : ℤ → Finset (Fin n → ℤ) := fun m ↦
    Fintype.piFinset fun i : Fin n ↦ Finset.Icc (⌊(s m)⁻¹ * z i⌋ - 1) (⌊(s m)⁻¹ * z i⌋ + 2)
  let A_z : Finset I :=
    (Finset.Ico (m_z - 2) (m_z + 2)).biUnion fun m ↦ (J_z m).image (Prod.mk m)
  have hAz_card : A_z.card ≤ N₀ := by
    refine Finset.card_biUnion_le.trans ?_
    have hcard_J : ∀ m, ((J_z m).image (Prod.mk m)).card ≤ 4 ^ n := fun m ↦ by
      refine Finset.card_image_le.trans ?_
      rw [Fintype.card_piFinset]
      refine (Finset.prod_le_pow_card _ _ 4 fun i _ ↦ ?_).trans_eq (by simp)
      rw [Int.card_Icc]; omega
    calc ∑ m ∈ Finset.Ico (m_z - 2) (m_z + 2), ((J_z m).image (Prod.mk m)).card
        ≤ ∑ _m ∈ Finset.Ico (m_z - 2) (m_z + 2), 4 ^ n := Finset.sum_le_sum fun m _ ↦ hcard_J m
      _ = N₀ := by rw [hN₀_eq]; simp [Int.card_Ico]
  have hw_ev_zero : ∀ p ∉ A_z, wEff p =ᶠ[𝓝 z] 0 := fun p hp ↦ by
    by_cases hwhit : inWhit p.1 p.2
    · by_cases hm : p.1 ∈ Finset.Ico (m_z - 2) (m_z + 2)
      · have hj_not : p.2 ∉ J_z p.1 := fun hj ↦
          hp (Finset.mem_biUnion.2 ⟨p.1, hm, Finset.mem_image.2 ⟨p.2, hj, rfl⟩⟩)
        rw [Fintype.mem_piFinset, not_forall] at hj_not
        obtain ⟨i, hi⟩ := hj_not
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
        have hgt1 : 1 < |(s p.1)⁻¹ * z i - p.2 i| := by
          have hfl := Int.floor_le ((s p.1)⁻¹ * z i)
          have hfl1 := Int.lt_floor_add_one ((s p.1)⁻¹ * z i)
          rcases hi with hlt | hlt
          · have hle : (p.2 i : ℝ) ≤ (⌊(s p.1)⁻¹ * z i⌋ - 1 : ℤ) - 1 := by
              exact_mod_cast Int.le_sub_one_of_lt hlt
            push_cast at hle; rw [lt_abs]; left; linarith
          · have hle : ((⌊(s p.1)⁻¹ * z i⌋ + 2 : ℤ) : ℝ) + 1 ≤ p.2 i := by
              exact_mod_cast Int.add_one_le_of_lt hlt
            push_cast at hle; rw [lt_abs]; right; linarith
        have hcont : Continuous fun y : E ↦ |(s p.1)⁻¹ * y i - p.2 i| :=
          continuous_abs.comp
            ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).sub
              continuous_const)
        filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hgt1] with y hy
        have hw0 : w p.1 p.2 y = 0 := by
          by_contra hne
          exact hy.not_gt (hw_abs_lt hne i)
        rw [hwEff_pos hwhit, hw0]; rfl
      · have hdz_low : ∀ y ∈ ball z (d z / 2), d z / 2 < d y := fun y hy ↦ by
          have := Metric.infDist_le_infDist_add_dist (x := z) (y := y) (s := K)
          have hyd : dist z y < d z / 2 := mem_ball'.1 hy
          change d z ≤ d y + dist z y at this; linarith
        have hdz_hi : ∀ y ∈ ball z (d z / 2), d y < 3 / 2 * d z := fun y hy ↦ by
          have := Metric.infDist_le_infDist_add_dist (x := y) (y := z) (s := K)
          have hyd : dist z y < d z / 2 := mem_ball'.1 hy
          rw [dist_comm] at this; change d y ≤ d z + dist z y at this; linarith
        filter_upwards [hball_nhds] with y hy
        by_contra hne
        have hw_ne : w p.1 p.2 y ≠ 0 := by rwa [hwEff_pos hwhit] at hne
        have hyc : dist y (c p.1 p.2) < s p.1 * (R / 4) :=
          (hw_supp hw_ne).trans_lt (mul_lt_mul_of_pos_left hsqrt_lt (hs_pos p.1))
        have hm_hi : p.1 < m_z + 2 := by
          have h1 : d (c p.1 p.2) ≤ d y + dist (c p.1 p.2) y := Metric.infDist_le_infDist_add_dist
          rw [dist_comm] at h1; have := hdz_hi y hy
          have h2 : s p.1 * R < 2 * d z := by linarith [hinWhit_lo hwhit]
          have h3 : s p.1 < s (m_z + 2) := by
            rw [div_lt_iff₀ hR] at hm_z_lt
            rw [show s (m_z + 2) = 4 * s m_z by
              rw [hs_def, hs_def, zpow_add₀ two_ne_zero]; norm_num; ring]
            nlinarith
          rw [hs_def, hs_def] at h3
          exact (zpow_lt_zpow_iff_right₀ one_lt_two).1 h3
        have hm_lo : m_z - 2 ≤ p.1 := by
          have h1 : d y ≤ d (c p.1 p.2) + dist y (c p.1 p.2) := Metric.infDist_le_infDist_add_dist
          have := hdz_low y hy
          have h2 : d z / 2 < s p.1 * (13 / 4 * R) := by linarith [hinWhit_hi hwhit]
          rw [le_div_iff₀ hR] at hm_z_le
          have h4 : s m_z < s (p.1 + 3) := by
            rw [show s (p.1 + 3) = 8 * s p.1 by
              rw [hs_def, hs_def, zpow_add₀ two_ne_zero]; norm_num; ring]
            nlinarith
          rw [hs_def, hs_def] at h4
          have := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h4; omega
        exact hm (Finset.mem_Ico.2 ⟨hm_lo, hm_hi⟩)
    · filter_upwards with y; exact hwEff_neg hwhit
  have hφ_ev_zero : ∀ p ∉ A_z, φ p =ᶠ[𝓝 z] 0 := fun p hp ↦
    (hw_ev_zero p hp).mono fun y hy ↦ by simp only [hφ_def, hy, zero_div, Pi.zero_apply]
  have hφ_deriv_zero : ∀ p ∉ A_z, fderiv ℝ (φ p) z = 0 := fun p hp ↦ by
    simp only [(hφ_ev_zero p hp).fderiv_eq, fderiv_zero, Pi.zero_apply]
  have hg_fderiv_z : fderiv ℝ g z =
      ∑ p ∈ F_z, (φ p z • L (b p) + (fderiv ℝ (φ p) z).smulRight (P p z)) := by
    have hterm_fd : ∀ p ∈ F_z, HasFDerivAt (fun y ↦ φ p y • P p y)
        (φ p z • L (b p) + (fderiv ℝ (φ p) z).smulRight (P p z)) z := fun p _ ↦ by
      have hφd : HasFDerivAt (φ p) (fderiv ℝ (φ p) z) z :=
        ((hφ_cd_z p).differentiableOn (by simp) z hzB).differentiableAt hball_nhds |>.hasFDerivAt
      exact hφd.smul (hP_fderiv p z)
    have hsum_fd : HasFDerivAt (fun y ↦ ∑ p ∈ F_z, φ p y • P p y)
        (∑ p ∈ F_z, (φ p z • L (b p) + (fderiv ℝ (φ p) z).smulRight (P p z))) z := by
      convert HasFDerivAt.sum hterm_fd using 1; ext y; simp
    have heq_nhds : g =ᶠ[𝓝 z] fun y ↦ ∑ p ∈ F_z, φ p y • P p y :=
      eventuallyEq_of_mem hball_nhds fun y hy ↦ hg_z y hy
    exact (heq_nhds.hasFDerivAt_iff.2 hsum_fd).fderiv
  have hsum_fderiv_phi : ∑ p ∈ F_z, fderiv ℝ (φ p) z = 0 := by
    have heq1 : (fun y ↦ ∑ p ∈ F_z, φ p y) =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
      eventuallyEq_of_mem hball_nhds fun y hy ↦ hsum1_z y hy
    have hfd1 : HasFDerivAt (fun y ↦ ∑ p ∈ F_z, φ p y) (∑ p ∈ F_z, fderiv ℝ (φ p) z) z := by
      convert HasFDerivAt.sum fun p _ ↦
        ((hφ_cd_z p).differentiableOn (by simp) z hzB).differentiableAt hball_nhds |>.hasFDerivAt
        using 1
      ext y; simp
    have h0 := (heq1.hasFDerivAt_iff.1 hfd1).fderiv
    simp at h0; exact h0.symm
  let P_ref : F := f (π z) + L (π z) (z - π z)
  have hid_fd : fderiv ℝ g z - L a =
      (∑ p ∈ F_z, φ p z • (L (b p) - L a)) +
        ∑ p ∈ F_z, (fderiv ℝ (φ p) z).smulRight (P p z - P_ref) := by
    rw [hg_fderiv_z, Finset.sum_add_distrib]
    have h1 : (∑ p ∈ F_z, φ p z • L (b p)) - L a = ∑ p ∈ F_z, φ p z • (L (b p) - L a) := by
      conv_lhs => rhs; rw [← one_smul ℝ (L a), ← hsum1_z z hzB, Finset.sum_smul]
      rw [← Finset.sum_sub_distrib]; congr 1; ext p; rw [smul_sub]
    have h2 : ∑ p ∈ F_z, (fderiv ℝ (φ p) z).smulRight (P p z) =
        ∑ p ∈ F_z, (fderiv ℝ (φ p) z).smulRight (P p z - P_ref) := by
      have hzero : ∑ p ∈ F_z, (fderiv ℝ (φ p) z).smulRight P_ref = 0 := by
        ext v
        have hv : (∑ p ∈ F_z, (fderiv ℝ (φ p) z).smulRight P_ref) v =
            (∑ p ∈ F_z, (fderiv ℝ (φ p) z) v) • P_ref := by
          simp [← Finset.sum_smul]
        have hv2 : ∑ p ∈ F_z, (fderiv ℝ (φ p) z) v = (∑ p ∈ F_z, fderiv ℝ (φ p) z) v := by
          simp
        rw [hv, hv2, hsum_fderiv_phi]; simp
      rw [← sub_zero (∑ p ∈ F_z, (fderiv ℝ (φ p) z).smulRight (P p z)), ← hzero,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ext v; simp [smul_sub]
    rw [add_sub_right_comm, h1, h2]
  have hdz_le : d z ≤ ‖z - a‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem haK (x := z)
  have hπza : ‖π z - a‖ ≤ 2 * ‖z - a‖ := by
    have h1 : ‖z - π z‖ = d z := by rw [← dist_eq_norm]; exact (hπ_dist z).symm
    calc ‖π z - a‖ ≤ ‖π z - z‖ + ‖z - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = d z + ‖z - a‖ := by rw [norm_sub_rev, h1]
      _ ≤ 2 * ‖z - a‖ := by linarith only [hdz_le]
  have hLπ_a : ‖L (π z) - L a‖ < ε' := by
    have := hδ₂_spec (π z) (hπ_mem z)
      (by rw [dist_eq_norm]; linarith only [hπza, hza_15', norm_nonneg (z - a)])
    rw [dist_eq_norm] at this
    exact this.trans_le (min_le_right _ _)
  have hsum1_bound : ‖∑ p ∈ F_z, φ p z • (L (b p) - L a)‖ ≤ ε / 4 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ F_z, ‖φ p z • (L (b p) - L a)‖ ≤ φ p z * (ε / 4) := fun p _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg p z)]
      by_cases hφ0 : φ p z = 0
      · simp [hφ0]
      have hwhit : inWhit p.1 p.2 := by
        by_contra hnw; exact hφ0 (by simp only [hφ_def, hwEff_neg hnw, zero_div])
      have hwne : w p.1 p.2 z ≠ 0 := by
        by_contra hw0; exact hφ0 (by simp only [hφ_def, hwEff_pos hwhit, hw0, zero_div])
      have hzb : ‖z - b p‖ < 2 * ‖z - a‖ :=
        (hgeom_active z hzK p hwhit hwne).trans_le (by linarith only [hdz_le])
      have hba : ‖b p - a‖ < 3 * ‖z - a‖ := by
        calc ‖b p - a‖ ≤ ‖b p - z‖ + ‖z - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖z - b p‖ + ‖z - a‖ := by rw [norm_sub_rev]
          _ < 3 * ‖z - a‖ := by linarith only [hzb]
      have hLba : ‖L (b p) - L a‖ ≤ ε / 4 := by
        have := hδ₂_spec (b p) (hb_mem p)
          (by rw [dist_eq_norm]; linarith only [hba, hza_15', norm_nonneg (z - a)])
        rw [dist_eq_norm] at this
        exact this.le.trans (min_le_left _ _)
      exact mul_le_mul_of_nonneg_left hLba (hφ_nonneg p z)
    calc ∑ p ∈ F_z, ‖φ p z • (L (b p) - L a)‖ ≤ ∑ p ∈ F_z, φ p z * (ε / 4) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ F_z, φ p z) * (ε / 4) := (Finset.sum_mul _ _ _).symm
      _ = ε / 4 := by rw [hsum1_z z hzB, one_mul]
  have hW_fderiv_bound : ‖fderiv ℝ W z‖ ≤ N₀ * (8 * M₀ * R / d z) := by
    have hW_fd : fderiv ℝ W z = ∑ p ∈ F_z ∩ A_z, fderiv ℝ (wEff p) z := by
      have heq : W =ᶠ[𝓝 z] fun y ↦ ∑ p ∈ F_z, wEff p y :=
        eventuallyEq_of_mem hball_nhds fun y hy ↦ hW_z y hy
      rw [heq.fderiv_eq, fderiv_fun_sum fun (p : I) _ ↦ by
        by_cases hw : inWhit p.1 p.2
        · have hw_eq : wEff p = w p.1 p.2 := funext fun y ↦ hwEff_pos hw
          rw [hw_eq]; exact (hw_cd p.1 p.2).differentiable (by simp) z
        · have hw_eq : wEff p = 0 := funext fun y ↦ hwEff_neg hw
          rw [hw_eq]; exact differentiableAt_const (0 : ℝ)]
      rw [← Finset.sum_subset Finset.inter_subset_left fun p _ hpA ↦ by
        simp [(hw_ev_zero p (fun h ↦ hpA (Finset.mem_inter_of_mem ‹_› h))).fderiv_eq]]
    rw [hW_fd]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ F_z ∩ A_z, ‖fderiv ℝ (wEff p) z‖ ≤ 8 * M₀ * R / d z := fun p hp ↦ by
      have hpA : p ∈ A_z := (Finset.mem_inter.1 hp).2
      obtain ⟨m, hm, hp_im⟩ := Finset.mem_biUnion.1 hpA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hp_im
      by_cases hw : inWhit m j
      · have hw_eq : wEff (m, j) = w m j := funext fun y ↦ hwEff_pos hw
        rw [hw_eq]
        refine (hw_fderiv_le m j z).trans ?_
        have hm_ge : s (m_z - 2) ≤ s m := by
          rw [hs_def, hs_def]
          exact (zpow_le_zpow_iff_right₀ one_lt_two).2 (Finset.mem_Ico.1 hm).1
        have hsinv : (s m)⁻¹ < 8 * R / d z := by
          have h1 : (s (m_z - 2))⁻¹ = 4 * (s m_z)⁻¹ := by
            rw [hs_def, hs_def, zpow_sub₀ two_ne_zero, inv_div]; norm_num; ring
          have h2 : d z / R < 2 * s m_z := hm_z_lt
          have h3 : (s m_z)⁻¹ < 2 * R / d z := by
            rw [lt_div_iff₀ hdz_pos, inv_mul_lt_iff₀ (hs_pos m_z)]
            rw [div_lt_iff₀ hR] at h2; linarith only [h2]
          calc (s m)⁻¹ ≤ (s (m_z - 2))⁻¹ := inv_anti₀ (hs_pos _) hm_ge
            _ = 4 * (s m_z)⁻¹ := h1
            _ < 4 * (2 * R / d z) := by gcongr
            _ = 8 * R / d z := by ring
        calc M₀ * (s m)⁻¹ ≤ M₀ * (8 * R / d z) := mul_le_mul_of_nonneg_left hsinv.le hM₀_nonneg
          _ = 8 * M₀ * R / d z := by ring
      · have hw_eq : wEff (m, j) = 0 := funext fun y ↦ hwEff_neg hw
        rw [hw_eq, fderiv_zero, Pi.zero_apply, norm_zero]; positivity
    calc ∑ p ∈ F_z ∩ A_z, ‖fderiv ℝ (wEff p) z‖
        ≤ ∑ _p ∈ F_z ∩ A_z, (8 * M₀ * R / d z) := Finset.sum_le_sum hterm
      _ = ((F_z ∩ A_z).card : ℝ) * (8 * M₀ * R / d z) := by simp
      _ ≤ N₀ * (8 * M₀ * R / d z) := by
          gcongr; exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hAz_card
  have hsum2_bound : ‖∑ p ∈ F_z, (fderiv ℝ (φ p) z).smulRight (P p z - P_ref)‖ ≤ ε / 2 := by
    have heq_sub : ∑ p ∈ F_z, (fderiv ℝ (φ p) z).smulRight (P p z - P_ref) =
        ∑ p ∈ F_z ∩ A_z, (fderiv ℝ (φ p) z).smulRight (P p z - P_ref) :=
      (Finset.sum_subset Finset.inter_subset_left fun p _ hpA ↦ by
        rw [hφ_deriv_zero p fun h ↦ hpA (Finset.mem_inter_of_mem ‹_› h),
          ContinuousLinearMap.zero_smulRight]).symm
    rw [heq_sub]
    refine (norm_sum_le _ _).trans ?_
    have hW_diff : DifferentiableAt ℝ W z := by
      have heq : W =ᶠ[𝓝 z] fun y ↦ ∑ p ∈ F_z, wEff p y :=
        eventuallyEq_of_mem hball_nhds fun y hy ↦ hW_z y hy
      exact heq.differentiableAt_iff.2 (DifferentiableAt.fun_sum fun (p : I) _ ↦ by
        by_cases hw : inWhit p.1 p.2
        · have hw_eq : wEff p = w p.1 p.2 := funext fun y ↦ hwEff_pos hw
          rw [hw_eq]; exact (hw_cd p.1 p.2).differentiable (by simp) z
        · have hw_eq : wEff p = 0 := funext fun y ↦ hwEff_neg hw
          rw [hw_eq]; exact differentiableAt_const (0 : ℝ))
    have hW1 : 1 ≤ W z := hW_ge_one z hzK
    have hterm : ∀ p ∈ F_z ∩ A_z,
        ‖(fderiv ℝ (φ p) z).smulRight (P p z - P_ref)‖ ≤
          ((1 + N₀) * (8 * M₀ * R)) * (43 * ε') := fun p hp ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have hpA : p ∈ A_z := (Finset.mem_inter.1 hp).2
      obtain ⟨m, hm, hp_im⟩ := Finset.mem_biUnion.1 hpA
      obtain ⟨j, hj, hp_eq⟩ := Finset.mem_image.1 hp_im
      subst hp_eq
      by_cases hwhit : inWhit m j
      · have hw_diff : DifferentiableAt ℝ (wEff (m, j)) z := by
          have hw_eq : wEff (m, j) = w m j := funext fun y ↦ hwEff_pos hwhit
          rw [hw_eq]
          exact ((hw_cd m j).differentiable (by simp)).differentiableAt
        have hφ_fd : fderiv ℝ (φ (m, j)) z =
            (W z)⁻¹ • fderiv ℝ (wEff (m, j)) z -
              (wEff (m, j) z / (W z) ^ 2) • fderiv ℝ W z := by
          have hW_ne : W z ≠ 0 := (zero_lt_one.trans_le hW1).ne'
          have hinv_d : HasFDerivAt (fun y ↦ (W y)⁻¹)
              ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (W z)⁻¹ (W z)⁻¹).comp
                (fderiv ℝ W z)) z :=
            (hasFDerivAt_inv' hW_ne).comp z hW_diff.hasFDerivAt
          have hd := hw_diff.hasFDerivAt.fun_mul hinv_d
          have hφ_eq : φ (m, j) = fun y ↦ wEff (m, j) y * (W y)⁻¹ := by
            ext y; simp only [hφ_def, div_eq_mul_inv]
          rw [hφ_eq, hd.fderiv]; ext v
          simp [div_eq_mul_inv, sub_eq_add_neg]; ring
        have hφ_fd_norm : ‖fderiv ℝ (φ (m, j)) z‖ ≤ (1 + N₀) * (8 * M₀ * R) / d z := by
          have hinv : (W z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW1
          have hw_le_W : wEff (m, j) z ≤ W z := by
            rw [hW_z z hzB]
            exact Finset.single_le_sum (fun q _ ↦ hwEff_nonneg q z) (Finset.mem_inter.1 hp).1
          have hratio : |wEff (m, j) z / (W z) ^ 2| ≤ 1 := by
            rw [abs_of_nonneg (div_nonneg (hwEff_nonneg _ _) (sq_nonneg _)),
              div_le_one (by positivity)]
            exact hw_le_W.trans (le_self_pow₀ hW1 (by norm_num))
          have hwfd : ‖fderiv ℝ (wEff (m, j)) z‖ ≤ 8 * M₀ * R / d z := by
            have hw_eq : wEff (m, j) = w m j := funext fun y ↦ hwEff_pos hwhit
            rw [hw_eq]
            refine (hw_fderiv_le m j z).trans ?_
            have hm_ge : s (m_z - 2) ≤ s m := by
              rw [hs_def, hs_def]
              exact (zpow_le_zpow_iff_right₀ one_lt_two).2 (Finset.mem_Ico.1 hm).1
            have hsinv : (s m)⁻¹ < 8 * R / d z := by
              have h1 : (s (m_z - 2))⁻¹ = 4 * (s m_z)⁻¹ := by
                rw [hs_def, hs_def, zpow_sub₀ two_ne_zero, inv_div]; norm_num; ring
              have h2 : d z / R < 2 * s m_z := hm_z_lt
              have h3 : (s m_z)⁻¹ < 2 * R / d z := by
                rw [lt_div_iff₀ hdz_pos, inv_mul_lt_iff₀ (hs_pos m_z)]
                rw [div_lt_iff₀ hR] at h2; linarith only [h2]
              calc (s m)⁻¹ ≤ (s (m_z - 2))⁻¹ := inv_anti₀ (hs_pos _) hm_ge
                _ = 4 * (s m_z)⁻¹ := h1
                _ < 4 * (2 * R / d z) := by gcongr
                _ = 8 * R / d z := by ring
            calc M₀ * (s m)⁻¹ ≤ M₀ * (8 * R / d z) :=
                mul_le_mul_of_nonneg_left hsinv.le hM₀_nonneg
              _ = 8 * M₀ * R / d z := by ring
          calc ‖fderiv ℝ (φ (m, j)) z‖
              ≤ ‖(W z)⁻¹ • fderiv ℝ (wEff (m, j)) z‖ +
                  ‖(wEff (m, j) z / (W z) ^ 2) • fderiv ℝ W z‖ := by
                rw [hφ_fd]; exact norm_sub_le _ _
            _ ≤ 1 * (8 * M₀ * R / d z) + 1 * (N₀ * (8 * M₀ * R / d z)) := by
                rw [norm_smul, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans hW1))]
                exact add_le_add (mul_le_mul hinv hwfd (norm_nonneg _) zero_le_one)
                  (mul_le_mul hratio hW_fderiv_bound (norm_nonneg _) zero_le_one)
            _ = (1 + N₀) * (8 * M₀ * R) / d z := by ring
        have hsm_lt : s m * R < 4 * d z := by
          have hm_lt : s m ≤ s (m_z + 1) := by
            rw [hs_def, hs_def]
            exact (zpow_le_zpow_iff_right₀ one_lt_two).2 (by have := (Finset.mem_Ico.1 hm).2; omega)
          have heq : s (m_z + 1) = 2 * s m_z := by
            rw [hs_def, hs_def, zpow_add₀ two_ne_zero]; norm_num; ring
          rw [le_div_iff₀ hR] at hm_z_le
          calc s m * R ≤ (2 * s m_z) * R := by rw [← heq]; gcongr
            _ ≤ 2 * d z := by linarith only [hm_z_le]
            _ < 4 * d z := by linarith only [hdz_pos]
        have hzc : dist z (c m j) < s m * (R / 2) := by
          rw [dist_eq_norm, show z - c m j = s m • ((s m)⁻¹ • z - TauCeti.latticePoint j) by
            rw [hc_def, smul_sub, smul_inv_smul₀ (hs_pos m).ne'],
            norm_smul, Real.norm_of_nonneg (hs_pos m).le]
          have hcoord : ∀ i : Fin n, ‖((s m)⁻¹ • z - TauCeti.latticePoint j) i‖ ≤ 2 := fun i ↦ by
            have hi := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hj i)
            have hfl := Int.floor_le ((s m)⁻¹ * z i)
            have hfl1 := Int.lt_floor_add_one ((s m)⁻¹ * z i)
            rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, TauCeti.latticePoint_apply,
              Real.norm_eq_abs, abs_le]
            constructor
            · have h1 : (j i : ℝ) ≤ ⌊(s m)⁻¹ * z i⌋ + 2 := by exact_mod_cast hi.2
              linarith only [hfl, h1]
            · have h1 : (⌊(s m)⁻¹ * z i⌋ : ℝ) - 1 ≤ j i := by exact_mod_cast hi.1
              linarith only [hfl1, h1]
          have hnorm2 : ‖(s m)⁻¹ • z - TauCeti.latticePoint j‖ ≤ 2 * Real.sqrt n := by
            rw [EuclideanSpace.norm_eq]
            calc √(∑ i : Fin n, ‖((s m)⁻¹ • z - TauCeti.latticePoint j) i‖ ^ 2)
                ≤ √(∑ _i : Fin n, (2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
                  by
                    have hn0 : 0 ≤ ‖((s m)⁻¹ • z - TauCeti.latticePoint j) i‖ := norm_nonneg _
                    have hc := hcoord i
                    exact sq_le_sq' (by linarith only [hn0, hc]) hc)
              _ = 2 * Real.sqrt n := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  rw [mul_comm, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
          have h2sqrt : 2 * Real.sqrt n < R / 2 := by linarith only [hsqrt_lt]
          exact (mul_le_mul_of_nonneg_left hnorm2 (hs_pos m).le).trans_lt
            (mul_lt_mul_of_pos_left h2sqrt (hs_pos m))
        have hzb : ‖z - b (m, j)‖ < 14 * d z := by
          have hcb : dist (c m j) (b (m, j)) = d (c m j) := by
            rw [hb_def]; exact (hπ_dist (c m j)).symm
          calc ‖z - b (m, j)‖ = dist z (b (m, j)) := (dist_eq_norm _ _).symm
            _ ≤ dist z (c m j) + dist (c m j) (b (m, j)) := dist_triangle _ _ _
            _ < s m * (R / 2) + s m * (3 * R) :=
                add_lt_add_of_lt_of_le hzc (hcb ▸ hinWhit_hi hwhit)
            _ = (7 / 2) * (s m * R) := by ring
            _ < (7 / 2) * (4 * d z) := by linarith only [hsm_lt]
            _ = 14 * d z := by ring
        have hbπ : ‖b (m, j) - π z‖ < 15 * d z := by
          have h1 : ‖z - π z‖ = d z := by rw [← dist_eq_norm]; exact (hπ_dist z).symm
          calc ‖b (m, j) - π z‖ ≤ ‖b (m, j) - z‖ + ‖z - π z‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖z - b (m, j)‖ + d z := by rw [norm_sub_rev, h1]
            _ < 15 * d z := by linarith only [hzb]
        have hba : ‖b (m, j) - a‖ < 15 * ‖z - a‖ := by
          calc ‖b (m, j) - a‖ ≤ ‖b (m, j) - z‖ + ‖z - a‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖z - b (m, j)‖ + ‖z - a‖ := by rw [norm_sub_rev]
            _ < 15 * ‖z - a‖ := by linarith only [hzb, hdz_le]
        have hLb_π : ‖L (b (m, j)) - L (π z)‖ ≤ 2 * ε' := by
          have hLb_a : ‖L (b (m, j)) - L a‖ < ε' := by
            have := hδ₂_spec (b (m, j)) (hb_mem _)
              (by rw [dist_eq_norm]; linarith only [hba, hza_15', norm_nonneg (z - a)])
            rw [dist_eq_norm] at this
            exact this.trans_le (min_le_right _ _)
          calc ‖L (b (m, j)) - L (π z)‖ = ‖(L (b (m, j)) - L a) - (L (π z) - L a)‖ := by
                congr 1; abel
            _ ≤ ‖L (b (m, j)) - L a‖ + ‖L (π z) - L a‖ := norm_sub_le _ _
            _ ≤ 2 * ε' := by linarith only [hLb_a, hLπ_a]
        have hP_diff : ‖P (m, j) z - P_ref‖ ≤ (15 * ε' + 28 * ε') * d z := by
          have h1 : P (m, j) z - P_ref =
              (f (b (m, j)) - f (π z) - L (π z) (b (m, j) - π z)) +
                (L (b (m, j)) - L (π z)) (z - b (m, j)) := by
            rw [hP_def]; dsimp [P_ref]; rw [_root_.sub_apply]; simp only [map_sub]; abel
          have hjet_bπ : ‖f (b (m, j)) - f (π z) - L (π z) (b (m, j) - π z)‖ ≤
              ε' * ‖b (m, j) - π z‖ :=
            hδ₁_spec (π z) (hπ_mem z) (b (m, j)) (hb_mem _)
              (by rw [norm_sub_rev]; linarith only [hbπ, hdz_le, hza_15, norm_nonneg (z - a)])
          have hL_term : ‖(L (b (m, j)) - L (π z)) (z - b (m, j))‖ ≤
              (2 * ε') * ‖z - b (m, j)‖ :=
            ((L (b (m, j)) - L (π z)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hLb_π (norm_nonneg _))
          rw [h1]
          calc ‖(f (b (m, j)) - f (π z) - L (π z) (b (m, j) - π z)) +
                  (L (b (m, j)) - L (π z)) (z - b (m, j))‖
              ≤ ε' * (15 * d z) + (2 * ε') * (14 * d z) :=
                (norm_add_le _ _).trans (add_le_add (hjet_bπ.trans (mul_le_mul_of_nonneg_left
                  hbπ.le hε'_pos.le)) (hL_term.trans (mul_le_mul_of_nonneg_left hzb.le
                  (mul_nonneg zero_le_two hε'_pos.le))))
            _ = (15 * ε' + 28 * ε') * d z := by ring
        have hprod := mul_le_mul hφ_fd_norm hP_diff (norm_nonneg _) (by positivity)
        calc ‖fderiv ℝ (φ (m, j)) z‖ * ‖P (m, j) z - P_ref‖
            ≤ ((1 + N₀) * (8 * M₀ * R) / d z) * ((15 * ε' + 28 * ε') * d z) := hprod
          _ = ((1 + N₀) * (8 * M₀ * R)) * (43 * ε') := by
              have hdz_ne : d z ≠ 0 := hdz_pos.ne'
              field_simp [hdz_ne]; ring
      · have heq0 : φ (m, j) = 0 := by
          ext y; simp only [hφ_def, hwEff_neg hwhit, zero_div, Pi.zero_apply]
        rw [heq0, fderiv_zero, Pi.zero_apply, norm_zero, zero_mul]
        exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) hε'_pos.le)
    calc ∑ p ∈ F_z ∩ A_z, ‖(fderiv ℝ (φ p) z).smulRight (P p z - P_ref)‖
        ≤ ∑ _p ∈ F_z ∩ A_z, ((1 + N₀) * (8 * M₀ * R)) * (43 * ε') := Finset.sum_le_sum hterm
      _ = ((F_z ∩ A_z).card : ℝ) * (((1 + N₀) * (8 * M₀ * R)) * (43 * ε')) := by simp
      _ ≤ N₀ * (((1 + N₀) * (8 * M₀ * R)) * (43 * ε')) := by
          gcongr; exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hAz_card
      _ = (Cₙ * 43) * ε' := by rw [hCₙ_eq]; ring
      _ ≤ ε / 2 := by
          have hCₙ_nn : 0 ≤ Cₙ := by rw [hCₙ_eq]; positivity
          rw [hε'_eq]
          have hden : 0 < 2 * (Cₙ * 43 + 1) := by positivity
          rw [← mul_div_assoc, div_le_div_iff₀ hden two_pos]
          nlinarith only [hCₙ_nn, hε]
  rw [dist_eq_norm, hfderiv_a, hid_fd]
  exact (norm_add_le _ _).trans_lt (by linarith [hsum1_bound, hsum2_bound])

/-- **Whitney $C^1$ Extension Theorem.** Given a compact set `K ⊆ EuclideanSpace ℝ (Fin n)`,
a map `f`, and a continuous map `L` on `K` satisfying the uniform $C^1$ Whitney jet condition,
there is a globally `C^1` map `g` agreeing with `(f, L)` on `K`. -/
theorem exists_contDiff_eqOn_of_whitneyJet {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] F}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hL : ContinuousOn L K)
    (hjet : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖x - y‖ < δ → ‖f y - f x - L x (y - x)‖ ≤ ε * ‖y - x‖) :
    ∃ g : EuclideanSpace ℝ (Fin n) → F, ContDiff ℝ 1 g ∧ EqOn g f K ∧
      ∀ x ∈ K, fderiv ℝ g x = L x := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, contDiff_const, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x₀, _⟩ := hK_ne
    refine ⟨fun _ ↦ f x₀, contDiff_const, fun x _ ↦ by rw [Subsingleton.elim x x₀], ?_⟩
    intro x _; ext v; simp [Subsingleton.elim v 0]
  let E := EuclideanSpace ℝ (Fin n)
  let d : E → ℝ := fun x ↦ Metric.infDist x K
  choose π hπ_mem hπ_dist using fun x : E ↦ hK.exists_infDist_eq_dist hK_ne x
  let R : ℝ := 4 * (Real.sqrt n + 1)
  have hR : 0 < R := by positivity
  have hsqrt_lt : Real.sqrt n < R / 4 := by dsimp [R]; linarith
  let s : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ m
  have hs_pos : ∀ m : ℤ, 0 < s m := fun m ↦ zpow_pos zero_lt_two m
  let c : ℤ → (Fin n → ℤ) → E := fun m j ↦ s m • TauCeti.latticePoint j
  let w : ℤ → (Fin n → ℤ) → E → ℝ :=
    fun m j x ↦ TauCeti.latticeBump n ((s m)⁻¹ • x - TauCeti.latticePoint j)
  let inWhit : ℤ → (Fin n → ℤ) → Prop :=
    fun m j ↦ s m * R ≤ d (c m j) ∧ d (c m j) ≤ s m * (3 * R)
  let I := ℤ × (Fin n → ℤ)
  let wEff : I → E → ℝ := fun p x ↦ if inWhit p.1 p.2 then w p.1 p.2 x else 0
  have hw_nonneg : ∀ m j x, 0 ≤ w m j x := fun _ _ _ ↦ TauCeti.latticeBump_nonneg _
  have hwEff_nonneg : ∀ p x, 0 ≤ wEff p x := fun p x ↦ by
    dsimp [wEff]; split_ifs <;> [exact hw_nonneg _ _ _; exact le_rfl]
  have hw_supp : ∀ {m j x}, w m j x ≠ 0 → dist x (c m j) ≤ s m * Real.sqrt n := by
    intro m j x hx
    have hcb := TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero hx
    rw [mem_closedBall_iff_norm] at hcb
    rw [dist_eq_norm, show x - c m j = s m • ((s m)⁻¹ • x - TauCeti.latticePoint j) by
      dsimp [c]; rw [smul_sub, smul_inv_smul₀ (hs_pos m).ne']]
    rw [norm_smul, Real.norm_of_nonneg (hs_pos m).le]
    exact mul_le_mul_of_nonneg_left hcb (hs_pos m).le
  have hw_cd : ∀ m j, ContDiff ℝ (⊤ : ℕ∞) (w m j) := fun m j ↦
    TauCeti.contDiff_latticeBump.comp ((contDiff_id.const_smul (s m)⁻¹).sub contDiff_const)
  have hdyadic : ∀ t : ℝ, 0 < t → ∃ m : ℤ, s m ≤ t ∧ t < 2 * s m := fun t ht ↦ by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let m : ℤ := ⌊Real.log t / Real.log 2⌋
    refine ⟨m, ?_, ?_⟩
    · have hm1 : (m : ℝ) * Real.log 2 ≤ Real.log t := (le_div_iff₀ hlog2).1 (Int.floor_le _)
      have h1 := Real.exp_le_exp.2 hm1
      rw [Real.exp_log ht, mul_comm, ← Real.rpow_def_of_pos zero_lt_two,
        Real.rpow_intCast] at h1
      exact h1
    · have hm2 : Real.log t < ((m : ℝ) + 1) * Real.log 2 :=
        (div_lt_iff₀ hlog2).1 (Int.lt_floor_add_one _)
      have h2 := Real.exp_lt_exp.2 hm2
      rw [Real.exp_log ht, add_mul, one_mul, Real.exp_add, mul_comm (m : ℝ) (Real.log 2),
        ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_intCast, Real.exp_log zero_lt_two,
        mul_comm _ 2] at h2
      exact h2
  have hlocal_fin : ∀ x ∉ K, ∃ Fₓ : Finset I,
      ∀ z ∈ ball x (d x / 2), ∀ p ∉ Fₓ, wEff p z = 0 := by
    intro x hxK
    have hdx_pos : 0 < d x := (hK.isClosed.notMem_iff_infDist_pos hK_ne).1 hxK
    obtain ⟨m₀, hm₀_le, hm₀_lt⟩ := hdyadic (d x / R) (by positivity)
    let B : ℤ := ⌈4 * (s m₀)⁻¹ * (‖x‖ + d x / 2) + 1⌉
    let Fₓ : Finset I :=
      Finset.Ico (m₀ - 2) (m₀ + 2) ×ˢ Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-B) B
    refine ⟨Fₓ, fun z hzB p hpF ↦ ?_⟩
    by_contra hne
    have hwhit : inWhit p.1 p.2 := by
      by_contra hnw; exact hne (by dsimp [wEff]; split_ifs; rfl)
    have hw_ne : w p.1 p.2 z ≠ 0 := by
      dsimp [wEff] at hne; split_ifs at hne; exact hne
    have hz_dist : dist x z < d x / 2 := mem_ball'.1 hzB
    have hdz_low : d x / 2 < d z := by
      have := Metric.infDist_le_infDist_add_dist (x := x) (y := z) (s := K)
      change d x ≤ d z + dist x z at this; linarith
    have hdz_high : d z < 3 / 2 * d x := by
      have := Metric.infDist_le_infDist_add_dist (x := z) (y := x) (s := K)
      rw [dist_comm z x] at this; change d z ≤ d x + dist x z at this; linarith
    have hzc : dist z (c p.1 p.2) < s p.1 * (R / 4) :=
      (hw_supp hw_ne).trans_lt (mul_lt_mul_of_pos_left hsqrt_lt (hs_pos p.1))
    have hm_hi : p.1 < m₀ + 2 := by
      have h1 : d (c p.1 p.2) ≤ d z + dist (c p.1 p.2) z := Metric.infDist_le_infDist_add_dist
      rw [dist_comm] at h1
      have h2 : s p.1 * R < 2 * d x := by linarith [hwhit.1]
      have h3 : s p.1 < s (m₀ + 2) := by
        have h4 : 2 * d x < 4 * s m₀ * R := by
          rw [div_lt_iff₀ hR] at hm₀_lt; nlinarith
        have h5 : s (m₀ + 2) = 4 * s m₀ := by
          dsimp [s]; rw [zpow_add₀ two_ne_zero]; norm_num; ring
        rw [h5]; nlinarith
      exact (zpow_lt_zpow_iff_right₀ one_lt_two).1 h3
    have hm_lo : m₀ - 2 ≤ p.1 := by
      have h1 : d z ≤ d (c p.1 p.2) + dist z (c p.1 p.2) := Metric.infDist_le_infDist_add_dist
      have h2 : d x / 2 < s p.1 * (13 / 4 * R) := by linarith [hwhit.2]
      have h3 : s m₀ < 8 * s p.1 := by
        rw [le_div_iff₀ hR] at hm₀_le; nlinarith
      have h4 : s m₀ < s (p.1 + 3) := by
        rwa [show s (p.1 + 3) = 8 * s p.1 by
          dsimp [s]; rw [zpow_add₀ two_ne_zero]; norm_num; ring]
      have h5 := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h4
      omega
    have hj_mem : p.2 ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-B) B := by
      rw [Fintype.mem_piFinset]; intro i
      have hcoord : |(s p.1)⁻¹ * z i - (p.2 i : ℝ)| < 1 := by
        have h0 := TauCeti.abs_lt_one_of_latticeBump_ne_zero hw_ne i
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, TauCeti.latticePoint_apply] at h0
        exact h0
      have hz_norm : |z i| ≤ ‖x‖ + d x / 2 := by
        have h1 : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
        have h2 : ‖z‖ ≤ ‖x‖ + d x / 2 := by
          have hzx : ‖z - x‖ < d x / 2 := mem_ball_iff_norm.1 hzB
          have h3 := norm_add_le (z - x) x
          rw [sub_add_cancel] at h3; linarith
        exact h1.trans h2
      have hsinv : (s p.1)⁻¹ ≤ 4 * (s m₀)⁻¹ := by
        have hm_ge : s (m₀ - 2) ≤ s p.1 := (zpow_le_zpow_iff_right₀ one_lt_two).2 hm_lo
        have heq : (s (m₀ - 2))⁻¹ = 4 * (s m₀)⁻¹ := by
          dsimp [s]; rw [zpow_sub₀ two_ne_zero, inv_div]; norm_num; ring
        rw [← heq]; exact inv_anti₀ (hs_pos _) hm_ge
      have habs : |(p.2 i : ℝ)| ≤ (B : ℝ) := by
        have htri : |(p.2 i : ℝ)| ≤ |(s p.1)⁻¹ * z i| + |(s p.1)⁻¹ * z i - p.2 i| := by
          have hsub := abs_sub_le (p.2 i : ℝ) ((s p.1)⁻¹ * z i) 0
          rw [sub_zero, sub_zero, abs_sub_comm] at hsub; linarith
        calc |(p.2 i : ℝ)| ≤ |(s p.1)⁻¹ * z i| + |(s p.1)⁻¹ * z i - p.2 i| := htri
          _ ≤ (s p.1)⁻¹ * |z i| + 1 := by
              rw [abs_mul, abs_of_pos (inv_pos.2 (hs_pos p.1))]
              exact add_le_add le_rfl hcoord.le
          _ ≤ (4 * (s m₀)⁻¹) * (‖x‖ + d x / 2) + 1 := by gcongr
          _ ≤ (B : ℝ) := Int.le_ceil _
      rw [abs_le] at habs
      exact Finset.mem_Icc.2 ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    exact hpF (Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨hm_lo, hm_hi⟩, hj_mem⟩)
  let W : E → ℝ := fun x ↦ ∑' p : I, wEff p x
  have hW_ge_one : ∀ x ∉ K, 1 ≤ W x := fun x hxK ↦ by
    have hdx_pos : 0 < d x := (hK.isClosed.notMem_iff_infDist_pos hK_ne).1 hxK
    obtain ⟨m₁, hm₁_le, hm₁_lt⟩ := hdyadic (d x / (5 / 4 * R)) (by positivity)
    obtain ⟨Fₓ, hFₓ⟩ := hlocal_fin x hxK
    have hsum_W : W x = ∑ p ∈ Fₓ, wEff p x :=
      tsum_eq_sum fun p hp ↦ hFₓ x (mem_ball_self (half_pos hdx_pos)) p hp
    let F₁ : Finset (Fin n → ℤ) := (Fₓ.filter fun p ↦ p.1 = m₁).image Prod.snd
    have hm₁_whit : ∀ j, w m₁ j x ≠ 0 → inWhit m₁ j := fun j hj ↦ by
      have hdist : dist x (c m₁ j) < s m₁ * (R / 4) :=
        (hw_supp hj).trans_lt (mul_lt_mul_of_pos_left hsqrt_lt (hs_pos m₁))
      have hlo : s m₁ * R ≤ d (c m₁ j) := by
        have h1 : d x ≤ d (c m₁ j) + dist x (c m₁ j) := Metric.infDist_le_infDist_add_dist
        rw [le_div_iff₀ (by positivity)] at hm₁_le; linarith
      have hhi : d (c m₁ j) ≤ s m₁ * (3 * R) := by
        have h1 : d (c m₁ j) ≤ d x + dist (c m₁ j) x := Metric.infDist_le_infDist_add_dist
        rw [dist_comm] at h1; rw [div_lt_iff₀ (by positivity)] at hm₁_lt; linarith
      exact ⟨hlo, hhi⟩
    have htsum1 : (∑' j : Fin n → ℤ, w m₁ j x) = 1 :=
      (TauCeti.hasSum_latticeBump_sub ((s m₁)⁻¹ • x)).tsum_eq
    have hsub1 : ∑' j : Fin n → ℤ, w m₁ j x = ∑ j ∈ F₁, w m₁ j x := by
      refine tsum_eq_sum fun j hjF ↦ ?_
      by_contra hne
      have hwhit := hm₁_whit j hne
      have hmem : (m₁, j) ∈ Fₓ := by
        by_contra hnot
        have h0 := hFₓ x (mem_ball_self (half_pos hdx_pos)) (m₁, j) hnot
        dsimp [wEff] at h0; split_ifs at h0; exact hne h0
      exact hjF (Finset.mem_image.2 ⟨(m₁, j), Finset.mem_filter.2 ⟨hmem, rfl⟩, rfl⟩)
    have heq1 : ∀ j, w m₁ j x = wEff (m₁, j) x := fun j ↦ by
      dsimp [wEff]; split_ifs with hw
      · rfl
      · by_contra hne; exact hw (hm₁_whit j hne)
    rw [hsum_W, ← htsum1, hsub1]
    simp_rw [heq1]
    have hsub_fx : F₁.image (Prod.mk m₁) ⊆ Fₓ := fun p hp ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨q, hq, hqj⟩ := Finset.mem_image.1 hj
      rw [Finset.mem_filter] at hq
      have hqm : q = (m₁, q.2) := Prod.ext hq.2 rfl
      rw [← hqj, ← hqm]; exact hq.1
    calc ∑ j ∈ F₁, wEff (m₁, j) x
        = ∑ p ∈ F₁.image (Prod.mk m₁), wEff p x :=
          (Finset.sum_image (f := fun p ↦ wEff p x) (g := Prod.mk m₁) (s := F₁)
            fun a _ b _ hab ↦ (Prod.ext_iff.1 hab).2).symm
      _ ≤ ∑ p ∈ Fₓ, wEff p x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fx fun p _ _ ↦ hwEff_nonneg p x
  let φ : I → E → ℝ := fun p x ↦ wEff p x / W x
  let b : I → E := fun p ↦ π (c p.1 p.2)
  let P : I → E → F := fun p x ↦ f (b p) + L (b p) (x - b p)
  let g : E → F := fun x ↦ if x ∈ K then f x else ∑' p : I, φ p x • P p x
  have hb_mem : ∀ p, b p ∈ K := fun p ↦ hπ_mem (c p.1 p.2)
  have hP_cd : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (P p) := fun p ↦
    contDiff_const.add ((L (b p)).contDiff.comp (contDiff_id.sub contDiff_const))
  have hP_fderiv : ∀ p x, HasFDerivAt (P p) (L (b p)) x := fun p x ↦ by
    have h1 : HasFDerivAt (fun y ↦ f (b p) + (L (b p) y - L (b p) (b p)))
        (0 + (L (b p) - 0)) x :=
      (hasFDerivAt_const (f (b p)) x).add ((L (b p)).hasFDerivAt.sub (hasFDerivAt_const _ x))
    rw [zero_add, sub_zero] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [P]; rw [map_sub])
  have hφ_nonneg : ∀ p x, 0 ≤ φ p x := fun p x ↦ by
    by_cases hxK : x ∈ K
    · dsimp [φ]
      by_cases hW : W x = 0
      · simp [hW]
      · exact div_nonneg (hwEff_nonneg p x) (by
          by_contra hlt; push Not at hlt
          exact hlt.not_ge (tsum_nonneg fun q ↦ hwEff_nonneg q x))
    · exact div_nonneg (hwEff_nonneg p x) (zero_le_one.trans (hW_ge_one x hxK))
  have hφ_cdOn : ∀ x ∉ K, ∃ Fₓ : Finset I,
      (∀ z ∈ ball x (d x / 2), ∀ p ∉ Fₓ, wEff p z = 0) ∧
      (∀ z ∈ ball x (d x / 2), W z = ∑ p ∈ Fₓ, wEff p z) ∧
      (∀ z ∈ ball x (d x / 2), ∑ p ∈ Fₓ, φ p z = 1) ∧
      (∀ z ∈ ball x (d x / 2), g z = ∑ p ∈ Fₓ, φ p z • P p z) ∧
      (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (φ p) (ball x (d x / 2))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g (ball x (d x / 2)) := by
    intro x hxK
    obtain ⟨Fₓ, hFₓ⟩ := hlocal_fin x hxK
    have hdx_pos : 0 < d x := (hK.isClosed.notMem_iff_infDist_pos hK_ne).1 hxK
    have hball_notK : ∀ z ∈ ball x (d x / 2), z ∉ K := fun z hzB hzK ↦ by
      have hle : d x ≤ dist x z := Metric.infDist_le_dist_of_mem hzK
      have hlt : dist x z < d x / 2 := mem_ball'.1 hzB
      linarith
    have hW_eq : ∀ z ∈ ball x (d x / 2), W z = ∑ p ∈ Fₓ, wEff p z := fun z hzB ↦
      tsum_eq_sum fun p hp ↦ hFₓ z hzB p hp
    have hW_ne : ∀ z ∈ ball x (d x / 2), W z ≠ 0 := fun z hzB ↦
      (zero_lt_one.trans_le (hW_ge_one z (hball_notK z hzB))).ne'
    have hwEff_cd : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (wEff p) := fun p ↦ by
      dsimp [wEff]; split_ifs
      · exact hw_cd p.1 p.2
      · exact contDiff_const
    have hW_cdOn : ContDiffOn ℝ (⊤ : ℕ∞) W (ball x (d x / 2)) :=
      (ContDiff.sum fun p _ ↦ hwEff_cd p).contDiffOn.congr fun z hz ↦ hW_eq z hz
    have hφ_cd : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (φ p) (ball x (d x / 2)) := fun p ↦
      (hwEff_cd p).contDiffOn.div hW_cdOn hW_ne
    have hsum1 : ∀ z ∈ ball x (d x / 2), ∑ p ∈ Fₓ, φ p z = 1 := fun z hzB ↦ by
      dsimp [φ]; rw [← Finset.sum_div, ← hW_eq z hzB, div_self (hW_ne z hzB)]
    have hg_eq : ∀ z ∈ ball x (d x / 2), g z = ∑ p ∈ Fₓ, φ p z • P p z := fun z hzB ↦ by
      dsimp [g]; split_ifs with hzK
      · exact (hball_notK z hzB hzK).elim
      · exact tsum_eq_sum fun p hp ↦ by simp [φ, hFₓ z hzB p hp]
    refine ⟨Fₓ, hFₓ, hW_eq, hsum1, hg_eq, hφ_cd, ?_⟩
    exact (ContDiffOn.sum fun p _ ↦ (hφ_cd p).smul (hP_cd p).contDiffOn).congr hg_eq
  have hgeom_active : ∀ z ∉ K, ∀ p : I, inWhit p.1 p.2 → w p.1 p.2 z ≠ 0 →
      ‖z - b p‖ < 2 * d z := fun z _ p hwhit hwne ↦ by
    have hzc : dist z (c p.1 p.2) < s p.1 * (R / 4) :=
      (hw_supp hwne).trans_lt (mul_lt_mul_of_pos_left hsqrt_lt (hs_pos p.1))
    have hsp : s p.1 * R < (4 / 3) * d z := by
      have h1 : d (c p.1 p.2) ≤ d z + dist (c p.1 p.2) z := Metric.infDist_le_infDist_add_dist
      rw [dist_comm] at h1; linarith [hwhit.1]
    have hdc : d (c p.1 p.2) < (4 / 3) * d z := by
      have h1 : d (c p.1 p.2) ≤ d z + dist (c p.1 p.2) z := Metric.infDist_le_infDist_add_dist
      rw [dist_comm] at h1; linarith
    have hcb : dist (c p.1 p.2) (b p) = d (c p.1 p.2) := (hπ_dist (c p.1 p.2)).symm
    calc ‖z - b p‖ = dist z (b p) := (dist_eq_norm z (b p)).symm
      _ ≤ dist z (c p.1 p.2) + dist (c p.1 p.2) (b p) := dist_triangle _ _ _
      _ < s p.1 * (R / 4) + (4 / 3) * d z := add_lt_add hzc (hcb ▸ hdc)
      _ < (1 / 3) * d z + (4 / 3) * d z := by linarith
      _ < 2 * d z := by
        have hdz0 : 0 ≤ d z := Metric.infDist_nonneg
        nlinarith [show 0 < d z by
          by_contra h0; linarith [hsp, mul_pos (hs_pos p.1) hR]]
  have hg_fderiv_K : ∀ a ∈ K, HasFDerivAt g (L a) a := fun a haK ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hjet (ε / 10) (by positivity)
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousOn_iff.1 hL a haK (ε / 10) (by positivity)
    let δ := min (δ₁ / 3) (δ₂ / 3)
    filter_upwards [Metric.ball_mem_nhds 0 (show 0 < δ by positivity)] with h hh
    rw [mem_ball_zero_iff] at hh
    let z := a + h
    have hza : ‖z - a‖ < δ := by simpa [z] using hh
    have hza1 : ‖z - a‖ < δ₁ := hza.trans_le ((min_le_left _ _).trans (by linarith))
    have hza1_3 : 3 * ‖z - a‖ < δ₁ := by have := hza.trans_le (min_le_left _ _); linarith
    have hza3 : 3 * ‖z - a‖ < δ₂ := by have := hza.trans_le (min_le_right _ _); linarith
    change ‖g z - g a - L a h‖ ≤ ε * ‖h‖
    rw [show g a = f a by simp [g, haK], show h = z - a by simp [z]]
    by_cases hzK : z ∈ K
    · rw [show g z = f z by simp [g, hzK]]
      exact (hδ₁_spec a haK z hzK (by simpa [norm_sub_rev] using hza1)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · obtain ⟨F_z, hF_z, _, hsum1, hg_eq, _, _⟩ := hφ_cdOn z hzK
      have hdz_pos : 0 < d z := (hK.isClosed.notMem_iff_infDist_pos hK_ne).1 hzK
      have hdz_le : d z ≤ ‖z - a‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem haK (x := z)
      have hg_z := hg_eq z (mem_ball_self (half_pos hdz_pos))
      have hsum_z := hsum1 z (mem_ball_self (half_pos hdz_pos))
      have hid : g z - f a - L a (z - a) =
          ∑ p ∈ F_z, φ p z • (P p z - (f a + L a (z - a))) := by
        calc g z - f a - L a (z - a)
            = (∑ p ∈ F_z, φ p z • P p z) - (∑ p ∈ F_z, φ p z) • (f a + L a (z - a)) := by
              rw [hg_z, hsum_z, one_smul]; abel
          _ = ∑ p ∈ F_z, φ p z • (P p z - (f a + L a (z - a))) := by
              simp_rw [Finset.sum_smul, smul_sub, ← Finset.sum_sub_distrib]
      rw [hid]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ p ∈ F_z, ‖φ p z • (P p z - (f a + L a (z - a)))‖ ≤
          φ p z * (ε * ‖z - a‖) := fun p _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg p z)]
        by_cases hφ0 : φ p z = 0
        · simp [hφ0]
        have hwhit : inWhit p.1 p.2 := by
          by_contra hnw; exact hφ0 (by simp [φ, wEff, hnw])
        have hwne : w p.1 p.2 z ≠ 0 := by
          by_contra hw0; exact hφ0 (by simp [φ, wEff, hw0])
        have hzb : ‖z - b p‖ < 2 * ‖z - a‖ :=
          (hgeom_active z hzK p hwhit hwne).trans_le (by linarith)
        have hba : ‖b p - a‖ < 3 * ‖z - a‖ := by
          calc ‖b p - a‖ ≤ ‖b p - z‖ + ‖z - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖z - b p‖ + ‖z - a‖ := by rw [norm_sub_rev]
            _ < 3 * ‖z - a‖ := by linarith
        have hP_sub : P p z - (f a + L a (z - a)) =
            (f (b p) - f a - L a (b p - a)) + (L (b p) - L a) (z - b p) := by
          dsimp [P]; rw [_root_.sub_apply]; simp only [map_sub]; abel
        have h1 : ‖f (b p) - f a - L a (b p - a)‖ ≤ (ε / 10) * ‖b p - a‖ :=
          hδ₁_spec a haK (b p) (hb_mem p) (by rw [norm_sub_rev]; linarith)
        have h2 : ‖(L (b p) - L a) (z - b p)‖ ≤ (ε / 10) * ‖z - b p‖ := by
          have hLdist : ‖L (b p) - L a‖ < ε / 10 := by
            simpa [dist_eq_norm] using hδ₂_spec (b p) (hb_mem p)
              (by rw [dist_eq_norm]; exact hba.trans hza3)
          exact ((L (b p) - L a).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hLdist.le (norm_nonneg _))
        have hnorm_P : ‖P p z - (f a + L a (z - a))‖ ≤ ε * ‖z - a‖ := by
          rw [hP_sub]
          calc ‖(f (b p) - f a - L a (b p - a)) + (L (b p) - L a) (z - b p)‖
              ≤ ‖f (b p) - f a - L a (b p - a)‖ + ‖(L (b p) - L a) (z - b p)‖ := norm_add_le _ _
            _ ≤ (ε / 10) * (3 * ‖z - a‖) + (ε / 10) * (2 * ‖z - a‖) :=
                add_le_add (h1.trans (mul_le_mul_of_nonneg_left hba.le (by positivity)))
                  (h2.trans (mul_le_mul_of_nonneg_left hzb.le (by positivity)))
            _ ≤ ε * ‖z - a‖ := by nlinarith [norm_nonneg (z - a)]
        exact mul_le_mul_of_nonneg_left hnorm_P (hφ_nonneg p z)
      calc ∑ p ∈ F_z, ‖φ p z • (P p z - (f a + L a (z - a)))‖
          ≤ ∑ p ∈ F_z, φ p z * (ε * ‖z - a‖) := Finset.sum_le_sum hterm
        _ = (∑ p ∈ F_z, φ p z) * (ε * ‖z - a‖) := (Finset.sum_mul _ _ _).symm
        _ = ε * ‖z - a‖ := by rw [hsum_z, one_mul]
  have hM₀_bdd : BddAbove (range fun u : E ↦ ‖fderiv ℝ (TauCeti.latticeBump n) u‖) :=
    ((TauCeti.contDiff_latticeBump (k := 1)).continuous_fderiv
      one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (TauCeti.hasCompactSupport_latticeBump.fderiv ℝ).norm
  let M₀ : ℝ := sSup (range fun u : E ↦ ‖fderiv ℝ (TauCeti.latticeBump n) u‖)
  have hM₀_nonneg : 0 ≤ M₀ := le_csSup_of_le hM₀_bdd ⟨0, rfl⟩ (norm_nonneg _)
  have hw_fderiv_le : ∀ m j z, ‖fderiv ℝ (w m j) z‖ ≤ M₀ * (s m)⁻¹ := fun m j z ↦ by
    let ψ : E → E := fun y ↦ (s m)⁻¹ • y - TauCeti.latticePoint j
    have hψ : HasFDerivAt ψ ((s m)⁻¹ • ContinuousLinearMap.id ℝ E) z := by
      have h1 : HasFDerivAt (fun y : E ↦ (s m)⁻¹ • y - TauCeti.latticePoint j)
          ((s m)⁻¹ • ContinuousLinearMap.id ℝ E - 0) z :=
        ((hasFDerivAt_id z).const_smul (s m)⁻¹).sub (hasFDerivAt_const _ z)
      rwa [sub_zero] at h1
    have hχ : HasFDerivAt (TauCeti.latticeBump n)
        (fderiv ℝ (TauCeti.latticeBump n) (ψ z)) (ψ z) :=
      ((TauCeti.contDiff_latticeBump (k := 1)).differentiable (by simp) (ψ z)).hasFDerivAt
    have hw_eq : w m j = TauCeti.latticeBump n ∘ ψ := rfl
    rw [hw_eq, (hχ.comp z hψ).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hid : ‖(s m)⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ (s m)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hs_pos m).le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 (hs_pos m).le)
        ContinuousLinearMap.norm_id_le
    exact mul_le_mul (le_csSup hM₀_bdd ⟨ψ z, rfl⟩) hid (norm_nonneg _) hM₀_nonneg
  have hg_diff : Differentiable ℝ g := fun x ↦ by
    by_cases hxK : x ∈ K
    · exact (hg_fderiv_K x hxK).differentiableAt
    · obtain ⟨_, _, _, _, _, _, hg_cd⟩ := hφ_cdOn x hxK
      have hx_pos : 0 < d x / 2 := half_pos ((hK.isClosed.notMem_iff_infDist_pos hK_ne).1 hxK)
      exact (hg_cd.differentiableOn (by simp) x (mem_ball_self hx_pos)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hx_pos))
  have hfderiv_cont : Continuous (fderiv ℝ g) := by
    rw [continuous_iff_continuousAt]; intro a
    by_cases haK : a ∉ K
    · obtain ⟨_, _, _, _, _, _, hg_cd⟩ := hφ_cdOn a haK
      have haB : a ∈ ball a (d a / 2) :=
        mem_ball_self (half_pos ((hK.isClosed.notMem_iff_infDist_pos hK_ne).1 haK))
      exact (hg_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
        (isOpen_ball.mem_nhds haB)
    push Not at haK
    exact whitney_fderiv_continuousAt_K hK hK_ne hL hjet hπ_mem hπ_dist hR hsqrt_lt hM₀_nonneg
      hs_pos (fun _ ↦ rfl) hdyadic (fun _ _ ↦ rfl) hw_supp hw_cd hw_fderiv_le
      (fun hwne i ↦ by
        have h0 := TauCeti.abs_lt_one_of_latticeBump_ne_zero hwne i
        rwa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, TauCeti.latticePoint_apply] at h0)
      (fun h ↦ h.1) (fun h ↦ h.2)
      (fun h ↦ by dsimp [wEff]; split_ifs; rfl)
      (fun h ↦ by dsimp [wEff]; split_ifs; rfl)
      hwEff_nonneg hW_ge_one (fun _ _ ↦ rfl)
      hφ_nonneg hb_mem (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      hP_fderiv hφ_cdOn hgeom_active hg_fderiv_K haK
  refine ⟨g, contDiff_one_iff_fderiv.2 ⟨hg_diff, hfderiv_cont⟩,
    fun x hxK ↦ by simp [g, hxK], fun x hxK ↦ (hg_fderiv_K x hxK).fderiv⟩

/-- On a finite-measure open set `U ⊆ EuclideanSpace ℝ (Fin n)`, an a.e. strongly measurable map
that is a.e. approximately differentiable on `U` agrees with a global `C^1` map `(g, fderiv ℝ g)`
on a compact set `K ⊆ U` with `volume (U \ K) < η`. -/
theorem exists_isCompact_contDiff_eqOn_of_ae_hasApproxDiffAtOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hU_fin : volume U < ⊤)
    (hf_meas : AEStronglyMeasurable f (volume.restrict U))
    (hf : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn f U x L) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K ⊆ U, IsCompact K ∧ volume (U \ K) < η ∧
      ∃ g : EuclideanSpace ℝ (Fin n) → F, ContDiff ℝ 1 g ∧ EqOn g f K ∧
        ∀ x ∈ K, fderiv ℝ g x = approxDeriv f U x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨∅, Subset.rfl, isCompact_empty, by simpa using hη, 0, contDiff_const,
        fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
    · have hU_eq : U = {x₀} := by
        ext x; exact ⟨fun _ ↦ Subsingleton.elim x x₀, fun hx ↦ hx ▸ hx₀⟩
      refine ⟨{x₀}, hU_eq ▸ Subset.rfl, isCompact_singleton, by simpa [hU_eq] using hη,
        fun _ ↦ f x₀, contDiff_const, fun x hx ↦ by rw [hx], fun x _ ↦ ?_⟩
      ext v; simp [Subsingleton.elim v 0]
  · obtain ⟨K, hKU, hK_comp, hK_vol, _, hL_cont, hjet⟩ :=
      exists_isCompact_whitneyJet_of_ae_hasApproxDiffAtOn hn hU hU_fin hf_meas hf hη
    obtain ⟨g, hg_cd, hgf, hgfderiv⟩ :=
      exists_contDiff_eqOn_of_whitneyJet hK_comp hL_cont hjet
    exact ⟨K, hKU, hK_comp, hK_vol, g, hg_cd, hgf, hgfderiv⟩

/-- **Whitney's Theorem.** An a.e. strongly measurable map `f : EuclideanSpace ℝ (Fin n) → F`
on an open set `U` is approximately differentiable a.e. on `U` iff for every `ε > 0` there exists
`g ∈ C¹` such that `volume {x ∈ U | f x ≠ g x} < ENNReal.ofReal ε`. -/
theorem ae_hasApproxDiffAtOn_iff_forall_exists_contDiff_measure_lt {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hf_meas : AEStronglyMeasurable f (volume.restrict U)) :
    (∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn f U x L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ g : EuclideanSpace ℝ (Fin n) → F,
        ContDiff ℝ 1 g ∧ volume {x ∈ U | f x ≠ g x} < ENNReal.ofReal ε := by
  refine ⟨fun hf ε hε ↦ ?_, fun h_approx ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
      · refine ⟨0, contDiff_const, ?_⟩
        have hemp :
            {x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 0))) |
              f x ≠ (0 : EuclideanSpace ℝ (Fin 0) → F) x} = ∅ := by
          ext x; simp
        rw [hemp, measure_empty]; exact ENNReal.ofReal_pos.2 hε
      · refine ⟨fun _ ↦ f x₀, contDiff_const, ?_⟩
        rw [show {x ∈ U | f x ≠ f x₀} = ∅ from eq_empty_iff_forall_notMem.2 fun x hx ↦
          hx.2 (by rw [Subsingleton.elim x x₀])]
        simpa using hε
    · let E := EuclideanSpace ℝ (Fin n)
      obtain ⟨ζ, χ, hζ, -, -, -, hχ_eq, hcov⟩ :=
        (isOpen_univ : IsOpen (univ : Set E)).exists_contDiff_decomposition_cutoff
      have hU_pieces : ∀ j : ℕ, ∃ R_j : ℝ, 0 < R_j ∧ tsupport (ζ j) ⊆ ball (0 : E) R_j := fun j ↦ by
        obtain ⟨R, hR⟩ := (hζ j).2.1.isBounded.subset_ball 0
        exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
      choose R_j hR_pos hR_sub using hU_pieces
      let U_j : ℕ → Set E := fun j ↦ U ∩ ball 0 (R_j j)
      have hU_j_open : ∀ j, IsOpen (U_j j) := fun j ↦ hU.inter isOpen_ball
      have hU_j_fin : ∀ j, volume (U_j j) < ⊤ := fun j ↦
        (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
      have hη_pos : ∀ j : ℕ, 0 < ENNReal.ofReal ε / 2 ^ (j + 2) := fun j ↦
        ENNReal.div_pos (ENNReal.ofReal_pos.2 hε).ne' (ENNReal.pow_ne_top (by norm_num))
      have hpiece : ∀ j : ℕ, ∃ K ⊆ U_j j, volume (U_j j \ K) < ENNReal.ofReal ε / 2 ^ (j + 2) ∧
          ∃ g : E → F, ContDiff ℝ 1 g ∧ EqOn g f K := fun j ↦ by
        have hfj : ∀ᵐ x ∂(volume.restrict (U_j j)), ∃ L, HasApproxDiffAtOn f (U_j j) x L := by
          have hsub_ae :=
            ae_mono (Measure.restrict_mono (show U_j j ⊆ U from inter_subset_left) le_rfl) hf
          have hmemB : ∀ᵐ x ∂(volume.restrict (U_j j)), x ∈ ball (0 : E) (R_j j) :=
            ae_mono
              (Measure.restrict_mono (show U_j j ⊆ ball 0 (R_j j) from inter_subset_right) le_rfl)
              (ae_restrict_mem isOpen_ball.measurableSet)
          filter_upwards [hsub_ae, hmemB] with x ⟨L, hL⟩ _
          refine ⟨L, fun ε' hε' ↦ ?_⟩
          have heq : {y ∈ U_j j | ‖f y - f x - L (y - x)‖ ≤ ε' * ‖y - x‖} =
              ball (0 : E) (R_j j) ∩ {y ∈ U | ‖f y - f x - L (y - x)‖ ≤ ε' * ‖y - x‖} := by
            ext y; simp [U_j]; tauto
          rw [heq, TauCeti.essentialInterior_inter isOpen_ball.measurableSet.nullMeasurableSet]
          exact ⟨TauCeti.interior_subset_essentialInterior (by
            rwa [isOpen_ball.interior_eq]), hL ε' hε'⟩
        obtain ⟨K, hKU, -, hvol, g, hgcd, hgf, -⟩ :=
          exists_isCompact_contDiff_eqOn_of_ae_hasApproxDiffAtOn (hU_j_open j) (hU_j_fin j)
            (hf_meas.mono_measure
              (Measure.restrict_mono (show U_j j ⊆ U from inter_subset_left) le_rfl))
            hfj (hη_pos j)
        exact ⟨K, hKU, hvol, g, hgcd, hgf⟩
      choose K _ hK_vol g_j hg_cd hg_eq using hpiece
      let g : E → F := fun x ↦ ∑' j : ℕ, ζ j x • g_j j x
      refine ⟨g, contDiff_iff_contDiffAt.2 fun x ↦ ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hcov x (mem_univ x)
        refine Finset.contDiffAt_tsum_of_eventually_eq_zero (Finset.range m) (fun j _ ↦ ?_) ?_
        · exact ((hζ j).1.of_le (by simp)).contDiffAt.smul (hg_cd j).contDiffAt
        · filter_upwards [hm] with y ⟨hyχ, _⟩ j hj
          have hy_not : y ∉ tsupport (ζ j) := fun hmem_ts ↦ by
            have h1 := hχ_eq j hmem_ts
            rw [Pi.one_apply, hyχ j (by simpa [Finset.mem_range] using hj)] at h1
            exact one_ne_zero h1.symm
          rw [image_eq_zero_of_notMem_tsupport hy_not, zero_smul]
      · have hsub : {x ∈ U | f x ≠ g x} ⊆ ⋃ j : ℕ, U_j j \ K j := fun x ⟨hxU, hxne⟩ ↦ by
          by_contra hx_not
          obtain ⟨m, hm⟩ := hcov x (mem_univ x)
          have hmem := hm.self_of_nhds
          have hterm : ∀ j : ℕ, ζ j x • g_j j x = ζ j x • f x := fun j ↦ by
            by_cases hζ0 : ζ j x = 0
            · simp [hζ0]
            · have hxB : x ∈ ball (0 : E) (R_j j) := hR_sub j (subset_tsupport _ hζ0)
              have hxK : x ∈ K j := by
                by_contra hnot
                exact hx_not (mem_iUnion.2 ⟨j, ⟨hxU, hxB⟩, hnot⟩)
              rw [hg_eq j hxK]
          have hsum1 : ∑ j ∈ Finset.range m, ζ j x = 1 := hmem.2 m le_rfl
          have hg_eq_f : g x = f x := by
            dsimp [g]; simp_rw [hterm]
            have htsum : ∑' j : ℕ, ζ j x • f x = ∑ j ∈ Finset.range m, ζ j x • f x :=
              tsum_eq_sum fun j hj ↦ by
                have hy_not : x ∉ tsupport (ζ j) := fun hmem_ts ↦ by
                  have h1 := hχ_eq j hmem_ts
                  rw [Pi.one_apply, hmem.1 j (by simpa [Finset.mem_range] using hj)] at h1
                  exact one_ne_zero h1.symm
                rw [image_eq_zero_of_notMem_tsupport hy_not, zero_smul]
            rw [htsum, ← Finset.sum_smul, hsum1, one_smul]
          exact hxne hg_eq_f.symm
        have hgeo : (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 2)) = 2⁻¹ := by
          simp_rw [pow_add, pow_two]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
            show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv]
          calc 2 * ((2⁻¹ : ℝ≥0∞) * 2⁻¹) = (2 * 2⁻¹) * 2⁻¹ := (mul_assoc _ _ _).symm
            _ = 1 * 2⁻¹ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
            _ = 2⁻¹ := one_mul _
        calc volume {x ∈ U | f x ≠ g x} ≤ volume (⋃ j : ℕ, U_j j \ K j) := measure_mono hsub
          _ ≤ ∑' j : ℕ, volume (U_j j \ K j) := measure_iUnion_le _
          _ ≤ ∑' j : ℕ, ENNReal.ofReal ε * (2⁻¹ : ℝ≥0∞) ^ (j + 2) :=
              tsum_le_tsum fun j ↦ (hK_vol j).le.trans_eq
                (by rw [div_eq_mul_inv, ENNReal.inv_pow])
          _ = ENNReal.ofReal ε * 2⁻¹ := by rw [ENNReal.tsum_mul_left, hgeo]
          _ < ENNReal.ofReal ε := by
              conv_rhs => rw [← mul_one (ENNReal.ofReal ε)]
              exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top
                (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)
  · let E := EuclideanSpace ℝ (Fin n)
    rw [ae_restrict_iff' hU.measurableSet, ae_iff, ← nonpos_iff_eq_zero]
    have hle : ∀ k : ℕ, volume {x : E | ¬ (x ∈ U → ∃ L, HasApproxDiffAtOn f U x L)} ≤
        ENNReal.ofReal (1 / (k + 1 : ℝ)) := fun k ↦ by
      obtain ⟨g_k, hg_cd, hg_vol⟩ := h_approx (1 / (k + 1 : ℝ)) (by positivity)
      let fmk := hf_meas.mk f
      let E₀ : Set E := {x ∈ U | fmk x = g_k x}
      have hE₀_meas : MeasurableSet E₀ :=
        hU.measurableSet.inter (hf_meas.stronglyMeasurable_mk.measurableSet_eq_fun
          hg_cd.continuous.stronglyMeasurable)
      let E₁ : Set E := E₀ ∩ {x ∈ U | f x = fmk x}
      have hf_eq_vol : volume {x ∈ U | f x ≠ fmk x} = 0 := by
        have hae : volume.restrict U {x | f x ≠ fmk x} = 0 := ae_iff.1 hf_meas.ae_eq_mk
        rwa [Measure.restrict_apply₀' hU.measurableSet.nullMeasurableSet,
          show {x | f x ≠ fmk x} ∩ U = {x ∈ U | f x ≠ fmk x} by
            ext x; simp only [mem_inter_iff, mem_ofPred_eq, and_comm]] at hae
      have hE₁_ae : E₁ =ᵐ[volume] E₀ := by
        refine ae_eq_set.2 ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ (hx2 hx1.1).elim)
          measure_empty, ?_⟩
        refine measure_mono_null (fun x ⟨hxE₀, hxE₁⟩ ↦ ?_) hf_eq_vol
        exact ⟨hxE₀.1, fun h ↦ hxE₁ ⟨hxE₀, hxE₀.1, h⟩⟩
      have hE₁_null : NullMeasurableSet E₁ volume := hE₀_meas.nullMeasurableSet.congr hE₁_ae.symm
      have hg_diff : ∀ᵐ x ∂(volume.restrict U), ∃ L, HasApproxDiffAtOn g_k U x L :=
        (ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ fun x hxU ↦
          ⟨fderiv ℝ g_k x, ((hg_cd.differentiable one_ne_zero x).hasFDerivAt).hasApproxDiffAtOn
            (TauCeti.interior_subset_essentialInterior (by rwa [hU.interior_eq]))⟩)
      have hf_on_E₁ := ae_hasApproxDiffAtOn_of_eqOn hE₁_null (inter_subset_left.trans fun _ h ↦ h.1)
        hg_cd.continuous.aestronglyMeasurable hg_diff fun x hx ↦ hx.1.2.symm.trans hx.2.2.symm
      have hbad_E₁ : volume {x ∈ E₁ | ¬ ∃ L, HasApproxDiffAtOn f U x L} = 0 := by
        have hbad : ∀ᵐ x ∂(volume.restrict E₁), ∃ L, HasApproxDiffAtOn f U x L :=
          hf_on_E₁.mono fun x ⟨hL, _⟩ ↦ ⟨_, hL.mono (inter_subset_left.trans fun _ h ↦ h.1)⟩
        have heq_set : {x ∈ E₁ | ¬ ∃ L, HasApproxDiffAtOn f U x L} =
            {x | ¬ ∃ L, HasApproxDiffAtOn f U x L} ∩ E₁ := by
          ext x; exact and_comm
        rw [heq_set, ← Measure.restrict_apply₀' hE₁_null]; exact ae_iff.1 hbad
      have hsub_bad : {x : E | ¬ (x ∈ U → ∃ L, HasApproxDiffAtOn f U x L)} ⊆
          {x ∈ E₁ | ¬ ∃ L, HasApproxDiffAtOn f U x L} ∪
            {x ∈ U | f x ≠ g_k x} ∪ {x ∈ U | f x ≠ fmk x} := fun x hx ↦ by
        simp only [not_imp, mem_ofPred_eq] at hx
        by_cases h1 : f x = fmk x
        · by_cases h2 : f x = g_k x
          · exact Or.inl (Or.inl ⟨⟨⟨hx.1, by rw [← h1, h2]⟩, hx.1, h1⟩, hx.2⟩)
          · exact Or.inl (Or.inr ⟨hx.1, h2⟩)
        · exact Or.inr ⟨hx.1, h1⟩
      calc volume {x : E | ¬ (x ∈ U → ∃ L, HasApproxDiffAtOn f U x L)}
          ≤ volume {x ∈ E₁ | ¬ ∃ L, HasApproxDiffAtOn f U x L} +
              volume {x ∈ U | f x ≠ g_k x} + volume {x ∈ U | f x ≠ fmk x} :=
            ((measure_mono hsub_bad).trans (measure_union_le _ _)).trans
              (add_le_add (measure_union_le _ _) le_rfl)
        _ ≤ 0 + ENNReal.ofReal (1 / (k + 1 : ℝ)) + 0 :=
            add_le_add (add_le_add hbad_E₁.le hg_vol.le) hf_eq_vol.le
        _ = ENNReal.ofReal (1 / (k + 1 : ℝ)) := by rw [zero_add, add_zero]
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / (k + 1 : ℝ))) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact ge_of_tendsto htend (Eventually.of_forall hle)

end WhitneyApproximation

section LusinMetric

variable {E F : Type*} [MeasureSpace E]

/-- The **Lusin distance** between `f g : E → F` on a set `s : Set E`, defined by
`(volume {x ∈ s | f x ≠ g x}).toReal`. -/
noncomputable def lusinDist (s : Set E) (f g : E → F) : ℝ :=
  (volume {x ∈ s | f x ≠ g x}).toReal

/-- Definitional unfolding of `MeasureTheory.lusinDist`. -/
theorem lusinDist_def (s : Set E) (f g : E → F) :
    lusinDist s f g = (volume {x ∈ s | f x ≠ g x}).toReal :=
  rfl

@[simp, grind =]
theorem lusinDist_self (s : Set E) (f : E → F) : lusinDist s f f = 0 := by
  simp [lusinDist]

theorem lusinDist_comm (s : Set E) (f g : E → F) : lusinDist s f g = lusinDist s g f := by
  simp only [lusinDist, ne_comm]

theorem lusinDist_nonneg (s : Set E) (f g : E → F) : 0 ≤ lusinDist s f g :=
  ENNReal.toReal_nonneg

theorem lusinDist_triangle {s : Set E} (hs : volume s < ⊤) (f g h : E → F) :
    lusinDist s f h ≤ lusinDist s f g + lusinDist s g h := by
  have hsub : {x ∈ s | f x ≠ h x} ⊆ {x ∈ s | f x ≠ g x} ∪ {x ∈ s | g x ≠ h x} := fun x ⟨hx, hne⟩ ↦
    by_cases (fun hfg : f x = g x ↦ Or.inr ⟨hx, fun hgh ↦ hne (hfg.trans hgh)⟩)
      fun hfg ↦ Or.inl ⟨hx, hfg⟩
  have h1 : volume {x ∈ s | f x ≠ g x} ≠ ⊤ :=
    ((measure_mono (sep_subset s _)).trans_lt hs).ne
  have h2 : volume {x ∈ s | g x ≠ h x} ≠ ⊤ :=
    ((measure_mono (sep_subset s _)).trans_lt hs).ne
  rw [lusinDist, lusinDist, lusinDist, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    ((measure_mono hsub).trans (measure_union_le _ _))

theorem lusinDist_eq_zero_iff {s : Set E} (hs : volume s < ⊤) {f g : E → F} :
    lusinDist s f g = 0 ↔ volume {x ∈ s | f x ≠ g x} = 0 := by
  have hne : volume {x ∈ s | f x ≠ g x} ≠ ⊤ :=
    ((measure_mono (sep_subset s _)).trans_lt hs).ne
  rw [lusinDist, ENNReal.toReal_eq_zero_iff, or_iff_left hne]

/-- **Completeness of the Lusin Metric.** On a measurable set `s` of finite measure, any
Cauchy sequence of measurable functions `f : ℕ → E → F` converges in `lusinDist s` to a measurable
function `g : E → F`, and admits a subsequence eventually equal to `g` outside a null subset of `s`.
-/
theorem tendsto_lusinDist_of_cauchy [MeasurableSpace F] [MeasurableEq F] [Nonempty F]
    {s : Set E} (hs : MeasurableSet s) (hs_fin : volume s < ⊤) {f : ℕ → E → F}
    (hf_meas : ∀ k, Measurable (f k))
    (hf_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, lusinDist s (f m) (f n) < ε) :
    ∃ g : E → F, Measurable g ∧ Tendsto (fun k ↦ lusinDist s (f k) g) atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ N ⊆ s, MeasurableSet N ∧ volume N = 0 ∧
        ∀ x ∈ s \ N, ∀ᶠ ℓ in atTop, f (φ ℓ) x = g x := by
  classical
  have hN : ∀ ℓ : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, lusinDist s (f m) (f n) < (2⁻¹ : ℝ) ^ (ℓ + 2) :=
    fun ℓ ↦ hf_cauchy ((2⁻¹ : ℝ) ^ (ℓ + 2)) (by positivity)
  choose N hN_spec using hN
  let φ : ℕ → ℕ := Nat.rec (N 0) fun ℓ p ↦ max (p + 1) (N (ℓ + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun ℓ ↦
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hN_le_φ : ∀ ℓ, N ℓ ≤ φ ℓ
    | 0 => le_rfl
    | ℓ + 1 => le_max_right _ _
  have hφ_step : ∀ ℓ : ℕ, lusinDist s (f (φ ℓ)) (f (φ (ℓ + 1))) < (2⁻¹ : ℝ) ^ (ℓ + 2) := fun ℓ ↦
    hN_spec ℓ (φ ℓ) (hN_le_φ ℓ) (φ (ℓ + 1)) ((hN_le_φ ℓ).trans (hφ_strict (Nat.lt_succ_self ℓ)).le)
  let A : ℕ → Set E := fun ℓ ↦ {x ∈ s | f (φ ℓ) x = f (φ (ℓ + 1)) x}
  let B : ℕ → Set E := fun ℓ ↦ ⋂ i ≥ ℓ, A i
  let C : Set E := ⋃ ℓ : ℕ, B ℓ
  have hA_meas : ∀ ℓ, MeasurableSet (A ℓ) := fun ℓ ↦
    hs.inter (measurableSet_eq_fun (hf_meas (φ ℓ)) (hf_meas (φ (ℓ + 1))))
  have hB_meas : ∀ ℓ, MeasurableSet (B ℓ) := fun ℓ ↦
    .iInter fun i ↦ .iInter fun _ ↦ hA_meas i
  have hC_meas : MeasurableSet C := .iUnion hB_meas
  have hB_sub_s : ∀ ℓ, B ℓ ⊆ s := fun ℓ x hx ↦
    (mem_iInter.1 (mem_iInter.1 hx ℓ) le_rfl).1
  have hC_sub_s : C ⊆ s := iUnion_subset hB_sub_s
  have hB_eq : ∀ ℓ, ∀ x ∈ B ℓ, ∀ i ≥ ℓ, f (φ i) x = f (φ ℓ) x := fun ℓ x hx i hi ↦ by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hkA : x ∈ A k := mem_iInter.1 (mem_iInter.1 hx k) hk
      exact hkA.2.symm.trans ih
  let piece : ℕ → Set E := fun ℓ ↦ B ℓ \ ⋃ j ∈ Finset.range ℓ, B j
  have hpiece_meas : ∀ ℓ, MeasurableSet (piece ℓ) := fun ℓ ↦
    (hB_meas ℓ).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hB_meas j)
  let y₀ : F := Classical.arbitrary F
  let g : E → F := fun x ↦ if h : x ∈ C then f (φ (Nat.find (mem_iUnion.1 h))) x else y₀
  have hg_meas : Measurable g := fun t ht ↦ by
    have heq : g ⁻¹' t = (⋃ ℓ : ℕ, piece ℓ ∩ f (φ ℓ) ⁻¹' t) ∪ (if y₀ ∈ t then Cᶜ else ∅) := by
      ext x; by_cases hxC : x ∈ C
      · let m := Nat.find (mem_iUnion.1 hxC)
        have hm_mem : x ∈ piece m := ⟨Nat.find_spec (mem_iUnion.1 hxC), fun h ↦ by
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
          exact Nat.find_min (mem_iUnion.1 hxC) (Finset.mem_range.1 hj) hxj⟩
        have hm_uniq : ∀ ℓ, x ∈ piece ℓ → ℓ = m := fun ℓ hℓ ↦
          le_antisymm (le_of_not_gt fun hgt ↦ hℓ.2 (mem_biUnion (Finset.mem_range.2 hgt)
            (Nat.find_spec (mem_iUnion.1 hxC)))) (Nat.find_le hℓ.1)
        refine ⟨fun hx ↦ Or.inl (mem_iUnion.2 ⟨m, hm_mem, ?_⟩), ?_⟩
        · simpa [g, hxC, m] using hx
        · rintro (hx | hx)
          · obtain ⟨ℓ, hℓ, hxt⟩ := mem_iUnion.1 hx
            rw [hm_uniq ℓ hℓ] at hxt
            simpa [g, hxC, m] using hxt
          · split_ifs at hx with hy0
            · exact (hx hxC).elim
            · exact hx.elim
      · refine ⟨fun hx ↦ Or.inr ?_, ?_⟩
        · have hy0 : y₀ ∈ t := by simpa [g, hxC] using hx
          simp [hy0, hxC]
        · rintro (hx | hx)
          · obtain ⟨ℓ, hℓ, _⟩ := mem_iUnion.1 hx
            exact (hxC (mem_iUnion.2 ⟨ℓ, hℓ.1⟩)).elim
          · split_ifs at hx with hy0
            · simpa [g, hxC] using hy0
            · exact hx.elim
    rw [heq]
    refine (MeasurableSet.iUnion fun ℓ ↦ (hpiece_meas ℓ).inter (hf_meas (φ ℓ) ht)).union ?_
    split_ifs
    · exact hC_meas.compl
    · exact MeasurableSet.empty
  have hg_eq_B : ∀ ℓ, ∀ x ∈ B ℓ, g x = f (φ ℓ) x := fun ℓ x hxB ↦ by
    have hxC : x ∈ C := mem_iUnion.2 ⟨ℓ, hxB⟩
    have hm : Nat.find (mem_iUnion.1 hxC) ≤ ℓ := Nat.find_le hxB
    dsimp [g]; split_ifs
    exact (hB_eq _ x (Nat.find_spec (mem_iUnion.1 hxC)) ℓ hm).symm
  have hB_tail_vol : ∀ ℓ : ℕ, volume (s \ B ℓ) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (ℓ + 1)) := fun ℓ ↦ by
    have hsub : s \ B ℓ ⊆ ⋃ k : ℕ, {x ∈ s | f (φ (ℓ + k)) x ≠ f (φ (ℓ + k + 1)) x} :=
      fun x ⟨hxs, hxB⟩ ↦ by
      simp only [B, mem_iInter, not_forall] at hxB
      obtain ⟨i, hi, hiA⟩ := hxB
      refine mem_iUnion.2 ⟨i - ℓ, hxs, fun heq ↦ hiA ⟨hxs, ?_⟩⟩
      rwa [show ℓ + (i - ℓ) = i by omega] at heq
    have hsum_geo : (∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (ℓ + k + 2))) =
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ (ℓ + 1)) := by
      have hts : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (ℓ + 2) * (2⁻¹ : ℝ≥0∞) ^ k) =
          (2⁻¹ : ℝ≥0∞) ^ (ℓ + 1) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv,
          pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat, ← hts]
      refine tsum_congr fun k ↦ ?_
      rw [show (ℓ + k + 2 : ℕ) = (ℓ + 2) + k by omega, pow_add, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    calc volume (s \ B ℓ)
        ≤ volume (⋃ k : ℕ, {x ∈ s | f (φ (ℓ + k)) x ≠ f (φ (ℓ + k + 1)) x}) := measure_mono hsub
      _ ≤ ∑' k : ℕ, volume {x ∈ s | f (φ (ℓ + k)) x ≠ f (φ (ℓ + k + 1)) x} := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (ℓ + k + 2)) := by
          refine tsum_le_tsum fun k ↦ ?_
          have hfin : volume {x ∈ s | f (φ (ℓ + k)) x ≠ f (φ (ℓ + k + 1)) x} ≠ ⊤ :=
            ((measure_mono (sep_subset s _)).trans_lt hs_fin).ne
          rw [← ENNReal.ofReal_toReal hfin]
          exact ENNReal.ofReal_le_ofReal (hφ_step (ℓ + k)).le
      _ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (ℓ + 1)) := hsum_geo
  have hNC_vol : volume (s \ C) = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hle : ∀ ℓ : ℕ, volume (s \ C) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (ℓ + 1)) := fun ℓ ↦
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion B ℓ))).trans (hB_tail_vol ℓ)
    have htend : Tendsto (fun ℓ : ℕ ↦ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (ℓ + 1))) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1))
    exact ge_of_tendsto htend (Eventually.of_forall hle)
  have hsub_tend : Tendsto (fun ℓ ↦ lusinDist s (f (φ ℓ)) g) atTop (𝓝 0) := by
    have hle : ∀ ℓ : ℕ, lusinDist s (f (φ ℓ)) g ≤ (2⁻¹ : ℝ) ^ (ℓ + 1) := fun ℓ ↦ by
      have hsub : {x ∈ s | f (φ ℓ) x ≠ g x} ⊆ s \ B ℓ := fun x ⟨hxs, hne⟩ ↦
        ⟨hxs, fun hxB ↦ hne (hg_eq_B ℓ x hxB).symm⟩
      calc lusinDist s (f (φ ℓ)) g ≤ (volume (s \ B ℓ)).toReal :=
            ENNReal.toReal_mono ((measure_mono sdiff_subset).trans_lt hs_fin).ne
              (measure_mono hsub)
        _ ≤ (ENNReal.ofReal ((2⁻¹ : ℝ) ^ (ℓ + 1))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB_tail_vol ℓ)
        _ = (2⁻¹ : ℝ) ^ (ℓ + 1) := ENNReal.toReal_ofReal (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
      (fun ℓ ↦ lusinDist_nonneg s (f (φ ℓ)) g) hle
  have htend : Tendsto (fun k ↦ lusinDist s (f k) g) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hf_cauchy (ε / 2) (half_pos hε)
    rw [Metric.tendsto_atTop] at hsub_tend
    obtain ⟨L₀, hL₀⟩ := hsub_tend (ε / 2) (half_pos hε)
    let ℓ := max N₀ L₀
    refine ⟨N₀, fun k hk ↦ ?_⟩
    have h1 : lusinDist s (f k) (f (φ ℓ)) < ε / 2 :=
      hN₀ k hk (φ ℓ) ((le_max_left _ _).trans (hφ_strict.id_le ℓ))
    have h2 : lusinDist s (f (φ ℓ)) g < ε / 2 := by
      have := hL₀ ℓ (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (lusinDist_nonneg _ _ _)] at this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lusinDist_nonneg _ _ _)]
    exact (lusinDist_triangle hs_fin (f k) (f (φ ℓ)) g).trans_lt (by linarith)
  refine ⟨g, hg_meas, htend, φ, hφ_strict, s \ C, sdiff_subset, hs.diff hC_meas, hNC_vol, ?_⟩
  intro x ⟨hxs, hxNC⟩
  have hxC : x ∈ C := by by_contra hnot; exact hxNC ⟨hxs, hnot⟩
  obtain ⟨ℓ, hxB⟩ := mem_iUnion.1 hxC
  refine eventually_atTop.2 ⟨ℓ, fun i hi ↦ ?_⟩
  rw [hB_eq ℓ x hxB i hi, hg_eq_B ℓ x hxB]

end LusinMetric

end MeasureTheory
