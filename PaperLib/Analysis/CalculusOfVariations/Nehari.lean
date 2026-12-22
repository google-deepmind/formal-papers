/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.MountainPass

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nehari Manifold Minimax Principle and Radial Fiber Maximization

This module develops the Nehari manifold minimax principle on real normed and Banach spaces on top
of `PaperLib.Analysis.CalculusOfVariations.MountainPass`: the Nehari infimum API, Mountain Pass
path intersection with the Nehari manifold, radial fiber maximization and Nehari projection
existence/uniqueness criteria, the Nehari--Mountain Pass Palais--Smale sequence and ground-state
attainment theorems, and domain-authentic quartic and quadratic witnesses.

## Main declarations

- `TauCeti.nehariInfimum`, `TauCeti.nehariInfimum_def`, `TauCeti.nehariInfimum_le`,
  `TauCeti.le_nehariInfimum`, `TauCeti.le_nehariInfimum_iff`: Nehari infimum over
  `TauCeti.nehariManifold φ`.
- `TauCeti.exists_mem_nehariManifold_of_mem_originMountainPassPaths`,
  `TauCeti.nehariInfimum_le_originMountainPassLevel`: Mountain Pass paths cross the Nehari
  manifold and bound the Mountain Pass minimax level from below by `TauCeti.nehariInfimum φ`.
- `TauCeti.ray_max_at_one_of_sign_change`, `TauCeti.ray_max_at_one_of_antitone_radial_div`,
  `TauCeti.exists_mem_nehariManifold_of_ray`,
  `TauCeti.exists_mem_nehariManifold_and_hasDerivAt_zero_of_ray`,
  `TauCeti.eq_of_smul_mem_nehariManifold_of_strictAntiOn`: radial fiber maximization, existence,
  stationarity, and uniqueness of Nehari projections along rays.
- `TauCeti.originMountainPassLevel_le_of_ray_max`, `TauCeti.alpha_le_of_mem_nehariManifold`,
  `TauCeti.bddBelow_image_nehariManifold`, `TauCeti.le_nehariInfimum_of_sphere_barrier`,
  `TauCeti.exists_approx_critical_point_nehariInfimum`,
  `TauCeti.exists_isPalaisSmaleSeqAt_nehariInfimum`,
  `TauCeti.exists_groundState_of_isPalaisSmaleAt_nehariInfimum`: Nehari--Mountain Pass minimax
  sandwich, Palais--Smale sequences at `TauCeti.nehariInfimum φ`, and ground-state attainment.
- `TauCeti.nehariManifold_half_norm_sq_eq_empty`, `TauCeti.nehariManifold_quartic_eq_sphere`,
  `TauCeti.nehariInfimum_quartic`, `TauCeti.exists_nehari_minimax_witnesses`,
  `TauCeti.exists_nehari_groundState_witness_euclidean_fin_two`: positive and negative witnesses on
  nontrivial real inner product spaces and `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Filter Set Topology

namespace TauCeti

/-! ### Nehari infimum -/

section NehariInfimum
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The *Nehari infimum* `inf_{u ∈ nehariManifold φ} φ u` of a functional `φ : E → ℝ`. -/
noncomputable def nehariInfimum (φ : E → ℝ) : ℝ := sInf (φ '' nehariManifold φ)

/-- Definitional equality for `TauCeti.nehariInfimum`. -/
theorem nehariInfimum_def (φ : E → ℝ) : nehariInfimum φ = sInf (φ '' nehariManifold φ) := rfl

/-- Under `BddBelow (φ '' nehariManifold φ)`, `TauCeti.nehariInfimum φ ≤ φ u` for every
`u ∈ TauCeti.nehariManifold φ`. -/
theorem nehariInfimum_le {φ : E → ℝ} (hbdd : BddBelow (φ '' nehariManifold φ)) {u : E}
    (hu : u ∈ nehariManifold φ) : nehariInfimum φ ≤ φ u :=
  csInf_le hbdd (mem_image_of_mem φ hu)

/-- When `TauCeti.nehariManifold φ` is nonempty, any uniform lower bound `M ≤ φ u` on
`TauCeti.nehariManifold φ` bounds `TauCeti.nehariInfimum φ` from below. -/
theorem le_nehariInfimum {φ : E → ℝ} (hne : (nehariManifold φ).Nonempty) {M : ℝ}
    (hM : ∀ u ∈ nehariManifold φ, M ≤ φ u) : M ≤ nehariInfimum φ :=
  le_csInf (hne.image φ) <| by rintro _ ⟨u, hu, rfl⟩; exact hM u hu

/-- When `TauCeti.nehariManifold φ` is nonempty and `φ '' nehariManifold φ` is bounded below,
`M ≤ TauCeti.nehariInfimum φ` holds if and only if `M ≤ φ u` for all `u ∈ nehariManifold φ`. -/
theorem le_nehariInfimum_iff {φ : E → ℝ} (hne : (nehariManifold φ).Nonempty)
    (hbdd : BddBelow (φ '' nehariManifold φ)) {M : ℝ} :
    M ≤ nehariInfimum φ ↔ ∀ u ∈ nehariManifold φ, M ≤ φ u :=
  ⟨fun h _ hu ↦ h.trans (nehariInfimum_le hbdd hu), le_nehariInfimum hne⟩
end NehariInfimum

/-! ### Path intersection with the Nehari manifold -/

section PathIntersection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Nehari manifold path-intersection lemma.** Let `φ : E → ℝ` be $C^1$, `ρ > 0`, and `e : E`
with `ρ < ‖e‖`. If `0 < fderiv ℝ φ u u` on the punctured closed ball `0 < ‖u‖ ≤ ρ` and
`fderiv ℝ φ e e ≤ 0`, then every Mountain Pass path `γ ∈ TauCeti.originMountainPassPaths e`
intersects `TauCeti.nehariManifold φ`. -/
theorem exists_mem_nehariManifold_of_mem_originMountainPassPaths {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {e : E} {ρ : ℝ} (hρ : 0 < ρ) (hρe : ρ < ‖e‖)
    (hpos : ∀ u : E, 0 < ‖u‖ → ‖u‖ ≤ ρ → 0 < fderiv ℝ φ u u)
    (hend : fderiv ℝ φ e e ≤ 0) {γ : C(Icc (0 : ℝ) 1, E)}
    (hγ : γ ∈ originMountainPassPaths e) :
    ∃ t : Icc (0 : ℝ) 1, γ t ∈ nehariManifold φ := by
  obtain ⟨h0, h1⟩ := mem_originMountainPassPaths_iff.mp hγ
  let p : ℝ → E := fun s ↦ γ (projIcc 0 1 zero_le_one s)
  have hp_cont : Continuous p := γ.continuous.comp continuous_projIcc
  let g : ℝ → ℝ := fun s ↦ ‖p s‖
  have hg_cont : Continuous g := hp_cont.norm
  have hp0 : p 0 = 0 := by change γ (projIcc 0 1 zero_le_one 0) = 0; rw [projIcc_left, h0]
  have hp1 : p 1 = e := by change γ (projIcc 0 1 zero_le_one 1) = e; rw [projIcc_right, h1]
  have hg0 : g 0 = 0 := by simp [g, hp0]
  have hg1 : g 1 = ‖e‖ := by simp [g, hp1]
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | g s ≤ ρ}
  have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, by rw [hg0]; exact hρ.le⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hg_cont continuous_const)
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun hEq ↦ by
    linarith [show ‖e‖ ≤ ρ by simpa only [hEq, hg1] using ht₀_mem.2]
  have hgt_of_gt : ∀ s ∈ Ioc t₀ 1, ρ < g s := fun s hs ↦ by
    by_contra! hle
    exact (not_le_of_gt hs.1) (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩)
  have hgt₀ : g t₀ = ρ := le_antisymm ht₀_mem.2 <| by
    by_contra! hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) t₀ hlt
    let s : ℝ := t₀ + min ((1 - t₀) / 2) (δ / 2)
    have hs_gt : t₀ < s := by
      dsimp only [s]; linarith [lt_min (half_pos (sub_pos.mpr ht₀_lt_one)) (half_pos hδ_pos)]
    have hs_le : s ≤ 1 := by dsimp only [s]; linarith [min_le_left ((1 - t₀) / 2) (δ / 2)]
    have hs_ball : s ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      dsimp only [s]; linarith [min_le_right ((1 - t₀) / 2) (δ / 2)]
    exact (hδ hs_ball).not_ge (hgt_of_gt s ⟨hs_gt, hs_le⟩).le
  have hge_rho : ∀ s ∈ Icc t₀ 1, ρ ≤ g s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · exact hgt₀.ge
    · exact (hgt_of_gt s ⟨hlt, hs.2⟩).le
  let h : ℝ → ℝ := fun s ↦ fderiv ℝ φ (p s) (p s)
  have hh_cont : Continuous h :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hφ.continuous_fderiv one_ne_zero).comp hp_cont).prodMk hp_cont)
  have hht₀ : 0 < h t₀ := hpos (p t₀) (by rw [show ‖p t₀‖ = ρ from hgt₀]; exact hρ)
    (by rw [show ‖p t₀‖ = ρ from hgt₀])
  have hh1 : h 1 ≤ 0 := by simpa only [h, hp1] using hend
  obtain ⟨s, hs_mem, hhs⟩ :=
    intermediate_value_Icc' ht₀_lt_one.le hh_cont.continuousOn ⟨hh1, hht₀.le⟩
  have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1.trans hs_mem.1, hs_mem.2⟩
  have hps_eq : p s = γ ⟨s, hs_Icc⟩ := by simp [p, projIcc_of_mem zero_le_one hs_Icc]
  refine ⟨⟨s, hs_Icc⟩, mem_nehariManifold_iff.mpr ⟨fun hzero ↦ ?_, by simpa [h, hps_eq] using hhs⟩⟩
  have hnorm0 : g s = 0 := by rw [show g s = ‖p s‖ from rfl, hps_eq, hzero, norm_zero]
  linarith [hge_rho s hs_mem]

/-- **Lower bound on the Mountain Pass level by the Nehari infimum.** Under the hypotheses of
`TauCeti.exists_mem_nehariManifold_of_mem_originMountainPassPaths`, if `φ '' nehariManifold φ` is
bounded below, then `TauCeti.nehariInfimum φ ≤ TauCeti.originMountainPassLevel φ e`. -/
theorem nehariInfimum_le_originMountainPassLevel {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {e : E} {ρ : ℝ} (hρ : 0 < ρ) (hρe : ρ < ‖e‖)
    (hpos : ∀ u : E, 0 < ‖u‖ → ‖u‖ ≤ ρ → 0 < fderiv ℝ φ u u)
    (hend : fderiv ℝ φ e e ≤ 0) (hbdd : BddBelow (φ '' nehariManifold φ)) :
    nehariInfimum φ ≤ originMountainPassLevel φ e := by
  rw [originMountainPassLevel_def]; refine le_minimaxValue fun γ hγ ↦ ?_
  rw [← originMountainPassPaths_def] at hγ
  obtain ⟨t, ht⟩ := exists_mem_nehariManifold_of_mem_originMountainPassPaths
    hφ hρ hρe hpos hend hγ
  exact (nehariInfimum_le hbdd ht).trans (le_pathSupremum hφ.continuous γ t)
end PathIntersection

/-! ### Ray monotonicity and radial Nehari projection -/

section RayMonotonicity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma hasDerivAt_comp_smul {φ : E → ℝ} (hφ : Differentiable ℝ φ) (u : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ φ (t • u)) (fderiv ℝ φ (s • u) u) s := by
  have hray : HasDerivAt (fun t : ℝ ↦ t • u) u s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const u
  exact (hφ (s • u)).hasFDerivAt.comp_hasDerivAt s hray

/-- **Radial maximization from derivative sign change.** If `φ : E → ℝ` is differentiable,
`0 ≤ fderiv ℝ φ (t • u) u` for `t ∈ (0, 1]`, and `fderiv ℝ φ (t • u) u ≤ 0` for `t ≥ 1`, then
`φ (t • u) ≤ φ u` for every `t ≥ 0`. -/
theorem ray_max_at_one_of_sign_change {φ : E → ℝ} (hφ : Differentiable ℝ φ) {u : E}
    (hinc : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ fderiv ℝ φ (t • u) u)
    (hdec : ∀ t : ℝ, 1 ≤ t → fderiv ℝ φ (t • u) u ≤ 0) :
    ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u := by
  let g : ℝ → ℝ := fun t ↦ φ (t • u)
  have hg_diff : Differentiable ℝ g := fun s ↦ (hasDerivAt_comp_smul hφ u s).differentiableAt
  have hg_deriv (s : ℝ) : deriv g s = fderiv ℝ φ (s • u) u := (hasDerivAt_comp_smul hφ u s).deriv
  have hmono : MonotoneOn g (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun s hs ↦ by
        rw [interior_Icc] at hs; rw [hg_deriv s]; exact hinc s hs.1 hs.2.le
  have hanti : AntitoneOn g (Ici (1 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun s hs ↦ by
        rw [interior_Ici] at hs; rw [hg_deriv s]; exact hdec s hs.le
  intro t ht; have hg1 : g 1 = φ u := by simp [g]
  rcases le_total t 1 with ht1 | ht1
  · exact (hmono ⟨ht, ht1⟩ (right_mem_Icc.mpr zero_le_one) ht1).trans_eq hg1
  · exact (hanti self_mem_Ici ht1 ht1).trans_eq hg1

/-- **Radial maximization from antitonicity of `t ↦ fderiv ℝ φ (t • u) u / t`.** If `φ : E → ℝ` is
differentiable, `t ↦ fderiv ℝ φ (t • u) u / t` is antitone on `(0, ∞)`, and `fderiv ℝ φ u u = 0`,
then `φ (t • u) ≤ φ u` for every `t ≥ 0`. -/
theorem ray_max_at_one_of_antitone_radial_div {φ : E → ℝ} (hφ : Differentiable ℝ φ) {u : E}
    (hanti : AntitoneOn (fun t : ℝ ↦ fderiv ℝ φ (t • u) u / t) (Ioi 0))
    (hzero : fderiv ℝ φ u u = 0) :
    ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u := by
  refine ray_max_at_one_of_sign_change hφ (fun t ht ht1 ↦ ?_) (fun t ht1 ↦ ?_)
  · have hle := hanti ht zero_lt_one ht1
    simp only [one_smul, hzero, div_one] at hle
    exact ((div_nonneg_iff.mp hle).resolve_right fun h ↦ by linarith [h.2]).1
  · have hle := hanti zero_lt_one (zero_lt_one.trans_le ht1) ht1
    simp only [one_smul, hzero, div_one] at hle
    exact ((div_nonpos_iff.mp hle).resolve_left fun h ↦ by linarith [h.2]).1

/-- **Radial Nehari projection existence.** If `u ≠ 0`, `t ↦ fderiv ℝ φ (t • u) u` is continuous on
`[t₁, t₂]` (`0 < t₁ ≤ t₂`), positive at `t₁`, and nonpositive at `t₂`, then there exists
`t ∈ [t₁, t₂]` (`t > 0`) such that `t • u ∈ TauCeti.nehariManifold φ`. -/
theorem exists_mem_nehariManifold_of_ray {φ : E → ℝ} {u : E} (hu : u ≠ 0) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ φ (t • u) u) (Icc t₁ t₂))
    (hpos : 0 < fderiv ℝ φ (t₁ • u) u) (hneg : fderiv ℝ φ (t₂ • u) u ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ t ∈ Icc t₁ t₂ ∧ t • u ∈ nehariManifold φ := by
  obtain ⟨t, ht_mem, hht⟩ := intermediate_value_Icc' ht₁₂ hcont ⟨hneg, hpos.le⟩
  have ht_pos : 0 < t := ht₁.trans_le ht_mem.1
  have hht' : fderiv ℝ φ (t • u) u = 0 := hht
  refine ⟨t, ht_pos, ht_mem, mem_nehariManifold_iff.mpr ⟨smul_ne_zero ht_pos.ne' hu, ?_⟩⟩
  rw [map_smul, smul_eq_mul, hht', mul_zero]

/-- **Radial Nehari projection and scalar fiber stationarity.** If `φ : E → ℝ` is differentiable,
`u ≠ 0`, `t ↦ fderiv ℝ φ (t • u) u` is continuous on `[t₁, t₂]` (`0 < t₁ ≤ t₂`), positive at `t₁`,
and nonpositive at `t₂`, then there exists `t > 0` with `t • u ∈ TauCeti.nehariManifold φ` and
`HasDerivAt (fun s : ℝ ↦ φ (s • u)) 0 t`. -/
theorem exists_mem_nehariManifold_and_hasDerivAt_zero_of_ray {φ : E → ℝ}
    (hφ : Differentiable ℝ φ) {u : E} (hu : u ≠ 0) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ φ (t • u) u) (Icc t₁ t₂))
    (hpos : 0 < fderiv ℝ φ (t₁ • u) u) (hneg : fderiv ℝ φ (t₂ • u) u ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ t • u ∈ nehariManifold φ ∧ HasDerivAt (fun s : ℝ ↦ φ (s • u)) 0 t := by
  obtain ⟨t, ht_pos, -, ht_neh⟩ := exists_mem_nehariManifold_of_ray hu ht₁ ht₁₂ hcont hpos hneg
  have h := (mem_nehariManifold_iff.mp ht_neh).2; rw [map_smul, smul_eq_mul] at h
  exact ⟨t, ht_pos, ht_neh,
    (mul_eq_zero.mp h).resolve_left ht_pos.ne' ▸ hasDerivAt_comp_smul hφ u t⟩

/-- **Uniqueness of the radial Nehari projection.** If `t ↦ fderiv ℝ φ (t • u) u / t` is strictly
antitone on `(0, ∞)`, then at most one positive scalar `t > 0` places `t • u` on
`TauCeti.nehariManifold φ`. -/
theorem eq_of_smul_mem_nehariManifold_of_strictAntiOn {φ : E → ℝ} {u : E}
    (hanti : StrictAntiOn (fun t : ℝ ↦ fderiv ℝ φ (t • u) u / t) (Ioi 0))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (h₁ : t₁ • u ∈ nehariManifold φ) (h₂ : t₂ • u ∈ nehariManifold φ) : t₁ = t₂ := by
  have hz {t : ℝ} (ht : 0 < t) (hm : t • u ∈ nehariManifold φ) : fderiv ℝ φ (t • u) u = 0 := by
    have h := (mem_nehariManifold_iff.mp hm).2; rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left ht.ne'
  exact hanti.injOn ht₁ ht₂ (by simp [hz ht₁ h₁, hz ht₂ h₂])
end RayMonotonicity

/-! ### Ray upper bound and Nehari--Mountain Pass Palais--Smale theorem -/

section NehariMinimax
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Ray upper bound on the Mountain Pass level.** If `φ : E → ℝ` is continuous with `φ 0 ≤ 0` and
sphere barrier `(ρ, α)`, and `u : E` maximizes `φ` along `[0, ∞)` with `0 ≤ T`, `ρ < ‖T • u‖`, and
`φ (T • u) ≤ 0`, then `HasMountainPassGeometry φ (T • u) ρ α` and
`TauCeti.originMountainPassLevel φ (T • u) ≤ φ u`. -/
theorem originMountainPassLevel_le_of_ray_max {φ : E → ℝ} (hφ : Continuous φ) (hφ0 : φ 0 ≤ 0)
    {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hsphere : ∀ v : E, ‖v‖ = ρ → α ≤ φ v) {u : E} {T : ℝ}
    (hT : 0 ≤ T) (hray : ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u) (hnorm : ρ < ‖T • u‖)
    (hφT : φ (T • u) ≤ 0) :
    HasMountainPassGeometry φ (T • u) ρ α ∧ originMountainPassLevel φ (T • u) ≤ φ u := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  refine ⟨hasMountainPassGeometry_iff.mpr ⟨hρ, hα, hnorm, hφ0, hφT, hsphere⟩, ?_⟩
  refine (mountainPassLevel_le_pathSupremum hφ
    (straightLinePath_mem_mountainPassPaths (T • u))).trans <| (pathSupremum_le_iff hφ).mpr ?_
  intro t; rw [straightLinePath_apply, smul_smul]; exact hray ((t : ℝ) * T)
      (mul_nonneg t.property.1 hT)

/-- **Positive energy lower bound on the Nehari manifold.** If `φ` is bounded below by `α` on the
sphere of radius `ρ > 0` and `u ∈ TauCeti.nehariManifold φ` maximizes `φ` along its positive ray,
then `α ≤ φ u`. -/
theorem alpha_le_of_mem_nehariManifold {φ : E → ℝ} {ρ α : ℝ} (hρ : 0 < ρ)
    (hsphere : ∀ v : E, ‖v‖ = ρ → α ≤ φ v) {u : E} (hu : u ∈ nehariManifold φ)
    (hray : ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u) : α ≤ φ u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (mem_nehariManifold_iff.mp hu).1
  have ht_pos : 0 < ρ / ‖u‖ := div_pos hρ hu_pos
  have hnorm : ‖(ρ / ‖u‖) • u‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, div_mul_cancel₀ ρ hu_pos.ne']
  exact (hsphere _ hnorm).trans (hray (ρ / ‖u‖) ht_pos.le)

/-- Under a sphere barrier `α ≤ φ v` (`‖v‖ = ρ > 0`) and ray maximization at every point of
`TauCeti.nehariManifold φ`, the image `φ '' TauCeti.nehariManifold φ` is bounded below by `α`. -/
theorem bddBelow_image_nehariManifold {φ : E → ℝ} {ρ α : ℝ} (hρ : 0 < ρ)
    (hsphere : ∀ v : E, ‖v‖ = ρ → α ≤ φ v)
    (hray : ∀ u ∈ nehariManifold φ, ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u) :
    BddBelow (φ '' nehariManifold φ) :=
  ⟨α, by rintro _ ⟨u, hu, rfl⟩; exact alpha_le_of_mem_nehariManifold hρ hsphere hu (hray u hu)⟩

/-- Under a sphere barrier `α ≤ φ v` (`‖v‖ = ρ > 0`), ray maximization on
`TauCeti.nehariManifold φ`, and nonemptiness of `TauCeti.nehariManifold φ`,
`α ≤ TauCeti.nehariInfimum φ`. -/
theorem le_nehariInfimum_of_sphere_barrier {φ : E → ℝ} {ρ α : ℝ} (hρ : 0 < ρ)
    (hsphere : ∀ v : E, ‖v‖ = ρ → α ≤ φ v)
    (hray : ∀ u ∈ nehariManifold φ, ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u)
    (hne : (nehariManifold φ).Nonempty) : α ≤ nehariInfimum φ :=
  le_nehariInfimum hne fun u hu ↦ alpha_le_of_mem_nehariManifold hρ hsphere hu (hray u hu)
end Normed

section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- **Nehari--Mountain Pass approximate critical point theorem.** Let `φ : E → ℝ` be $C^1$ on a
real Banach space `E` with `φ 0 ≤ 0`, a positive sphere barrier `(ρ, α)`, positive radial
derivative on `0 < ‖v‖ ≤ ρ`, ray maximization at every point of `TauCeti.nehariManifold φ`, and
an admissible Mountain Pass endpoint `T • u` along each Nehari ray. If `TauCeti.nehariManifold φ`
is nonempty, then for every `ε > 0` there exists `v : E` with
`|φ v - TauCeti.nehariInfimum φ| ≤ ε` and `‖fderiv ℝ φ v‖ ≤ ε`. -/
theorem exists_approx_critical_point_nehariInfimum {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 ≤ 0) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hsphere : ∀ v : E, ‖v‖ = ρ → α ≤ φ v)
    (hpos : ∀ v : E, 0 < ‖v‖ → ‖v‖ ≤ ρ → 0 < fderiv ℝ φ v v)
    (hray : ∀ u ∈ nehariManifold φ, ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u)
    (hend : ∀ u ∈ nehariManifold φ,
      ∃ T : ℝ, 0 < T ∧ ρ < ‖T • u‖ ∧ φ (T • u) ≤ 0 ∧ fderiv ℝ φ (T • u) (T • u) ≤ 0)
    (hne : (nehariManifold φ).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, |φ v - nehariInfimum φ| ≤ ε ∧ ‖fderiv ℝ φ v‖ ≤ ε := by
  have hbdd : BddBelow (φ '' nehariManifold φ) := bddBelow_image_nehariManifold hρ hsphere hray
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ :=
    exists_lt_of_csInf_lt (hne.image φ) (lt_add_of_pos_right (nehariInfimum φ) hhalf)
  obtain ⟨T, hT, hnorm, hφT, hfdT⟩ := hend u hu
  obtain ⟨hmp, hhigh⟩ := originMountainPassLevel_le_of_ray_max hφ.continuous hφ0 hρ hα hsphere
    hT.le (hray u hu) hnorm hφT
  have hlow := nehariInfimum_le_originMountainPassLevel hφ hρ hnorm hpos hfdT hbdd
  obtain ⟨v, hv_val, hv_df⟩ := hmp.exists_approx_critical_point hφ hhalf
  refine ⟨v, ?_, hv_df.trans (half_le_self hε.le)⟩
  rw [abs_le] at hv_val ⊢; exact ⟨by linarith, by linarith⟩

/-- **Nehari--Mountain Pass Palais--Smale sequence theorem.** Under the hypotheses of
`TauCeti.exists_approx_critical_point_nehariInfimum`, `φ` admits a Palais--Smale sequence at
level `TauCeti.nehariInfimum φ`. -/
theorem exists_isPalaisSmaleSeqAt_nehariInfimum {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 ≤ 0) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hsphere : ∀ v : E, ‖v‖ = ρ → α ≤ φ v)
    (hpos : ∀ v : E, 0 < ‖v‖ → ‖v‖ ≤ ρ → 0 < fderiv ℝ φ v v)
    (hray : ∀ u ∈ nehariManifold φ, ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u)
    (hend : ∀ u ∈ nehariManifold φ,
      ∃ T : ℝ, 0 < T ∧ ρ < ‖T • u‖ ∧ φ (T • u) ≤ 0 ∧ fderiv ℝ φ (T • u) (T • u) ≤ 0)
    (hne : (nehariManifold φ).Nonempty) :
    ∃ v : ℕ → E, IsPalaisSmaleSeqAt φ (nehariInfimum φ) v := by
  choose v hv_val hv_df using fun n : ℕ ↦ exists_approx_critical_point_nehariInfimum
    hφ hφ0 hρ hα hsphere hpos hray hend hne (ε := ((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hval_lim : Tendsto (φ ∘ v) atTop (𝓝 (nehariInfimum φ)) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
        (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hv_val n)
  have hdf_lim : Tendsto (fun n ↦ ‖fderiv ℝ φ (v n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) hv_df
  exact ⟨v, isPalaisSmaleSeqAt_iff.mpr ⟨hval_lim, hdf_lim⟩⟩

/-- **Nehari ground-state existence theorem.** Under the hypotheses of
`TauCeti.exists_isPalaisSmaleSeqAt_nehariInfimum`, if additionally `φ` satisfies the Palais--Smale
condition at level `TauCeti.nehariInfimum φ`, then there exists a ground-state critical point
`u ∈ TauCeti.nehariManifold φ` attaining `φ u = TauCeti.nehariInfimum φ` and `fderiv ℝ φ u = 0`. -/
theorem exists_groundState_of_isPalaisSmaleAt_nehariInfimum {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 ≤ 0) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hsphere : ∀ v : E, ‖v‖ = ρ → α ≤ φ v)
    (hpos : ∀ v : E, 0 < ‖v‖ → ‖v‖ ≤ ρ → 0 < fderiv ℝ φ v v)
    (hray : ∀ u ∈ nehariManifold φ, ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u)
    (hend : ∀ u ∈ nehariManifold φ,
      ∃ T : ℝ, 0 < T ∧ ρ < ‖T • u‖ ∧ φ (T • u) ≤ 0 ∧ fderiv ℝ φ (T • u) (T • u) ≤ 0)
    (hne : (nehariManifold φ).Nonempty)
    (hps : IsPalaisSmaleAt φ (nehariInfimum φ)) :
    ∃ u ∈ nehariManifold φ, φ u = nehariInfimum φ ∧ fderiv ℝ φ u = 0 := by
  obtain ⟨v, hv_ps⟩ :=
    exists_isPalaisSmaleSeqAt_nehariInfimum hφ hφ0 hρ hα hsphere hpos hray hend hne
  obtain ⟨u, σ, hσ, hlim⟩ := isPalaisSmaleAt_iff.mp hps v hv_ps
  have hsub := hv_ps.comp_strictMono hσ
  have hφu : φ u = nehariInfimum φ :=
    tendsto_nhds_unique ((hφ.continuous.tendsto u).comp hlim) hsub.tendsto_apply
  have hcrit : fderiv ℝ φ u = 0 := norm_eq_zero.mp <| tendsto_nhds_unique
    (((hφ.continuous_fderiv one_ne_zero).norm.tendsto u).comp hlim) hsub.tendsto_norm_fderiv
  have hc_pos : 0 < φ u :=
    hφu.symm ▸ hα.trans_le (le_nehariInfimum_of_sphere_barrier hρ hsphere hray hne)
  exact ⟨u, mem_nehariManifold_of_fderiv_eq_zero (fun h0 ↦ by linarith [h0 ▸ hc_pos]) hcrit,
    hφu, hcrit⟩
end Banach
end NehariMinimax

/-! ### Domain-authentic quartic and quadratic witnesses -/

section Witnesses
private lemma hasFDerivAt_quartic_model {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    HasFDerivAt (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2 - (1 / 4) * ‖v‖ ^ 4)
      ((1 - ‖u‖ ^ 2) • innerSL ℝ u) u := by
  have hquad : HasFDerivAt (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2) (innerSL ℝ u) u := by
    convert (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1; ext w; simp
  have hquart : HasFDerivAt (fun v : E ↦ (1 / 4) * ‖v‖ ^ 4) ((‖u‖ ^ 2) • innerSL ℝ u) u := by
    have heq : (fun v : E ↦ (1 / 4) * ‖v‖ ^ 4) =
        (fun s : ℝ ↦ (1 / 4) * s ^ 2) ∘ (fun v : E ↦ ‖v‖ ^ 2) := by ext v; simp; ring
    rw [heq]
    have hg : HasDerivAt (fun s : ℝ ↦ (1 / 4) * s ^ 2) ((1 / 2) * ‖u‖ ^ 2) (‖u‖ ^ 2) := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ‖u‖ ^ 2) (‖u‖ ^ 2) := by
        simpa using hasDerivAt_pow 2 (‖u‖ ^ 2)
      convert hsq.const_mul (1 / 4) using 1; ring
    convert hg.comp_hasFDerivAt u (hasStrictFDerivAt_norm_sq u).hasFDerivAt using 1
    ext w; simp; ring
  convert hquad.sub hquart using 1; ext w; simp; ring

private lemma contDiff_quartic_model {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ 1 (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2 - (1 / 4) * ‖v‖ ^ 4) := by
  have heq : (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2 - (1 / 4) * ‖v‖ ^ 4) =
      fun v : E ↦ (1 / 2) * ‖v‖ ^ 2 - (1 / 4) * (‖v‖ ^ 2) ^ 2 := by ext v; ring
  rw [heq]
  exact (contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub
    (contDiff_const.mul ((contDiff_id.norm_sq ℝ).pow 2))

/-- On any real inner product space `E`, the quadratic functional `ψ u = (1 / 2) * ‖u‖ ^ 2` has
empty Nehari manifold. -/
theorem nehariManifold_half_norm_sq_eq_empty (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    nehariManifold (fun u : E ↦ (1 / 2) * ‖u‖ ^ 2) = ∅ := by
  ext u; simp only [mem_nehariManifold_iff, mem_empty_iff_false, iff_false, not_and]; intro hu
  rw [fderiv_half_norm_sq_apply_self (Differentiable.norm_sq ℝ differentiable_id u)]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)

/-- On any real inner product space `E`, the Nehari manifold of the quartic model
`φ u = (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4` is the unit sphere `{u : E | ‖u‖ = 1}`. -/
theorem nehariManifold_quartic_eq_sphere (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    nehariManifold (fun u : E ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4) = {u : E | ‖u‖ = 1} := by
  ext u; rw [mem_nehariManifold_iff, mem_ofPred_eq, (hasFDerivAt_quartic_model u).fderiv]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  refine ⟨fun ⟨hu, hzero⟩ ↦ ?_, fun hnorm ↦ ⟨fun h0 ↦ by simp [h0] at hnorm, by rw [hnorm]; ring⟩⟩
  have hsq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hsq_eq : ‖u‖ ^ 2 = 1 := by linarith [(mul_eq_zero.mp hzero).resolve_right hsq_ne]
  nlinarith [norm_nonneg u]

private lemma exists_unit_mem_nehariManifold_quartic (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ e₁ : E, ‖e₁‖ = 1 ∧
      e₁ ∈ nehariManifold (fun u : E ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let e₁ : E := ‖v₀‖⁻¹ • v₀
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀_pos), inv_mul_cancel₀ hv₀_pos.ne']
  exact ⟨e₁, he₁_norm, (nehariManifold_quartic_eq_sphere E).symm ▸ he₁_norm⟩

/-- On any nontrivial real inner product space `E`, the quartic model
`φ u = (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4` has Nehari infimum `1 / 4`. -/
theorem nehariInfimum_quartic (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] :
    nehariInfimum (fun u : E ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4) = 1 / 4 := by
  let φ : E → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4
  obtain ⟨e₁, he₁_norm, -⟩ := exists_unit_mem_nehariManifold_quartic E
  have himg : φ '' nehariManifold φ = {1 / 4} := by
    rw [nehariManifold_quartic_eq_sphere]; ext y
    simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨u, hu, hy⟩ ↦ by subst hy; dsimp only [φ]; rw [hu]; norm_num,
      fun hy ↦ ⟨e₁, he₁_norm, by subst hy; dsimp only [φ]; rw [he₁_norm]; norm_num⟩⟩
  rw [nehariInfimum_def, himg, csInf_singleton]

private lemma quartic_model_nehari_hypotheses (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    let φ : E → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4
    (∀ v : E, ‖v‖ = 1 / 2 → (7 / 64 : ℝ) ≤ φ v) ∧
    (∀ v : E, 0 < ‖v‖ → ‖v‖ ≤ 1 / 2 → 0 < fderiv ℝ φ v v) ∧
    (∀ u ∈ nehariManifold φ, ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u) ∧
    (∀ u ∈ nehariManifold φ,
      ∃ T : ℝ, 0 < T ∧ (1 / 2 : ℝ) < ‖T • u‖ ∧ φ (T • u) ≤ 0 ∧
        fderiv ℝ φ (T • u) (T • u) ≤ 0) := by
  let φ : E → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4
  refine ⟨fun v hv ↦ by dsimp only [φ]; rw [hv]; norm_num, ?_, ?_, ?_⟩
  · intro v hv0 hv1; rw [(hasFDerivAt_quartic_model v).fderiv]
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    have hsq_le : ‖v‖ ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_pos_of_pos hv0]
  · intro u hu
    refine ray_max_at_one_of_antitone_radial_div (contDiff_quartic_model.differentiable one_ne_zero)
      (fun a (ha : 0 < a) b (hb : 0 < b) hab ↦ ?_) (mem_nehariManifold_iff.mp hu).2
    have hu_norm : ‖u‖ = 1 := by rwa [nehariManifold_quartic_eq_sphere] at hu
    have hdiv (s : ℝ) (hs : 0 < s) : fderiv ℝ φ (s • u) u / s = 1 - s ^ 2 := by
      rw [(hasFDerivAt_quartic_model (s • u)).fderiv]
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, hu_norm, mul_one, one_pow, smul_eq_mul]
      field_simp [hs.ne']
    change fderiv ℝ φ (b • u) u / b ≤ fderiv ℝ φ (a • u) u / a
    rw [hdiv a ha, hdiv b hb]; nlinarith
  · intro u hu; have hu_norm : ‖u‖ = 1 := by rwa [nehariManifold_quartic_eq_sphere] at hu
    refine ⟨2, zero_lt_two, by rw [norm_smul, Real.norm_eq_abs, hu_norm]; norm_num,
      by dsimp only [φ]; rw [norm_smul, Real.norm_eq_abs, hu_norm]; norm_num, ?_⟩
    rw [(hasFDerivAt_quartic_model ((2 : ℝ) • u)).fderiv]
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
      norm_smul, Real.norm_eq_abs, hu_norm]
    norm_num

/-- **Positive and negative Nehari minimax witnesses on any nontrivial real inner product space.**
The quartic functional `φ u = (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4` satisfies all Nehari--Mountain
Pass minimax hypotheses (with sphere radius `1 / 2` and barrier `7 / 64`), has
`TauCeti.nehariInfimum φ = 1 / 4`, and attains a ground state, while `ψ u = (1 / 2) * ‖u‖ ^ 2` has
empty Nehari manifold. -/
theorem exists_nehari_minimax_witnesses (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ φ ψ : E → ℝ,
      ContDiff ℝ 1 φ ∧ φ 0 = 0 ∧
      (∀ v : E, ‖v‖ = 1 / 2 → (7 / 64 : ℝ) ≤ φ v) ∧
      (∀ v : E, 0 < ‖v‖ → ‖v‖ ≤ 1 / 2 → 0 < fderiv ℝ φ v v) ∧
      (∀ u ∈ nehariManifold φ, ∀ t : ℝ, 0 ≤ t → φ (t • u) ≤ φ u) ∧
      (∀ u ∈ nehariManifold φ,
        ∃ T : ℝ, 0 < T ∧ (1 / 2 : ℝ) < ‖T • u‖ ∧ φ (T • u) ≤ 0 ∧
          fderiv ℝ φ (T • u) (T • u) ≤ 0) ∧
      (nehariManifold φ).Nonempty ∧ nehariInfimum φ = 1 / 4 ∧
      (∃ u ∈ nehariManifold φ, φ u = nehariInfimum φ ∧ fderiv ℝ φ u = 0) ∧
      nehariManifold ψ = ∅ := by
  let φ : E → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4
  obtain ⟨e₁, he₁_norm, he₁_neh⟩ := exists_unit_mem_nehariManifold_quartic E
  obtain ⟨hsphere, hpos, hray, hend⟩ := quartic_model_nehari_hypotheses E
  refine ⟨φ, fun u ↦ (1 / 2) * ‖u‖ ^ 2, contDiff_quartic_model, by simp [φ], hsphere, hpos, hray,
    hend, ⟨e₁, he₁_neh⟩, nehariInfimum_quartic E, ⟨e₁, he₁_neh, ?_, ?_⟩,
    nehariManifold_half_norm_sq_eq_empty E⟩
  · rw [nehariInfimum_quartic E]; dsimp only [φ]; rw [he₁_norm]; norm_num
  · rw [(hasFDerivAt_quartic_model e₁).fderiv, he₁_norm]; simp

/-- **End-to-end Nehari ground-state witness on `EuclideanSpace ℝ (Fin 2)`.** On the concrete
Euclidean plane, the quartic model satisfies `TauCeti.IsPalaisSmaleAt φ (TauCeti.nehariInfimum φ)`
and attains a ground state via `TauCeti.exists_groundState_of_isPalaisSmaleAt_nehariInfimum`. -/
theorem exists_nehari_groundState_witness_euclidean_fin_two :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 φ ∧ IsPalaisSmaleAt φ (nehariInfimum φ) ∧ nehariInfimum φ = 1 / 4 ∧
      ∃ u ∈ nehariManifold φ, φ u = nehariInfimum φ ∧ fderiv ℝ φ u = 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let φ : E → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4
  have hps : IsPalaisSmaleAt φ (nehariInfimum φ) := isPalaisSmaleAt_iff.mpr fun v hv ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
      ((hasAmbrosettiRabinowitz_quartic E).isBounded_range_of_isPalaisSmaleSeqAt hv)
    obtain ⟨u, -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR (v n) (mem_range_self n)
    exact ⟨u, σ, hσ, hlim⟩
  obtain ⟨e₁, -, he₁_neh⟩ := exists_unit_mem_nehariManifold_quartic E
  obtain ⟨hsphere, hpos, hray, hend⟩ := quartic_model_nehari_hypotheses E
  exact ⟨φ, contDiff_quartic_model, hps, nehariInfimum_quartic E,
    exists_groundState_of_isPalaisSmaleAt_nehariInfimum contDiff_quartic_model (by simp [φ])
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 7 / 64)
      hsphere hpos hray hend ⟨e₁, he₁_neh⟩ hps⟩
end Witnesses
end TauCeti
