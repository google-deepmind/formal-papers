/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Affine.MazurUlam

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Mankiewicz's Ball Extension Theorem, Sphere Uniqueness, and the Mazur--Ulam Property

This module establishes Mankiewicz's extension theorem for surjective isometries between centered
closed balls in arbitrary real normed spaces (without completeness), radial uniqueness and
complex-linearity criteria for extensions from unit spheres, and the Mazur--Ulam property for real
normed spaces.

## Main declarations

* `IsometryEquiv.map_zero_of_closedBall`: any surjective isometry
  `Metric.closedBall (0 : E) r ≃ᵢ Metric.closedBall (0 : F) r` (`0 < r`) maps `0` to `0`.
* `IsometryEquiv.extendOfClosedBall`, `IsometryEquiv.extendOfClosedBall_apply`,
  `IsometryEquiv.extendOfClosedBall_symm`, `IsometryEquiv.extendOfClosedUnitBall`,
  `IsometryEquiv.extendOfClosedUnitBall_apply`, `IsometryEquiv.extendOfClosedUnitBall_symm`:
  canonical real-linear isometric extension `E ≃ₗᵢ[ℝ] F` of a surjective isometry between centered
  closed balls.
* `IsometryEquiv.existsUnique_linearIsometryEquiv_of_closedBall`,
  `IsometryEquiv.existsUnique_linearIsometryEquiv_of_closedUnitBall`: existence and uniqueness of
  the real-linear isometric extension from centered closed balls.
* `LinearMap.apply_eq_norm_smul_of_eqOn_sphere`, `LinearIsometryEquiv.eq_of_eqOn_sphere`,
  `LinearMap.isComplexLinear_of_eqOn_sphere_iff`: radial uniqueness and complex-linearity
  characterization for linear maps agreeing on the unit sphere.
* `NormedSpace.HasMazurUlamProperty`, `NormedSpace.hasMazurUlamProperty_iff`,
  `NormedSpace.HasMazurUlamProperty.existsUnique_linearIsometryEquiv`,
  `NormedSpace.HasMazurUlamProperty.of_linearIsometryEquiv`,
  `NormedSpace.hasMazurUlamProperty_iff_of_linearIsometryEquiv`,
  `NormedSpace.hasMazurUlamProperty_real`: the Mazur--Ulam property, uniqueness, isometric
  invariance, and a nontrivial witness on `ℝ`.
* `IsometryEquiv.closedBall_embedding_not_map_zero_witness`,
  `LinearMap.complexConj_not_complexLinear_witness`: sharpness witnesses on `ℝ` and `ℂ`.

## References

* Soon-Mo Jung, *Extension of isometries in real Hilbert spaces*, arXiv:2112.13563 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Set Metric

/-! ### Mankiewicz's Ball Extension Theorem -/

namespace IsometryEquiv

section MapZero

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every surjective isometry between centered closed balls of positive radius preserves the
origin. -/
theorem map_zero_of_closedBall {r : ℝ} (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r)
    (hr : 0 < r) : (G ⟨0, mem_closedBall_self hr.le⟩ : F) = 0 := by
  set y₀ : F := (G ⟨0, mem_closedBall_self hr.le⟩).val
  by_contra hy0
  have hnorm_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy0
  set z : F := -(r / ‖y₀‖) • y₀
  have hz_mem : z ∈ closedBall (0 : F) r := by
    rw [mem_closedBall_zero_iff]
    simp only [z, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hnorm_pos.le)]
    field_simp [hnorm_pos.ne']
    exact le_rfl
  set x : closedBall (0 : E) r := G.symm ⟨z, hz_mem⟩
  have hdist : dist y₀ z = ‖(x : E)‖ := by
    have h1 : dist (G ⟨0, mem_closedBall_self hr.le⟩) (G x) =
        dist (⟨0, mem_closedBall_self hr.le⟩ : closedBall (0 : E) r) x := G.dist_eq _ _
    simpa only [Subtype.dist_eq, apply_symm_apply, dist_zero_left, y₀, x] using h1
  have hdist_calc : dist y₀ z = ‖y₀‖ + r := by
    rw [dist_eq_norm, show y₀ - z = (1 + r / ‖y₀‖) • y₀ by
      simp only [z, add_smul, one_smul, neg_smul, sub_neg_eq_add]]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hnorm_pos.ne']
  have hx_le : ‖(x : E)‖ ≤ r := mem_closedBall_zero_iff.mp x.property
  linarith

private lemma norm_apply_of_closedBall {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r)
    (x : closedBall (0 : E) r) : ‖(G x : F)‖ = ‖(x : E)‖ := by
  have h0 := G.map_zero_of_closedBall hr
  have h1 := G.dist_eq x ⟨0, mem_closedBall_self hr.le⟩
  simpa only [Subtype.dist_eq, h0, dist_zero_right] using h1

end MapZero

section Mankiewicz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Point reflection `w ↦ v - w` on the symmetric lens `{w | dist w 0 ≤ ‖v‖ ∧ dist w v ≤ ‖v‖}`. -/
private noncomputable def lensRefl {V : Type*} [NormedAddCommGroup V] (v : V) :
    ({w : V | dist w 0 ≤ ‖v‖ ∧ dist w v ≤ ‖v‖} : Set V) ≃ᵢ
      ({w : V | dist w 0 ≤ ‖v‖ ∧ dist w v ≤ ‖v‖} : Set V) where
  toFun w := ⟨v - w.val, by
    refine ⟨?_, ?_⟩
    · rw [dist_zero_right, ← dist_eq_norm, dist_comm]
      exact w.property.2
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_zero_right]
      exact w.property.1⟩
  invFun w := ⟨v - w.val, by
    refine ⟨?_, ?_⟩
    · rw [dist_zero_right, ← dist_eq_norm, dist_comm]
      exact w.property.2
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_zero_right]
      exact w.property.1⟩
  left_inv w := Subtype.ext (sub_sub_cancel v w.val)
  right_inv w := Subtype.ext (sub_sub_cancel v w.val)
  isometry_toFun := Isometry.of_dist_eq fun w₁ w₂ => by
    change dist (v - w₁.val) (v - w₂.val) = dist w₁.val w₂.val
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]

private lemma midpoint_fixed_lens {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    let W : Set V := {w : V | dist w 0 ≤ ‖v‖ ∧ dist w v ≤ ‖v‖}
    let z0 : W := ⟨0, by exact ⟨by simp [norm_nonneg], by simp [dist_zero_left]⟩⟩
    let zv : W := ⟨v, by exact ⟨by simp [dist_zero_right], by simp [norm_nonneg]⟩⟩
    let zm : W := ⟨(2⁻¹ : ℝ) • v, by
      refine ⟨?_, ?_⟩
      · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [norm_nonneg v]
      · rw [dist_eq_norm, show (2⁻¹ : ℝ) • v - v = -((2⁻¹ : ℝ) • v) by module,
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [norm_nonneg v]⟩
    ∀ e : W ≃ᵢ W, e z0 = z0 → e zv = zv → e zm = zm := by
  intro W z0 zv zm
  set s : Set (W ≃ᵢ W) := {e | e z0 = z0 ∧ e zv = zv}
  have hs_ne : Nonempty s := ⟨⟨IsometryEquiv.refl W, rfl, rfl⟩⟩
  have h_bdd : BddAbove (range fun e : s => dist ((e : W ≃ᵢ W) zm) zm) := by
    refine ⟨dist z0 zm + dist z0 zm, forall_mem_range.2 <| Subtype.forall.2 ?_⟩
    rintro e ⟨hx, _⟩
    calc
      dist (e zm) zm ≤ dist (e zm) z0 + dist z0 zm := dist_triangle (e zm) z0 zm
      _ = dist (e z0) (e zm) + dist z0 zm := by rw [hx, dist_comm]
      _ = dist z0 zm + dist z0 zm := by rw [e.dist_eq z0 zm]
  set R : W ≃ᵢ W := lensRefl v
  set f : (W ≃ᵢ W) → (W ≃ᵢ W) := fun e => ((e.trans R).trans e.symm).trans R
  have hf_dist : ∀ e : W ≃ᵢ W, dist (f e zm) zm = 2 * dist (e zm) zm := by
    intro e
    have h1 : dist (f e zm) zm = dist (e.symm (R (e zm))) zm := by
      change dist (v - (e.symm (R (e zm)) : V)) ((2⁻¹ : ℝ) • v) =
        dist (e.symm (R (e zm)) : V) ((2⁻¹ : ℝ) • v)
      rw [dist_eq_norm, dist_eq_norm,
        show v - (e.symm (R (e zm)) : V) - (2⁻¹ : ℝ) • v =
          -((e.symm (R (e zm)) : V) - (2⁻¹ : ℝ) • v) by module,
        norm_neg]
    have h2 : dist (e.symm (R (e zm))) zm = dist (R (e zm)) (e zm) := by
      rw [← e.dist_eq, e.apply_symm_apply]
    have h3 : dist (R (e zm)) (e zm) = 2 * dist (e zm) zm := by
      change dist (v - (e zm : V)) (e zm : V) = 2 * dist (e zm : V) ((2⁻¹ : ℝ) • v)
      rw [dist_eq_norm, dist_eq_norm,
        show v - (e zm : V) - (e zm : V) = -((2 : ℝ) • ((e zm : V) - (2⁻¹ : ℝ) • v)) by
          module,
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [h1, h2, h3]
  have hRz0 : R z0 = zv := Subtype.ext (by simp [R, lensRefl, z0, zv])
  have hRzv : R zv = z0 := Subtype.ext (by simp [R, lensRefl, z0, zv])
  have hf_maps_to : MapsTo f s s := by
    rintro e ⟨hx, hy⟩
    constructor
    · simp only [f, trans_apply, hx, hRz0, e.symm_apply_eq.2 hy.symm, hRzv]
    · simp only [f, trans_apply, hy, hRzv, e.symm_apply_eq.2 hx.symm, hRz0]
  set c : ℝ := ⨆ e : s, dist ((e : W ≃ᵢ W) zm) zm
  have hc : c ≤ c / 2 := by
    apply ciSup_le
    rintro ⟨e, he⟩
    simp only [le_div_iff₀' (zero_lt_two' ℝ), ← hf_dist]
    exact le_ciSup h_bdd ⟨f e, hf_maps_to he⟩
  have hc0 : c ≤ 0 := by linarith
  intro e hx hy
  exact dist_le_zero.1 (le_trans (le_ciSup h_bdd ⟨e, hx, hy⟩) hc0)

private lemma map_half_of_closedBall {r : ℝ} (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r)
    (hr : 0 < r) (v : closedBall (0 : E) r) :
    (G ⟨(2⁻¹ : ℝ) • (v : E), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hv : ‖(v : E)‖ ≤ r := mem_closedBall_zero_iff.mp v.property
      linarith [norm_nonneg (v : E)]⟩ : F) = (2⁻¹ : ℝ) • (G v : F) := by
  have hG0 := G.map_zero_of_closedBall hr
  have hG0' : G.symm ⟨0, mem_closedBall_self hr.le⟩ = ⟨0, mem_closedBall_self hr.le⟩ := by
    rw [symm_apply_eq]
    exact Subtype.ext hG0.symm
  have hnorm_v : ‖(G v : F)‖ = ‖(v : E)‖ := norm_apply_of_closedBall G hr v
  have hv_le : ‖(v : E)‖ ≤ r := mem_closedBall_zero_iff.mp v.property
  set W : Set E := {w : E | dist w 0 ≤ ‖(v : E)‖ ∧ dist w (v : E) ≤ ‖(v : E)‖}
  set W' : Set F := {w' : F | dist w' 0 ≤ ‖(G v : F)‖ ∧ dist w' (G v : F) ≤ ‖(G v : F)‖}
  have hW_sub : ∀ w ∈ W, w ∈ closedBall (0 : E) r := fun w hw =>
    mem_closedBall_zero_iff.mpr (by simpa [dist_zero_right] using hw.1.trans hv_le)
  have hW'_sub : ∀ w' ∈ W', w' ∈ closedBall (0 : F) r := fun w' hw' =>
    mem_closedBall_zero_iff.mpr (by
      simpa [dist_zero_right] using hw'.1.trans (hnorm_v.symm ▸ hv_le))
  let GW : W ≃ᵢ W' :=
    { toFun := fun w => ⟨(G ⟨w.val, hW_sub w.val w.property⟩ : F), by
        refine ⟨?_, ?_⟩
        · have h1 := G.dist_eq ⟨w.val, hW_sub w.val w.property⟩ ⟨0, mem_closedBall_self hr.le⟩
          simpa only [Subtype.dist_eq, hG0, hnorm_v] using h1.le.trans w.property.1
        · have h1 := G.dist_eq ⟨w.val, hW_sub w.val w.property⟩ v
          simpa only [Subtype.dist_eq, hnorm_v] using h1.le.trans w.property.2⟩
      invFun := fun w' => ⟨(G.symm ⟨w'.val, hW'_sub w'.val w'.property⟩ : E), by
        refine ⟨?_, ?_⟩
        · have h1 := G.symm.dist_eq ⟨w'.val, hW'_sub w'.val w'.property⟩ ⟨0,
          mem_closedBall_self hr.le⟩
          simpa only [Subtype.dist_eq, hG0', ← hnorm_v] using h1.le.trans w'.property.1
        · have h1 := G.symm.dist_eq ⟨w'.val, hW'_sub w'.val w'.property⟩ (G v)
          simpa only [Subtype.dist_eq, symm_apply_apply, ← hnorm_v] using h1.le.trans w'.property.2⟩
      left_inv := fun w => Subtype.ext (by
        change (G.symm (G ⟨w.val, hW_sub w.val w.property⟩) : E) = w.val
        exact congrArg Subtype.val (G.symm_apply_apply ⟨w.val, hW_sub w.val w.property⟩))
      right_inv := fun w' => Subtype.ext (by
        change (G (G.symm ⟨w'.val, hW'_sub w'.val w'.property⟩) : F) = w'.val
        exact congrArg Subtype.val (G.apply_symm_apply ⟨w'.val, hW'_sub w'.val w'.property⟩))
      isometry_toFun := fun w₁ w₂ =>
        G.isometry ⟨w₁.val, hW_sub w₁.val w₁.property⟩ ⟨w₂.val, hW_sub w₂.val w₂.property⟩ }
  set e : W ≃ᵢ W := ((GW.trans (lensRefl (G v : F))).trans GW.symm).trans (lensRefl (v : E))
  set z0 : W := ⟨0, ⟨by simp [norm_nonneg], by simp [dist_zero_left]⟩⟩
  set zv : W := ⟨(v : E), ⟨by simp [dist_zero_right], by simp [norm_nonneg]⟩⟩
  set zm : W := ⟨(2⁻¹ : ℝ) • (v : E), by
    refine ⟨?_, ?_⟩
    · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith [norm_nonneg (v : E)]
    · rw [dist_eq_norm, show (2⁻¹ : ℝ) • (v : E) - (v : E) = -((2⁻¹ : ℝ) • (v : E)) by module,
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith [norm_nonneg (v : E)]⟩
  set z0' : W' := ⟨0, ⟨by simp [norm_nonneg], by simp [dist_zero_left]⟩⟩
  set zv' : W' := ⟨(G v : F), ⟨by simp [dist_zero_right], by simp [norm_nonneg]⟩⟩
  have hGW0 : GW z0 = z0' := Subtype.ext hG0
  have hGWv : GW zv = zv' := Subtype.ext rfl
  have hR'0 : lensRefl (G v : F) z0' = zv' := Subtype.ext (sub_zero _)
  have hR'v : lensRefl (G v : F) zv' = z0' := Subtype.ext (sub_self _)
  have hR0 : lensRefl (v : E) z0 = zv := Subtype.ext (sub_zero _)
  have hRv : lensRefl (v : E) zv = z0 := Subtype.ext (sub_self _)
  have he0 : e z0 = z0 := by
    simp only [e, trans_apply, hGW0, hR'0, ← hGWv, symm_apply_apply, hRv]
  have hev : e zv = zv := by
    simp only [e, trans_apply, hGWv, hR'v, ← hGW0, symm_apply_apply, hR0]
  have hem : e zm = zm := midpoint_fixed_lens (v : E) e he0 hev
  have hRzm : lensRefl (v : E) zm = zm := Subtype.ext (by
    change (v : E) - (2⁻¹ : ℝ) • (v : E) = (2⁻¹ : ℝ) • (v : E)
    module)
  have h1 : lensRefl (G v : F) (GW zm) = GW zm := by
    have h2 : (lensRefl (v : E)) (GW.symm (lensRefl (G v : F) (GW zm))) = zm := hem
    have h3 : GW.symm (lensRefl (G v : F) (GW zm)) = zm :=
      (lensRefl (v : E)).injective (h2.trans hRzm.symm)
    simpa only [apply_symm_apply] using congrArg GW h3
  have hfix : (G v : F) - (GW zm : F) = (GW zm : F) := congrArg Subtype.val h1
  have htwo : (2 : ℝ) • (GW zm : F) = (G v : F) := by
    rw [two_smul, ← sub_eq_iff_eq_add.mp hfix]
  have hhalf : (GW zm : F) = (2⁻¹ : ℝ) • (G v : F) := by
    rw [← htwo, smul_smul]
    norm_num
  exact hhalf

private lemma map_pow_inv_two_of_closedBall {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r) :
    ∀ (n : ℕ) (v : closedBall (0 : E) r),
      (G ⟨(2⁻¹ : ℝ) ^ n • (v : E), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        have h2 : ‖(v : E)‖ ≤ r := mem_closedBall_zero_iff.mp v.property
        nlinarith [norm_nonneg (v : E)]⟩ : F) = (2⁻¹ : ℝ) ^ n • (G v : F)
  | 0, v => by simp
  | n + 1, v => by
    have hmem : (2⁻¹ : ℝ) ^ n • (v : E) ∈ closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have h2 : ‖(v : E)‖ ≤ r := mem_closedBall_zero_iff.mp v.property
      nlinarith [norm_nonneg (v : E)]
    have hstep := map_half_of_closedBall G hr ⟨(2⁻¹ : ℝ) ^ n • (v : E), hmem⟩
    have hih := map_pow_inv_two_of_closedBall G hr n v
    have hsmul : (2⁻¹ : ℝ) ^ (n + 1) • (v : E) = (2⁻¹ : ℝ) • ((2⁻¹ : ℝ) ^ n • (v : E)) := by
      rw [pow_succ', mul_smul]
    have hsub : (⟨(2⁻¹ : ℝ) ^ (n + 1) • (v : E), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : (2⁻¹ : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        have h2 : ‖(v : E)‖ ≤ r := mem_closedBall_zero_iff.mp v.property
        nlinarith [norm_nonneg (v : E)]⟩ : closedBall (0 : E) r) =
        ⟨(2⁻¹ : ℝ) • ((2⁻¹ : ℝ) ^ n • (v : E)), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
          have h2 : ‖(2⁻¹ : ℝ) ^ n • (v : E)‖ ≤ r := mem_closedBall_zero_iff.mp hmem
          linarith [norm_nonneg ((2⁻¹ : ℝ) ^ n • (v : E))]⟩ := Subtype.ext hsmul
    calc
      (G ⟨(2⁻¹ : ℝ) ^ (n + 1) • (v : E), _⟩ : F)
          = (G ⟨(2⁻¹ : ℝ) • ((2⁻¹ : ℝ) ^ n • (v : E)), _⟩ : F) :=
            congrArg (fun z : closedBall (0 : E) r => (G z : F)) hsub
      _ = (2⁻¹ : ℝ) • (G ⟨(2⁻¹ : ℝ) ^ n • (v : E), hmem⟩ : F) := hstep
      _ = (2⁻¹ : ℝ) • ((2⁻¹ : ℝ) ^ n • (G v : F)) := by rw [hih]
      _ = (2⁻¹ : ℝ) ^ (n + 1) • (G v : F) := by rw [pow_succ', mul_smul]

private lemma exists_pow_inv_two_mem_closedBall {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℝ} (hr : 0 < r) (x : V) :
    ∃ n : ℕ, (2⁻¹ : ℝ) ^ n • x ∈ closedBall (0 : V) r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / r)
  refine ⟨n, ?_⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpow : (n : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast Nat.lt_two_pow_self (n := n)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [inv_pow, inv_mul_le_iff₀ h2n]
  have h1 : ‖x‖ < r * (n : ℝ) := by
    rwa [div_lt_iff₀ hr, mul_comm] at hn
  nlinarith

private noncomputable def extendBallFun {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r) (x : E) : F :=
  let n := Classical.choose (exists_pow_inv_two_mem_closedBall hr x)
  (2 : ℝ) ^ n • (G ⟨(2⁻¹ : ℝ) ^ n • x,
    Classical.choose_spec (exists_pow_inv_two_mem_closedBall hr x)⟩ : F)

private lemma extendBallFun_eq_of_mem {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r)
    {x : E} {n : ℕ} (hn : (2⁻¹ : ℝ) ^ n • x ∈ closedBall (0 : E) r) :
    extendBallFun G hr x = (2 : ℝ) ^ n • (G ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩ : F) := by
  have hle : ∀ {a b : ℕ} (ha : (2⁻¹ : ℝ) ^ a • x ∈ closedBall (0 : E) r)
      (hb : (2⁻¹ : ℝ) ^ b • x ∈ closedBall (0 : E) r), a ≤ b →
      (2 : ℝ) ^ a • (G ⟨(2⁻¹ : ℝ) ^ a • x, ha⟩ : F) =
        (2 : ℝ) ^ b • (G ⟨(2⁻¹ : ℝ) ^ b • x, hb⟩ : F) := by
    intro a b ha hb hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hstep := map_pow_inv_two_of_closedBall G hr k ⟨(2⁻¹ : ℝ) ^ a • x, ha⟩
    have hval : (2⁻¹ : ℝ) ^ (a + k) • x = (2⁻¹ : ℝ) ^ k • ((2⁻¹ : ℝ) ^ a • x) := by
      rw [smul_smul, ← pow_add, add_comm]
    have hsub : (⟨(2⁻¹ : ℝ) ^ (a + k) • x, hb⟩ : closedBall (0 : E) r) =
        ⟨(2⁻¹ : ℝ) ^ k • ((2⁻¹ : ℝ) ^ a • x), by rwa [← hval]⟩ := Subtype.ext hval
    rw [hsub, hstep, pow_add, smul_smul, mul_assoc]
    have hcancel : (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hcancel, mul_one]
  set m := Classical.choose (exists_pow_inv_two_mem_closedBall hr x)
  have hm := Classical.choose_spec (exists_pow_inv_two_mem_closedBall hr x)
  change (2 : ℝ) ^ m • (G ⟨(2⁻¹ : ℝ) ^ m • x, hm⟩ : F) =
    (2 : ℝ) ^ n • (G ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩ : F)
  rcases le_total m n with hmn | hnm
  · exact hle hm hn hmn
  · exact (hle hn hm hnm).symm

private lemma extendBallFun_dist {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r) (x y : E) :
    dist (extendBallFun G hr x) (extendBallFun G hr y) = dist x y := by
  obtain ⟨n₁, hn₁⟩ := exists_pow_inv_two_mem_closedBall hr x
  obtain ⟨n₂, hn₂⟩ := exists_pow_inv_two_mem_closedBall hr y
  set n := max n₁ n₂
  have hnx : (2⁻¹ : ℝ) ^ n • x ∈ closedBall (0 : E) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ n₁ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left _ _)
    have h2 : (2⁻¹ : ℝ) ^ n₁ * ‖x‖ ≤ r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at hn₁
      exact hn₁
    nlinarith [norm_nonneg x]
  have hny : (2⁻¹ : ℝ) ^ n • y ∈ closedBall (0 : E) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ n₂ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _)
    have h2 : (2⁻¹ : ℝ) ^ n₂ * ‖y‖ ≤ r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at hn₂
      exact hn₂
    nlinarith [norm_nonneg y]
  rw [extendBallFun_eq_of_mem G hr hnx, extendBallFun_eq_of_mem G hr hny]
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity)]
  have hGdist : dist (G ⟨(2⁻¹ : ℝ) ^ n • x, hnx⟩ : F) (G ⟨(2⁻¹ : ℝ) ^ n • y, hny⟩ : F) =
      dist ((2⁻¹ : ℝ) ^ n • x) ((2⁻¹ : ℝ) ^ n • y) := G.dist_eq _ _
  rw [hGdist, dist_smul₀, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  have hcancel : (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hcancel, one_mul]

private lemma extendBallFun_left_inv {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r) (x : E) :
    extendBallFun G.symm hr (extendBallFun G hr x) = x := by
  obtain ⟨n, hn⟩ := exists_pow_inv_two_mem_closedBall hr x
  rw [extendBallFun_eq_of_mem G hr hn]
  have hval : (2⁻¹ : ℝ) ^ n • ((2 : ℝ) ^ n • (G ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩ : F)) =
      (G ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩ : F) := by
    rw [smul_smul, ← mul_pow]
    norm_num
  have hny : (2⁻¹ : ℝ) ^ n • ((2 : ℝ) ^ n • (G ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩ : F)) ∈
      closedBall (0 : F) r := hval.symm ▸ (G ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩).property
  rw [extendBallFun_eq_of_mem G.symm hr hny]
  have hsub : (⟨(2⁻¹ : ℝ) ^ n • ((2 : ℝ) ^ n • (G ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩ : F)), hny⟩ :
      closedBall (0 : F) r) = G ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩ := Subtype.ext hval
  rw [hsub, symm_apply_apply, smul_smul, ← mul_pow]
  norm_num

/-- **Mankiewicz's Extension Theorem** (centered closed balls): every surjective isometry
`G : Metric.closedBall (0 : E) r ≃ᵢ Metric.closedBall (0 : F) r` of positive radius `0 < r`
between real normed spaces extends to a surjective real-linear isometry `E ≃ₗᵢ[ℝ] F`. -/
noncomputable def extendOfClosedBall {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r) : E ≃ₗᵢ[ℝ] F :=
  let iso : E ≃ᵢ F :=
    { toFun := extendBallFun G hr
      invFun := extendBallFun G.symm hr
      left_inv := extendBallFun_left_inv G hr
      right_inv := extendBallFun_left_inv G.symm hr
      isometry_toFun := Isometry.of_dist_eq (extendBallFun_dist G hr) }
  iso.toRealLinearIsometryEquivOfMapZero (by
    change extendBallFun G hr 0 = 0
    have h0 : (2⁻¹ : ℝ) ^ 0 • (0 : E) ∈ closedBall (0 : E) r := by
      simp [mem_closedBall_self hr.le]
    rw [extendBallFun_eq_of_mem G hr h0]
    simp [G.map_zero_of_closedBall hr])

@[simp]
theorem extendOfClosedBall_apply {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r)
    (x : closedBall (0 : E) r) : G.extendOfClosedBall hr x.val = (G x).val := by
  change extendBallFun G hr x.val = (G x).val
  have h0 : (2⁻¹ : ℝ) ^ 0 • x.val ∈ closedBall (0 : E) r := by simp [x.property]
  rw [extendBallFun_eq_of_mem G hr h0]
  simp

@[simp]
theorem extendOfClosedBall_symm {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r) :
    (G.extendOfClosedBall hr).symm = G.symm.extendOfClosedBall hr := by
  ext y
  rfl

/-- **Mankiewicz's Extension Theorem** (existence and uniqueness on centered closed balls): every
surjective isometry `G : Metric.closedBall (0 : E) r ≃ᵢ Metric.closedBall (0 : F) r` (`0 < r`)
admits a unique extension to a surjective real-linear isometry `E ≃ₗᵢ[ℝ] F`. -/
theorem existsUnique_linearIsometryEquiv_of_closedBall {r : ℝ}
    (G : closedBall (0 : E) r ≃ᵢ closedBall (0 : F) r) (hr : 0 < r) :
    ∃! T : E ≃ₗᵢ[ℝ] F, ∀ x : closedBall (0 : E) r, T x.val = (G x).val := by
  refine ⟨G.extendOfClosedBall hr, G.extendOfClosedBall_apply hr, ?_⟩
  intro T hT
  ext x
  obtain ⟨n, hn⟩ := exists_pow_inv_two_mem_closedBall hr x
  have h1 : (2⁻¹ : ℝ) ^ n • T x = (2⁻¹ : ℝ) ^ n • G.extendOfClosedBall hr x := by
    rw [← map_smul, ← map_smul, hT ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩,
      G.extendOfClosedBall_apply hr ⟨(2⁻¹ : ℝ) ^ n • x, hn⟩]
  have h2 := congrArg ((2 : ℝ) ^ n • ·) h1
  simpa only [smul_smul, ← mul_pow, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_pow, one_smul] using h2

/-- **Mankiewicz's Extension Theorem** (closed unit ball): every surjective isometry
`G : Metric.closedBall (0 : E) 1 ≃ᵢ Metric.closedBall (0 : F) 1` extends to a surjective
real-linear isometry `E ≃ₗᵢ[ℝ] F`. -/
noncomputable def extendOfClosedUnitBall
    (G : closedBall (0 : E) 1 ≃ᵢ closedBall (0 : F) 1) : E ≃ₗᵢ[ℝ] F :=
  G.extendOfClosedBall zero_lt_one

@[simp]
theorem extendOfClosedUnitBall_apply
    (G : closedBall (0 : E) 1 ≃ᵢ closedBall (0 : F) 1) (x : closedBall (0 : E) 1) :
    G.extendOfClosedUnitBall x.val = (G x).val :=
  G.extendOfClosedBall_apply zero_lt_one x

@[simp]
theorem extendOfClosedUnitBall_symm
    (G : closedBall (0 : E) 1 ≃ᵢ closedBall (0 : F) 1) :
    G.extendOfClosedUnitBall.symm = G.symm.extendOfClosedUnitBall :=
  G.extendOfClosedBall_symm zero_lt_one

/-- Every surjective isometry between closed unit balls admits a unique extension to a surjective
real-linear isometry `E ≃ₗᵢ[ℝ] F`. -/
theorem existsUnique_linearIsometryEquiv_of_closedUnitBall
    (G : closedBall (0 : E) 1 ≃ᵢ closedBall (0 : F) 1) :
    ∃! T : E ≃ₗᵢ[ℝ] F, ∀ x : closedBall (0 : E) 1, T x.val = (G x).val :=
  G.existsUnique_linearIsometryEquiv_of_closedBall zero_lt_one

end Mankiewicz

end IsometryEquiv

/-! ### Radial Uniqueness and Complex-Linearity on the Unit Sphere -/

namespace LinearMap

section SphereUniqueness

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A real-linear map agreeing with `Δ` on the unit sphere is uniquely determined radially at every
nonzero point by `f x = ‖x‖ • Δ (‖x‖⁻¹ • x)`. -/
theorem apply_eq_norm_smul_of_eqOn_sphere {f : X →ₗ[ℝ] Y} {Δ : sphere (0 : X) 1 → Y}
    (hΔ : ∀ u : sphere (0 : X) 1, f u.val = Δ u) {x : X} (hx : x ≠ 0) :
    f x = ‖x‖ • Δ ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩ := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm
  calc
    f x = f (‖x‖ • (‖x‖⁻¹ • x)) := by rw [smul_inv_smul₀ hnorm]
    _ = ‖x‖ • f (‖x‖⁻¹ • x) := map_smul f ‖x‖ _
    _ = ‖x‖ • Δ ⟨‖x‖⁻¹ • x, hu⟩ := by rw [hΔ ⟨‖x‖⁻¹ • x, hu⟩]

end SphereUniqueness

section ComplexLinear

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A real-linear map `f : X →ₗ[ℝ] Y` between complex normed spaces extending
`Δ : sphere (0 : X) 1 → Y` is `ℂ`-linear if and only if `Δ` commutes with multiplication by
`Complex.I` on the unit sphere. -/
theorem isComplexLinear_of_eqOn_sphere_iff {f : X →ₗ[ℝ] Y} {Δ : sphere (0 : X) 1 → Y}
    (hΔ : ∀ u : sphere (0 : X) 1, f u.val = Δ u) :
    (∀ (c : ℂ) (x : X), f (c • x) = c • f x) ↔
      ∀ u : sphere (0 : X) 1,
        Δ ⟨Complex.I • u.val, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_I, one_mul,
            mem_sphere_zero_iff_norm.mp u.property]⟩ = Complex.I • Δ u := by
  constructor
  · intro hf u
    have huI : Complex.I • u.val ∈ sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_I, one_mul,
        mem_sphere_zero_iff_norm.mp u.property]
    rw [← hΔ ⟨Complex.I • u.val, huI⟩, ← hΔ u]
    exact hf Complex.I u.val
  · intro hI c x
    have hfI : ∀ z : X, f (Complex.I • z) = Complex.I • f z := by
      intro z
      by_cases hz : z = 0
      · simp [hz]
      · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        set u : sphere (0 : X) 1 := ⟨‖z‖⁻¹ • z, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hnorm⟩
        have huI : Complex.I • u.val ∈ sphere (0 : X) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_I, one_mul,
            mem_sphere_zero_iff_norm.mp u.property]
        have hz_eq : z = ‖z‖ • u.val := (smul_inv_smul₀ hnorm z).symm
        calc
          f (Complex.I • z) = f (‖z‖ • (Complex.I • u.val)) := by
            conv_lhs => rw [hz_eq]
            rw [smul_comm]
          _ = ‖z‖ • f (Complex.I • u.val) := map_smul f ‖z‖ _
          _ = ‖z‖ • Δ ⟨Complex.I • u.val, huI⟩ := by rw [hΔ ⟨Complex.I • u.val, huI⟩]
          _ = ‖z‖ • (Complex.I • Δ u) := by rw [hI u]
          _ = Complex.I • (‖z‖ • f u.val) := by rw [hΔ u, smul_comm]
          _ = Complex.I • f z := by rw [← map_smul, ← hz_eq]
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    conv_lhs => rw [hc, add_smul, mul_smul]
    conv_rhs => rw [hc, add_smul, mul_smul]
    rw [Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
      map_add, map_smul, map_smul, hfI]

end ComplexLinear

end LinearMap

namespace LinearIsometryEquiv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Two surjective real-linear isometries agreeing on the unit sphere are equal. -/
theorem eq_of_eqOn_sphere {T₁ T₂ : X ≃ₗᵢ[ℝ] Y}
    (h : ∀ u : sphere (0 : X) 1, T₁ u.val = T₂ u.val) : T₁ = T₂ := by
  have hlin : (T₁ : X →ₗ[ℝ] Y) = (T₂ : X →ₗ[ℝ] Y) :=
    TauCeti.LinearMap.eq_of_eqOn_unitSphere fun x hx => h ⟨x, hx⟩
  ext x
  exact DFunLike.congr_fun hlin x

end LinearIsometryEquiv

/-! ### The Mazur--Ulam Property -/

namespace NormedSpace

/-- A real normed space `E` has the **Mazur--Ulam property** (for targets in universe `v`) if every
surjective isometry `Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : Y) 1` onto the unit sphere of a
real normed space `Y` extends to a surjective real-linear isometry `E ≃ₗᵢ[ℝ] Y`. -/
def HasMazurUlamProperty.{u, v} (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Δ : sphere (0 : E) 1 ≃ᵢ sphere (0 : Y) 1),
    ∃ T : E ≃ₗᵢ[ℝ] Y, ∀ x : sphere (0 : E) 1, T x.val = (Δ x).val

/-- Unfolding characterization of `NormedSpace.HasMazurUlamProperty`. -/
theorem hasMazurUlamProperty_iff.{u, v} (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasMazurUlamProperty.{u, v} E ↔
      ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (Δ : sphere (0 : E) 1 ≃ᵢ sphere (0 : Y) 1),
        ∃ T : E ≃ₗᵢ[ℝ] Y, ∀ x : sphere (0 : E) 1, T x.val = (Δ x).val :=
  Iff.rfl

/-- If `E` has the Mazur--Ulam property, then every surjective isometry from the unit sphere of `E`
onto the unit sphere of `Y` extends uniquely to a surjective real-linear isometry `E ≃ₗᵢ[ℝ] Y`. -/
theorem HasMazurUlamProperty.existsUnique_linearIsometryEquiv.{u, v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : HasMazurUlamProperty.{u, v} E)
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Δ : sphere (0 : E) 1 ≃ᵢ sphere (0 : Y) 1) :
    ∃! T : E ≃ₗᵢ[ℝ] Y, ∀ x : sphere (0 : E) 1, T x.val = (Δ x).val := by
  obtain ⟨T, hT⟩ := hE Y Δ
  exact ⟨T, hT, fun T' hT' => LinearIsometryEquiv.eq_of_eqOn_sphere fun u => by
    rw [hT' u, hT u]⟩

/-- The Mazur--Ulam property transfers along surjective real-linear isometries. -/
theorem HasMazurUlamProperty.of_linearIsometryEquiv.{u, w, v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (hE : HasMazurUlamProperty.{u, v} E) :
    HasMazurUlamProperty.{w, v} F := by
  intro Y _ _ Δ
  let eS : sphere (0 : E) 1 ≃ᵢ sphere (0 : F) 1 :=
    { toFun := fun u => ⟨e u.val, by
        rw [mem_sphere_zero_iff_norm, e.norm_map, mem_sphere_zero_iff_norm.mp u.property]⟩
      invFun := fun v => ⟨e.symm v.val, by
        rw [mem_sphere_zero_iff_norm, e.symm.norm_map, mem_sphere_zero_iff_norm.mp v.property]⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply v.val)
      isometry_toFun := fun u₁ u₂ => e.isometry u₁.val u₂.val }
  obtain ⟨T, hT⟩ := hE Y (eS.trans Δ)
  refine ⟨e.symm.trans T, fun v => ?_⟩
  have h1 := hT (eS.symm v)
  have hval : (eS.symm v).val = e.symm v.val := rfl
  have hΔ : (eS.trans Δ) (eS.symm v) = Δ v := by
    rw [IsometryEquiv.trans_apply, eS.apply_symm_apply]
  rw [hval, hΔ] at h1
  exact h1

/-- The Mazur--Ulam property is invariant under surjective real-linear isometries. -/
theorem hasMazurUlamProperty_iff_of_linearIsometryEquiv.{u, w, v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    HasMazurUlamProperty.{u, v} E ↔ HasMazurUlamProperty.{w, v} F :=
  ⟨fun h => h.of_linearIsometryEquiv e, fun h => h.of_linearIsometryEquiv e.symm⟩

/-- `ℝ` has the Mazur--Ulam property. -/
theorem hasMazurUlamProperty_real.{v} : HasMazurUlamProperty.{0, v} ℝ := by
  intro Y _ _ Δ
  set u₁ : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
  set u₂ : sphere (0 : ℝ) 1 := ⟨-1, by simp⟩
  set y₀ : Y := (Δ u₁).val
  have hy₀ : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.mp (Δ u₁).property
  have hreal_sphere : ∀ x : sphere (0 : ℝ) 1, x = u₁ ∨ x = u₂ := by
    intro x
    have h1 : |x.val| = 1 := by
      rw [← Real.norm_eq_abs]
      exact mem_sphere_zero_iff_norm.mp x.property
    rcases (abs_eq (by norm_num)).mp h1 with hx1 | hx2
    · exact Or.inl (Subtype.ext hx1)
    · exact Or.inr (Subtype.ext hx2)
  have hΔu₂ : (Δ u₂).val = -y₀ := by
    have hneg_mem : -y₀ ∈ sphere (0 : Y) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_neg, hy₀]
    rcases hreal_sphere (Δ.symm ⟨-y₀, hneg_mem⟩) with h1 | h2
    · exfalso
      have hEq : (-y₀ : Y) = y₀ := by
        have := congrArg (fun z : sphere (0 : Y) 1 => z.val) (congrArg Δ h1)
        simpa only [IsometryEquiv.apply_symm_apply] using this
      have hzero : y₀ = 0 := by
        have : (2 : ℝ) • y₀ = 0 := by
          rw [two_smul]
          exact add_eq_zero_iff_neg_eq.mpr hEq
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero
      simp [hzero] at hy₀
    · have := congrArg (fun z : sphere (0 : Y) 1 => z.val) (congrArg Δ h2)
      simpa only [IsometryEquiv.apply_symm_apply] using this.symm
  have hS : ∀ y : sphere (0 : Y) 1, y.val = y₀ ∨ y.val = -y₀ := by
    intro y
    rcases hreal_sphere (Δ.symm y) with h1 | h2
    · left
      have := congrArg (fun z : sphere (0 : Y) 1 => z.val) (congrArg Δ h1)
      simpa only [IsometryEquiv.apply_symm_apply] using this
    · right
      have := congrArg (fun z : sphere (0 : Y) 1 => z.val) (congrArg Δ h2)
      rw [IsometryEquiv.apply_symm_apply] at this
      rw [this, hΔu₂]
  have hlin_surj : Function.Surjective (fun t : ℝ => t • y₀) := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    · have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have hu : ‖y‖⁻¹ • y ∈ sphere (0 : Y) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hnorm
      rcases hS ⟨‖y‖⁻¹ • y, hu⟩ with h1 | h2
      · refine ⟨‖y‖, ?_⟩
        dsimp only
        rw [← h1, smul_inv_smul₀ hnorm]
      · refine ⟨-‖y‖, ?_⟩
        dsimp only
        have h2' : y₀ = -(‖y‖⁻¹ • y) := by
          have := congrArg Neg.neg h2
          simpa only [neg_neg] using this.symm
        rw [h2', neg_smul, smul_neg, neg_neg, smul_inv_smul₀ hnorm]
  let f : ℝ →ₗᵢ[ℝ] Y :=
    { toFun := fun t => t • y₀
      map_add' := fun a b => add_smul a b y₀
      map_smul' := fun a b => by simp [smul_smul]
      norm_map' := fun t => by
        change ‖t • y₀‖ = ‖t‖
        rw [norm_smul, hy₀, mul_one] }
  refine ⟨LinearIsometryEquiv.ofSurjective f hlin_surj, fun u => ?_⟩
  rcases hreal_sphere u with rfl | rfl
  · simp [f, y₀, u₁]
  · simp [f, u₂, hΔu₂]

end NormedSpace

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Surjectivity onto the target ball is essential for `IsometryEquiv.map_zero_of_closedBall`:
translation by `1` is an isometric embedding `closedBall (0 : ℝ) 1 → closedBall (0 : ℝ) 2` that
does not fix `0`. -/
theorem IsometryEquiv.closedBall_embedding_not_map_zero_witness :
    ∃ f : closedBall (0 : ℝ) 1 → closedBall (0 : ℝ) 2,
      Isometry f ∧ (f ⟨0, by norm_num⟩ : ℝ) ≠ 0 := by
  refine ⟨fun x => ⟨x.val + 1, ?_⟩, ?_, by norm_num⟩
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have hx : |x.val| ≤ 1 := by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp x.property
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  · intro x y
    change edist (x.val + 1) (y.val + 1) = edist x.val y.val
    simp [edist_dist, Real.dist_eq]

/-- Sharpness of `LinearMap.isComplexLinear_of_eqOn_sphere_iff`: complex conjugation on `ℂ` is a
surjective real-linear isometry that fails to be `ℂ`-linear, and indeed fails to commute with
`Complex.I` at `1 ∈ sphere (0 : ℂ) 1`. -/
theorem LinearMap.complexConj_not_complexLinear_witness :
    ¬ (∀ (c : ℂ) (z : ℂ), Complex.conjCLE (c • z) = c • Complex.conjCLE z) ∧
      ∃ u : sphere (0 : ℂ) 1,
        Complex.conjCLE (Complex.I • u.val) ≠ Complex.I • Complex.conjCLE u.val := by
  refine ⟨?_, ⟨1, by simp⟩, ?_⟩
  · intro h
    have hI := h Complex.I 1
    simp only [smul_eq_mul, mul_one, ContinuousAlgEquiv.coeCLE_apply, Complex.conjCAE_apply,
      Complex.conj_I, map_one] at hI
    have := congrArg Complex.im hI
    norm_num at this
  · intro h
    simp only [smul_eq_mul, mul_one, ContinuousAlgEquiv.coeCLE_apply, Complex.conjCAE_apply,
      Complex.conj_I, map_one] at h
    have := congrArg Complex.im h
    norm_num at this

end Witnesses
