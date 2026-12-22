/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry

import PaperLib.Analysis.Normed.Mankiewicz
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology

/-!
# Local Mankiewicz Extension Theorem on Open Connected Sets and Convex Bodies

This module develops Mankiewicz's (1972) affine extension theorem for surjective isometries
between convex bodies or open connected subsets of arbitrary real normed spaces (without
completeness), reducing local ball rigidity directly to the closed-ball extension machinery of
`PaperLib.Analysis.Normed.Mankiewicz`:

1. **Affine rigidity on sets with nonempty interior
   (`NormedSpace.affineMap_eq_of_eqOn_interior_nonempty`)**: two real affine maps agreeing on a
   set with nonempty interior are globally equal.
2. **Centered open-ball linear extension (`NormedSpace.existsUnique_linearIsometryEquiv_of_ball`,
   `NormedSpace.localBall_map_midpoint`, `NormedSpace.localBall_map_half`)**: restricting a
   dist-preserving map `f₀` (`f₀ 0 = 0`, covering `ball (0 : Y) ρ`) to concentric closed balls
   `closedBall 0 r` (`0 < r < ρ`) and applying `IsometryEquiv.extendOfClosedBall` yields a unique
   surjective real-linear isometry `X ≃ₗᵢ[ℝ] Y` agreeing with `f₀` on all of `ball (0 : X) ρ`,
   and hence preserving midpoints and halving on all of `ball (0 : X) ρ`.
3. **Off-center ball extension (`NormedSpace.existsUnique_affineIsometryEquiv_of_local_ball`)**:
   if `ball x₀ r ⊆ E`, `f` preserves distances on `E`, and `ball (f x₀) s ⊆ f '' E` (`r, s > 0`),
   then `f` agrees on `ball x₀ (min r s)` with a unique global surjective affine isometry
   `X ≃ᵃⁱ[ℝ] Y`.
4. **Open preconnected and convex-body Mankiewicz theorems
   (`NormedSpace.eq_of_affineMap_eqOn_isOpen`,
   `NormedSpace.existsUnique_affineIsometryEquiv_of_isOpen_isPreconnected`,
   `NormedSpace.existsUnique_affineIsometryEquiv_of_convex_body`,
   `NormedSpace.mankiewicz_extension`, `NormedSpace.mankiewicz_extension_subtype`)**: every
   surjective isometry between convex bodies or open connected sets with open image in real normed
   spaces extends uniquely to a surjective affine isometry `X ≃ᵃⁱ[ℝ] Y`.
5. **Connectedness sharpness witness
   (`NormedSpace.exists_disconnected_isometry_not_affine_pi_fin_two`)**: a disconnected open union
   `(-1, 1)² ∪ ((4, 0) + (-1, 1)²)` in `(Fin 2 → ℝ, ‖·‖_∞)` admitting a non-affine surjective
   self-isometry.

## Main declarations

* `NormedSpace.affineMap_eq_of_eqOn_interior_nonempty`: global uniqueness of affine maps agreeing
  on a set with nonempty interior.
* `NormedSpace.existsUnique_linearIsometryEquiv_of_ball`: unique linear isometric extension on the
  full open ball `ball (0 : X) ρ`.
* `NormedSpace.localBall_map_midpoint`, `NormedSpace.localBall_map_half`: midpoint and halving
  preservation on all of `ball (0 : X) ρ`.
* `NormedSpace.existsUnique_affineIsometryEquiv_of_local_ball`: unique affine isometric extension
  on `ball x₀ (min r s)` from `ball x₀ r ⊆ E` and `ball (f x₀) s ⊆ f '' E`.
* `NormedSpace.eq_of_affineMap_eqOn_isOpen`: uniqueness of an affine extension on a nonempty
  open set.
* `NormedSpace.existsUnique_affineIsometryEquiv_of_isOpen_isPreconnected`: Mankiewicz's theorem
  for open preconnected sets with open image.
* `NormedSpace.existsUnique_affineIsometryEquiv_of_convex_body`: Mankiewicz's (1972) theorem for
  convex bodies with nonempty interior.
* `NormedSpace.mankiewicz_extension` and `NormedSpace.mankiewicz_extension_subtype`: combined
  Mankiewicz extension theorem in ambient-set and subtype forms.
* `NormedSpace.exists_disconnected_isometry_not_affine_pi_fin_two`: sharpness witness showing
  connectedness cannot be dropped in the open-set Mankiewicz theorem.

## References

* Soon-Mo Jung, *Extension of isometries in real Hilbert spaces*, arXiv:2112.13563 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace NormedSpace

/-! ### 1. Affine Rigidity on Sets with Nonempty Interior -/

section AffineRigidity

/-- **Affine rigidity on sets with nonempty interior**: if two real affine maps `F, G : X →ᵃ[ℝ] Y`
agree on a set `E : Set X` whose interior is nonempty, then `F = G`. -/
theorem affineMap_eq_of_eqOn_interior_nonempty
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} (hE : (interior E).Nonempty) {F G : X →ᵃ[ℝ] Y}
    (hFG : Set.EqOn F G E) : F = G := by
  obtain ⟨x₀, hx₀⟩ := hE
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hsub : ball x₀ r ⊆ E := hball.trans interior_subset
  have hFx₀ : F x₀ = G x₀ := hFG (interior_subset hx₀)
  have hlin : F.linear = G.linear := by
    ext v
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have ht_pos : 0 < t := by positivity
    have hmem : x₀ + t • v ∈ ball x₀ r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hlt : ‖v‖ / (‖v‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hne : ‖v‖ + 1 ≠ 0 := by positivity
      calc
        t * ‖v‖ = (r / 2) * (‖v‖ / (‖v‖ + 1)) := by simp only [t]; field_simp [hne]
        _ < (r / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hr)
        _ < r := by linarith
    have heq : F (x₀ + t • v) = G (x₀ + t • v) := hFG (hsub hmem)
    have hFapp : F (x₀ + t • v) = F.linear (t • v) + F x₀ := by
      simpa [add_comm, vadd_eq_add] using F.map_vadd x₀ (t • v)
    have hGapp : G (x₀ + t • v) = G.linear (t • v) + G x₀ := by
      simpa [add_comm, vadd_eq_add] using G.map_vadd x₀ (t • v)
    rw [hFapp, hGapp, hFx₀, add_right_cancel_iff, map_smul, map_smul] at heq
    have hinv := congrArg (t⁻¹ • ·) heq
    simpa [smul_smul, ht_pos.ne'] using hinv
  ext x
  have hFapp : F x = F.linear (x - x₀) + F x₀ := by
    simpa [vadd_eq_add, sub_add_cancel] using F.map_vadd x₀ (x - x₀)
  have hGapp : G x = G.linear (x - x₀) + G x₀ := by
    simpa [vadd_eq_add, sub_add_cancel] using G.map_vadd x₀ (x - x₀)
  rw [hFapp, hGapp, hlin, hFx₀]

end AffineRigidity

/-! ### 2. Centered and Off-Center Open-Ball Extensions -/

section LocalBall

private noncomputable def closedBallEquivOfBall
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {ρ r : ℝ} (hr : 0 < r) (hrρ : r < ρ) {f₀ : X → Y} (hf0 : f₀ 0 = 0)
    (hdist : ∀ x ∈ ball (0 : X) ρ, ∀ y ∈ ball (0 : X) ρ,
      dist (f₀ x) (f₀ y) = dist x y)
    (hsurj : ball (0 : Y) ρ ⊆ f₀ '' ball (0 : X) ρ) :
    closedBall (0 : X) r ≃ᵢ closedBall (0 : Y) r :=
  let φ : closedBall (0 : X) r → closedBall (0 : Y) r := fun x ↦ ⟨f₀ x.val, by
    have hxρ : x.val ∈ ball (0 : X) ρ :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp x.property).trans_lt hrρ)
    rw [mem_closedBall_zero_iff, ← dist_zero_right, ← hf0,
      hdist x.val hxρ 0 (mem_ball_self (hr.trans hrρ)), dist_zero_right]
    exact mem_closedBall_zero_iff.mp x.property⟩
  have hφ_isom : Isometry φ := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    have hx₁ : x₁.val ∈ ball (0 : X) ρ :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp x₁.property).trans_lt hrρ)
    have hx₂ : x₂.val ∈ ball (0 : X) ρ :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp x₂.property).trans_lt hrρ)
    exact hdist x₁.val hx₁ x₂.val hx₂
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hyρ : y.val ∈ ball (0 : Y) ρ :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp y.property).trans_lt hrρ)
    obtain ⟨x, hxρ, hfx⟩ := hsurj hyρ
    have hx_mem : x ∈ closedBall (0 : X) r := by
      rw [mem_closedBall_zero_iff, ← dist_zero_right,
        ← hdist x hxρ 0 (mem_ball_self (hr.trans hrρ)), hfx, hf0, dist_zero_right]
      exact mem_closedBall_zero_iff.mp y.property
    exact ⟨⟨x, hx_mem⟩, Subtype.ext hfx⟩
  ⟨Equiv.ofBijective φ ⟨hφ_isom.injective, hφ_surj⟩, hφ_isom⟩

/-- **Centered open-ball extension**: if `f₀ : X → Y` fixes `0`, preserves distances on
`ball (0 : X) ρ`, and covers `ball (0 : Y) ρ` via `f₀ '' ball (0 : X) ρ` (`0 < ρ`), then there
exists a unique surjective real-linear isometry `L : X ≃ₗᵢ[ℝ] Y` agreeing with `f₀` on all of
`ball (0 : X) ρ`. -/
theorem existsUnique_linearIsometryEquiv_of_ball
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ρ : ℝ} (hρ : 0 < ρ) {f₀ : X → Y} (hf0 : f₀ 0 = 0)
    (hdist : ∀ x ∈ ball (0 : X) ρ, ∀ y ∈ ball (0 : X) ρ,
      dist (f₀ x) (f₀ y) = dist x y)
    (hsurj : ball (0 : Y) ρ ⊆ f₀ '' ball (0 : X) ρ) :
    ∃! L : X ≃ₗᵢ[ℝ] Y, ∀ x ∈ ball (0 : X) ρ, L x = f₀ x := by
  let G0 := closedBallEquivOfBall (half_pos hρ) (half_lt_self hρ) hf0 hdist hsurj
  let L : X ≃ₗᵢ[ℝ] Y := G0.extendOfClosedBall (half_pos hρ)
  have hL_eq : ∀ x ∈ ball (0 : X) ρ, L x = f₀ x := fun x hx ↦ by
    let r : ℝ := max (ρ / 2) ((‖x‖ + ρ) / 2)
    have hr : 0 < r := lt_of_lt_of_le (half_pos hρ) (le_max_left _ _)
    have hrρ : r < ρ := max_lt (half_lt_self hρ) (by linarith [mem_ball_zero_iff.mp hx])
    have hxr : x ∈ closedBall (0 : X) r := by
      rw [mem_closedBall_zero_iff]
      exact le_trans (by linarith [mem_ball_zero_iff.mp hx]) (le_max_right _ _)
    let Gr := closedBallEquivOfBall hr hrρ hf0 hdist hsurj
    let Lr : X ≃ₗᵢ[ℝ] Y := Gr.extendOfClosedBall hr
    have hagree : Lr = L := by
      refine (G0.existsUnique_linearIsometryEquiv_of_closedBall (half_pos hρ)).unique ?_ ?_
      · intro z
        have hz_r : z.val ∈ closedBall (0 : X) r :=
          closedBall_subset_closedBall (le_max_left _ _) z.property
        exact (Gr.extendOfClosedBall_apply hr ⟨z.val, hz_r⟩).trans rfl
      · exact G0.extendOfClosedBall_apply (half_pos hρ)
    rw [← hagree]
    exact Gr.extendOfClosedBall_apply hr ⟨x, hxr⟩
  refine ⟨L, hL_eq, fun L' hL' ↦ ?_⟩
  refine (G0.existsUnique_linearIsometryEquiv_of_closedBall (half_pos hρ)).unique
    (fun z ↦ ?_) (G0.extendOfClosedBall_apply (half_pos hρ))
  have hzρ : z.val ∈ ball (0 : X) ρ :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp z.property).trans_lt (half_lt_self hρ))
  exact (hL' z.val hzρ).trans rfl

/-- **Centered open-ball midpoint preservation**: if `f₀ : X → Y` fixes `0`, preserves distances
on `ball (0 : X) ρ`, and covers `ball (0 : Y) ρ` via `f₀ '' ball (0 : X) ρ`, then `f₀` preserves
midpoints of any two points in `ball (0 : X) ρ`. -/
theorem localBall_map_midpoint
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ρ : ℝ} (hρ : 0 < ρ) {f₀ : X → Y} (hf0 : f₀ 0 = 0)
    (hdist : ∀ x ∈ ball (0 : X) ρ, ∀ y ∈ ball (0 : X) ρ,
      dist (f₀ x) (f₀ y) = dist x y)
    (hsurj : ball (0 : Y) ρ ⊆ f₀ '' ball (0 : X) ρ)
    {x y : X} (hx : x ∈ ball (0 : X) ρ) (hy : y ∈ ball (0 : X) ρ) :
    f₀ (midpoint ℝ x y) = midpoint ℝ (f₀ x) (f₀ y) := by
  obtain ⟨L, hL, _⟩ := existsUnique_linearIsometryEquiv_of_ball hρ hf0 hdist hsurj
  have hmid : midpoint ℝ x y ∈ ball (0 : X) ρ := by
    rw [mem_ball_zero_iff, midpoint_eq_smul_add, invOf_eq_inv, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have h1 := mem_ball_zero_iff.mp hx
    have h2 := mem_ball_zero_iff.mp hy
    calc
      (2⁻¹ : ℝ) * ‖x + y‖ ≤ (2⁻¹ : ℝ) * (‖x‖ + ‖y‖) := by gcongr; exact norm_add_le x y
      _ < (2⁻¹ : ℝ) * (ρ + ρ) := mul_lt_mul_of_pos_left (add_lt_add h1 h2) (by positivity)
      _ = ρ := by ring
  rw [← hL _ hmid, ← hL x hx, ← hL y hy]
  simp only [midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add]

/-- **Centered open-ball halving**: if `f₀ : X → Y` fixes `0`, preserves distances on
`ball (0 : X) ρ`, and covers `ball (0 : Y) ρ` via `f₀ '' ball (0 : X) ρ`, then
`f₀ ((2⁻¹ : ℝ) • x) = (2⁻¹ : ℝ) • f₀ x` for every `x ∈ ball (0 : X) ρ`. -/
theorem localBall_map_half
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ρ : ℝ} (hρ : 0 < ρ) {f₀ : X → Y} (hf0 : f₀ 0 = 0)
    (hdist : ∀ x ∈ ball (0 : X) ρ, ∀ y ∈ ball (0 : X) ρ,
      dist (f₀ x) (f₀ y) = dist x y)
    (hsurj : ball (0 : Y) ρ ⊆ f₀ '' ball (0 : X) ρ)
    {x : X} (hx : x ∈ ball (0 : X) ρ) :
    f₀ ((2⁻¹ : ℝ) • x) = (2⁻¹ : ℝ) • f₀ x := by
  have h0 : (0 : X) ∈ ball (0 : X) ρ := mem_ball_self hρ
  have hmid := localBall_map_midpoint hρ hf0 hdist hsurj hx h0
  rw [hf0] at hmid
  simpa only [midpoint_eq_smul_add, invOf_eq_inv, add_zero] using hmid

/-- **Local ball extension (affine case)**: if `ball x₀ r ⊆ E`, `f : X → Y` preserves distances on
`E`, and `ball (f x₀) s ⊆ f '' E` (with `0 < r` and `0 < s`), then there exists a unique surjective
real-affine isometry `F : X ≃ᵃⁱ[ℝ] Y` agreeing with `f` on `ball x₀ (min r s)`. -/
theorem existsUnique_affineIsometryEquiv_of_local_ball
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} {x₀ : X} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hball : ball x₀ r ⊆ E) {f : X → Y}
    (hdist : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) = dist x y)
    (hsurj : ball (f x₀) s ⊆ f '' E) :
    ∃! F : X ≃ᵃⁱ[ℝ] Y, ∀ x ∈ ball x₀ (min r s), F x = f x := by
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hx₀E : x₀ ∈ E := hball (mem_ball_self hr)
  let f₀ : X → Y := fun v ↦ f (x₀ + v) - f x₀
  have hf0 : f₀ 0 = 0 := by simp [f₀]
  have hdist0 : ∀ u ∈ ball (0 : X) ρ, ∀ v ∈ ball (0 : X) ρ,
      dist (f₀ u) (f₀ v) = dist u v := fun u hu v hv ↦ by
    have hu_E : x₀ + u ∈ E := hball <| by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _)
    have hv_E : x₀ + v ∈ E := hball <| by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hv).trans_le (min_le_left _ _)
    calc
      dist (f₀ u) (f₀ v) = dist (f (x₀ + u)) (f (x₀ + v)) := by
        simp only [f₀, dist_eq_norm, sub_sub_sub_cancel_right]
      _ = dist (x₀ + u) (x₀ + v) := hdist _ hu_E _ hv_E
      _ = dist u v := by simp only [dist_eq_norm, add_sub_add_left_eq_sub]
  have hsurj0 : ball (0 : Y) ρ ⊆ f₀ '' ball (0 : X) ρ := fun w hw ↦ by
    have hw_s : f x₀ + w ∈ ball (f x₀) s := by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _)
    obtain ⟨x, hxE, hfx⟩ := hsurj hw_s
    have hxm : x - x₀ ∈ ball (0 : X) ρ := by
      rw [mem_ball_zero_iff, ← dist_eq_norm, ← hdist x hxE x₀ hx₀E, hfx,
        dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.mp hw
    refine ⟨x - x₀, hxm, ?_⟩
    simp only [f₀, add_sub_cancel, hfx, add_sub_cancel_left]
  obtain ⟨L, hL, _⟩ := existsUnique_linearIsometryEquiv_of_ball hρ hf0 hdist0 hsurj0
  let F : X ≃ᵃⁱ[ℝ] Y :=
    ((AffineIsometryEquiv.vaddConst ℝ x₀).symm.trans L.toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.vaddConst ℝ (f x₀))
  have hF : ∀ x ∈ ball x₀ ρ, F x = f x := fun x hx ↦ by
    have hxm : x - x₀ ∈ ball (0 : X) ρ := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact mem_ball.mp hx
    have hLx := hL (x - x₀) hxm
    change L (x -ᵥ x₀) +ᵥ f x₀ = f x
    rw [vsub_eq_sub, vadd_eq_add, hLx]
    simp only [f₀, add_sub_cancel, sub_add_cancel]
  refine ⟨F, hF, fun F' hF' ↦ ?_⟩
  have hInt : (interior (ball x₀ ρ)).Nonempty := by
    rw [isOpen_ball.interior_eq]
    exact ⟨x₀, mem_ball_self hρ⟩
  have heq : F'.toAffineMap = F.toAffineMap :=
    affineMap_eq_of_eqOn_interior_nonempty hInt fun x hx ↦ by
      change F' x = F x
      rw [hF' x hx, hF x hx]
  ext x
  exact DFunLike.congr_fun heq x

end LocalBall

/-! ### 3. Mankiewicz's Theorem on Open Preconnected Sets and Convex Bodies -/

section MankiewiczExtension

private lemma exists_local_affineIsometryEquiv_of_isOpen_isometry
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} {f : X → Y}
    (hdist : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) = dist x y)
    {x : X} (hxE : x ∈ interior E) (hfx : f x ∈ interior (f '' E)) :
    ∃ (δ : ℝ) (F : X ≃ᵃⁱ[ℝ] Y),
      0 < δ ∧ ball x δ ⊆ E ∧ ∀ z ∈ ball x δ, F z = f z := by
  obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp isOpen_interior x hxE
  obtain ⟨s, hs, hball_s⟩ := Metric.isOpen_iff.mp isOpen_interior (f x) hfx
  have hr_sub : ball x r ⊆ E := hball_r.trans interior_subset
  have hs_sub : ball (f x) s ⊆ f '' E := hball_s.trans interior_subset
  obtain ⟨F, hF, _⟩ := existsUnique_affineIsometryEquiv_of_local_ball hr hs hr_sub hdist hs_sub
  exact ⟨min r s, F, lt_min hr hs, (ball_subset_ball (min_le_left _ _)).trans hr_sub, hF⟩

/-- Any affine map agreeing with `f` on a nonempty open set `E` coincides with `F.toAffineMap`
for any `F : X ≃ᵃⁱ[ℝ] Y` agreeing with `f` on `E`. -/
theorem eq_of_affineMap_eqOn_isOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} (hEne : E.Nonempty) (hEopen : IsOpen E)
    {f : X → Y} {F : X ≃ᵃⁱ[ℝ] Y} (hF : Set.EqOn F f E)
    {G : X →ᵃ[ℝ] Y} (hG : Set.EqOn G f E) :
    G = F.toAffineMap := by
  have hInt : (interior E).Nonempty := by
    rw [hEopen.interior_eq]
    exact hEne
  exact affineMap_eq_of_eqOn_interior_nonempty hInt fun x hx ↦ by
    change G x = F x
    rw [hG hx, hF hx]

/-- Compatibility alias for `NormedSpace.eq_of_affineMap_eqOn_isOpen`: any affine map agreeing
with `f` on a nonempty open set `E` coincides with `F.toAffineMap` for any `F : X ≃ᵃⁱ[ℝ] Y`
agreeing with `f` on `E` (preconnectedness is not needed). -/
theorem eq_of_affineMap_eqOn_isOpen_isPreconnected
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} (hEne : E.Nonempty) (hEopen : IsOpen E)
    {f : X → Y} {F : X ≃ᵃⁱ[ℝ] Y} (hF : Set.EqOn F f E)
    {G : X →ᵃ[ℝ] Y} (hG : Set.EqOn G f E) :
    G = F.toAffineMap :=
  eq_of_affineMap_eqOn_isOpen hEne hEopen hF hG

/-- **Mankiewicz's theorem on open preconnected sets**: if `E : Set X` is nonempty, open, and
preconnected, and `f : X → Y` preserves distances on `E` with `f '' E` open in `Y`, then there
exists a unique surjective real-affine isometry `F : X ≃ᵃⁱ[ℝ] Y` agreeing with `f` on `E`. -/
theorem existsUnique_affineIsometryEquiv_of_isOpen_isPreconnected
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} {f : X → Y}
    (hEne : E.Nonempty) (hEopen : IsOpen E) (hEconn : IsPreconnected E)
    (hdist : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) = dist x y)
    (hImOpen : IsOpen (f '' E)) :
    ∃! F : X ≃ᵃⁱ[ℝ] Y, Set.EqOn F f E := by
  obtain ⟨x₀, hx₀⟩ := hEne
  have hx₀_int : x₀ ∈ interior E := by rwa [hEopen.interior_eq]
  have hfx₀_int : f x₀ ∈ interior (f '' E) := by
    rw [hImOpen.interior_eq]
    exact ⟨x₀, hx₀, rfl⟩
  obtain ⟨δ₀, F, hδ₀, hball₀, hF₀⟩ :=
    exists_local_affineIsometryEquiv_of_isOpen_isometry hdist hx₀_int hfx₀_int
  let U : Set X := {x ∈ E | ∃ δ > 0, ball x δ ⊆ E ∧ ∀ z ∈ ball x δ, F z = f z}
  have hx₀U : x₀ ∈ U := ⟨hx₀, δ₀, hδ₀, hball₀, hF₀⟩
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨_, δ, hδ, hball_E, hF_ball⟩
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    let δ' : ℝ := δ - dist y x
    have hδ' : 0 < δ' := sub_pos.mpr (mem_ball.mp hy)
    have hsub : ball y δ' ⊆ ball x δ := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z y x]
    exact ⟨hball_E (mem_ball.mpr (mem_ball.mp hy)), δ', hδ', hsub.trans hball_E,
      fun z hz ↦ hF_ball z (hsub hz)⟩
  have hEU_open : IsOpen (E \ U) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxE, hxU⟩
    have hx_int : x ∈ interior E := by rwa [hEopen.interior_eq]
    have hfx_int : f x ∈ interior (f '' E) := by
      rw [hImOpen.interior_eq]
      exact ⟨x, hxE, rfl⟩
    obtain ⟨δx, Fx, hδx, hballx, hFx⟩ :=
      exists_local_affineIsometryEquiv_of_isOpen_isometry hdist hx_int hfx_int
    refine ⟨δx, hδx, fun y hy ↦ ⟨hballx hy, fun hyU ↦ ?_⟩⟩
    obtain ⟨_, δy, hδy, _, hFy⟩ := hyU
    have hInt : (interior (ball x δx ∩ ball y δy)).Nonempty := by
      rw [(isOpen_ball.inter isOpen_ball).interior_eq]
      exact ⟨y, hy, mem_ball_self hδy⟩
    have heq_aff : Fx.toAffineMap = F.toAffineMap :=
      affineMap_eq_of_eqOn_interior_nonempty hInt fun z hz ↦ by
        change Fx z = F z
        rw [hFx z hz.1, hFy z hz.2]
    have hF_ballx : ∀ z ∈ ball x δx, F z = f z := fun z hz ↦ by
      have h1 : F z = Fx z := (DFunLike.congr_fun heq_aff z).symm
      rw [h1, hFx z hz]
    exact hxU ⟨hxE, δx, hδx, hballx, hF_ballx⟩
  have hE_sub_U : E ⊆ U := by
    intro x hxE
    by_contra hxU
    have hne : (E ∩ (U ∩ (E \ U))).Nonempty :=
      hEconn U (E \ U) hU_open hEU_open (fun z hz ↦ by tauto)
        ⟨x₀, hx₀, hx₀U⟩ ⟨x, hxE, hxE, hxU⟩
    obtain ⟨z, _, hzU, _, hznU⟩ := hne
    exact hznU hzU
  have hF_eq : Set.EqOn F f E := fun x hxE ↦ by
    obtain ⟨_, δ, hδ, _, hF_ball⟩ := hE_sub_U hxE
    exact hF_ball x (mem_ball_self hδ)
  refine ⟨F, hF_eq, fun F' hF' ↦ ?_⟩
  have heq := eq_of_affineMap_eqOn_isOpen ⟨x₀, hx₀⟩ hEopen hF_eq
    (G := F'.toAffineMap) (fun x hx ↦ hF' hx)
  ext x
  exact DFunLike.congr_fun heq x

/-- **Mankiewicz's theorem (1972) for convex bodies**: if `E : Set X` is convex with nonempty
interior, `f : X → Y` preserves distances on `E`, and `f '' E` is convex with nonempty interior,
then there exists a unique surjective real-affine isometry `F : X ≃ᵃⁱ[ℝ] Y` agreeing with `f`
on `E`. -/
theorem existsUnique_affineIsometryEquiv_of_convex_body
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} {f : X → Y}
    (hEconv : Convex ℝ E) (hEint : (interior E).Nonempty)
    (hdist : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) = dist x y)
    (hImConv : Convex ℝ (f '' E)) (hImInt : (interior (f '' E)).Nonempty) :
    ∃! F : X ≃ᵃⁱ[ℝ] Y, Set.EqOn F f E := by
  obtain ⟨x₀, hx₀_int⟩ := hEint
  obtain ⟨y₀, hy₀_int⟩ := hImInt
  obtain ⟨x₁, hx₁E, hfx₁⟩ := interior_subset hy₀_int
  obtain ⟨ε₀, hε₀, hball_ε₀⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀_int
  let t₀ : ℝ := min 1 (ε₀ / (2 * (‖x₀ - x₁‖ + 1)))
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (by positivity)
  have ht₀_le : t₀ ≤ 1 := min_le_left _ _
  let xStar : X := x₁ + t₀ • (x₀ - x₁)
  have hxStar_int : xStar ∈ interior E :=
    hEconv.add_smul_sub_mem_interior hx₁E hx₀_int ⟨ht₀_pos, ht₀_le⟩
  have hxStar_E : xStar ∈ E := interior_subset hxStar_int
  have hfxStar_int : f xStar ∈ interior (f '' E) := by
    refine hball_ε₀ ?_
    rw [mem_ball, ← hfx₁, hdist xStar hxStar_E x₁ hx₁E, dist_eq_norm]
    have hsub : xStar - x₁ = t₀ • (x₀ - x₁) := by simp only [xStar]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht₀_pos.le]
    have hlt : ‖x₀ - x₁‖ / (‖x₀ - x₁‖ + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    have hne : ‖x₀ - x₁‖ + 1 ≠ 0 := by positivity
    calc
      t₀ * ‖x₀ - x₁‖ ≤ (ε₀ / (2 * (‖x₀ - x₁‖ + 1))) * ‖x₀ - x₁‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = (ε₀ / 2) * (‖x₀ - x₁‖ / (‖x₀ - x₁‖ + 1)) := by field_simp [hne]
      _ < (ε₀ / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hε₀)
      _ < ε₀ := by linarith
  obtain ⟨δ₀, F, hδ₀, hball₀, hF₀⟩ :=
    exists_local_affineIsometryEquiv_of_isOpen_isometry hdist hxStar_int hfxStar_int
  let g : X → X := fun x ↦ F.symm (f x)
  let K₁ : Set X := g '' E
  have hK₁_eq : K₁ = F.symm '' (f '' E) := by
    simp only [K₁, g, Set.image_image]
  have hK₁_conv : Convex ℝ K₁ := by
    rw [hK₁_eq]
    exact hImConv.affine_image F.symm.toAffineMap
  have hg_dist : ∀ x ∈ E, ∀ y ∈ E, dist (g x) (g y) = dist x y := fun x hx y hy ↦ by
    simp only [g, F.symm.dist_map]
    exact hdist x hx y hy
  have hg_local : ∀ z ∈ ball xStar δ₀, g z = z := fun z hz ↦ by
    simp only [g, ← hF₀ z hz, F.symm_apply_apply]
  have hxStar_K₁int : xStar ∈ interior K₁ := by
    rw [hK₁_eq]
    change xStar ∈ interior (F.symm.toHomeomorph '' (f '' E))
    rw [← F.symm.toHomeomorph.image_interior]
    refine ⟨f xStar, hfxStar_int, ?_⟩
    have h1 : f xStar = F xStar := (hF₀ xStar (mem_ball_self hδ₀)).symm
    change F.symm (f xStar) = xStar
    rw [h1, F.symm_apply_apply]
  let C : Set X := interior E ∩ interior K₁
  have hC_open : IsOpen C := isOpen_interior.inter isOpen_interior
  have hC_conv : Convex ℝ C := hEconv.interior.inter hK₁_conv.interior
  have hC_conn : IsPreconnected C := hC_conv.isPreconnected
  have hxStar_C : xStar ∈ C := ⟨hxStar_int, hxStar_K₁int⟩
  let U : Set X := {x ∈ C | ∃ δ > 0, ball x δ ⊆ C ∧ ∀ z ∈ ball x δ, g z = z}
  have hxStar_U : xStar ∈ U := by
    obtain ⟨δC, hδC, hball_C⟩ := Metric.isOpen_iff.mp hC_open xStar hxStar_C
    let δ := min δ₀ δC
    refine ⟨hxStar_C, δ, lt_min hδ₀ hδC, (ball_subset_ball (min_le_right _ _)).trans hball_C,
      fun z hz ↦ hg_local z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨_, δ, hδ, hball_C, hg_ball⟩
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    let δ' := δ - dist y x
    have hδ' : 0 < δ' := sub_pos.mpr (mem_ball.mp hy)
    have hsub : ball y δ' ⊆ ball x δ := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z y x]
    exact ⟨hball_C (mem_ball.mpr (mem_ball.mp hy)), δ', hδ', hsub.trans hball_C,
      fun z hz ↦ hg_ball z (hsub hz)⟩
  have hU_rel_closed : C ∩ closure U ⊆ U := by
    rintro x ⟨hxC, hx_clos⟩
    have hgx_eq : g x = x := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨u, huU, hu_ball⟩ := Metric.mem_closure_iff.mp hx_clos _ (half_pos hε)
      have huE : u ∈ E := interior_subset huU.1.1
      have hgu : g u = u := by
        obtain ⟨_, δu, hδu, _, hgu_ball⟩ := huU
        exact hgu_ball u (mem_ball_self hδu)
      calc
        dist (g x) x ≤ dist (g x) (g u) + dist (g u) x := dist_triangle _ _ _
        _ = dist x u + dist u x := by rw [hg_dist x (interior_subset hxC.1) u huE, hgu]
        _ = 2 * dist x u := by rw [dist_comm u x]; ring
        _ ≤ ε := by linarith [mem_ball.mp hu_ball]
    have hgx_K₁ : g x ∈ interior K₁ := by
      rw [hgx_eq]
      exact hxC.2
    obtain ⟨δx, H, hδx, _, hHx⟩ :=
      exists_local_affineIsometryEquiv_of_isOpen_isometry hg_dist hxC.1 hgx_K₁
    obtain ⟨δC, hδC, hball_C⟩ := Metric.isOpen_iff.mp hC_open x hxC
    let δ := min δx δC
    have hδ : 0 < δ := lt_min hδx hδC
    obtain ⟨u, huU, hu_ball⟩ := Metric.mem_closure_iff.mp hx_clos _ hδ
    have hu_mem : u ∈ ball x δ := by rwa [mem_ball, dist_comm]
    obtain ⟨_, δu, hδu, _, hgu⟩ := huU
    have hInt : (interior (ball x δ ∩ ball u δu)).Nonempty := by
      rw [(isOpen_ball.inter isOpen_ball).interior_eq]
      exact ⟨u, hu_mem, mem_ball_self hδu⟩
    have heq_aff : H.toAffineMap = (AffineIsometryEquiv.refl ℝ X).toAffineMap :=
      affineMap_eq_of_eqOn_interior_nonempty hInt fun z hz ↦ by
        change H z = z
        rw [hHx z (ball_subset_ball (min_le_left _ _) hz.1), hgu z hz.2]
    have hg_ball : ∀ z ∈ ball x δ, g z = z := fun z hz ↦ by
      rw [← hHx z (ball_subset_ball (min_le_left _ _) hz)]
      exact DFunLike.congr_fun heq_aff z
    exact ⟨hxC, δ, hδ, (ball_subset_ball (min_le_right _ _)).trans hball_C, hg_ball⟩
  have hC_sub_U : C ⊆ U := by
    intro x hxC
    by_contra hxU
    have hx_compl : x ∈ (closure U)ᶜ := fun hclos ↦ hxU (hU_rel_closed ⟨hxC, hclos⟩)
    have hsub : C ⊆ U ∪ (closure U)ᶜ := fun z hz ↦ by
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · exact Or.inr fun hclos ↦ hzU (hU_rel_closed ⟨hz, hclos⟩)
    have hne := hC_conn U (closure U)ᶜ hU_open isClosed_closure.isOpen_compl hsub
      ⟨xStar, hxStar_C, hxStar_U⟩ ⟨x, hxC, hx_compl⟩
    obtain ⟨z, _, hzU, hz_nclos⟩ := hne
    exact hz_nclos (subset_closure hzU)
  have hg_C : ∀ x ∈ C, g x = x := fun x hxC ↦ by
    obtain ⟨_, δ, hδ, _, hg_ball⟩ := hC_sub_U hxC
    exact hg_ball x (mem_ball_self hδ)
  have hg_inter : ∀ z ∈ E ∩ K₁, g z = z := fun z ⟨hzE, hzK₁⟩ ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let s : ℝ := min 1 (ε / (2 * (‖xStar - z‖ + 1)))
    have hs_mem : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
    let zs : X := z + s • (xStar - z)
    have hzs_E : zs ∈ interior E := hEconv.add_smul_sub_mem_interior hzE hxStar_int hs_mem
    have hzs_K₁ : zs ∈ interior K₁ := hK₁_conv.add_smul_sub_mem_interior hzK₁ hxStar_K₁int hs_mem
    have hzs_C : zs ∈ C := ⟨hzs_E, hzs_K₁⟩
    have hgzs : g zs = zs := hg_C zs hzs_C
    have hdist_zs : dist zs z < ε / 2 := by
      rw [dist_eq_norm, show zs - z = s • (xStar - z) by simp only [zs]; abel,
        norm_smul, Real.norm_of_nonneg hs_mem.1.le]
      have hlt : ‖xStar - z‖ / (‖xStar - z‖ + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have hne : ‖xStar - z‖ + 1 ≠ 0 := by positivity
      calc
        s * ‖xStar - z‖ ≤ (ε / (2 * (‖xStar - z‖ + 1))) * ‖xStar - z‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = (ε / 2) * (‖xStar - z‖ / (‖xStar - z‖ + 1)) := by field_simp [hne]
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hε)
        _ = ε / 2 := mul_one _
    calc
      dist (g z) z ≤ dist (g z) (g zs) + dist (g zs) z := dist_triangle _ _ _
      _ = dist z zs + dist zs z := by
        rw [hg_dist z hzE zs (interior_subset hzs_E), hgzs]
      _ = 2 * dist zs z := by rw [dist_comm z zs]; ring
      _ ≤ ε := by linarith
  have hE_sub_K₁ : E ⊆ K₁ := by
    intro x hxE
    by_contra hxK₁
    let zPt : ℝ → X := fun t ↦ (1 - t) • xStar + t • x
    have hzPt_E : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → zPt t ∈ E := fun {t} ht ↦
      hEconv hxStar_E hxE (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | zPt t ∈ K₁}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by
      simpa only [zPt, sub_zero, one_smul, zero_smul, add_zero] using
        interior_subset hxStar_K₁int⟩
    have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
    obtain ⟨δK, hδK, hball_K⟩ := Metric.isOpen_iff.mp isOpen_interior xStar hxStar_K₁int
    let t₁ : ℝ := min 1 (δK / (2 * (‖x - xStar‖ + 1)))
    have ht₁_pos : 0 < t₁ := lt_min zero_lt_one (by positivity)
    have ht₁_S : t₁ ∈ S := by
      refine ⟨⟨ht₁_pos.le, min_le_left _ _⟩, interior_subset (hball_K ?_)⟩
      rw [mem_ball_iff_norm]
      have hsub : zPt t₁ - xStar = t₁ • (x - xStar) := by simp only [zPt]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht₁_pos.le]
      have hlt : ‖x - xStar‖ / (‖x - xStar‖ + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have hne : ‖x - xStar‖ + 1 ≠ 0 := by positivity
      calc
        t₁ * ‖x - xStar‖ ≤ (δK / (2 * (‖x - xStar‖ + 1))) * ‖x - xStar‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = (δK / 2) * (‖x - xStar‖ / (‖x - xStar‖ + 1)) := by field_simp [hne]
        _ < (δK / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hδK)
        _ < δK := by linarith
    let T : ℝ := sSup S
    have hT_pos : 0 < T := lt_of_lt_of_le ht₁_pos (le_csSup hS_bdd ht₁_S)
    have hT_le_one : T ≤ 1 := csSup_le ⟨0, h0S⟩ fun t ht ↦ ht.1.2
    have hT_mem : T ∈ Icc (0 : ℝ) 1 := ⟨hT_pos.le, hT_le_one⟩
    have hz_Ico : ∀ t ∈ Ico (0 : ℝ) T, zPt t ∈ E ∩ K₁ := fun t ht ↦ by
      obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ ht.2
      have hs_pos : 0 < s := lt_of_le_of_lt ht.1 hts
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, hts.le.trans hsS.1.2⟩
      refine ⟨hzPt_E ht_Icc, ?_⟩
      have hcomb : (1 - t / s) • zPt 0 + (t / s) • zPt s = zPt t := by
        have hs0 : s ≠ 0 := hs_pos.ne'
        have h0 : zPt 0 = xStar := by simp [zPt]
        have hs_eq : zPt s = (1 - s) • xStar + s • x := rfl
        have hc1 : (1 - t / s) + (t / s) * (1 - s) = 1 - t := by field_simp [hs0]; ring
        have hc2 : (t / s) * s = t := by field_simp [hs0]
        calc
          (1 - t / s) • zPt 0 + (t / s) • zPt s
              = (1 - t / s) • xStar + ((t / s) * (1 - s)) • xStar + ((t / s) * s) • x := by
                rw [h0, hs_eq, smul_add (t / s), smul_smul, smul_smul, ← add_assoc]
          _ = ((1 - t / s) + (t / s) * (1 - s)) • xStar + ((t / s) * s) • x := by
                rw [← add_smul]
          _ = (1 - t) • xStar + t • x := by rw [hc1, hc2]
      rw [← hcomb]
      exact hK₁_conv h0S.2 hsS.2 (sub_nonneg.mpr ((div_le_one hs_pos).mpr hts.le))
        (div_nonneg ht.1 hs_pos.le) (by ring)
    have hgz_T : g (zPt T) = zPt T := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      let dT : ℝ := min (T / 2) (ε / (4 * (‖x - xStar‖ + 1)))
      have hdT_pos : 0 < dT := lt_min (half_pos hT_pos) (by positivity)
      let t : ℝ := T - dT
      have ht_nonneg : 0 ≤ t := by
        have h1 : dT ≤ T / 2 := min_le_left _ _
        dsimp only [t]
        linarith
      have ht_lt : t < T := sub_lt_self T hdT_pos
      have ht_Ico : t ∈ Ico (0 : ℝ) T := ⟨ht_nonneg, ht_lt⟩
      have hz_t := hz_Ico t ht_Ico
      have hgt : g (zPt t) = zPt t := hg_inter (zPt t) hz_t
      have hdist_tT : dist (zPt t) (zPt T) < ε / 2 := by
        have hsub : zPt t - zPt T = (-dT) • (x - xStar) := by
          simp only [zPt, t]
          module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hdT_pos.le),
          neg_neg]
        have hlt : ‖x - xStar‖ / (‖x - xStar‖ + 1) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith)
        have hne : ‖x - xStar‖ + 1 ≠ 0 := by positivity
        calc
          dT * ‖x - xStar‖ ≤ (ε / (4 * (‖x - xStar‖ + 1))) * ‖x - xStar‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ = (ε / 4) * (‖x - xStar‖ / (‖x - xStar‖ + 1)) := by field_simp [hne]
          _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left hlt (by positivity)
          _ < ε / 2 := by linarith
      calc
        dist (g (zPt T)) (zPt T)
            ≤ dist (g (zPt T)) (g (zPt t)) + dist (g (zPt t)) (zPt T) :=
              dist_triangle _ _ _
        _ = dist (zPt T) (zPt t) + dist (zPt t) (zPt T) := by
            rw [hg_dist (zPt T) (hzPt_E hT_mem) (zPt t) hz_t.1, hgt]
        _ = 2 * dist (zPt t) (zPt T) := by rw [dist_comm (zPt T) (zPt t)]; ring
        _ ≤ ε := by linarith
    have hzT_K₁ : zPt T ∈ K₁ := by
      rw [← hgz_T]
      exact ⟨zPt T, hzPt_E hT_mem, rfl⟩
    have hT_ne_one : T ≠ 1 := by
      intro hT1
      rw [hT1] at hzT_K₁
      have hz1 : zPt 1 = x := by simp [zPt]
      rw [hz1] at hzT_K₁
      exact hxK₁ hzT_K₁
    have hT_lt_one : T < 1 := lt_of_le_of_ne hT_le_one hT_ne_one
    have hzT_int : zPt T ∈ interior E := by
      have hmem : x + (1 - T) • (xStar - x) ∈ interior E :=
        hEconv.add_smul_sub_mem_interior hxE hxStar_int ⟨sub_pos.mpr hT_lt_one, by linarith⟩
      have heq : x + (1 - T) • (xStar - x) = zPt T := by simp only [zPt]; module
      rwa [heq] at hmem
    obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp isOpen_interior (zPt T) hzT_int
    let s : ℝ := min 1 (T + ε / (2 * (‖x - xStar‖ + 1)))
    have hstep_pos : 0 < ε / (2 * (‖x - xStar‖ + 1)) := by positivity
    have hs_gt : T < s := lt_min hT_lt_one (by linarith)
    have hs_le : s ≤ 1 := min_le_left _ _
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hT_pos.le.trans hs_gt.le, hs_le⟩
    have hzs_E : zPt s ∈ E := hzPt_E hs_mem
    have hdist_sT : dist (zPt s) (zPt T) < ε := by
      have hsub : zPt s - zPt T = (s - T) • (x - xStar) := by simp only [zPt]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs_gt.le)]
      have hlt : ‖x - xStar‖ / (‖x - xStar‖ + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have hne : ‖x - xStar‖ + 1 ≠ 0 := by positivity
      have hs_le_add : s - T ≤ ε / (2 * (‖x - xStar‖ + 1)) :=
        sub_le_iff_le_add'.mpr (min_le_right _ _)
      calc
        (s - T) * ‖x - xStar‖ ≤ (ε / (2 * (‖x - xStar‖ + 1))) * ‖x - xStar‖ :=
          mul_le_mul_of_nonneg_right hs_le_add (norm_nonneg _)
        _ = (ε / 2) * (‖x - xStar‖ / (‖x - xStar‖ + 1)) := by field_simp [hne]
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hε)
        _ < ε := by linarith
    have hgzs_E : g (zPt s) ∈ E := by
      refine interior_subset (hball_ε ?_)
      rw [mem_ball, ← hgz_T, hg_dist (zPt s) hzs_E (zPt T) (hzPt_E hT_mem)]
      exact hdist_sT
    have hgzs_K₁ : g (zPt s) ∈ K₁ := ⟨zPt s, hzs_E, rfl⟩
    have hggzs : g (g (zPt s)) = g (zPt s) := hg_inter (g (zPt s)) ⟨hgzs_E, hgzs_K₁⟩
    have hgzs_eq : g (zPt s) = zPt s := by
      rw [← dist_eq_zero, ← hg_dist (g (zPt s)) hgzs_E (zPt s) hzs_E, hggzs, dist_self]
    have hzs_K₁ : zPt s ∈ K₁ := hgzs_eq ▸ hgzs_K₁
    have hsS : s ∈ S := ⟨hs_mem, hzs_K₁⟩
    exact not_le_of_gt hs_gt (le_csSup hS_bdd hsS)
  have hF_eq : Set.EqOn F f E := fun x hxE ↦ by
    have hx_inter : x ∈ E ∩ K₁ := ⟨hxE, hE_sub_K₁ hxE⟩
    have hgx := hg_inter x hx_inter
    simp only [g] at hgx
    have h := congrArg F hgx
    simpa only [F.apply_symm_apply] using h.symm
  refine ⟨F, hF_eq, fun F' hF' ↦ ?_⟩
  have heq : F'.toAffineMap = F.toAffineMap :=
    affineMap_eq_of_eqOn_interior_nonempty ⟨x₀, hx₀_int⟩ fun x hx ↦ by
      change F' x = F x
      rw [hF' hx, hF_eq hx]
  ext x
  exact DFunLike.congr_fun heq x

/-- **Mankiewicz's extension theorem (combined form)**: if `E : Set X` is nonempty and
`f : X → Y` preserves distances on `E`, then under either the convex-body hypothesis
(`E` and `f '' E` convex with nonempty interiors) or the open-preconnected hypothesis
(`E` open and preconnected with `f '' E` open), there exists a unique surjective real-affine
isometry `F : X ≃ᵃⁱ[ℝ] Y` agreeing with `f` on `E`. -/
theorem mankiewicz_extension
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} {f : X → Y}
    (hEne : E.Nonempty)
    (hdist : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) = dist x y)
    (hcase : (Convex ℝ E ∧ (interior E).Nonempty ∧
        Convex ℝ (f '' E) ∧ (interior (f '' E)).Nonempty) ∨
      (IsOpen E ∧ IsPreconnected E ∧ IsOpen (f '' E))) :
    ∃! F : X ≃ᵃⁱ[ℝ] Y, Set.EqOn F f E := by
  rcases hcase with ⟨hEconv, hEint, hImConv, hImInt⟩ | ⟨hEopen, hEconn, hImOpen⟩
  · exact existsUnique_affineIsometryEquiv_of_convex_body hEconv hEint hdist hImConv hImInt
  · exact existsUnique_affineIsometryEquiv_of_isOpen_isPreconnected
      hEne hEopen hEconn hdist hImOpen

/-- **Mankiewicz's extension theorem (subtype form)**: if `f : E → K` is a surjective isometry
between nonempty subsets `E ⊆ X` and `K ⊆ Y` of real normed spaces satisfying either the
convex-body or open-preconnected hypothesis, then `f` extends uniquely to a surjective real-affine
isometry `F : X ≃ᵃⁱ[ℝ] Y`. -/
theorem mankiewicz_extension_subtype
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : Set X) (K : Set Y) (f : E → K) (hf : Isometry f)
    (hsurj : Function.Surjective f) (hEne : E.Nonempty)
    (hcase : (Convex ℝ E ∧ (interior E).Nonempty ∧ Convex ℝ K ∧ (interior K).Nonempty) ∨
      (IsOpen E ∧ IsPreconnected E ∧ IsOpen K)) :
    ∃! F : X ≃ᵃⁱ[ℝ] Y, ∀ x : E, F x.val = (f x).val := by
  classical
  let fExt : X → Y := fun x ↦ if hx : x ∈ E then (f ⟨x, hx⟩ : Y) else 0
  have hfExt_eq : ∀ x : E, fExt x.val = (f x).val := fun x ↦ by
    simp only [fExt]
    split_ifs with h
    · rfl
    · exact (h x.property).elim
  have hfExt_im : fExt '' E = K := by
    ext y
    constructor
    · rintro ⟨x, hxE, rfl⟩
      rw [hfExt_eq ⟨x, hxE⟩]
      exact (f ⟨x, hxE⟩).property
    · intro hyK
      obtain ⟨x, hx⟩ := hsurj ⟨y, hyK⟩
      refine ⟨x.val, x.property, ?_⟩
      rw [hfExt_eq x, hx]
  have hfExt_dist : ∀ x ∈ E, ∀ y ∈ E, dist (fExt x) (fExt y) = dist x y := by
    intro x hx y hy
    rw [hfExt_eq ⟨x, hx⟩, hfExt_eq ⟨y, hy⟩]
    simpa only [Subtype.dist_eq] using hf.dist_eq ⟨x, hx⟩ ⟨y, hy⟩
  rw [← hfExt_im] at hcase
  obtain ⟨F, hF, hFuniq⟩ := mankiewicz_extension hEne hfExt_dist hcase
  refine ⟨F, fun x ↦ ?_, fun F' hF' ↦ hFuniq F' fun x hx ↦ ?_⟩
  · rw [hF x.property, hfExt_eq x]
  · rw [hF' ⟨x, hx⟩, hfExt_eq ⟨x, hx⟩]

end MankiewiczExtension

/-! ### 4. Connectedness Sharpness Witness -/

section Witnesses

private lemma pi_fin_two_norm_eq (z : Fin 2 → ℝ) : ‖z‖ = max |z 0| |z 1| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1

private lemma pi_fin_two_dist_eq (x y : Fin 2 → ℝ) :
    dist x y = max |x 0 - y 0| |x 1 - y 1| := by
  rw [dist_eq_norm, pi_fin_two_norm_eq]
  rfl

/-- **Sharpness witness for connectedness**: on `Fin 2 → ℝ` equipped with the `ℓ^∞` norm, the
open disconnected union `E = (-1, 1)² ∪ ((4, 0) + (-1, 1)²)` admits a surjective self-isometry
`f : E → E` (the identity on `(-1, 1)²` and vertical reflection on `(4, 0) + (-1, 1)²`) that
cannot agree on `E` with any affine map `(Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ)`. -/
theorem exists_disconnected_isometry_not_affine_pi_fin_two :
    ∃ (E : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsOpen E ∧ E.Nonempty ∧ ¬ IsPreconnected E ∧
        (∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) = dist x y) ∧
        f '' E = E ∧
        ¬ ∃ F : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ), Set.EqOn F f E := by
  let c : Fin 2 → ℝ := ![4, 0]
  let B₁ : Set (Fin 2 → ℝ) := ball 0 1
  let B₂ : Set (Fin 2 → ℝ) := ball c 1
  let E : Set (Fin 2 → ℝ) := B₁ ∪ B₂
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ if x 0 < 2 then x else ![x 0, -x 1]
  have hB₁_iff : ∀ x : Fin 2 → ℝ, x ∈ B₁ ↔ |x 0| < 1 ∧ |x 1| < 1 := fun x ↦ by
    simp only [B₁, mem_ball_zero_iff, pi_fin_two_norm_eq, max_lt_iff]
  have hB₂_iff : ∀ x : Fin 2 → ℝ, x ∈ B₂ ↔ |x 0 - 4| < 1 ∧ |x 1| < 1 := fun x ↦ by
    simp only [B₂, mem_ball, pi_fin_two_dist_eq, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, max_lt_iff]
  have hf_B₁ : ∀ x ∈ B₁, f x = x := fun x hx ↦ by
    have h0 : x 0 < 2 := by linarith [(abs_lt.mp ((hB₁_iff x).mp hx).1).2]
    simp only [f, h0, ↓reduceIte]
  have hf_B₂ : ∀ x ∈ B₂, f x = ![x 0, -x 1] := fun x hx ↦ by
    have h0 : ¬ x 0 < 2 := by linarith [(abs_lt.mp ((hB₂_iff x).mp hx).1).1]
    simp only [f, h0, ↓reduceIte]
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 := (abs_lt.mp ((hB₁_iff x).mp hx1).1).2
    have h2 := (abs_lt.mp ((hB₂_iff x).mp hx2).1).1
    linarith
  have hE_open : IsOpen E := isOpen_ball.union isOpen_ball
  have h0B₁ : (0 : Fin 2 → ℝ) ∈ B₁ := mem_ball_self zero_lt_one
  have hcB₂ : c ∈ B₂ := mem_ball_self zero_lt_one
  have hE_ne : E.Nonempty := ⟨0, Or.inl h0B₁⟩
  have hE_nconn : ¬ IsPreconnected E := by
    intro hconn
    have hne := hconn B₁ B₂ isOpen_ball isOpen_ball (fun _ hx ↦ hx)
      ⟨0, Or.inl h0B₁, h0B₁⟩ ⟨c, Or.inr hcB₂, hcB₂⟩
    obtain ⟨x, _, hx1, hx2⟩ := hne
    exact Set.disjoint_left.mp hdisj hx1 hx2
  have hf_invol : ∀ x : Fin 2 → ℝ, f (f x) = x := fun x ↦ by
    by_cases h : x 0 < 2
    · simp [f, h]
    · simp only [f, h, ↓reduceIte, Matrix.cons_val_zero]
      ext i
      fin_cases i <;> simp
  have hf_maps : ∀ x ∈ E, f x ∈ E := fun x hx ↦ by
    rcases hx with hx1 | hx2
    · rw [hf_B₁ x hx1]
      exact Or.inl hx1
    · rw [hf_B₂ x hx2]
      refine Or.inr ((hB₂_iff _).mpr ?_)
      simpa [abs_neg] using (hB₂_iff x).mp hx2
  have hf_im : f '' E = E := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hf_maps y hy
    · intro hx
      exact ⟨f x, hf_maps x hx, hf_invol x⟩
  have hf_dist : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) = dist x y := by
    intro x hx y hy
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · rw [hf_B₁ x hx1, hf_B₁ y hy1]
    · rw [hf_B₁ x hx1, hf_B₂ y hy2, pi_fin_two_dist_eq, pi_fin_two_dist_eq]
      have hx0 := abs_lt.mp ((hB₁_iff x).mp hx1).1
      have hx1b := abs_lt.mp ((hB₁_iff x).mp hx1).2
      have hy0 := abs_lt.mp ((hB₂_iff y).mp hy2).1
      have hy1b := abs_lt.mp ((hB₂_iff y).mp hy2).2
      have h0gt : 2 < |x 0 - y 0| := by
        rw [lt_abs]
        right
        linarith
      have h1lt1 : |x 1 - y 1| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h1lt2 : |x 1 - (-y 1)| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_left (h1lt2.trans h0gt).le, max_eq_left (h1lt1.trans h0gt).le]
    · rw [hf_B₂ x hx2, hf_B₁ y hy1, pi_fin_two_dist_eq, pi_fin_two_dist_eq]
      have hx0 := abs_lt.mp ((hB₂_iff x).mp hx2).1
      have hx1b := abs_lt.mp ((hB₂_iff x).mp hx2).2
      have hy0 := abs_lt.mp ((hB₁_iff y).mp hy1).1
      have hy1b := abs_lt.mp ((hB₁_iff y).mp hy1).2
      have h0gt : 2 < |x 0 - y 0| := by
        rw [lt_abs]
        left
        linarith
      have h1lt1 : |x 1 - y 1| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h1lt2 : |-x 1 - y 1| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_left (h1lt2.trans h0gt).le, max_eq_left (h1lt1.trans h0gt).le]
    · rw [hf_B₂ x hx2, hf_B₂ y hy2, pi_fin_two_dist_eq, pi_fin_two_dist_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show -x 1 - -y 1 = -(x 1 - y 1) by ring, abs_neg]
  have hf_not_aff : ¬ ∃ F : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ), Set.EqOn F f E := by
    rintro ⟨F, hFE⟩
    have hB₁_int : (interior B₁).Nonempty := by
      rw [isOpen_ball.interior_eq]
      exact ⟨0, h0B₁⟩
    have hF_id : F = AffineMap.id ℝ (Fin 2 → ℝ) :=
      affineMap_eq_of_eqOn_interior_nonempty hB₁_int fun x hx ↦ by
        rw [hFE (Or.inl hx), hf_B₁ x hx, AffineMap.id_apply]
    let p : Fin 2 → ℝ := ![4, (2⁻¹ : ℝ)]
    have hp_B₂ : p ∈ B₂ := (hB₂_iff p).mpr ⟨by norm_num [p], by norm_num [p]⟩
    have hFp : F p = f p := hFE (Or.inr hp_B₂)
    rw [hF_id, AffineMap.id_apply, hf_B₂ p hp_B₂] at hFp
    have h1 := congrFun hFp 1
    norm_num [p] at h1
  exact ⟨E, f, hE_open, hE_ne, hE_nconn, hf_dist, hf_im, hf_not_aff⟩

end Witnesses

end NormedSpace
