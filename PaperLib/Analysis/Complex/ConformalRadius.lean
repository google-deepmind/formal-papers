/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.Complex.ConformalDistortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness

/-!
# Conformal Radius of Planar Domains

This module defines the conformal mapping predicate `Complex.HasConformalMap` and the conformal
radius `Complex.conformalRadius (z : ℂ) (D : Set ℂ) : ℝ` of a planar set `D ⊆ ℂ` at a point
`z ∈ ℂ`, and develops its fundamental API: uniqueness up to rotation of the unit disk,
nonvanishing derivative and positivity on simply connected proper domains (via the Riemann mapping
theorem), exact evaluation on disks, Schwarz monotonicity, conformal pushforward and affine scaling,
and the Koebe 1/4 and Schwarz boundary-distance sandwich inequalities together with sharpness
witnesses.

## Main declarations

* `Complex.HasConformalMap`, `Complex.hasConformalMap_def`, `Complex.hasConformalMap_iff`, and
  accessors (`HasConformalMap.apply_zero`, `HasConformalMap.differentiableOn`,
  `HasConformalMap.bijOn`, `HasConformalMap.injOn`, `HasConformalMap.image_eq`): conformal maps
  from `Metric.ball (0 : ℂ) 1` onto `D` sending `0` to `z`.
* `Complex.HasConformalMap.norm_deriv_eq`, `Complex.HasConformalMap.exists_eqOn_comp_circle_mul`:
  uniqueness up to rotation and equality of `‖deriv f 0‖`.
* `Complex.conformalRadius`, `Complex.conformalRadius_def`,
  `Complex.HasConformalMap.conformalRadius_eq_norm_deriv`, `Complex.HasConformalMap.deriv_ne_zero`,
  `Complex.HasConformalMap.conformalRadius_pos`, `Complex.conformalRadius_nonneg`,
  `Complex.conformalRadius_eq_zero_of_not_exists`: conformal radius definition and core API.
* `Complex.exists_hasConformalMap_of_isSimplyConnected`,
  `Complex.conformalRadius_pos_of_isSimplyConnected`: existence and positivity for simply
  connected proper domains via `TauCeti.riemannMapping`.
* `Complex.conformalRadius_ball`, `Complex.conformalRadius_ball_zero`,
  `Complex.conformalRadius_ball_zero_of_mem`, `Complex.conformalRadius_mono`,
  `Complex.conformalRadius_image`, `Complex.conformalRadius_affine`: disk formulas, Schwarz
  monotonicity, and conformal pushforward.
* `Complex.quarter_mul_conformalRadius_le_infDist`, `Complex.infDist_le_conformalRadius`,
  `Complex.ball_quarter_mul_conformalRadius_subset`: Koebe 1/4 and Schwarz boundary-distance
  sandwich.
* `Complex.conformalRadius_ball_zero_one`, `Complex.conformalRadius_half_ball_one`,
  `Complex.infDist_half_compl_ball_one`, `Complex.conformalRadius_zero_univ`,
  `Complex.conformalRadius_image_koebeFun`, `Complex.infDist_image_koebeFun`: non-vacuity and
  sharpness witnesses.

## References

* Morris Ang, Xin Sun, Pu Yu, Zijie Zhuang, *Boundary touching probability and nested-path
  exponent for non-simple CLE*, arXiv:2401.15904 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Complex

/-! ### Conformal maps from the unit disk -/

/-- `f` is a conformal map from the open unit disk `Metric.ball (0 : ℂ) 1` onto `D` sending `0` to
`z`. -/
def HasConformalMap (f : ℂ → ℂ) (D : Set ℂ) (z : ℂ) : Prop :=
  f 0 = z ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.BijOn f (Metric.ball 0 1) D

/-- Definitional characterization of `Complex.HasConformalMap`. -/
theorem hasConformalMap_def (f : ℂ → ℂ) (D : Set ℂ) (z : ℂ) :
    HasConformalMap f D z ↔
      f 0 = z ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.BijOn f (Metric.ball 0 1) D :=
  Iff.rfl

/-- Simp characterization of `Complex.HasConformalMap`. -/
@[simp, grind =]
theorem hasConformalMap_iff {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ} :
    HasConformalMap f D z ↔
      f 0 = z ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.BijOn f (Metric.ball 0 1) D :=
  Iff.rfl

/-- A conformal map from `Metric.ball 0 1` onto `D` centered at `z` sends `0` to `z`. -/
theorem HasConformalMap.apply_zero {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : f 0 = z :=
  hf.1

/-- A conformal map from `Metric.ball 0 1` onto `D` is complex differentiable on `Metric.ball 0 1`.
-/
theorem HasConformalMap.differentiableOn {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : DifferentiableOn ℂ f (Metric.ball 0 1) :=
  hf.2.1

/-- A conformal map from `Metric.ball 0 1` onto `D` restricts to a bijection onto `D`. -/
theorem HasConformalMap.bijOn {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : Set.BijOn f (Metric.ball 0 1) D :=
  hf.2.2

/-- A conformal map from `Metric.ball 0 1` onto `D` maps `Metric.ball 0 1` into `D`. -/
theorem HasConformalMap.mapsTo {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : Set.MapsTo f (Metric.ball 0 1) D :=
  hf.bijOn.mapsTo

/-- A conformal map from `Metric.ball 0 1` onto `D` is injective on `Metric.ball 0 1`. -/
theorem HasConformalMap.injOn {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : Set.InjOn f (Metric.ball 0 1) :=
  hf.bijOn.injOn

/-- A conformal map from `Metric.ball 0 1` onto `D` surjects onto `D`. -/
theorem HasConformalMap.surjOn {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : Set.SurjOn f (Metric.ball 0 1) D :=
  hf.bijOn.surjOn

/-- The image of `Metric.ball 0 1` under a conformal map onto `D` equals `D`. -/
theorem HasConformalMap.image_eq {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : f '' Metric.ball 0 1 = D :=
  hf.bijOn.image_eq

/-- If `HasConformalMap f D z`, then the basepoint `z` belongs to `D`. -/
theorem HasConformalMap.mem {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : z ∈ D := by
  rw [← hf.apply_zero]
  exact hf.mapsTo (Metric.mem_ball_self one_pos)

/-- If `HasConformalMap f D z`, then `D` is open. -/
theorem HasConformalMap.isOpen {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : IsOpen D := by
  rw [← hf.image_eq]
  exact TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf.differentiableOn hf.injOn

/-- If `HasConformalMap f D z`, then `D` is simply connected. -/
theorem HasConformalMap.isSimplyConnected {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : IsSimplyConnected D := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, h0⟩
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    SimplyConnectedSpace.ofContractible _
  rw [← hf.image_eq]
  exact TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball hsc
    hf.differentiableOn hf.injOn

/-- Every conformal map from `Metric.ball 0 1` onto `D` has nonvanishing derivative at `0`. -/
theorem HasConformalMap.deriv_ne_zero {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : deriv f 0 ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn
    (Metric.mem_ball_self one_pos)

/-- Shifting and rescaling a conformal map by `z` and `deriv f 0` yields a normalized schlicht
map in `Complex.IsSchlicht`. -/
theorem HasConformalMap.isSchlicht_renorm {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : IsSchlicht (fun w ↦ (f w - z) / deriv f 0) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hd0 : deriv f 0 ≠ 0 := hf.deriv_ne_zero
  refine isSchlicht_iff.mpr ⟨(hf.differentiableOn.sub_const z).div_const _, ?_, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    exact hf.injOn hw₁ hw₂ (sub_left_inj.mp ((div_left_inj₀ hd0).mp heq))
  · simp [hf.apply_zero]
  · have hdf := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    rw [((hdf.sub_const z).div_const (deriv f 0)).deriv, div_self hd0]

/-- The image of a conformal map from `Metric.ball 0 1` is never all of `ℂ`. -/
theorem HasConformalMap.ne_univ {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : D ≠ Set.univ := by
  intro hD
  obtain ⟨w, hw⟩ := nonempty_compl_image_ball_of_isSchlicht hf.isSchlicht_renorm
  apply hw
  have hmem : z + w * deriv f 0 ∈ D := hD.symm ▸ Set.mem_univ _
  obtain ⟨u, hu, hu_eq⟩ := hf.surjOn hmem
  refine ⟨u, hu, ?_⟩
  dsimp only
  rw [hu_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ hf.deriv_ne_zero]

/-- `Complex.HasConformalMap` is preserved under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem HasConformalMap.congr {f g : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) (heq : Set.EqOn f g (Metric.ball 0 1)) :
    HasConformalMap g D z :=
  ⟨(heq (Metric.mem_ball_self one_pos)).symm.trans hf.apply_zero,
    hf.differentiableOn.congr heq.symm, hf.bijOn.congr heq⟩

/-- Post-composing a conformal map onto `D` with a holomorphic bijection `g : D → D'` produces a
conformal map onto `D'` centered at `g z`. -/
theorem HasConformalMap.comp {f g : ℂ → ℂ} {D D' : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) (hg : DifferentiableOn ℂ g D) (hgbij : Set.BijOn g D D') :
    HasConformalMap (g ∘ f) D' (g z) :=
  ⟨congrArg g hf.apply_zero, hg.comp hf.differentiableOn hf.mapsTo, hgbij.comp hf.bijOn⟩

private lemma bijOn_invFunOn_of_bijOn {f : ℂ → ℂ} {U V : Set ℂ} (hbij : Set.BijOn f U V) :
    Set.BijOn (Function.invFunOn f U) V U :=
  ⟨hbij.surjOn.mapsTo_invFunOn, hbij.surjOn.rightInvOn_invFunOn.injOn,
    fun u hu ↦ ⟨f u, hbij.mapsTo hu, hbij.injOn.leftInvOn_invFunOn hu⟩⟩

/-- **Uniqueness up to rotation:** any two conformal maps from `Metric.ball 0 1` onto `D` sending
`0` to `z` differ on `Metric.ball 0 1` by pre-composition with a rotation of the unit disk. -/
theorem HasConformalMap.exists_eqOn_comp_circle_mul {f g : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) (hg : HasConformalMap g D z) :
    ∃ u : Circle, Set.EqOn g (fun w ↦ f ((u : ℂ) * w)) (Metric.ball 0 1) := by
  let F : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  let G : ℂ → ℂ := Function.invFunOn g (Metric.ball 0 1)
  have hFbij : Set.BijOn F D (Metric.ball 0 1) := bijOn_invFunOn_of_bijOn hf.bijOn
  have hGbij : Set.BijOn G D (Metric.ball 0 1) := bijOn_invFunOn_of_bijOn hg.bijOn
  have hFdiff : DifferentiableOn ℂ F D := by
    have h := DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.injOn
    rwa [hf.image_eq] at h
  have hGdiff : DifferentiableOn ℂ G D := by
    have h := DifferentiableOn.invFunOn hg.differentiableOn isOpen_ball hg.injOn
    rwa [hg.image_eq] at h
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hFz : F z = 0 := by rw [← hf.apply_zero]; exact hf.injOn.leftInvOn_invFunOn h0
  have hGz : G z = 0 := by rw [← hg.apply_zero]; exact hg.injOn.leftInvOn_invFunOn h0
  obtain ⟨u, hGF⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero
    hf.isOpen hFdiff hGdiff hFbij.injOn hGbij.injOn hFbij.image_eq hGbij.image_eq
    hf.mem hFz hGz
  refine ⟨u⁻¹, fun w hw ↦ ?_⟩
  have hgw : g w ∈ D := hg.mapsTo hw
  have h1 : G (g w) = (u : ℂ) * F (g w) := hGF hgw
  dsimp only [G] at h1
  rw [hg.injOn.leftInvOn_invFunOn hw] at h1
  have hu_mul : ((u⁻¹ : Circle) : ℂ) * w = F (g w) := by
    conv_lhs => rw [h1]
    rw [← mul_assoc]
    simp
  have hf_inv : f (F (g w)) = g w := hf.surjOn.rightInvOn_invFunOn hgw
  rw [← hu_mul] at hf_inv
  exact hf_inv.symm

/-- **Derivative-norm invariance:** any two conformal maps from `Metric.ball 0 1` onto `D` sending
`0` to `z` have the same derivative modulus at `0`. -/
theorem HasConformalMap.norm_deriv_eq {f g : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) (hg : HasConformalMap g D z) :
    ‖deriv f 0‖ = ‖deriv g 0‖ := by
  obtain ⟨u, hgu⟩ := hf.exists_eqOn_comp_circle_mul hg
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hev : g =ᶠ[𝓝 0] fun w ↦ f ((u : ℂ) * w) :=
    hgu.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  have hdf : HasDerivAt f (deriv f 0) ((u : ℂ) * 0) := by
    simpa using (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hcomp : HasDerivAt (fun w ↦ f ((u : ℂ) * w)) (deriv f 0 * (u : ℂ)) 0 :=
    hdf.comp 0 (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (u : ℂ))
  rw [hev.deriv_eq, hcomp.deriv, norm_mul, Circle.norm_coe, mul_one]

/-! ### Conformal radius: definition and core API -/

/-- The conformal radius of a planar set `D ⊆ ℂ` at `z : ℂ`:
`sup { ‖deriv f 0‖ | HasConformalMap f D z }`, defaulting to `0` when no conformal map from
`Metric.ball (0 : ℂ) 1` onto `D` sends `0` to `z`. -/
noncomputable def conformalRadius (z : ℂ) (D : Set ℂ) : ℝ :=
  sSup { r : ℝ | ∃ f, HasConformalMap f D z ∧ r = ‖deriv f 0‖ }

/-- Definitional formula for `Complex.conformalRadius`. -/
theorem conformalRadius_def (z : ℂ) (D : Set ℂ) :
    conformalRadius z D = sSup { r : ℝ | ∃ f, HasConformalMap f D z ∧ r = ‖deriv f 0‖ } :=
  rfl

/-- If `HasConformalMap f D z`, then `conformalRadius z D = ‖deriv f 0‖`. -/
theorem HasConformalMap.conformalRadius_eq_norm_deriv {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : conformalRadius z D = ‖deriv f 0‖ := by
  rw [conformalRadius_def]
  have hset : { r : ℝ | ∃ g, HasConformalMap g D z ∧ r = ‖deriv g 0‖ } = {‖deriv f 0‖} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact (hf.norm_deriv_eq hg).symm
    · rintro rfl; exact ⟨f, hf, rfl⟩
  rw [hset, csSup_singleton]

/-- If `HasConformalMap f D z`, then `conformalRadius z D` is strictly positive. -/
theorem HasConformalMap.conformalRadius_pos {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : 0 < conformalRadius z D := by
  rw [hf.conformalRadius_eq_norm_deriv]
  exact norm_pos_iff.mpr hf.deriv_ne_zero

/-- If no conformal map from `Metric.ball 0 1` onto `D` sends `0` to `z`, then
`conformalRadius z D = 0`. -/
theorem conformalRadius_eq_zero_of_not_exists {z : ℂ} {D : Set ℂ}
    (h : ¬ ∃ f, HasConformalMap f D z) : conformalRadius z D = 0 := by
  rw [conformalRadius_def]
  have hempty : { r : ℝ | ∃ f, HasConformalMap f D z ∧ r = ‖deriv f 0‖ } = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, hf, _⟩; exact h ⟨f, hf⟩
  rw [hempty, Real.sSup_empty]

/-- The conformal radius is always nonnegative. -/
theorem conformalRadius_nonneg (z : ℂ) (D : Set ℂ) : 0 ≤ conformalRadius z D := by
  by_cases h : ∃ f, HasConformalMap f D z
  · obtain ⟨f, hf⟩ := h
    exact hf.conformalRadius_pos.le
  · rw [conformalRadius_eq_zero_of_not_exists h]

/-- `conformalRadius z D` is strictly positive if and only if a conformal map from
`Metric.ball 0 1` onto `D` sending `0` to `z` exists. -/
theorem conformalRadius_pos_iff {z : ℂ} {D : Set ℂ} :
    0 < conformalRadius z D ↔ ∃ f, HasConformalMap f D z := by
  constructor
  · intro hpos
    by_contra hno
    rw [conformalRadius_eq_zero_of_not_exists hno] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨f, hf⟩
    exact hf.conformalRadius_pos

/-- `conformalRadius z D = 0` if and only if no conformal map from `Metric.ball 0 1` onto `D`
sends `0` to `z`. -/
theorem conformalRadius_eq_zero_iff {z : ℂ} {D : Set ℂ} :
    conformalRadius z D = 0 ↔ ¬ ∃ f, HasConformalMap f D z := by
  rw [← conformalRadius_pos_iff, not_lt]
  exact le_antisymm_iff.trans (and_iff_left (conformalRadius_nonneg z D))

/-- Outside `D`, the conformal radius vanishes. -/
theorem conformalRadius_eq_zero_of_notMem {z : ℂ} {D : Set ℂ} (hz : z ∉ D) :
    conformalRadius z D = 0 :=
  conformalRadius_eq_zero_of_not_exists fun ⟨_, hf⟩ ↦ hz hf.mem

/-- On `Set.univ`, no conformal map from `Metric.ball 0 1` exists. -/
theorem not_exists_hasConformalMap_univ (z : ℂ) : ¬ ∃ f, HasConformalMap f Set.univ z :=
  fun ⟨_, hf⟩ ↦ hf.ne_univ rfl

/-- The conformal radius of `ℂ = Set.univ` at any point is `0`. -/
@[simp]
theorem conformalRadius_univ (z : ℂ) : conformalRadius z Set.univ = 0 :=
  conformalRadius_eq_zero_of_not_exists (not_exists_hasConformalMap_univ z)

/-! ### Existence via the Riemann mapping theorem -/

private lemma bijOn_unitDiscMoebiusFormula {a : ℂ} (ha : ‖a‖ < 1) :
    Set.BijOn (fun w : ℂ ↦ (w - a) / (1 - starRingEnd ℂ a * w))
      (Metric.ball 0 1) (Metric.ball 0 1) := by
  refine ⟨TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha, ?_, ?_⟩
  · exact (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha).injOn
  · intro w hw
    have ha_neg : ‖-a‖ < 1 := by simpa using ha
    refine ⟨(w - (-a)) / (1 - starRingEnd ℂ (-a) * w),
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_neg hw, ?_⟩
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_neg hw
    simpa only [neg_neg] using hinv

/-- **Existence of centered conformal maps for simply connected proper domains:** if `D ⊆ ℂ` is
open, simply connected, and proper (`D ≠ Set.univ`), and `z ∈ D`, then there exists a conformal
map from `Metric.ball 0 1` onto `D` sending `0` to `z`. -/
theorem exists_hasConformalMap_of_isSimplyConnected {D : Set ℂ} (hDo : IsOpen D)
    (hDs : IsSimplyConnected D) (hD : D ≠ Set.univ) {z : ℂ} (hz : z ∈ D) :
    ∃ f, HasConformalMap f D z := by
  obtain ⟨g, hgbij, hgdiff, -⟩ := TauCeti.riemannMapping hDo hDs hD
  let a : ℂ := g z
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hgbij.mapsTo hz)
  let φ : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
  have hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hφbij : Set.BijOn φ (Metric.ball 0 1) (Metric.ball 0 1) :=
    bijOn_unitDiscMoebiusFormula ha
  let h : ℂ → ℂ := φ ∘ g
  have hhdiff : DifferentiableOn ℂ h D := hφdiff.comp hgdiff hgbij.mapsTo
  have hhbij : Set.BijOn h D (Metric.ball 0 1) := hφbij.comp hgbij
  have hhz : h z = 0 := by
    simp [h, φ, a]
  let f : ℂ → ℂ := Function.invFunOn h D
  have hfbij : Set.BijOn f (Metric.ball 0 1) D := bijOn_invFunOn_of_bijOn hhbij
  have hfdiff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    have hinv := DifferentiableOn.invFunOn hhdiff hDo hhbij.injOn
    rwa [hhbij.image_eq] at hinv
  have hf0 : f 0 = z := by
    rw [← hhz]
    exact hhbij.injOn.leftInvOn_invFunOn hz
  exact ⟨f, hf0, hfdiff, hfbij⟩

/-- **Positivity of conformal radius on simply connected proper domains:** if `D ⊆ ℂ` is open,
simply connected, and proper (`D ≠ Set.univ`), and `z ∈ D`, then `0 < conformalRadius z D`. -/
theorem conformalRadius_pos_of_isSimplyConnected {D : Set ℂ} (hDo : IsOpen D)
    (hDs : IsSimplyConnected D) (hD : D ≠ Set.univ) {z : ℂ} (hz : z ∈ D) :
    0 < conformalRadius z D :=
  conformalRadius_pos_iff.mpr (exists_hasConformalMap_of_isSimplyConnected hDo hDs hD hz)

/-! ### Exact values on disks, Schwarz monotonicity, and conformal pushforward -/

/-- The conformal radius of a disk `Metric.ball z r` at its center `z` is `r` for all `0 ≤ r`. -/
theorem conformalRadius_ball (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    conformalRadius z (Metric.ball z r) = r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [Metric.ball_zero]
    exact conformalRadius_eq_zero_of_notMem (Set.notMem_empty z)
  · let f : ℂ → ℂ := fun w ↦ z + (r : ℂ) * w
    have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
    have hbij : Set.BijOn f (Metric.ball 0 1) (Metric.ball z r) := by
      refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        simp only [f, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
        simpa [dist_zero_right] using (mul_lt_mul_of_pos_left hw hr_pos).trans_eq (mul_one r)
      · exact mul_left_cancel₀ hr_ne (add_left_cancel heq)
      · refine ⟨(w - z) / (r : ℂ), ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          rw [sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            div_lt_one hr_pos]
          exact hw
        · simp [f, mul_div_cancel₀ _ hr_ne]
    have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
      intro w _
      exact ((differentiableAt_const z).add ((differentiableAt_const (r : ℂ)).mul
        differentiableAt_id)).differentiableWithinAt
    have hf : HasConformalMap f (Metric.ball z r) z := ⟨by simp [f], hdiff, hbij⟩
    have hderiv : deriv f 0 = (r : ℂ) := by
      have hd : HasDerivAt f (r : ℂ) 0 := by
        simpa [f] using ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add z
      exact hd.deriv
    rw [hf.conformalRadius_eq_norm_deriv, hderiv, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The conformal radius of `Metric.ball (0 : ℂ) r` at `0` is `r` for all `0 ≤ r`. -/
theorem conformalRadius_ball_zero {r : ℝ} (hr : 0 ≤ r) :
    conformalRadius (0 : ℂ) (Metric.ball (0 : ℂ) r) = r :=
  conformalRadius_ball 0 hr

/-- Exact conformal radius of the unit disk at any interior point `z ∈ Metric.ball (0 : ℂ) 1`:
`conformalRadius z (Metric.ball (0 : ℂ) 1) = 1 - ‖z‖ ^ 2`. -/
theorem conformalRadius_ball_zero_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    conformalRadius z (Metric.ball (0 : ℂ) 1) = 1 - ‖z‖ ^ 2 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hneg_lt : ‖-z‖ < 1 := by simpa using hz_lt
  let f : ℂ → ℂ := fun w ↦ (w - (-z)) / (1 - starRingEnd ℂ (-z) * w)
  have hf : HasConformalMap f (Metric.ball 0 1) z := by
    refine ⟨by simp [f], ?_, bijOn_unitDiscMoebiusFormula hneg_lt⟩
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt
  have hd : HasDerivAt f ((1 - starRingEnd ℂ (-z) * (-z)) / (1 - starRingEnd ℂ (-z) * 0) ^ 2) 0 :=
    TauCeti.hasDerivAt_unitDiscMoebiusFormula (-z) 0 (by simp)
  have hderiv : deriv f 0 = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [hd.deriv]
    simp only [mul_zero, sub_zero, one_pow, div_one, map_neg, neg_mul, mul_neg, neg_neg]
    rw [Complex.conj_mul']
    push_cast
    rfl
  have h1_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [hf.conformalRadius_eq_norm_deriv, hderiv, Complex.norm_real, Real.norm_of_nonneg h1_nn]

/-- **Schwarz monotonicity:** if `D₁ ⊆ D₂` and both domains admit conformal maps from
`Metric.ball 0 1` sending `0` to `z`, then `conformalRadius z D₁ ≤ conformalRadius z D₂`. -/
theorem conformalRadius_mono {f₁ f₂ : ℂ → ℂ} {D₁ D₂ : Set ℂ} {z : ℂ}
    (hf₁ : HasConformalMap f₁ D₁ z) (hf₂ : HasConformalMap f₂ D₂ z) (hsub : D₁ ⊆ D₂) :
    conformalRadius z D₁ ≤ conformalRadius z D₂ := by
  let F₂ : ℂ → ℂ := Function.invFunOn f₂ (Metric.ball 0 1)
  let g : ℂ → ℂ := F₂ ∘ f₁
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hF₂_diff : DifferentiableOn ℂ F₂ D₂ := by
    have h := DifferentiableOn.invFunOn hf₂.differentiableOn isOpen_ball hf₂.injOn
    rwa [hf₂.image_eq] at h
  have hF₂_bij : Set.BijOn F₂ D₂ (Metric.ball 0 1) := bijOn_invFunOn_of_bijOn hf₂.bijOn
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hF₂_diff.comp hf₁.differentiableOn (hf₁.mapsTo.mono_right hsub)
  have hg0 : g 0 = 0 := by
    dsimp [g, F₂]
    rw [hf₁.apply_zero, ← hf₂.apply_zero, hf₂.injOn.leftInvOn_invFunOn h0]
  have hg_maps : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall (g 0) 1) := fun w hw ↦ by
    rw [hg0, mem_closedBall_zero_iff]
    exact (mem_ball_zero_iff.mp (hF₂_bij.mapsTo (hsub (hf₁.mapsTo hw)))).le
  have hschwarz : ‖deriv g 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hg_diff hg_maps one_pos
  have hF₂_deriv : HasDerivAt F₂ (deriv f₂ 0)⁻¹ z := by
    rw [← hf₂.apply_zero]
    exact TauCeti.hasDerivAt_invFunOn hf₂.differentiableOn isOpen_ball hf₂.injOn h0
  have hf₁_deriv : HasDerivAt f₁ (deriv f₁ 0) 0 :=
    (hf₁.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hg_deriv : deriv g 0 = (deriv f₂ 0)⁻¹ * deriv f₁ 0 := by
    have hcomp : HasDerivAt g ((deriv f₂ 0)⁻¹ * deriv f₁ 0) 0 :=
      HasDerivAt.comp 0 (hf₁.apply_zero.symm ▸ hF₂_deriv) hf₁_deriv
    exact hcomp.deriv
  rw [hg_deriv, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hf₂.deriv_ne_zero),
    mul_one] at hschwarz
  rwa [hf₁.conformalRadius_eq_norm_deriv, hf₂.conformalRadius_eq_norm_deriv]

/-- Schwarz monotonicity without an explicit conformal map hypothesis on the smaller domain
`D₁`. -/
theorem conformalRadius_mono_of_hasConformalMap {f₂ : ℂ → ℂ} {D₁ D₂ : Set ℂ} {z : ℂ}
    (hf₂ : HasConformalMap f₂ D₂ z) (hsub : D₁ ⊆ D₂) :
    conformalRadius z D₁ ≤ conformalRadius z D₂ := by
  by_cases h₁ : ∃ f₁, HasConformalMap f₁ D₁ z
  · obtain ⟨f₁, hf₁⟩ := h₁
    exact conformalRadius_mono hf₁ hf₂ hsub
  · rw [conformalRadius_eq_zero_of_not_exists h₁]
    exact conformalRadius_nonneg z D₂

/-- **Conformal pushforward and derivative scaling:** if `HasConformalMap f D z` and `g` is a
holomorphic bijection from `D` onto `D'`, then `g ∘ f` is a conformal map onto `D'` sending `0` to
`g z`, and `conformalRadius (g z) D' = ‖deriv g z‖ * conformalRadius z D`. -/
theorem conformalRadius_image {f g : ℂ → ℂ} {D D' : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) (hg : DifferentiableOn ℂ g D) (hgbij : Set.BijOn g D D') :
    HasConformalMap (g ∘ f) D' (g z) ∧
      conformalRadius (g z) D' = ‖deriv g z‖ * conformalRadius z D := by
  have hcomp : HasConformalMap (g ∘ f) D' (g z) := hf.comp hg hgbij
  refine ⟨hcomp, ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hf0_deriv : HasDerivAt f (deriv f 0) 0 :=
    (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hgz_deriv : HasDerivAt g (deriv g z) (f 0) := by
    rw [hf.apply_zero]
    exact (hg.differentiableAt (hf.isOpen.mem_nhds hf.mem)).hasDerivAt
  have hgf_deriv : deriv (g ∘ f) 0 = deriv g z * deriv f 0 :=
    (hgz_deriv.comp 0 hf0_deriv).deriv
  rw [hcomp.conformalRadius_eq_norm_deriv, hf.conformalRadius_eq_norm_deriv, hgf_deriv, norm_mul]

/-- Affine scaling law for conformal radius under `w ↦ a * w + b` (`a ≠ 0`). -/
theorem conformalRadius_affine {a : ℂ} (ha : a ≠ 0) (b z : ℂ) (D : Set ℂ) :
    conformalRadius (a * z + b) ((fun w ↦ a * w + b) '' D) = ‖a‖ * conformalRadius z D := by
  let T : ℂ → ℂ := fun w ↦ a * w + b
  let Tinv : ℂ → ℂ := fun w ↦ (w - b) / a
  have hT_bij : Set.BijOn T D (T '' D) :=
    ⟨Set.mapsTo_image T D, fun w₁ _ w₂ _ h ↦ mul_left_cancel₀ ha (add_right_cancel h),
      Set.surjOn_image T D⟩
  have hTinv_bij : Set.BijOn Tinv (T '' D) D := by
    refine ⟨?_, fun w₁ _ w₂ _ h ↦ ?_, fun w hw ↦ ⟨T w, Set.mem_image_of_mem T hw, ?_⟩⟩
    · rintro _ ⟨w, hw, rfl⟩
      simpa [T, Tinv, mul_div_cancel_left₀ _ ha] using hw
    · exact mul_left_cancel₀ (inv_ne_zero ha) (by simpa [Tinv, div_eq_mul_inv] using h)
    · simp [T, Tinv, mul_div_cancel_left₀ _ ha]
  have hT_diff : DifferentiableOn ℂ T D := fun _ _ ↦
    (((differentiableAt_const a).mul differentiableAt_id).add
      (differentiableAt_const b)).differentiableWithinAt
  have hTinv_diff : DifferentiableOn ℂ Tinv (T '' D) := fun _ _ ↦
    (((differentiableAt_id.sub (differentiableAt_const b)).div_const a)).differentiableWithinAt
  by_cases h : ∃ f, HasConformalMap f D z
  · obtain ⟨f, hf⟩ := h
    have hderiv : deriv T z = a := by
      have hd : HasDerivAt T a z := by simpa [T] using ((hasDerivAt_id z).const_mul a).add_const b
      exact hd.deriv
    simpa [T, hderiv] using (conformalRadius_image hf hT_diff hT_bij).2
  · have hno : ¬ ∃ g, HasConformalMap g (T '' D) (T z) := by
      rintro ⟨g, hg⟩
      have hcomp := hg.comp hTinv_diff hTinv_bij
      have hTz : Tinv (T z) = z := by simp [T, Tinv, mul_div_cancel_left₀ _ ha]
      rw [hTz] at hcomp
      exact h ⟨Tinv ∘ g, hcomp⟩
    rw [conformalRadius_eq_zero_of_not_exists h, conformalRadius_eq_zero_of_not_exists hno,
      mul_zero]

/-! ### Koebe 1/4 and Schwarz boundary-distance sandwich -/

/-- **Koebe 1/4 boundary-distance lower bound:** `(1 / 4) * conformalRadius z D ≤ infDist z Dᶜ`
for every `z : ℂ` and `D : Set ℂ`. -/
theorem quarter_mul_conformalRadius_le_infDist (z : ℂ) (D : Set ℂ) :
    (1 / 4 : ℝ) * conformalRadius z D ≤ Metric.infDist z Dᶜ := by
  by_cases h : ∃ f, HasConformalMap f D z
  · obtain ⟨f, hf⟩ := h
    have hkoebe := one_fourth_norm_deriv_le_conformalBoundaryDist_disk hf.differentiableOn hf.injOn
    rw [conformalBoundaryDist_def, hf.apply_zero, hf.image_eq] at hkoebe
    rwa [hf.conformalRadius_eq_norm_deriv]
  · rw [conformalRadius_eq_zero_of_not_exists h, mul_zero]
    exact Metric.infDist_nonneg

/-- **Koebe 1/4 open-disk inclusion:** `Metric.ball z ((1 / 4) * conformalRadius z D) ⊆ D` for
every `z : ℂ` and `D : Set ℂ`. -/
theorem ball_quarter_mul_conformalRadius_subset (z : ℂ) (D : Set ℂ) :
    Metric.ball z ((1 / 4 : ℝ) * conformalRadius z D) ⊆ D := by
  by_cases h : ∃ f, HasConformalMap f D z
  · obtain ⟨f, hf⟩ := h
    rw [hf.conformalRadius_eq_norm_deriv]
    intro w hw
    have hsub := ball_one_fourth_subset_image_of_isSchlicht hf.isSchlicht_renorm
    have hmem : (w - z) / deriv f 0 ∈ Metric.ball (0 : ℂ) (1 / 4) := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      rw [sub_zero, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hf.deriv_ne_zero)]
      simpa [mul_comm] using hw
    obtain ⟨u, hu, hu_eq⟩ := hsub hmem
    have hfw : f u = w := by
      have h1 := congrArg (· * deriv f 0) hu_eq
      dsimp only at h1
      rw [div_mul_cancel₀ _ hf.deriv_ne_zero, div_mul_cancel₀ _ hf.deriv_ne_zero,
        sub_left_inj] at h1
      exact h1
    rw [← hfw]
    exact hf.mapsTo hu
  · rw [conformalRadius_eq_zero_of_not_exists h, mul_zero, Metric.ball_zero]
    exact Set.empty_subset D

/-- **Schwarz boundary-distance upper bound:** if `HasConformalMap f D z`, then
`Metric.infDist z Dᶜ ≤ conformalRadius z D`. -/
theorem infDist_le_conformalRadius {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ}
    (hf : HasConformalMap f D z) : Metric.infDist z Dᶜ ≤ conformalRadius z D := by
  have hsch := conformalBoundaryDist_le_norm_deriv_disk hf.differentiableOn hf.injOn
  rw [conformalBoundaryDist_def, hf.apply_zero, hf.image_eq] at hsch
  rwa [hf.conformalRadius_eq_norm_deriv]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: the conformal radius of the open unit disk at `0` is `1`. -/
@[simp]
theorem conformalRadius_ball_zero_one :
    conformalRadius (0 : ℂ) (Metric.ball (0 : ℂ) 1) = 1 :=
  conformalRadius_ball_zero zero_le_one

/-- Exact Möbius evaluation: the conformal radius of the unit disk at `1 / 2` is `3 / 4`, realized
explicitly by `w ↦ (w + 1 / 2) / (1 + w / 2)`. -/
theorem conformalRadius_half_ball_one :
    conformalRadius (1 / 2 : ℂ) (Metric.ball (0 : ℂ) 1) = 3 / 4 := by
  let f : ℂ → ℂ := fun w ↦ (w + 1 / 2) / (1 + w / 2)
  have ha : ‖-(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hf_eq : f = fun w : ℂ ↦ (w - (-(1 / 2 : ℂ))) / (1 - starRingEnd ℂ (-(1 / 2 : ℂ)) * w) := by
    ext w
    simp only [f, map_neg, one_div, map_inv₀, map_ofNat, sub_neg_eq_add, neg_mul]
    ring
  have hf : HasConformalMap f (Metric.ball 0 1) (1 / 2) := by
    refine ⟨by simp [f], ?_, ?_⟩
    · rw [hf_eq]; exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha
    · rw [hf_eq]; exact bijOn_unitDiscMoebiusFormula ha
  have hderiv : deriv f 0 = (3 / 4 : ℂ) := by
    have hd := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-(1 / 2 : ℂ)) 0 (by simp)
    rw [← hf_eq] at hd
    rw [hd.deriv]
    simp only [mul_zero, sub_zero, one_pow, div_one, map_neg, map_div₀, map_one, map_ofNat]
    norm_num
  rw [hf.conformalRadius_eq_norm_deriv, hderiv]
  norm_num

/-- Distance from `1 / 2` to the complement of the open unit disk is `1 / 2`. -/
theorem infDist_half_compl_ball_one :
    Metric.infDist (1 / 2 : ℂ) (Metric.ball (0 : ℂ) 1)ᶜ = 1 / 2 := by
  have h1_mem : (1 : ℂ) ∈ (Metric.ball (0 : ℂ) 1)ᶜ := by simp
  refine le_antisymm ?_ ?_
  · calc Metric.infDist (1 / 2 : ℂ) (Metric.ball (0 : ℂ) 1)ᶜ
        ≤ dist (1 / 2 : ℂ) 1 := Metric.infDist_le_dist_of_mem h1_mem
      _ = 1 / 2 := by rw [dist_eq_norm]; norm_num
  · refine (Metric.le_infDist ⟨1, h1_mem⟩).mpr fun w hw ↦ ?_
    have hw_norm : 1 ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have htri : ‖w‖ - ‖(1 / 2 : ℂ)‖ ≤ ‖w - (1 / 2 : ℂ)‖ := norm_sub_norm_le w (1 / 2)
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [dist_comm, dist_eq_norm]
    linarith

/-- Non-vacuity witness via Liouville's theorem: the conformal radius of `ℂ = Set.univ` at `0` is
`0`. -/
theorem conformalRadius_zero_univ : conformalRadius (0 : ℂ) Set.univ = 0 :=
  conformalRadius_univ 0

/-- Sharpness witness for the Koebe 1/4 lower bound: the Koebe image
`koebeFun '' Metric.ball 0 1` has conformal radius `1` at `0` and boundary distance `1 / 4`. -/
theorem conformalRadius_image_koebeFun :
    conformalRadius (0 : ℂ) (koebeFun '' Metric.ball 0 1) = 1 := by
  have hk := isSchlicht_koebeFun
  have hf : HasConformalMap koebeFun (koebeFun '' Metric.ball 0 1) 0 :=
    ⟨hk.map_zero, hk.differentiableOn,
      ⟨Set.mapsTo_image _ _, hk.injOn, Set.surjOn_image _ _⟩⟩
  rw [hf.conformalRadius_eq_norm_deriv, hk.deriv_zero, norm_one]

/-- Boundary distance of the Koebe domain `koebeFun '' Metric.ball 0 1` at `0` is `1 / 4`,
matching `(1 / 4) * conformalRadius 0 (koebeFun '' Metric.ball 0 1)`. -/
theorem infDist_image_koebeFun :
    Metric.infDist (0 : ℂ) (koebeFun '' Metric.ball 0 1)ᶜ = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · calc Metric.infDist (0 : ℂ) (koebeFun '' Metric.ball 0 1)ᶜ
        ≤ dist (0 : ℂ) (-(1 / 4 : ℂ)) :=
          Metric.infDist_le_dist_of_mem neg_one_fourth_notMem_image_koebeFun
      _ = 1 / 4 := by rw [dist_zero_left, norm_neg]; norm_num
  · have h := quarter_mul_conformalRadius_le_infDist 0 (koebeFun '' Metric.ball 0 1)
    rwa [conformalRadius_image_koebeFun, mul_one] at h

end Complex
