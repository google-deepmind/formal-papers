/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Handle
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final

/-!
# Graph Minors XV, (3.3): Adding a Crosscap to a Surface Span

This file proves **Graph Minors XV, (3.3)** (`theorem_3_3 : GM12Theorem52Statement →
GM15Theorem33Statement`):
given a `Σ`-span `(H, η, T)` of order `θ`, a region `Λ` of `H` bounded by a circuit containing
vertices `a₁, …, a_φ, b₁, …, b_φ` in circular order (`3 ≤ φ ≤ θ`) such that
`{a₁, …, a_φ, b₁, …, b_φ}` is free with respect to `T`, and `φ` pairwise vertex-disjoint
`η(H)`-paths `P₁, …, P_φ` in `G` joining `η(a_i)` and `η(b_i)`, there exists a `Σ'`-span
`(H', η', T')` of order `φ` on the surface `Σ'` obtained from `Σ` by adding a crosscap.

The proof follows Robertson and Seymour, *Graph Minors. XV. Giant Steps*, pages 120–121:
1. Characterize `bd MobiusBand` as the range of a boundary circle embedding `mobBd : Circle →
MobiusBand`
   sending antipodal points `z` and `-z` (`z.im > 0`) to `[(u, 0)]` and `[(u, 1)]`
   (`bd_mobiusBand`).
2. Cut `MobiusBand` along one vertical line `{u₀} × [0, 1]` to obtain a striped closed disc in
   `MobiusBand` (`exists_striped_disc_in_mobiusBand`).
3. Construct the unpinched and pinched crosscap splits (`isCappedSplit_crosscap_unpinched`,
   `exists_pinched_crosscapSplit`), verify `IsRigid H'` via `theorem_3_2`, `theorem_3_3_claim_2`,
   and `theorem_3_3_claim_3`, and apply XII (5.2) (`GM12Theorem52Statement`) to conclude
   `theorem_3_3`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM15

open Set Function Topology Metric
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM12 GM14
open scoped unitInterval

universe u v w

/-! ## 1. Boundary and Striped Discs in `MobiusBand` -/

/-- Vertical flip `(u, v) ↦ (u, 1 - v)` on `MobiusBand`. -/
def mobFlip : MobiusBand → MobiusBand :=
  Quotient.lift
    (fun p : unitInterval × unitInterval =>
      Quotient.mk Surface.mobiusSetoid (p.1, unitInterval.symm p.2))
    (by
      intro p q h
      apply Quotient.sound
      rcases mobius_rel h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ⟨h1, h2, by rw [h3]⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨h1, h2, by rw [h3]⟩))

theorem continuous_mobFlip : Continuous mobFlip :=
  Continuous.quotient_lift (continuous_quotient_mk'.comp
    (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))) _

theorem mobFlip_involutive : Function.Involutive mobFlip := by
  intro y
  obtain ⟨⟨u, v⟩, rfl⟩ := Quotient.exists_rep y
  change Quotient.mk Surface.mobiusSetoid (u, unitInterval.symm (unitInterval.symm v)) =
    Quotient.mk Surface.mobiusSetoid (u, v)
  simp

/-- Horizontal half-shift on `unitInterval × unitInterval` into `MobiusBand`. -/
noncomputable def mobShiftAux (p : unitInterval × unitInterval) : MobiusBand :=
  if (p.1 : ℝ) ≤ 1 / 2 then
    Quotient.mk Surface.mobiusSetoid
      (projIcc 0 1 zero_le_one ((p.1 : ℝ) + 1 / 2), p.2)
  else
    Quotient.mk Surface.mobiusSetoid
      (projIcc 0 1 zero_le_one ((p.1 : ℝ) - 1 / 2), unitInterval.symm p.2)

theorem continuous_mobShiftAux : Continuous mobShiftAux := by
  unfold mobShiftAux
  refine Continuous.if_le ?_ ?_ (continuous_subtypeVal.comp continuous_fst) continuous_const ?_
  · exact continuous_quotient_mk'.comp (by fun_prop)
  · exact continuous_quotient_mk'.comp (by fun_prop)
  · intro p hp
    have h1 : projIcc 0 1 zero_le_one ((p.1 : ℝ) + 1 / 2) = 1 := by
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
      ext
      dsimp
      linarith
    have h0 : projIcc 0 1 zero_le_one ((p.1 : ℝ) - 1 / 2) = 0 := by
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
      ext
      dsimp
      linarith
    rw [h1, h0]
    apply Quotient.sound
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, rfl, by simp⟩)

/-- Horizontal half-shift on `MobiusBand`, sending `[(0, v)]` to `[(1/2, v)]`. -/
noncomputable def mobShift : MobiusBand → MobiusBand :=
  Quotient.lift mobShiftAux (by
    have hrel : ∀ p q : unitInterval × unitInterval,
        p.1 = 0 → q.1 = 1 → q.2 = unitInterval.symm p.2 → mobShiftAux p = mobShiftAux q := by
      intro p q hp1 hq1 hq2
      dsimp [mobShiftAux]
      simp only [hp1, hq1, hq2, Icc.coe_zero, Icc.coe_one, zero_add, unitInterval.symm_symm]
      norm_num
    intro p q h
    rcases mobius_rel h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rfl
    · exact hrel p q h1 h2 h3
    · exact (hrel q p h1 h2 h3).symm)

theorem continuous_mobShift : Continuous mobShift :=
  Continuous.quotient_lift continuous_mobShiftAux _

theorem mobShift_mobShift (y : MobiusBand) : mobShift (mobShift y) = mobFlip y := by
  obtain ⟨⟨u, v⟩, rfl⟩ := Quotient.exists_rep y
  change mobShift (mobShiftAux (u, v)) =
    Quotient.mk Surface.mobiusSetoid (u, unitInterval.symm v)
  dsimp [mobShiftAux]
  split_ifs with hu
  · have hmem : (u : ℝ) + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [u.property.1], by linarith⟩
    have hproj : projIcc 0 1 zero_le_one ((u : ℝ) + 1 / 2) = ⟨(u : ℝ) + 1 / 2, hmem⟩ :=
      projIcc_of_mem zero_le_one hmem
    change mobShiftAux (projIcc 0 1 zero_le_one ((u : ℝ) + 1 / 2), v) = _
    rw [hproj]
    dsimp [mobShiftAux]
    by_cases hzero : (u : ℝ) = 0
    · have hu0 : u = 0 := Subtype.ext hzero
      subst hu0
      simp only [Icc.coe_zero, zero_add, le_refl, ↓reduceIte]
      have h1 : projIcc 0 1 zero_le_one ((1 / 2 : ℝ) + 1 / 2) = 1 := by
        rw [projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
        ext; dsimp; norm_num
      rw [h1]
      apply Quotient.sound
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, rfl, by simp⟩)
    · have hgt : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hzero)
      have hnot : ¬ ((u : ℝ) + 1 / 2 ≤ 1 / 2) := by linarith
      simp only [hnot, ↓reduceIte, add_sub_cancel_right]
      have hp : projIcc 0 1 zero_le_one (u : ℝ) = u := by
        rw [projIcc_of_mem zero_le_one u.property]
      rw [hp]
  · have hmem : (u : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [u.property.2]⟩
    have hproj : projIcc 0 1 zero_le_one ((u : ℝ) - 1 / 2) = ⟨(u : ℝ) - 1 / 2, hmem⟩ :=
      projIcc_of_mem zero_le_one hmem
    change mobShiftAux (projIcc 0 1 zero_le_one ((u : ℝ) - 1 / 2), unitInterval.symm v) = _
    rw [hproj]
    dsimp [mobShiftAux]
    have hle : (u : ℝ) - 1 / 2 ≤ 1 / 2 := by linarith [u.property.2]
    simp only [hle, ↓reduceIte, sub_add_cancel]
    have hp : projIcc 0 1 zero_le_one (u : ℝ) = u := by
      rw [projIcc_of_mem zero_le_one u.property]
    rw [hp]

/-- Homeomorphism of `MobiusBand` shifting the horizontal coordinate by `1 / 2`. -/
noncomputable def mobShiftHomeo : MobiusBand ≃ₜ MobiusBand where
  toFun := mobShift
  invFun := fun y => mobFlip (mobShift y)
  left_inv y := by
    dsimp
    rw [mobShift_mobShift, mobFlip_involutive]
  right_inv y := by
    dsimp
    have hflip : ∀ x, mobShift (mobFlip x) = mobFlip (mobShift x) := by
      intro x
      have h1 : mobShift (mobShift (mobShift x)) = mobShift (mobFlip x) :=
        congrArg mobShift (mobShift_mobShift x)
      rw [mobShift_mobShift (mobShift x)] at h1
      exact h1.symm
    rw [hflip, mobShift_mobShift, mobFlip_involutive]
  continuous_toFun := continuous_mobShift
  continuous_invFun := continuous_mobFlip.comp continuous_mobShift

/-- Any point `[(u, v)]` in `MobiusBand` with `0 < u < 1` and `0 < v < 1` is an interior point. -/
theorem mobius_interior_strict {u v : unitInterval}
    (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1)
    (hv0 : 0 < (v : ℝ)) (hv1 : (v : ℝ) < 1) :
    IsInteriorPoint (Quotient.mk Surface.mobiusSetoid (u, v)) := by
  set s : ℝ := 1 - 2 * (u : ℝ)
  set d : ℝ := 2 * (v : ℝ) - 1
  let w : ℂ := ⟨(s + d) / 2, (s - d) / 2⟩
  have hw : nn w < 1 := by
    simp only [nn, w]
    rcases abs_cases ((s + d) / 2) with h1 | h1 <;>
      rcases abs_cases ((s - d) / 2) with h2 | h2 <;>
      linarith
  have hz : ‖mu w‖ < 1 := by rwa [norm_mu]
  have hmem : ((0 : ℕ), mu w) ∈ Dsk (sW mobW) := by
    refine ⟨?_, hz.le⟩
    rw [sW_zero]
    simp [mobW]
  have hz' : ‖((0 : ℕ), mu w).2‖ < 1 := hz
  have h3 : IsInteriorPoint ((fun a : ℕ × ℂ => mobG a.2) (0, mu w)) :=
    isInteriorPoint_of_lt (W := sW mobW) (finW_sW mobW) presents_mob hmem hz'
  replace h3 : IsInteriorPoint (mobG (mu w)) := h3
  have e : mobP (mu w) = (u, v) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [mobP_fst hz.le]
      simp only [mobU, cylS, nu_mu, w]
      linarith
    · apply Subtype.ext
      rw [mobP_snd hz.le]
      simp only [mobV, nu_mu, w]
      linarith
  have h4 : mobG (mu w) = Quotient.mk Surface.mobiusSetoid (u, v) := by
    simp only [mobG, e]
  rwa [h4] at h3

/-- Any point `[(u, v)]` in `MobiusBand` with `0 < v < 1` is an interior point. -/
theorem mobius_interior {u v : unitInterval} (hv0 : 0 < (v : ℝ)) (hv1 : (v : ℝ) < 1) :
    IsInteriorPoint (Quotient.mk Surface.mobiusSetoid (u, v)) := by
  rcases eq_or_lt_of_le u.property.1 with hu0 | hu0
  · have hu : u = 0 := Subtype.ext hu0.symm
    subst hu
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hshift : mobShiftHomeo (Quotient.mk Surface.mobiusSetoid (0, v)) =
        Quotient.mk Surface.mobiusSetoid (half, v) := by
      change mobShiftAux (0, v) = Quotient.mk Surface.mobiusSetoid (half, v)
      dsimp [mobShiftAux]
      have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [hle, ↓reduceIte, zero_add]
      congr 2
      exact projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
    have hint : IsInteriorPoint (Quotient.mk Surface.mobiusSetoid (half, v)) :=
      mobius_interior_strict (by change (0 : ℝ) < 1 / 2; norm_num)
        (by change (1 / 2 : ℝ) < 1; norm_num) hv0 hv1
    rw [← hshift] at hint
    exact (isInteriorPoint_homeomorph_iff mobShiftHomeo _).mp hint
  · rcases eq_or_lt_of_le u.property.2 with hu1 | hu1
    · have hu : u = 1 := Subtype.ext hu1
      subst hu
      have heq : Quotient.mk Surface.mobiusSetoid (1, v) =
          Quotient.mk Surface.mobiusSetoid (0, unitInterval.symm v) := by
        apply Quotient.sound
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, rfl, by simp⟩)
      rw [heq]
      let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      have hshift : mobShiftHomeo (Quotient.mk Surface.mobiusSetoid (0, unitInterval.symm v)) =
          Quotient.mk Surface.mobiusSetoid (half, unitInterval.symm v) := by
        change mobShiftAux (0, unitInterval.symm v) = _
        dsimp [mobShiftAux]
        have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [hle, ↓reduceIte, zero_add]
        congr 2
        exact projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
      have hint : IsInteriorPoint (Quotient.mk Surface.mobiusSetoid (half, unitInterval.symm v)) :=
        mobius_interior_strict (by change (0 : ℝ) < 1 / 2; norm_num)
          (by change (1 / 2 : ℝ) < 1; norm_num)
          (by simp only [unitInterval.coe_symm_eq]; linarith)
          (by simp only [unitInterval.coe_symm_eq]; linarith)
      rw [← hshift] at hint
      exact (isInteriorPoint_homeomorph_iff mobShiftHomeo _).mp hint
    · exact mobius_interior_strict hu0 hu1 hv0 hv1

/-- Upper semicircle parametrization from `unitInterval` to `Circle`:
`u ↦ ⟨1 - 2u, √(1 - (1 - 2u)²)⟩`. -/
noncomputable def circleTop (u : unitInterval) : Circle :=
  ⟨⟨1 - 2 * (u : ℝ), Real.sqrt (1 - (1 - 2 * (u : ℝ)) ^ 2)⟩, by
    refine mem_sphere_zero_iff_norm.mpr ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    dsimp
    have hnonneg : 0 ≤ 1 - (1 - 2 * (u : ℝ)) ^ 2 := by
      have : 1 - (1 - 2 * (u : ℝ)) ^ 2 = 4 * (u : ℝ) * (1 - (u : ℝ)) := by ring
      rw [this]
      nlinarith [u.property.1, u.property.2]
    rw [Real.sq_sqrt hnonneg, add_sub_cancel, Real.sqrt_one]⟩

/-- Lower semicircle parametrization from `unitInterval` to `Circle`:
`u ↦ ⟨2u - 1, -√(1 - (1 - 2u)²)⟩`. -/
noncomputable def circleBot (u : unitInterval) : Circle :=
  ⟨⟨2 * (u : ℝ) - 1, - Real.sqrt (1 - (1 - 2 * (u : ℝ)) ^ 2)⟩, by
    refine mem_sphere_zero_iff_norm.mpr ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    dsimp
    have hnonneg : 0 ≤ 1 - (1 - 2 * (u : ℝ)) ^ 2 := by
      have : 1 - (1 - 2 * (u : ℝ)) ^ 2 = 4 * (u : ℝ) * (1 - (u : ℝ)) := by ring
      rw [this]
      nlinarith [u.property.1, u.property.2]
    have hsq : (2 * (u : ℝ) - 1) ^ 2 = (1 - 2 * (u : ℝ)) ^ 2 := by ring
    rw [neg_sq, Real.sq_sqrt hnonneg, hsq, add_sub_cancel, Real.sqrt_one]⟩

theorem continuous_circleTop : Continuous circleTop := by
  unfold circleTop
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun u : unitInterval => (1 - 2 * (u : ℝ) : ℂ)) := by fun_prop
  have h2 : Continuous (fun u : unitInterval =>
      ((Real.sqrt (1 - (1 - 2 * (u : ℝ)) ^ 2) : ℝ) : ℂ) * Complex.I) := by fun_prop
  refine (h1.add h2).congr fun u => ?_
  apply Complex.ext <;> simp

theorem continuous_circleBot : Continuous circleBot := by
  unfold circleBot
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun u : unitInterval => (2 * (u : ℝ) - 1 : ℂ)) := by fun_prop
  have h2 : Continuous (fun u : unitInterval =>
      ((- Real.sqrt (1 - (1 - 2 * (u : ℝ)) ^ 2) : ℝ) : ℂ) * Complex.I) := by fun_prop
  refine (h1.add h2).congr fun u => ?_
  apply Complex.ext <;> simp

@[simp]
theorem circleTop_zero : circleTop 0 = 1 := by
  apply Subtype.ext
  apply Complex.ext <;> simp [circleTop]

@[simp]
theorem circleTop_one : circleTop 1 = -1 := by
  apply Subtype.ext
  apply Complex.ext <;> norm_num [circleTop]

@[simp]
theorem circleBot_zero : circleBot 0 = -1 := by
  apply Subtype.ext
  apply Complex.ext <;> norm_num [circleBot]

@[simp]
theorem circleBot_one : circleBot 1 = 1 := by
  apply Subtype.ext
  apply Complex.ext <;> norm_num [circleBot]

theorem circleTop_im_nonneg (u : unitInterval) : 0 ≤ (circleTop u : ℂ).im :=
  Real.sqrt_nonneg _

theorem circleBot_im_nonpos (u : unitInterval) : (circleBot u : ℂ).im ≤ 0 := by
  change - Real.sqrt _ ≤ 0
  linarith [Real.sqrt_nonneg (1 - (1 - 2 * (u : ℝ)) ^ 2)]

/-- First coordinate on `unitInterval` of a point `z : Circle` on the upper semicircle. -/
noncomputable def mobBdTopU (z : Circle) : unitInterval :=
  projIcc 0 1 zero_le_one ((1 - (z : ℂ).re) / 2)

/-- First coordinate on `unitInterval` of a point `z : Circle` on the lower semicircle. -/
noncomputable def mobBdBotU (z : Circle) : unitInterval :=
  projIcc 0 1 zero_le_one ((1 + (z : ℂ).re) / 2)

theorem circle_re_mem_Icc (z : Circle) : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
  have h1 : |(z : ℂ).re| ≤ ‖(z : ℂ)‖ := Complex.abs_re_le_norm z
  rw [Circle.norm_coe] at h1
  exact abs_le.mp h1

theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  linarith

theorem mobBdTopU_coe (z : Circle) : (mobBdTopU z : ℝ) = (1 - (z : ℂ).re) / 2 := by
  have hre := circle_re_mem_Icc z
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hre.2], by linarith [hre.1]⟩)

theorem mobBdBotU_coe (z : Circle) : (mobBdBotU z : ℝ) = (1 + (z : ℂ).re) / 2 := by
  have hre := circle_re_mem_Icc z
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hre.1], by linarith [hre.2]⟩)

@[simp]
theorem mobBdTopU_circleTop (u : unitInterval) : mobBdTopU (circleTop u) = u := by
  apply Subtype.ext
  rw [mobBdTopU_coe]
  change (1 - (1 - 2 * (u : ℝ))) / 2 = (u : ℝ)
  ring

@[simp]
theorem mobBdBotU_circleBot (u : unitInterval) : mobBdBotU (circleBot u) = u := by
  apply Subtype.ext
  rw [mobBdBotU_coe]
  change (1 + (2 * (u : ℝ) - 1)) / 2 = (u : ℝ)
  ring

theorem circleTop_mobBdTopU {z : Circle} (hz : 0 ≤ (z : ℂ).im) :
    circleTop (mobBdTopU z) = z := by
  have hsq := circle_re_sq_add_im_sq z
  apply Subtype.ext
  apply Complex.ext
  · change 1 - 2 * (mobBdTopU z : ℝ) = (z : ℂ).re
    rw [mobBdTopU_coe]
    ring
  · change Real.sqrt (1 - (1 - 2 * (mobBdTopU z : ℝ)) ^ 2) = (z : ℂ).im
    rw [mobBdTopU_coe]
    have heq : 1 - (1 - 2 * ((1 - (z : ℂ).re) / 2)) ^ 2 = (z : ℂ).im ^ 2 := by linarith
    rw [heq, Real.sqrt_sq hz]

theorem circleBot_mobBdBotU {z : Circle} (hz : (z : ℂ).im ≤ 0) :
    circleBot (mobBdBotU z) = z := by
  have hsq := circle_re_sq_add_im_sq z
  apply Subtype.ext
  apply Complex.ext
  · change 2 * (mobBdBotU z : ℝ) - 1 = (z : ℂ).re
    rw [mobBdBotU_coe]
    ring
  · change - Real.sqrt (1 - (1 - 2 * (mobBdBotU z : ℝ)) ^ 2) = (z : ℂ).im
    rw [mobBdBotU_coe]
    have heq : 1 - (1 - 2 * ((1 + (z : ℂ).re) / 2)) ^ 2 = (- (z : ℂ).im) ^ 2 := by linarith
    rw [heq, Real.sqrt_sq (by linarith), neg_neg]

/-- Boundary circle parametrization of `MobiusBand`:
maps the upper semicircle (`0 ≤ z.im`) to `[(mobBdTopU z, 0)]` and the lower semicircle
(`z.im ≤ 0`) to `[(mobBdBotU z, 1)]`. -/
noncomputable def mobBd (z : Circle) : MobiusBand :=
  if 0 ≤ (z : ℂ).im then
    Quotient.mk Surface.mobiusSetoid (mobBdTopU z, 0)
  else
    Quotient.mk Surface.mobiusSetoid (mobBdBotU z, 1)

theorem mobBd_of_im_nonneg {z : Circle} (hz : 0 ≤ (z : ℂ).im) :
    mobBd z = Quotient.mk Surface.mobiusSetoid (mobBdTopU z, 0) := by
  dsimp [mobBd]
  simp only [hz, ↓reduceIte]

theorem mobBd_of_im_nonpos {z : Circle} (hz : (z : ℂ).im ≤ 0) :
    mobBd z = Quotient.mk Surface.mobiusSetoid (mobBdBotU z, 1) := by
  dsimp [mobBd]
  split_ifs with h
  · have him0 : (z : ℂ).im = 0 := le_antisymm hz h
    have hsq := circle_re_sq_add_im_sq z
    rw [him0] at hsq
    have hre_sq : (z : ℂ).re ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hre_sq with hre1 | hre_neg1
    · have ht : mobBdTopU z = 0 := by
        apply Subtype.ext; rw [mobBdTopU_coe, hre1]; norm_num
      have hb : mobBdBotU z = 1 := by
        apply Subtype.ext; rw [mobBdBotU_coe, hre1]; norm_num
      rw [ht, hb]
      apply Quotient.sound
      exact Relation.EqvGen.rel _ _ ⟨rfl, rfl, by simp⟩
    · have ht : mobBdTopU z = 1 := by
        apply Subtype.ext; rw [mobBdTopU_coe, hre_neg1]; norm_num
      have hb : mobBdBotU z = 0 := by
        apply Subtype.ext; rw [mobBdBotU_coe, hre_neg1]; norm_num
      rw [ht, hb]
      apply Quotient.sound
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, rfl, by simp⟩)
  · rfl

@[simp]
theorem mobBd_circleTop (u : unitInterval) :
    mobBd (circleTop u) = Quotient.mk Surface.mobiusSetoid (u, 0) := by
  rw [mobBd_of_im_nonneg (circleTop_im_nonneg u), mobBdTopU_circleTop]

@[simp]
theorem mobBd_circleBot (u : unitInterval) :
    mobBd (circleBot u) = Quotient.mk Surface.mobiusSetoid (u, 1) := by
  rw [mobBd_of_im_nonpos (circleBot_im_nonpos u), mobBdBotU_circleBot]

theorem continuous_mobBd : Continuous mobBd := by
  unfold mobBd
  refine Continuous.if_le ?_ ?_ continuous_const
    (Complex.continuous_im.comp continuous_subtypeVal) ?_
  · unfold mobBdTopU
    exact continuous_quotient_mk'.comp (by fun_prop)
  · unfold mobBdBotU
    exact continuous_quotient_mk'.comp (by fun_prop)
  · intro z hz
    have h := mobBd_of_im_nonpos (z := z) (by linarith)
    dsimp [mobBd] at h
    have h0 : 0 ≤ (z : ℂ).im := by linarith
    simpa [h0] using h

theorem injective_mobBd : Function.Injective mobBd := by
  intro z₁ z₂ heq
  by_cases h1 : 0 ≤ (z₁ : ℂ).im <;> by_cases h2 : 0 ≤ (z₂ : ℂ).im
  · rw [mobBd_of_im_nonneg h1, mobBd_of_im_nonneg h2] at heq
    rcases mobius_rel (Quotient.exact heq) with h | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
    · have hu : mobBdTopU z₁ = mobBdTopU z₂ := Prod.ext_iff.mp h |>.1
      rw [← circleTop_mobBdTopU h1, ← circleTop_mobBdTopU h2, hu]
    · exact absurd (congrArg Subtype.val h3) (by simp)
    · exact absurd (congrArg Subtype.val h3) (by simp)
  · have h2' : (z₂ : ℂ).im < 0 := lt_of_not_ge h2
    rw [mobBd_of_im_nonneg h1, mobBd_of_im_nonpos h2'.le] at heq
    rcases mobius_rel (Quotient.exact heq) with h | ⟨hu1, hu2, _⟩ | ⟨hu2, hu1, _⟩
    · exact absurd (congrArg Subtype.val (Prod.ext_iff.mp h).2) (by simp)
    · have hre : (z₂ : ℂ).re = 1 := by
        have hval : (mobBdBotU z₂ : ℝ) = 1 := congrArg Subtype.val hu2
        rw [mobBdBotU_coe] at hval
        linarith
      have hsq := circle_re_sq_add_im_sq z₂
      rw [hre] at hsq
      nlinarith
    · have hre : (z₂ : ℂ).re = -1 := by
        have hval : (mobBdBotU z₂ : ℝ) = 0 := congrArg Subtype.val hu2
        rw [mobBdBotU_coe] at hval
        linarith
      have hsq := circle_re_sq_add_im_sq z₂
      rw [hre] at hsq
      nlinarith
  · have h1' : (z₁ : ℂ).im < 0 := lt_of_not_ge h1
    rw [mobBd_of_im_nonpos h1'.le, mobBd_of_im_nonneg h2] at heq
    rcases mobius_rel (Quotient.exact heq) with h | ⟨hu1, hu2, _⟩ | ⟨hu2, hu1, _⟩
    · exact absurd (congrArg Subtype.val (Prod.ext_iff.mp h).2) (by simp)
    · have hre : (z₁ : ℂ).re = -1 := by
        have hval : (mobBdBotU z₁ : ℝ) = 0 := congrArg Subtype.val hu1
        rw [mobBdBotU_coe] at hval
        linarith
      have hsq := circle_re_sq_add_im_sq z₁
      rw [hre] at hsq
      nlinarith
    · have hre : (z₁ : ℂ).re = 1 := by
        have hval : (mobBdBotU z₁ : ℝ) = 1 := congrArg Subtype.val hu1
        rw [mobBdBotU_coe] at hval
        linarith
      have hsq := circle_re_sq_add_im_sq z₁
      rw [hre] at hsq
      nlinarith
  · have h1' : (z₁ : ℂ).im < 0 := lt_of_not_ge h1
    have h2' : (z₂ : ℂ).im < 0 := lt_of_not_ge h2
    rw [mobBd_of_im_nonpos h1'.le, mobBd_of_im_nonpos h2'.le] at heq
    rcases mobius_rel (Quotient.exact heq) with h | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
    · have hu : mobBdBotU z₁ = mobBdBotU z₂ := Prod.ext_iff.mp h |>.1
      rw [← circleBot_mobBdBotU h1'.le, ← circleBot_mobBdBotU h2'.le, hu]
    · exact absurd (congrArg Subtype.val h3) (by simp)
    · exact absurd (congrArg Subtype.val h3) (by simp)

theorem isEmbedding_mobBd : IsEmbedding mobBd :=
  (continuous_mobBd.isClosedEmbedding injective_mobBd).isEmbedding

theorem range_mobBd :
    range mobBd = {y : MobiusBand | ∃ u : unitInterval,
      y = Quotient.mk Surface.mobiusSetoid (u, 0) ∨
      y = Quotient.mk Surface.mobiusSetoid (u, 1)} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : 0 ≤ (z : ℂ).im
    · exact ⟨mobBdTopU z, .inl (mobBd_of_im_nonneg hz)⟩
    · exact ⟨mobBdBotU z, .inr (mobBd_of_im_nonpos (lt_of_not_ge hz).le)⟩
  · rintro ⟨u, rfl | rfl⟩
    · exact ⟨circleTop u, mobBd_circleTop u⟩
    · exact ⟨circleBot u, mobBd_circleBot u⟩

/-- The boundary of `MobiusBand` is the range of `mobBd`. -/
theorem bd_mobiusBand : bd MobiusBand = range mobBd := by
  have hsub : bd MobiusBand ⊆ range mobBd := by
    intro y hy
    obtain ⟨⟨u, v⟩, rfl⟩ := Quotient.exists_rep y
    rw [range_mobBd]
    rcases eq_or_lt_of_le v.property.1 with hv0 | hv0
    · exact ⟨u, .inl (by congr 2; exact Subtype.ext hv0.symm)⟩
    · rcases eq_or_lt_of_le v.property.2 with hv1 | hv1
      · exact ⟨u, .inr (by congr 2; exact Subtype.ext hv1)⟩
      · exact (hy (mobius_interior hv0 hv1)).elim
  obtain ⟨m_mob⟩ := nonempty_mob_homeo
  have hO : IsOArc (bd MobiusBand) := isOArc_bd_one m_mob
  exact oarc_eq isEmbedding_mobBd.toHomeomorph hO hsub

/-- Map from `ℂ` to `MobiusBand` used to build striped closed discs by cutting along `{u₀} × [0,
1]`.
Here `z.re - 1 ∈ [0, 1]` is the vertical coordinate `v`, and `z.im` (or `z.im - 1`) is the
horizontal coordinate `u`. -/
noncomputable def mobRectMap (z : ℂ) : MobiusBand :=
  if z.im ≤ 1 then
    Quotient.mk Surface.mobiusSetoid
      (projIcc 0 1 zero_le_one z.im, projIcc 0 1 zero_le_one (z.re - 1))
  else
    Quotient.mk Surface.mobiusSetoid
      (projIcc 0 1 zero_le_one (z.im - 1),
        unitInterval.symm (projIcc 0 1 zero_le_one (z.re - 1)))

theorem continuous_mobRectMap : Continuous mobRectMap := by
  unfold mobRectMap
  refine Continuous.if_le ?_ ?_ Complex.continuous_im continuous_const ?_
  · exact continuous_quotient_mk'.comp (by fun_prop)
  · exact continuous_quotient_mk'.comp (by fun_prop)
  · intro z hz
    have h1 : projIcc 0 1 zero_le_one z.im = 1 := by
      rw [hz, projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
      rfl
    have h0 : projIcc 0 1 zero_le_one (z.im - 1) = 0 := by
      rw [hz, sub_self, projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
      rfl
    rw [h1, h0]
    apply Quotient.sound
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, rfl, by simp⟩)

theorem injOn_mobRectMap (u₀ : unitInterval) (ε : ℝ)
    (hε0 : 0 < ε) (hε_u0 : ε < (u₀ : ℝ)) (hε_u1 : ε < 1 - (u₀ : ℝ)) :
    InjOn mobRectMap (Icc (1 : ℝ) 2 ×ℂ Icc ((u₀ : ℝ) + ε) ((u₀ : ℝ) + 1 - ε)) := by
  intro z₁ hz₁ z₂ hz₂ heq
  obtain ⟨hz₁_re, hz₁_im⟩ := Complex.mem_reProdIm.mp hz₁
  obtain ⟨hz₂_re, hz₂_im⟩ := Complex.mem_reProdIm.mp hz₂
  have hv₁ : (projIcc 0 1 zero_le_one (z₁.re - 1) : ℝ) = z₁.re - 1 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hz₁_re.1],
        by linarith [hz₁_re.2]⟩)
  have hv₂ : (projIcc 0 1 zero_le_one (z₂.re - 1) : ℝ) = z₂.re - 1 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hz₂_re.1],
        by linarith [hz₂_re.2]⟩)
  dsimp [mobRectMap] at heq
  split_ifs at heq with h1 h2 h2
  · have hu₁ : (projIcc 0 1 zero_le_one z₁.im : ℝ) = z₁.im :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hz₁_im.1], h1⟩)
    have hu₂ : (projIcc 0 1 zero_le_one z₂.im : ℝ) = z₂.im :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hz₂_im.1], h2⟩)
    rcases mobius_rel (Quotient.exact heq) with h | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    · have hp := Prod.ext_iff.mp h
      have him : z₁.im = z₂.im := by linarith [congrArg Subtype.val hp.1]
      have hre : z₁.re = z₂.re := by linarith [congrArg Subtype.val hp.2]
      exact Complex.ext hre him
    · have : (projIcc 0 1 zero_le_one z₁.im : ℝ) = 0 := congrArg Subtype.val ha
      linarith [hz₁_im.1]
    · have : (projIcc 0 1 zero_le_one z₂.im : ℝ) = 0 := congrArg Subtype.val ha
      linarith [hz₂_im.1]
  · have hu₁ : (projIcc 0 1 zero_le_one z₁.im : ℝ) = z₁.im :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hz₁_im.1], h1⟩)
    have hu₂ : (projIcc 0 1 zero_le_one (z₂.im - 1) : ℝ) = z₂.im - 1 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [hz₂_im.2]⟩)
    rcases mobius_rel (Quotient.exact heq) with h | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    · have hp := Prod.ext_iff.mp h
      have : z₁.im = z₂.im - 1 := by linarith [congrArg Subtype.val hp.1]
      linarith [hz₁_im.1, hz₂_im.2]
    · have : (projIcc 0 1 zero_le_one z₁.im : ℝ) = 0 := congrArg Subtype.val ha
      linarith [hz₁_im.1]
    · have : (projIcc 0 1 zero_le_one (z₂.im - 1) : ℝ) = 0 := congrArg Subtype.val ha
      linarith
  · have hu₁ : (projIcc 0 1 zero_le_one (z₁.im - 1) : ℝ) = z₁.im - 1 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [hz₁_im.2]⟩)
    have hu₂ : (projIcc 0 1 zero_le_one z₂.im : ℝ) = z₂.im :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hz₂_im.1], h2⟩)
    rcases mobius_rel (Quotient.exact heq) with h | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    · have hp := Prod.ext_iff.mp h
      have : z₁.im - 1 = z₂.im := by linarith [congrArg Subtype.val hp.1]
      linarith [hz₁_im.2, hz₂_im.1]
    · have : (projIcc 0 1 zero_le_one (z₁.im - 1) : ℝ) = 0 := congrArg Subtype.val ha
      linarith
    · have : (projIcc 0 1 zero_le_one z₂.im : ℝ) = 0 := congrArg Subtype.val ha
      linarith [hz₂_im.1]
  · have hu₁ : (projIcc 0 1 zero_le_one (z₁.im - 1) : ℝ) = z₁.im - 1 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [hz₁_im.2]⟩)
    have hu₂ : (projIcc 0 1 zero_le_one (z₂.im - 1) : ℝ) = z₂.im - 1 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [hz₂_im.2]⟩)
    rcases mobius_rel (Quotient.exact heq) with h | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    · have hp := Prod.ext_iff.mp h
      have him : z₁.im = z₂.im := by linarith [congrArg Subtype.val hp.1]
      have hsymm : projIcc 0 1 zero_le_one (z₁.re - 1) = projIcc 0 1 zero_le_one (z₂.re - 1) := by
        have := congrArg unitInterval.symm hp.2
        simpa using this
      have hre : z₁.re = z₂.re := by linarith [congrArg Subtype.val hsymm]
      exact Complex.ext hre him
    · have : (projIcc 0 1 zero_le_one (z₁.im - 1) : ℝ) = 0 := congrArg Subtype.val ha
      linarith
    · have : (projIcc 0 1 zero_le_one (z₂.im - 1) : ℝ) = 0 := congrArg Subtype.val ha
      linarith

/-- Cutting `MobiusBand` along a vertical line `{u₀} × [0, 1]` (`0 < u₀ < 1`) disjoint from a
closed set `K_all ⊆ MobiusBand` yields a closed disc `D_mob ⊆ MobiusBand` containing `K_all`. -/
theorem exists_striped_disc_in_mobiusBand (u₀ : unitInterval)
    (hu₀0 : 0 < (u₀ : ℝ)) (hu₀1 : (u₀ : ℝ) < 1)
    {K_all : Set MobiusBand} (hK_cl : IsClosed K_all)
    (hK_disj : Disjoint K_all (Quotient.mk Surface.mobiusSetoid '' ({u₀} ×ˢ univ))) :
    ∃ D_mob : Set MobiusBand,
      IsClosedDisc D_mob ∧
      K_all ⊆ D_mob ∧
      Disjoint D_mob (Quotient.mk Surface.mobiusSetoid '' ({u₀} ×ˢ univ)) ∧
      D_mob ∩ bd MobiusBand ⊆ discBd D_mob ∧
      ∀ u_j : unitInterval, 0 < (u_j : ℝ) → (u_j : ℝ) < 1 →
        Quotient.mk Surface.mobiusSetoid '' ({u_j} ×ˢ univ) ⊆ K_all →
        Quotient.mk Surface.mobiusSetoid '' ({u_j} ×ˢ univ) ⊆ D_mob ∧
        (Quotient.mk Surface.mobiusSetoid '' ({u_j} ×ˢ univ)) ∩ discBd D_mob =
          {Quotient.mk Surface.mobiusSetoid (u_j, 0),
           Quotient.mk Surface.mobiusSetoid (u_j, 1)} := by
  let Q_all : Set (unitInterval × unitInterval) :=
    Quotient.mk Surface.mobiusSetoid ⁻¹' K_all
  have hQ_cl : IsClosed Q_all := hK_cl.preimage continuous_quotient_mk'
  let U_set : Set unitInterval := (Prod.fst '' Q_all) ∪ {0, 1}
  have hU_cl : IsClosed U_set :=
    (hQ_cl.isCompact.image continuous_fst).isClosed.union
      ((isClosed_singleton.union isClosed_singleton))
  have hU_ne : U_set.Nonempty := ⟨0, .inr (.inl rfl)⟩
  have hu₀_not_U : u₀ ∉ U_set := by
    rintro (⟨⟨u, v⟩, hp, rfl⟩ | rfl | rfl)
    · exact Set.disjoint_left.mp hK_disj hp ⟨(u, v), ⟨rfl, mem_univ _⟩, rfl⟩
    · exact hu₀0.ne rfl
    · exact hu₀1.ne rfl
  have hdist_pos : 0 < Metric.infDist u₀ U_set :=
    (hU_cl.notMem_iff_infDist_pos hU_ne).mp hu₀_not_U
  let ε : ℝ := min ((u₀ : ℝ) / 2) (min ((1 - (u₀ : ℝ)) / 2) (Metric.infDist u₀ U_set / 2))
  have hε0 : 0 < ε := by
    dsimp [ε]
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε_u0 : ε < (u₀ : ℝ) := by
    have : ε ≤ (u₀ : ℝ) / 2 := min_le_left _ _
    linarith
  have hε_u1 : ε < 1 - (u₀ : ℝ) := by
    have : ε ≤ (1 - (u₀ : ℝ)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε_dist : ε < Metric.infDist u₀ U_set := by
    have : ε ≤ Metric.infDist u₀ U_set / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let R_ε : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Icc ((u₀ : ℝ) + ε) ((u₀ : ℝ) + 1 - ε)
  let U_ε : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Ioo ((u₀ : ℝ) + ε) ((u₀ : ℝ) + 1 - ε)
  have hR_comp : IsCompact R_ε := isCompact_Icc.reProdIm isCompact_Icc
  have hinj : InjOn mobRectMap R_ε :=
    injOn_mobRectMap u₀ ε hε0 hε_u0 hε_u1
  let D_mob : Set MobiusBand := mobRectMap '' R_ε
  obtain ⟨hD_rect, hbd_rect⟩ :=
    isClosedDisc_rect (a := 1) (b := 2)
      (c := (u₀ : ℝ) + ε) (d := (u₀ : ℝ) + 1 - ε) (by norm_num) (by linarith)
  obtain ⟨hD_img, hbd_img⟩ := hD_rect.image_injOn continuous_mobRectMap.continuousOn hinj
  have hD_disc : IsClosedDisc D_mob := hD_img
  have hD_bd : discBd D_mob = mobRectMap '' frontier R_ε :=
    hbd_img.trans (congrArg (mobRectMap '' ·) hbd_rect)
  have hK_sub_U : K_all ⊆ mobRectMap '' U_ε := by
    intro y hy
    obtain ⟨⟨u, v⟩, rfl⟩ := Quotient.exists_rep y
    have hu_U : u ∈ U_set := .inl ⟨(u, v), hy, rfl⟩
    have hdist : Metric.infDist u₀ U_set ≤ dist u₀ u := Metric.infDist_le_dist_of_mem hu_U
    have h_abs : ε < |(u : ℝ) - (u₀ : ℝ)| := by
      have : Dist.dist u₀ u = |(u : ℝ) - (u₀ : ℝ)| := by
        rw [_root_.dist_comm]
        exact Real.dist_eq (u : ℝ) (u₀ : ℝ)
      linarith
    rcases lt_or_gt_of_ne (fun h : (u : ℝ) = (u₀ : ℝ) =>
        by rw [h, sub_self, abs_zero] at h_abs; linarith) with hlt | hgt
    · have hu_lt : (u : ℝ) < (u₀ : ℝ) - ε := by
        rw [abs_of_neg (by linarith)] at h_abs
        linarith
      rcases eq_or_lt_of_le u.property.1 with hu0_eq | hu0_pos
      · have hu0 : u = 0 := Subtype.ext hu0_eq.symm
        subst hu0
        let z : ℂ := ⟨1 + (1 - (v : ℝ)), 1⟩
        have hz_re : z.re ∈ Icc (1 : ℝ) 2 := ⟨by dsimp [z]; linarith [v.property.2],
            by dsimp [z]; linarith [v.property.1]⟩
        have hz_im : z.im ∈ Ioo ((u₀ : ℝ) + ε) ((u₀ : ℝ) + 1 - ε) :=
          ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
        refine ⟨z, Complex.mem_reProdIm.mpr ⟨hz_re, hz_im⟩, ?_⟩
        dsimp [mobRectMap, z]
        simp only [le_refl, ↓reduceIte, add_sub_cancel_left]
        have h1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 :=
          projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
        have hv' : projIcc 0 1 zero_le_one (1 - (v : ℝ)) = unitInterval.symm v :=
          projIcc_of_mem zero_le_one (unitInterval.symm v).property
        rw [h1, hv']
        apply Quotient.sound
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, rfl, rfl⟩)
      · let z : ℂ := ⟨1 + (1 - (v : ℝ)), (u : ℝ) + 1⟩
        have hz_re : z.re ∈ Icc (1 : ℝ) 2 := ⟨by dsimp [z]; linarith [v.property.2],
            by dsimp [z]; linarith [v.property.1]⟩
        have hz_im : z.im ∈ Ioo ((u₀ : ℝ) + ε) ((u₀ : ℝ) + 1 - ε) :=
          ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
        refine ⟨z, Complex.mem_reProdIm.mpr ⟨hz_re, hz_im⟩, ?_⟩
        dsimp [mobRectMap, z]
        have hnot : ¬ ((u : ℝ) + 1 ≤ 1) := by linarith
        simp only [hnot, ↓reduceIte, add_sub_cancel_right, add_sub_cancel_left]
        have hu' : projIcc 0 1 zero_le_one (u : ℝ) = u := projIcc_of_mem zero_le_one u.property
        have hv' : projIcc 0 1 zero_le_one (1 - (v : ℝ)) = unitInterval.symm v :=
          projIcc_of_mem zero_le_one (unitInterval.symm v).property
        rw [hu', hv', unitInterval.symm_symm]
    · have hu_gt : (u₀ : ℝ) + ε < (u : ℝ) := by
        rw [abs_of_pos (by linarith)] at h_abs
        linarith
      let z : ℂ := ⟨1 + (v : ℝ), (u : ℝ)⟩
      have hz_re : z.re ∈ Icc (1 : ℝ) 2 := ⟨by dsimp [z]; linarith [v.property.1],
          by dsimp [z]; linarith [v.property.2]⟩
      have hz_im : z.im ∈ Ioo ((u₀ : ℝ) + ε) ((u₀ : ℝ) + 1 - ε) :=
        ⟨by dsimp [z]; linarith, by dsimp [z]; linarith [u.property.2]⟩
      refine ⟨z, Complex.mem_reProdIm.mpr ⟨hz_re, hz_im⟩, ?_⟩
      dsimp [mobRectMap, z]
      simp only [u.property.2, ↓reduceIte, add_sub_cancel_left]
      have hu' : projIcc 0 1 zero_le_one (u : ℝ) = u := projIcc_of_mem zero_le_one u.property
      have hv' : projIcc 0 1 zero_le_one (v : ℝ) = v := projIcc_of_mem zero_le_one v.property
      rw [hu', hv']
  have hU_sub_R : U_ε ⊆ R_ε := fun z hz =>
    Complex.mem_reProdIm.mpr
      ⟨(Complex.mem_reProdIm.mp hz).1, Ioo_subset_Icc_self (Complex.mem_reProdIm.mp hz).2⟩
  have hK_sub_D : K_all ⊆ D_mob := hK_sub_U.trans (image_mono hU_sub_R)
  have hD_disj : Disjoint D_mob (Quotient.mk Surface.mobiusSetoid '' ({u₀} ×ˢ univ)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hzR, rfl⟩ ⟨⟨u', v⟩, ⟨hu'_eq, _⟩, heq⟩
    have hu' : u₀ = u' := hu'_eq.symm
    subst hu'
    replace heq := heq.symm
    obtain ⟨_, hz_im⟩ := Complex.mem_reProdIm.mp hzR
    dsimp [mobRectMap] at heq
    split_ifs at heq with h1
    · have hu : (projIcc 0 1 zero_le_one z.im : ℝ) = z.im :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hz_im.1], h1⟩)
      rcases mobius_rel (Quotient.exact heq) with h | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
      · have : z.im = (u₀ : ℝ) := by linarith [congrArg Subtype.val (Prod.ext_iff.mp h).1]
        linarith [hz_im.1]
      · have : (projIcc 0 1 zero_le_one z.im : ℝ) = 0 := congrArg Subtype.val ha
        linarith [hz_im.1]
      · have : (u₀ : ℝ) = 0 := congrArg Subtype.val ha
        linarith
    · have hu : (projIcc 0 1 zero_le_one (z.im - 1) : ℝ) = z.im - 1 :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [hz_im.2]⟩)
      rcases mobius_rel (Quotient.exact heq) with h | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
      · have : z.im - 1 = (u₀ : ℝ) := by linarith [congrArg Subtype.val (Prod.ext_iff.mp h).1]
        linarith [hz_im.2]
      · have : (projIcc 0 1 zero_le_one (z.im - 1) : ℝ) = 0 := congrArg Subtype.val ha
        linarith
      · have : (u₀ : ℝ) = 0 := congrArg Subtype.val ha
        linarith
  have hbd_sub : D_mob ∩ bd MobiusBand ⊆ discBd D_mob := by
    rw [hD_bd, bd_mobiusBand, range_mobBd]
    rintro _ ⟨⟨z, hzR, rfl⟩, ⟨u, heq⟩⟩
    obtain ⟨hz_re, _⟩ := Complex.mem_reProdIm.mp hzR
    have hv : (projIcc 0 1 zero_le_one (z.re - 1) : ℝ) = z.re - 1 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hz_re.1],
          by linarith [hz_re.2]⟩)
    have hre_12 : z.re = 1 ∨ z.re = 2 := by
      dsimp [mobRectMap] at heq
      split_ifs at heq with h1
      · rcases heq with heq | heq <;>
          rcases mobius_rel (Quotient.exact heq) with h | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
        · left; have := congrArg Subtype.val (Prod.ext_iff.mp h).2; simp only [Icc.coe_zero]
              at this; linarith
        · right; have := congrArg Subtype.val h3; simp only [unitInterval.coe_symm_eq, Icc.coe_zero]
              at this; linarith
        · right; have := congrArg Subtype.val h3; simp only [unitInterval.coe_symm_eq, Icc.coe_zero]
              at this; linarith
        · right; have := congrArg Subtype.val (Prod.ext_iff.mp h).2; simp only [Icc.coe_one]
              at this; linarith
        · left; have := congrArg Subtype.val h3; simp only [unitInterval.coe_symm_eq, Icc.coe_one]
              at this; linarith
        · left; have := congrArg Subtype.val h3; simp only [unitInterval.coe_symm_eq, Icc.coe_one]
              at this; linarith
      · rcases heq with heq | heq <;>
          rcases mobius_rel (Quotient.exact heq) with h | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
        · right; have := congrArg Subtype.val (Prod.ext_iff.mp h).2; simp only
              [unitInterval.coe_symm_eq, Icc.coe_zero] at this; linarith
        · left; have := congrArg Subtype.val h3; simp only [unitInterval.coe_symm_eq, Icc.coe_zero]
              at this; linarith
        · left; have := congrArg Subtype.val h3; simp only [unitInterval.coe_symm_eq, Icc.coe_zero]
              at this; linarith
        · left; have := congrArg Subtype.val (Prod.ext_iff.mp h).2; simp only
              [unitInterval.coe_symm_eq, Icc.coe_one] at this; linarith
        · right; have := congrArg Subtype.val h3; simp only [unitInterval.coe_symm_eq, Icc.coe_one]
              at this; linarith
        · right; have := congrArg Subtype.val h3; simp only [unitInterval.coe_symm_eq, Icc.coe_one]
              at this; linarith
    exact ⟨z, reProdIm_mem_frontier_of_re_eq hzR hre_12, rfl⟩
  refine ⟨D_mob, hD_disc, hK_sub_D, hD_disj, hbd_sub, fun u_j hu_j0 hu_j1 hu_j_sub => ?_⟩
  have hu_j_D : Quotient.mk Surface.mobiusSetoid '' ({u_j} ×ˢ univ) ⊆ D_mob :=
    hu_j_sub.trans hK_sub_D
  refine ⟨hu_j_D, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨⟨⟨u', v⟩, ⟨hu'_eq, _⟩, rfl⟩, hy_bd⟩
    have hu' : u_j = u' := hu'_eq.symm
    subst hu'
    obtain ⟨z₁, hz₁U, h₁⟩ := hK_sub_U (hu_j_sub ⟨(u_j, v), ⟨rfl, mem_univ _⟩, rfl⟩)
    rw [hD_bd] at hy_bd
    obtain ⟨z₂, hz₂_fr, h₂⟩ := hy_bd
    have hz₂R : z₂ ∈ R_ε := (hR_comp.isClosed.frontier_eq ▸ hz₂_fr).1
    have hz_eq : z₁ = z₂ := hinj (hU_sub_R hz₁U) hz₂R (h₁.trans h₂.symm)
    subst hz_eq
    obtain ⟨hz₁_re, hz₁_im⟩ := Complex.mem_reProdIm.mp hz₁U
    have hre : z₁.re = 1 ∨ z₁.re = 2 := re_eq_of_mem_frontier_reProdIm hz₂_fr hz₁_im
    dsimp [mobRectMap] at h₁
    split_ifs at h₁ with h1
    · have hu₁ : (projIcc 0 1 zero_le_one z₁.im : ℝ) = z₁.im :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hz₁_im.1], h1⟩)
      have hu_eq : projIcc 0 1 zero_le_one z₁.im = u_j := by
        rcases mobius_rel (Quotient.exact h₁) with h | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
        · exact (Prod.ext_iff.mp h).1
        · have : (projIcc 0 1 zero_le_one z₁.im : ℝ) = 0 := congrArg Subtype.val ha
          linarith [hz₁_im.1]
        · have : (u_j : ℝ) = 0 := congrArg Subtype.val ha
          linarith
      rcases hre with hre1 | hre2
      · left
        rw [← h₁, hre1, sub_self, hu_eq]
        have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
          projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
        rw [h0]
      · right
        rw [← h₁, hre2, show (2 : ℝ) - 1 = 1 by ring, hu_eq]
        have h1' : projIcc 0 1 zero_le_one (1 : ℝ) = 1 :=
          projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
        rw [h1']
        rfl
    · have hu₁ : (projIcc 0 1 zero_le_one (z₁.im - 1) : ℝ) = z₁.im - 1 :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [hz₁_im.2]⟩)
      have hu_eq : projIcc 0 1 zero_le_one (z₁.im - 1) = u_j := by
        rcases mobius_rel (Quotient.exact h₁) with h | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
        · exact (Prod.ext_iff.mp h).1
        · have : (projIcc 0 1 zero_le_one (z₁.im - 1) : ℝ) = 0 := congrArg Subtype.val ha
          linarith
        · have : (u_j : ℝ) = 0 := congrArg Subtype.val ha
          linarith
      rcases hre with hre1 | hre2
      · right
        rw [← h₁, hre1, sub_self, hu_eq]
        have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
          projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
        rw [h0, unitInterval.symm_zero]
        rfl
      · left
        rw [← h₁, hre2, show (2 : ℝ) - 1 = 1 by ring, hu_eq]
        have h1' : projIcc 0 1 zero_le_one (1 : ℝ) = 1 :=
          projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
        rw [h1', unitInterval.symm_one]
  · rintro y (rfl | rfl)
    · refine ⟨⟨(u_j, 0), ⟨rfl, mem_univ _⟩, rfl⟩, hbd_sub
          ⟨hu_j_D ⟨(u_j, 0), ⟨rfl, mem_univ _⟩, rfl⟩, ?_⟩⟩
      rw [bd_mobiusBand, range_mobBd]
      exact ⟨u_j, .inl rfl⟩
    · refine ⟨⟨(u_j, 1), ⟨rfl, mem_univ _⟩, rfl⟩, hbd_sub
          ⟨hu_j_D ⟨(u_j, 1), ⟨rfl, mem_univ _⟩, rfl⟩, ?_⟩⟩
      rw [bd_mobiusBand, range_mobBd]
      exact ⟨u_j, .inr rfl⟩

/-! ## 2. Unpinched and Pinched Crosscap Splits -/

/-- A vertical segment `{u} × [0, 1]` (`0 < u < 1`) in `MobiusBand` is a line with ends
`[(u, 0)]` and `[(u, 1)]`. -/
theorem isLineWithEnds_mobVertical (u : unitInterval)
    (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
    IsLineWithEnds (Quotient.mk Surface.mobiusSetoid '' ({u} ×ˢ univ))
      (Quotient.mk Surface.mobiusSetoid (u, 0))
      (Quotient.mk Surface.mobiusSetoid (u, 1)) := by
  let f : unitInterval → MobiusBand := fun v => Quotient.mk Surface.mobiusSetoid (u, v)
  have hf_cont : Continuous f :=
    continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ heq
    rcases mobius_rel (Quotient.exact heq) with h | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    · exact (Prod.ext_iff.mp h).2
    · have : (u : ℝ) = 0 := congrArg Subtype.val ha
      linarith
    · have : (u : ℝ) = 0 := congrArg Subtype.val ha
      linarith
  have hf_emb : IsEmbedding f := (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  have hrange : range f = Quotient.mk Surface.mobiusSetoid '' ({u} ×ˢ univ) := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(u, v), ⟨rfl, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨u', v⟩, ⟨hu', _⟩, rfl⟩
      have : u' = u := hu'
      subst this
      exact ⟨v, rfl⟩
  exact ⟨hf_emb.toHomeomorph.trans (Homeomorph.setCongr hrange), rfl, rfl⟩

/-- Homeomorphism between `Circle` and `bd MobiusBand` induced by `mobBd`. -/
noncomputable def mobBdHomeo : Circle ≃ₜ ↥(bd MobiusBand) :=
  isEmbedding_mobBd.toHomeomorph.trans (Homeomorph.setCongr bd_mobiusBand.symm)

@[simp]
theorem mobBdHomeo_coe (z : Circle) : (mobBdHomeo z : MobiusBand) = mobBd z := rfl

@[simp]
theorem mobBdHomeo_symm_mobBd (z : Circle) (hz : mobBd z ∈ bd MobiusBand) :
    mobBdHomeo.symm ⟨mobBd z, hz⟩ = z := by
  apply mobBdHomeo.injective
  rw [mobBdHomeo.apply_symm_apply]
  rfl

/-- Gluing map from `bd MobiusBand` to `univ \ Λ` sending `mobBd z` to `g z`. -/
noncomputable def crosscapGlueMap {S : Type w} [TopologicalSpace S] {Λ : Set S}
    (hΛ_open : IsOpen Λ) (g : Circle ≃ₜ ↥(subBd Λ))
    (p : ↥(bd MobiusBand)) : ↥(univ \ Λ : Set S) :=
  ⟨(g (mobBdHomeo.symm p)).val, by
    have hmem : (g (mobBdHomeo.symm p)).val ∈ closure Λ \ Λ := by
      rw [← hΛ_open.frontier_eq, ← subBd_eq_frontier]
      exact (g (mobBdHomeo.symm p)).property
    exact ⟨mem_univ _, hmem.2⟩⟩

@[simp]
theorem crosscapGlueMap_mobBd {S : Type w} [TopologicalSpace S] {Λ : Set S}
    (hΛ_open : IsOpen Λ) (g : Circle ≃ₜ ↥(subBd Λ)) (z : Circle) :
    (crosscapGlueMap hΛ_open g ⟨mobBd z, bd_mobiusBand.symm ▸ ⟨z, rfl⟩⟩).val = (g z).val := by
  dsimp [crosscapGlueMap]
  rw [mobBdHomeo_symm_mobBd]

theorem continuous_crosscapGlueMap {S : Type w} [TopologicalSpace S] {Λ : Set S}
    (hΛ_open : IsOpen Λ) (g : Circle ≃ₜ ↥(subBd Λ)) :
    Continuous (crosscapGlueMap hΛ_open g) :=
  Continuous.subtype_mk
    (continuous_subtypeVal.comp (g.continuous.comp mobBdHomeo.symm.continuous)) _

theorem injective_crosscapGlueMap {S : Type w} [TopologicalSpace S] {Λ : Set S}
    (hΛ_open : IsOpen Λ) (g : Circle ≃ₜ ↥(subBd Λ)) :
    Function.Injective (crosscapGlueMap hΛ_open g) := by
  intro p q hpq
  have hval := congrArg Subtype.val hpq
  exact mobBdHomeo.symm.injective (g.injective (Subtype.ext hval))

theorem range_crosscapGlueMap {S : Type w} [TopologicalSpace S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {Λ : Set S}
    (hΛ_open : IsOpen Λ) (hOArc : IsOArc (subBd Λ))
    (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ)
    (g : Circle ≃ₜ ↥(subBd Λ)) :
    range (crosscapGlueMap hΛ_open g) = bd ↥(univ \ Λ : Set S) := by
  obtain ⟨_, _, hbd_eq, _⟩ := compl_open_isSurface hS hΛ_open hOArc hout
  rw [hbd_eq]
  apply Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact (g (mobBdHomeo.symm p)).property
  · intro y hy
    let z := g.symm ⟨y.val, hy⟩
    have hz : (g z).val = y.val := congrArg Subtype.val (g.apply_symm_apply ⟨y.val, hy⟩)
    refine ⟨mobBdHomeo z, Subtype.ext ?_⟩
    dsimp [crosscapGlueMap]
    rw [mobBdHomeo.symm_apply_apply, hz]

/-- Unpinched capped split on `GluedSpace hb_inj` for adding a crosscap. -/
theorem isCappedSplit_crosscap_unpinched {S : Type w} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) {Λ : Set S}
    (hΛ_open : IsOpen Λ) (hΛ : IsOpenDisc Λ) (hOArc : IsOArc (subBd Λ))
    (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ)
    (g : Circle ≃ₜ ↥(subBd Λ))
    (hb_inj : Function.Injective (crosscapGlueMap hΛ_open g)) :
    let S' := GluedSpace hb_inj
    let S₁ : Set S' := range (GluedSpace.inl hb_inj)
    let S₂ : Set S' := range (GluedSpace.inr hb_inj)
    ∃ (C_unp : Fin 1 → Set S') (ι_unp : ↥S₁ → S),
      GM12.IsCappedSplit C_unp S₁ S₂ ι_unp ![Λ] ∧
      C_unp 0 = GluedSpace.inr hb_inj '' bd MobiusBand ∧
      range ι_unp = univ \ Λ ∧
      ∀ y : ↥(univ \ Λ : Set S),
        ι_unp ⟨GluedSpace.inl hb_inj y, ⟨y, rfl⟩⟩ = y.val := by
  have : CompactSpace S := hS.1
  have hX_closed : IsClosed (univ \ Λ : Set S) := isClosed_univ.sdiff hΛ_open
  have : CompactSpace ↥(univ \ Λ : Set S) := isCompact_iff_compactSpace.mp hX_closed.isCompact
  obtain ⟨m_mob⟩ := nonempty_mob_homeo
  have hMob_surf : IsSurface MobiusBand := isSurface_of_homeo m_mob (isSurface_model 0 1 1).1
  have : CompactSpace MobiusBand := hMob_surf.1
  have hb_cont := continuous_crosscapGlueMap hΛ_open g
  have hb_range := range_crosscapGlueMap hS hΛ_open hOArc hout g
  have : T2Space (GluedSpace hb_inj) := GluedSpace.t2Space (isClosed_bd MobiusBand) hb_cont hb_inj
  obtain ⟨hS', hConn', _, hS₁_surf, hS₂_surf, hU_eq, hbd₁_eq, hbd₂_eq⟩ :=
    isClosedSurface_of_crosscap_glue hS hΛ hOArc hout hb_cont hb_inj hb_range
  let S' := GluedSpace hb_inj
  let S₁ : Set S' := range (GluedSpace.inl hb_inj)
  let S₂ : Set S' := range (GluedSpace.inr hb_inj)
  have hinl_emb : IsClosedEmbedding (GluedSpace.inl hb_inj) :=
    (GluedSpace.continuous_inl hb_inj).isClosedEmbedding (GluedSpace.inl_injective hb_inj)
  have hinr_emb : IsClosedEmbedding (GluedSpace.inr hb_inj) :=
    (GluedSpace.continuous_inr hb_inj).isClosedEmbedding (GluedSpace.inr_injective hb_inj)
  let e₁ : ↥(univ \ Λ : Set S) ≃ₜ ↥S₁ := hinl_emb.isEmbedding.toHomeomorph
  let C_unp : Fin 1 → Set S' := ![GluedSpace.inr hb_inj '' bd MobiusBand]
  let ι_unp : ↥S₁ → S := fun x => (e₁.symm x).val
  have hι_emb : IsEmbedding ι_unp :=
    hX_closed.isClosedEmbedding_subtypeVal.isEmbedding.comp e₁.symm.isEmbedding
  have hι_inl : ∀ y : ↥(univ \ Λ : Set S),
      ι_unp ⟨GluedSpace.inl hb_inj y, ⟨y, rfl⟩⟩ = y.val := by
    intro y
    change (e₁.symm (e₁ y)).val = y.val
    rw [e₁.symm_apply_apply]
  have hι_range : range ι_unp = univ \ Λ := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (e₁.symm p).property
    · intro hx
      exact ⟨e₁ ⟨x, hx⟩, hι_inl ⟨x, hx⟩⟩
  have hiUnion1 : ∀ (F : Fin 1 → Set S'), (⋃ i, F i) = F 0 := by
    intro F; ext x; simp
  have hinter_eq : S₁ ∩ S₂ = ⋃ i, C_unp i := by
    rw [hiUnion1]
    exact GluedSpace.range_inl_inter_range_inr_eq_inr hb_inj
  refine ⟨C_unp, ι_unp, ?_, rfl, hι_range, hι_inl⟩
  refine
    { surface := ⟨hS', hConn'⟩
      isOArc := fun i => by
        fin_cases i
        change IsOArc (GluedSpace.inr hb_inj '' bd MobiusBand)
        exact isOArc_image hinr_emb.isEmbedding (isOArc_bd_one m_mob)
      disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
      manifold₁ := hS₁_surf
      manifold₂ := hS₂_surf
      union := hU_eq
      inter := hinter_eq
      bd₁ := hbd₁_eq.symm.trans hinter_eq
      bd₂ := hbd₂_eq.symm.trans hinter_eq
      surface_hat := hS
      isEmbedding := hι_emb
      isOpenDisc := fun i => by fin_cases i; exact hΛ
      bounds := fun i => by
        fin_cases i
        change subBd Λ = ι_unp '' (Subtype.val ⁻¹' (GluedSpace.inr hb_inj '' bd MobiusBand))
        ext x
        constructor
        · intro hx
          have hx_mem : x ∈ univ \ Λ := by
            have hmem : x ∈ closure Λ \ Λ := by
              rw [← hΛ_open.frontier_eq, ← subBd_eq_frontier]
              exact hx
            exact ⟨mem_univ _, hmem.2⟩
          let z := g.symm ⟨x, hx⟩
          have hz_bd : mobBd z ∈ bd MobiusBand := by rw [bd_mobiusBand]; exact ⟨z, rfl⟩
          have hb_z : crosscapGlueMap hΛ_open g ⟨mobBd z, hz_bd⟩ = ⟨x, hx_mem⟩ := by
            apply Subtype.ext
            rw [crosscapGlueMap_mobBd]
            exact congrArg Subtype.val (g.apply_symm_apply ⟨x, hx⟩)
          have hinl_eq : GluedSpace.inl hb_inj ⟨x, hx_mem⟩ =
              GluedSpace.inr hb_inj (mobBd z) := by
            rw [← hb_z]
            exact (GluedSpace.inl_eq_inr hb_inj).mpr ⟨hz_bd, rfl⟩
          refine ⟨⟨GluedSpace.inl hb_inj ⟨x, hx_mem⟩, ⟨⟨x, hx_mem⟩, rfl⟩⟩, ?_, hι_inl ⟨x, hx_mem⟩⟩
          change GluedSpace.inl hb_inj ⟨x, hx_mem⟩ ∈ GluedSpace.inr hb_inj '' bd MobiusBand
          rw [hinl_eq]
          exact ⟨mobBd z, hz_bd, rfl⟩
        · rintro ⟨⟨_, ⟨y, rfl⟩⟩, ⟨p, hp_bd, heq⟩, rfl⟩
          rw [hι_inl y]
          obtain ⟨hp_bd', rfl⟩ := (GluedSpace.inl_eq_inr hb_inj).mp heq.symm
          exact (g (mobBdHomeo.symm ⟨p, hp_bd'⟩)).property
      disjoint_D := fun i j hij => (hij (Subsingleton.elim i j)).elim
      compl := by
        rw [hι_range]
        ext x
        simp only [mem_compl_iff, mem_sdiff, mem_univ, true_and, mem_iUnion,
          Fin.exists_fin_one, Matrix.cons_val_zero, not_not] }

/-- Homeomorphism between `MobiusBand` (`Quotient Surface.mobiusSetoid`) and
`Quotient GM12.mobiusSetoid`. -/
noncomputable def mobiusSetoidHomeo : MobiusBand ≃ₜ Quotient GM12.mobiusSetoid where
  toFun := Quotient.lift (Quotient.mk GM12.mobiusSetoid) (fun _ _ h => Quotient.sound h)
  invFun := Quotient.lift (Quotient.mk Surface.mobiusSetoid) (fun _ _ h => Quotient.sound h)
  left_inv y := by obtain ⟨p, rfl⟩ := Quotient.exists_rep y; rfl
  right_inv y := by obtain ⟨p, rfl⟩ := Quotient.exists_rep y; rfl
  continuous_toFun := Continuous.quotient_lift continuous_quotient_mk' _
  continuous_invFun := Continuous.quotient_lift continuous_quotient_mk' _

/-- Given `δ : Circle → ℝ`, the pinched subset `Q_mid` of `unitInterval × unitInterval`. -/
def mobPinchPairSet (δ : Circle → ℝ) : Set (unitInterval × unitInterval) :=
  {p | δ (circleTop p.1) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 - δ (circleBot p.1)}

theorem mobPinchPairSet_saturated (δ : Circle → ℝ) {p q : unitInterval × unitInterval}
    (h : Surface.mobiusSetoid p q) (hp : p ∈ mobPinchPairSet δ) :
    q ∈ mobPinchPairSet δ := by
  rcases mobius_rel h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hp
  · obtain ⟨hp1, hp2⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [h2, circleTop_one, h3, unitInterval.coe_symm_eq]
      rw [h1, circleBot_zero] at hp2
      linarith
    · rw [h2, circleBot_one, h3, unitInterval.coe_symm_eq]
      rw [h1, circleTop_zero] at hp1
      linarith
  · obtain ⟨hp1, hp2⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [h1, circleTop_zero]
      have h3' : (q.2 : ℝ) = 1 - (p.2 : ℝ) := by
        have := congrArg Subtype.val h3
        simp only [unitInterval.coe_symm_eq] at this
        linarith
      rw [h2, circleBot_one] at hp2
      linarith
    · rw [h1, circleBot_zero]
      have h3' : (q.2 : ℝ) = 1 - (p.2 : ℝ) := by
        have := congrArg Subtype.val h3
        simp only [unitInterval.coe_symm_eq] at this
        linarith
      rw [h2, circleTop_one] at hp1
      linarith

theorem mk_mem_image_mobPinchPairSet_iff (δ : Circle → ℝ) (p : unitInterval × unitInterval) :
    Quotient.mk Surface.mobiusSetoid p ∈
      Quotient.mk Surface.mobiusSetoid '' mobPinchPairSet δ ↔ p ∈ mobPinchPairSet δ := by
  constructor
  · rintro ⟨q, hq, heq⟩
    exact mobPinchPairSet_saturated δ (Quotient.exact heq) hq
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- Forward map of `pinchMobHomeo` on `unitInterval × unitInterval`. -/
noncomputable def pinchMobPair (δ : Circle → ℝ)
    (p : unitInterval × unitInterval) : unitInterval × unitInterval :=
  (p.1, projIcc 0 1 zero_le_one
    (δ (circleTop p.1) + (p.2 : ℝ) * (1 - δ (circleTop p.1) - δ (circleBot p.1))))

theorem pinchMobPair_snd_coe {δ : Circle → ℝ}
    (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) (p : unitInterval × unitInterval) :
    ((pinchMobPair δ p).2 : ℝ) =
      δ (circleTop p.1) + (p.2 : ℝ) * (1 - δ (circleTop p.1) - δ (circleBot p.1)) := by
  have h1 := hδ_bd (circleTop p.1)
  have h2 := hδ_bd (circleBot p.1)
  have hv := p.2.property
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨by nlinarith [h1.1, h1.2, h2.1, h2.2, hv.1, hv.2],
     by nlinarith [h1.1, h1.2, h2.1, h2.2, hv.1, hv.2]⟩)

theorem pinchMobPair_mem {δ : Circle → ℝ}
    (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) (p : unitInterval × unitInterval) :
    pinchMobPair δ p ∈ mobPinchPairSet δ := by
  have h1 := hδ_bd (circleTop p.1)
  have h2 := hδ_bd (circleBot p.1)
  have hv := p.2.property
  refine ⟨?_, ?_⟩
  · change δ (circleTop p.1) ≤ ((pinchMobPair δ p).2 : ℝ)
    rw [pinchMobPair_snd_coe hδ_bd]
    nlinarith [h1.1, h1.2, h2.1, h2.2, hv.1, hv.2]
  · change ((pinchMobPair δ p).2 : ℝ) ≤ 1 - δ (circleBot p.1)
    rw [pinchMobPair_snd_coe hδ_bd]
    nlinarith [h1.1, h1.2, h2.1, h2.2, hv.1, hv.2]

/-- Homeomorphism between `MobiusBand` and its pinched sub-band
`Quotient.mk Surface.mobiusSetoid '' mobPinchPairSet δ`. -/
noncomputable def pinchMobHomeo {δ : Circle → ℝ}
    (hδ_cont : Continuous δ) (hδ_bd : ∀ z, 0 ≤ δ z ∧ δ z ≤ 1 / 4) :
    MobiusBand ≃ₜ ↥(Quotient.mk Surface.mobiusSetoid '' mobPinchPairSet δ) := by
  let f_aux : unitInterval × unitInterval → MobiusBand :=
    fun p => Quotient.mk Surface.mobiusSetoid (pinchMobPair δ p)
  have hf_aux_cont : Continuous f_aux := by
    unfold f_aux pinchMobPair
    have := continuous_circleTop
    have := continuous_circleBot
    exact continuous_quotient_mk'.comp (by fun_prop)
  have hf_rel : ∀ p q : unitInterval × unitInterval,
      Surface.mobiusSetoid p q → f_aux p = f_aux q := by
    have hstep : ∀ p q : unitInterval × unitInterval,
        p.1 = 0 → q.1 = 1 → q.2 = unitInterval.symm p.2 → f_aux p = f_aux q := by
      intro p q hp1 hq1 hq2
      apply Quotient.sound
      refine Relation.EqvGen.rel _ _ ⟨hp1, hq1, ?_⟩
      apply Subtype.ext
      change ((pinchMobPair δ q).2 : ℝ) = 1 - ((pinchMobPair δ p).2 : ℝ)
      rw [pinchMobPair_snd_coe hδ_bd, pinchMobPair_snd_coe hδ_bd,
        hp1, hq1, hq2, circleTop_zero, circleBot_zero, circleTop_one, circleBot_one,
        unitInterval.coe_symm_eq]
      ring
    intro p q h
    rcases mobius_rel h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rfl
    · exact hstep p q h1 h2 h3
    · exact (hstep q p h1 h2 h3).symm
  let f_mob : MobiusBand → MobiusBand := Quotient.lift f_aux hf_rel
  have hf_mob_cont : Continuous f_mob := Continuous.quotient_lift hf_aux_cont _
  have hf_mob_mem : ∀ y : MobiusBand,
      f_mob y ∈ Quotient.mk Surface.mobiusSetoid '' mobPinchPairSet δ := by
    intro y
    obtain ⟨p, rfl⟩ := Quotient.exists_rep y
    exact ⟨pinchMobPair δ p, pinchMobPair_mem hδ_bd p, rfl⟩
  let f : MobiusBand → ↥(Quotient.mk Surface.mobiusSetoid '' mobPinchPairSet δ) :=
    fun y => ⟨f_mob y, hf_mob_mem y⟩
  have hf_cont : Continuous f := Continuous.subtype_mk hf_mob_cont _
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro y₁ y₂ heq
      obtain ⟨p, rfl⟩ := Quotient.exists_rep y₁
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y₂
      have h_eq : f_aux p = f_aux q := congrArg Subtype.val heq
      apply Quotient.sound
      rcases mobius_rel (Quotient.exact h_eq) with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hpq := Prod.ext_iff.mp h
        have hu : p.1 = q.1 := hpq.1
        have hv_eq : ((pinchMobPair δ p).2 : ℝ) = ((pinchMobPair δ q).2 : ℝ) :=
          congrArg Subtype.val hpq.2
        rw [pinchMobPair_snd_coe hδ_bd, pinchMobPair_snd_coe hδ_bd, ← hu] at hv_eq
        have hpos : 0 < 1 - δ (circleTop p.1) - δ (circleBot p.1) := by
          linarith [(hδ_bd (circleTop p.1)).2, (hδ_bd (circleBot p.1)).2]
        have hv : p.2 = q.2 := Subtype.ext (by nlinarith)
        rw [Prod.ext hu hv]
      · change p.1 = 0 at h1
        change q.1 = 1 at h2
        refine Relation.EqvGen.rel _ _ ⟨h1, h2, ?_⟩
        apply Subtype.ext
        simp only [unitInterval.coe_symm_eq]
        have hv_eq : ((pinchMobPair δ q).2 : ℝ) = 1 - ((pinchMobPair δ p).2 : ℝ) := by
          have := congrArg Subtype.val h3
          simpa [unitInterval.coe_symm_eq] using this
        rw [pinchMobPair_snd_coe hδ_bd, pinchMobPair_snd_coe hδ_bd,
          h1, h2, circleTop_zero, circleBot_zero, circleTop_one, circleBot_one] at hv_eq
        have hpos : 0 < 1 - δ 1 - δ (-1) := by
          linarith [(hδ_bd 1).2, (hδ_bd (-1)).2]
        nlinarith
      · change q.1 = 0 at h1
        change p.1 = 1 at h2
        refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨h1, h2, ?_⟩)
        apply Subtype.ext
        simp only [unitInterval.coe_symm_eq]
        have hv_eq : ((pinchMobPair δ p).2 : ℝ) = 1 - ((pinchMobPair δ q).2 : ℝ) := by
          have := congrArg Subtype.val h3
          simpa [unitInterval.coe_symm_eq] using this
        rw [pinchMobPair_snd_coe hδ_bd, pinchMobPair_snd_coe hδ_bd,
          h1, h2, circleTop_zero, circleBot_zero, circleTop_one, circleBot_one] at hv_eq
        have hpos : 0 < 1 - δ 1 - δ (-1) := by
          linarith [(hδ_bd 1).2, (hδ_bd (-1)).2]
        nlinarith
    · rintro ⟨_, ⟨⟨u, w⟩, ⟨hw1, hw2⟩, rfl⟩⟩
      dsimp at hw1 hw2
      have hpos : 0 < 1 - δ (circleTop u) - δ (circleBot u) := by
        linarith [(hδ_bd (circleTop u)).2, (hδ_bd (circleBot u)).2]
      let v_val : ℝ := ((w : ℝ) - δ (circleTop u)) / (1 - δ (circleTop u) - δ (circleBot u))
      have hv_mem : v_val ∈ Icc (0 : ℝ) 1 := by
        dsimp [v_val]
        exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      let v : unitInterval := ⟨v_val, hv_mem⟩
      refine ⟨Quotient.mk Surface.mobiusSetoid (u, v), Subtype.ext ?_⟩
      change Quotient.mk Surface.mobiusSetoid (pinchMobPair δ (u, v)) =
        Quotient.mk Surface.mobiusSetoid (u, w)
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [pinchMobPair_snd_coe hδ_bd]
      change δ (circleTop u) + v_val * (1 - δ (circleTop u) - δ (circleBot u)) = (w : ℝ)
      dsimp [v_val]
      rw [div_mul_cancel₀ _ hpos.ne']
      ring
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

/-- Collar coordinate map on `unitInterval × unitInterval`:
maps `(u, v)` with `v < 1 / 2` to `(v, circleTop u)` and `(u, v)` with `1 / 2 < v` to
`(1 - v, circleBot u)`. -/
noncomputable def collarCoordsAux (p : unitInterval × unitInterval) : ℝ × Circle :=
  if (p.2 : ℝ) < 1 / 2 then
    ((p.2 : ℝ), circleTop p.1)
  else if 1 / 2 < (p.2 : ℝ) then
    (1 - (p.2 : ℝ), circleBot p.1)
  else
    (1 / 2, 1)

theorem collarCoordsAux_rel {p q : unitInterval × unitInterval}
    (h : Surface.mobiusSetoid p q) : collarCoordsAux p = collarCoordsAux q := by
  have hstep : ∀ p q : unitInterval × unitInterval,
      p.1 = 0 → q.1 = 1 → q.2 = unitInterval.symm p.2 → collarCoordsAux p = collarCoordsAux q := by
    intro p q hp1 hq1 hq2
    dsimp [collarCoordsAux]
    have hq2_coe : (q.2 : ℝ) = 1 - (p.2 : ℝ) := by
      rw [hq2, unitInterval.coe_symm_eq]
    rw [hp1, hq1, hq2_coe, circleTop_zero, circleBot_zero, circleTop_one, circleBot_one]
    rcases lt_trichotomy (p.2 : ℝ) (1 / 2) with hlt | heq | hgt
    · have hnot1 : ¬ (1 - (p.2 : ℝ) < 1 / 2) := by linarith
      have hgt1 : 1 / 2 < 1 - (p.2 : ℝ) := by linarith
      simp only [hlt, hnot1, hgt1, ↓reduceIte, sub_sub_cancel]
    · have hnot1 : ¬ ((p.2 : ℝ) < 1 / 2) := by linarith
      have hnot2 : ¬ (1 / 2 < (p.2 : ℝ)) := by linarith
      have hnot3 : ¬ (1 - (p.2 : ℝ) < 1 / 2) := by linarith
      have hnot4 : ¬ (1 / 2 < 1 - (p.2 : ℝ)) := by linarith
      simp only [hnot1, hnot2, hnot3, hnot4, ↓reduceIte]
    · have hnot1 : ¬ ((p.2 : ℝ) < 1 / 2) := by linarith
      have hlt1 : 1 - (p.2 : ℝ) < 1 / 2 := by linarith
      simp only [hnot1, hgt, hlt1, ↓reduceIte]
  rcases mobius_rel h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rfl
  · exact hstep p q h1 h2 h3
  · exact (hstep q p h1 h2 h3).symm

/-- Collar coordinate map on `MobiusBand`. -/
noncomputable def collarCoords : MobiusBand → ℝ × Circle :=
  Quotient.lift collarCoordsAux (fun _ _ h => collarCoordsAux_rel h)

@[simp]
theorem collarCoords_mobBd (z : Circle) : collarCoords (mobBd z) = (0, z) := by
  by_cases hz : 0 ≤ (z : ℂ).im
  · rw [mobBd_of_im_nonneg hz]
    change collarCoordsAux (mobBdTopU z, 0) = (0, z)
    dsimp [collarCoordsAux]
    have hlt : (0 : ℝ) < 1 / 2 := by norm_num
    simp only [hlt, ↓reduceIte, circleTop_mobBdTopU hz]
  · have hz' : (z : ℂ).im ≤ 0 := (lt_of_not_ge hz).le
    rw [mobBd_of_im_nonpos hz']
    change collarCoordsAux (mobBdBotU z, 1) = (0, z)
    dsimp [collarCoordsAux]
    have hnot : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have hgt : (1 / 2 : ℝ) < 1 := by norm_num
    simp only [hnot, hgt, ↓reduceIte, sub_self, circleBot_mobBdBotU hz']

/-- The collar subset of `unitInterval × unitInterval` for `δ : Circle → ℝ`. -/
def mobCollarPairSet (δ : Circle → ℝ) : Set (unitInterval × unitInterval) :=
  {p | (p.2 : ℝ) ≤ δ (circleTop p.1) ∨ 1 - δ (circleBot p.1) ≤ (p.2 : ℝ)}

/-- The cuff subset of `unitInterval × unitInterval` for `δ : Circle → ℝ`. -/
def mobCuffPairSet (δ : Circle → ℝ) : Set (unitInterval × unitInterval) :=
  {p | (p.2 : ℝ) = δ (circleTop p.1) ∨ (p.2 : ℝ) = 1 - δ (circleBot p.1)}

theorem mobCollarPairSet_saturated (δ : Circle → ℝ) {p q : unitInterval × unitInterval}
    (h : Surface.mobiusSetoid p q) (hp : p ∈ mobCollarPairSet δ) :
    q ∈ mobCollarPairSet δ := by
  rcases mobius_rel h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hp
  · rcases hp with hp1 | hp2
    · right
      rw [h2, circleBot_one, h3, unitInterval.coe_symm_eq]
      rw [h1, circleTop_zero] at hp1
      linarith
    · left
      rw [h2, circleTop_one, h3, unitInterval.coe_symm_eq]
      rw [h1, circleBot_zero] at hp2
      linarith
  · have h3' : (q.2 : ℝ) = 1 - (p.2 : ℝ) := by
      have := congrArg Subtype.val h3
      simp only [unitInterval.coe_symm_eq] at this
      linarith
    rcases hp with hp1 | hp2
    · right
      rw [h1, circleBot_zero, h3']
      rw [h2, circleTop_one] at hp1
      linarith
    · left
      rw [h1, circleTop_zero, h3']
      rw [h2, circleBot_one] at hp2
      linarith

theorem mk_mem_image_mobCollarPairSet_iff (δ : Circle → ℝ) (p : unitInterval × unitInterval) :
    Quotient.mk Surface.mobiusSetoid p ∈
      Quotient.mk Surface.mobiusSetoid '' mobCollarPairSet δ ↔ p ∈ mobCollarPairSet δ := by
  constructor
  · rintro ⟨q, hq, heq⟩
    exact mobCollarPairSet_saturated δ (Quotient.exact heq) hq
  · intro hp
    exact ⟨p, hp, rfl⟩

end PaperLib.GraphMinor.GM15
end
