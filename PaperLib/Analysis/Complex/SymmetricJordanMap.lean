/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.UpperHalfPlane
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Topology.ConnectedComponents

/-!
# Conjugation-Symmetric Carathéodory Maps and Plane-Domain Component Splitting

This module develops topological and conformal symmetry properties for planar Jordan domains and
simply connected planar open sets:

1. **Simple connectivity of components of intersections**: any connected component of the
   intersection of two simply connected open sets in `ℂ` is itself simply connected
   (`Complex.isSimplyConnected_connectedComponentIn_inter`).
2. **Conjugation invariance of Jordan domains**: the image of a Jordan domain under complex
   conjugation is a Jordan domain (`Complex.isJordanDomain_conj`).
3. **Symmetric upper-half-plane Carathéodory map**: every conjugation-symmetric Jordan domain
   `V ⊆ ℂ` with distinct real frontier points `a, b` admits a Carathéodory map `G` from the closed
   upper half-plane onto `closure V \ {(a : ℂ)}` satisfying `G 0 = (b : ℂ)`, `G(∞) = (a : ℂ)`,
   anti-symmetry `G (-conj z) = conj (G z)` across the imaginary axis, and mapping `i ℝ₊`
   bijectively onto `V ∩ ℝ`, whence `V ∩ ℝ` is connected
   (`Complex.exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain`).
4. **Real-slice and component-interval identification**: for any conjugation-symmetric Jordan domain
   `V`, `{x : ℝ | (x : ℂ) ∈ V}` is connected
   (`Complex.isConnected_inter_real_of_isJordanDomain_conj_symm`)
   and equals the open interval `(a, b)` determined by its two real frontier points `a < b`
   (`Complex.inter_real_eq_Ioo_of_isJordanDomain_conj_symm`), identifying `{x : ℝ | (x : ℂ) ∈ V}`
   with any connected component `L` of `{x : ℝ | (x : ℂ) ∈ Ω}` contained in `V ∩ ℝ` for `V ⊆ Ω`
   (`Complex.inter_real_eq_of_isJordanDomain_conj_symm`).
5. **Non-vacuity witnesses**: explicit verification on `Metric.ball (0 : ℂ) 1` (`a = -1`, `b = 1`),
   the conjugated disc `Metric.ball Complex.I 1`, and overlapping discs `Metric.ball (0 : ℂ) 2` and
   `Metric.ball (1 : ℂ) 2`.

## Main declarations

* `Complex.isSimplyConnected_connectedComponentIn_inter`
* `Complex.isJordanDomain_conj`
* `Complex.exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain`
* `Complex.frontier_inter_real_eq_pair_of_isJordanDomain_conj_symm`
* `Complex.inter_real_eq_Ioo_of_isJordanDomain_conj_symm`
* `Complex.isConnected_inter_real_of_isJordanDomain_conj_symm`
* `Complex.inter_real_eq_of_isJordanDomain_conj_symm`
* `Complex.isSimplyConnected_connectedComponentIn_inter_ball_witness`
* `Complex.isJordanDomain_conj_ball_witness`
* `Complex.exists_symmetric_upperHalfPlane_bijOn_unitBall_witness`

## References

* Paata Ivanisvili, *The Hayman--Wu constant is $π^2$*, arXiv:2608.12844 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Bornology Filter Metric Set Topology

/-! ### Components of intersections of simply connected plane domains -/

/-- Any connected component of the intersection of two simply connected open subsets of `ℂ` is
simply connected. -/
theorem isSimplyConnected_connectedComponentIn_inter {Ω₁ Ω₂ : Set ℂ} {x₀ : ℂ}
    (hΩ₁o : IsOpen Ω₁) (hΩ₁sc : IsSimplyConnected Ω₁)
    (hΩ₂o : IsOpen Ω₂) (hΩ₂sc : IsSimplyConnected Ω₂) (hx₀ : x₀ ∈ Ω₁ ∩ Ω₂) :
    IsSimplyConnected (connectedComponentIn (Ω₁ ∩ Ω₂) x₀) := by
  let V : Set ℂ := connectedComponentIn (Ω₁ ∩ Ω₂) x₀
  have hVo : IsOpen V := (hΩ₁o.inter hΩ₂o).connectedComponentIn
  have hVc : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx₀
  refine TauCeti.isSimplyConnected_of_filledHull_subset hVo hVc fun z hz => ?_
  by_contra hzV
  have hV1 : V ⊆ Ω₁ := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hV2 : V ⊆ Ω₂ := (connectedComponentIn_subset _ _).trans inter_subset_right
  have hzΩ₁ : z ∈ Ω₁ := hΩ₁sc.filledHull_subset hΩ₁o (TauCeti.filledHull_mono hV1 hz)
  have hzΩ₂ : z ∈ Ω₂ := hΩ₂sc.filledHull_subset hΩ₂o (TauCeti.filledHull_mono hV2 hz)
  let C : Set ℂ := connectedComponentIn (Ω₁ ∩ Ω₂) z
  let K : Set ℂ := connectedComponentIn Vᶜ z
  have hCV_compl : C ⊆ Vᶜ := fun y hyC hyV => by
    have hCV : C = V := (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyV).symm
    exact hzV (by change z ∈ V; rw [← hCV]; exact mem_connectedComponentIn ⟨hzΩ₁, hzΩ₂⟩)
  have hCK : C ⊆ K := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hzΩ₁, hzΩ₂⟩) hCV_compl
  have hK_bdd : IsBounded K := TauCeti.mem_filledHull_iff.mp hz
  have hCne : C.Nonempty := ⟨z, mem_connectedComponentIn ⟨hzΩ₁, hzΩ₂⟩⟩
  have hC_ne_univ : C ≠ univ := fun hCu =>
    hCV_compl (hCu ▸ mem_univ x₀) (mem_connectedComponentIn hx₀)
  have hfr_ne : (frontier C).Nonempty := by
    by_contra hfr
    rcases frontier_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp hfr) with hC0 | hC1
    · exact hCne.ne_empty hC0
    · exact hC_ne_univ hC1
  obtain ⟨w, hwfr⟩ := hfr_ne
  have hwK : w ∈ K := by
    change w ∈ connectedComponentIn Vᶜ z
    rw [← (hVo.isClosed_compl.connectedComponentIn (x := z)).closure_eq]
    exact closure_mono hCK hwfr.1
  have hw_in : ∀ {Ω : Set ℂ}, IsOpen Ω → IsSimplyConnected Ω → V ⊆ Ω → w ∈ Ω := by
    intro Ω hΩo hΩsc hVΩ
    refine hΩsc.filledHull_subset hΩo (TauCeti.mem_filledHull_iff.mpr (hK_bdd.subset ?_))
    change connectedComponentIn Ωᶜ w ⊆ connectedComponentIn Vᶜ z
    rw [connectedComponentIn_eq hwK]
    exact connectedComponentIn_mono w (compl_subset_compl.mpr hVΩ)
  exact TauCeti.frontier_connectedComponentIn_subset_compl (hΩ₁o.inter hΩ₂o) z hwfr
    ⟨hw_in hΩ₁o hΩ₁sc hV1, hw_in hΩ₂o hΩ₂sc hV2⟩

/-! ### Conjugation invariance of Jordan domains -/

/-- The image of a Jordan domain in `ℂ` under complex conjugation is a Jordan domain. -/
theorem isJordanDomain_conj {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω) :
    TauCeti.IsJordanDomain (starRingEnd ℂ '' Ω) := by
  let e : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  have he_eq : (e '' Ω) = starRingEnd ℂ '' Ω := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← he_eq]
    exact e.isOpen_image.mpr hΩ.isOpen
  · rw [← he_eq]
    exact hΩ.isConnected.image e e.continuous.continuousOn
  · obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : ℂ)
    refine (isBounded_closedBall : IsBounded (closedBall (0 : ℂ) R)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa [mem_closedBall_zero_iff, Complex.norm_conj] using mem_closedBall_zero_iff.mp (hR hz)
  · rw [← he_eq, ← e.image_frontier]
    exact hΩ.isJordanCurve_frontier.image_homeomorph e

/-! ### Symmetric upper-half-plane Carathéodory maps -/

/-- Auxiliary real-part shift preserving the upper half-plane, closed upper half-plane, and real
axis. -/
private lemma bijOn_add_ofReal (x₀ : ℝ) :
    BijOn (fun z : ℂ => z + (x₀ : ℂ)) UpperHalfPlane.upperHalfPlaneSet
        UpperHalfPlane.upperHalfPlaneSet ∧
      BijOn (fun z : ℂ => z + (x₀ : ℂ)) {z : ℂ | 0 ≤ z.im} {z : ℂ | 0 ≤ z.im} ∧
      BijOn (fun z : ℂ => z + (x₀ : ℂ)) {z : ℂ | z.im = 0} {z : ℂ | z.im = 0} := by
  have him (z : ℂ) : (z + (x₀ : ℂ)).im = z.im := by simp
  refine ⟨⟨fun z hz => by simpa [UpperHalfPlane.upperHalfPlaneSet] using hz,
      (add_left_injective _).injOn, fun w hw => ⟨w - (x₀ : ℂ), by
        simpa [UpperHalfPlane.upperHalfPlaneSet] using hw, sub_add_cancel _ _⟩⟩,
    ⟨fun z hz => by simpa [him] using hz,
      (add_left_injective _).injOn, fun w hw => ⟨w - (x₀ : ℂ), by simpa using hw,
        sub_add_cancel _ _⟩⟩,
    ⟨fun z hz => by simpa [him] using hz,
      (add_left_injective _).injOn, fun w hw => ⟨w - (x₀ : ℂ), by simpa using hw,
        sub_add_cancel _ _⟩⟩⟩

/-- Auxiliary anti-conjugation reflection `z ↦ -conj z` preserving the upper half-plane, closed
upper half-plane, and real axis. -/
private lemma bijOn_neg_conj :
    BijOn (fun z : ℂ => -(starRingEnd ℂ z)) UpperHalfPlane.upperHalfPlaneSet
        UpperHalfPlane.upperHalfPlaneSet ∧
      BijOn (fun z : ℂ => -(starRingEnd ℂ z)) {z : ℂ | 0 ≤ z.im} {z : ℂ | 0 ≤ z.im} ∧
      BijOn (fun z : ℂ => -(starRingEnd ℂ z)) {z : ℂ | z.im = 0} {z : ℂ | z.im = 0} := by
  have hinv : Function.Involutive (fun z : ℂ => -(starRingEnd ℂ z)) := fun z => by simp
  have him (z : ℂ) : (-(starRingEnd ℂ z)).im = z.im := by simp
  refine ⟨⟨fun z hz => by simpa [UpperHalfPlane.upperHalfPlaneSet] using hz,
      hinv.injective.injOn, fun w hw => ⟨-(starRingEnd ℂ w), by
        simpa [UpperHalfPlane.upperHalfPlaneSet] using hw, hinv w⟩⟩,
    ⟨fun z hz => by simpa [him] using hz,
      hinv.injective.injOn, fun w hw => ⟨-(starRingEnd ℂ w), by simpa using hw, hinv w⟩⟩,
    ⟨fun z hz => by simpa [him] using hz,
      hinv.injective.injOn, fun w hw => ⟨-(starRingEnd ℂ w), by simpa using hw, hinv w⟩⟩⟩

/-- Auxiliary conjugation bijection on a conjugation-invariant Jordan domain, its closure minus a
real boundary point, and its frontier minus a real boundary point. -/
private lemma bijOn_conj_symm {V : Set ℂ} (hVs : MapsTo (starRingEnd ℂ) V V) (a : ℝ) :
    BijOn (starRingEnd ℂ) V V ∧
      BijOn (starRingEnd ℂ) (closure V \ {(a : ℂ)}) (closure V \ {(a : ℂ)}) ∧
      BijOn (starRingEnd ℂ) (frontier V \ {(a : ℂ)}) (frontier V \ {(a : ℂ)}) := by
  have hinv : Function.Involutive (starRingEnd ℂ) := starRingEnd_self_apply
  let e : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  have he_V : e '' V = V := Subset.antisymm (fun _ ⟨w, hw, hw'⟩ => hw' ▸ hVs hw)
    fun w hw => ⟨starRingEnd ℂ w, hVs hw, hinv w⟩
  have hcl_maps : MapsTo (starRingEnd ℂ) (closure V) (closure V) := fun z hz => by
    have he : e '' closure V = closure V := (e.image_closure V).trans (congrArg closure he_V)
    exact he ▸ mem_image_of_mem e hz
  have hfr_maps : MapsTo (starRingEnd ℂ) (frontier V) (frontier V) := fun z hz => by
    have he : e '' frontier V = frontier V := (e.image_frontier V).trans (congrArg frontier he_V)
    exact he ▸ mem_image_of_mem e hz
  have ha_fix : starRingEnd ℂ (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  have mk_bij {S : Set ℂ} (hS : MapsTo (starRingEnd ℂ) S S) : BijOn (starRingEnd ℂ) S S :=
    ⟨hS, hinv.injective.injOn, fun w hw => ⟨starRingEnd ℂ w, hS hw, hinv w⟩⟩
  refine ⟨mk_bij hVs, mk_bij fun z hz => ⟨hcl_maps hz.1, fun h => hz.2 ?_⟩,
      mk_bij fun z hz => ⟨hfr_maps hz.1, fun h => hz.2 ?_⟩⟩ <;>
    · rw [mem_singleton_iff] at h ⊢
      exact hinv.injective (h.trans ha_fix.symm)

/-- Algebraic reduction of a disc automorphism fixing `1` and `-1` in Cayley coordinates:
if `u * ((w - c) / (1 - conj c * w))` fixes `1` and `-1`, then `u = 1`, `c.im = 0`, and in
upper-half-plane coordinates the automorphism is positive real scaling
`z ↦ ((1 - c.re) / (1 + c.re)) * z`. -/
private lemma discAuto_cayley_eq_smul_of_fix_pm_one {u : Circle} {c : Complex.UnitDisc}
    (h1 : (u : ℂ) * (((1 : ℂ) - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * 1)) = 1)
    (hm1 : (u : ℂ) * (((-1 : ℂ) - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * (-1))) = -1) :
    let r : ℝ := (c : ℂ).re
    (u : ℂ) = 1 ∧ (c : ℂ) = (r : ℂ) ∧ 0 < (1 - r) / (1 + r) ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        let w : ℂ := (z - I) / (z + I)
        I * (1 + (u : ℂ) * ((w - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * w))) /
            (1 - (u : ℂ) * ((w - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * w))) =
          (((1 - r) / (1 + r) : ℝ) : ℂ) * z := by
  have hc_lt : ‖(c : ℂ)‖ < 1 := c.norm_lt_one
  have hd1 : 1 - starRingEnd ℂ (c : ℂ) ≠ 0 := by
    intro h
    have hnorm : ‖starRingEnd ℂ (c : ℂ)‖ = 1 := by
      simpa using congrArg norm (sub_eq_zero.mp h).symm
    rw [Complex.norm_conj] at hnorm
    linarith
  have hdm1 : 1 + starRingEnd ℂ (c : ℂ) ≠ 0 := by
    intro h
    have hnorm : ‖starRingEnd ℂ (c : ℂ)‖ = 1 := by
      have : starRingEnd ℂ (c : ℂ) = -1 := eq_neg_of_add_eq_zero_right h
      simp [this]
    rw [Complex.norm_conj] at hnorm
    linarith
  have heq1 : (u : ℂ) * (1 - (c : ℂ)) = 1 - starRingEnd ℂ (c : ℂ) := by
    rw [mul_div_assoc', mul_one, div_eq_one_iff_eq hd1] at h1
    exact h1
  have heqm1 : (u : ℂ) * (1 + (c : ℂ)) = 1 + starRingEnd ℂ (c : ℂ) := by
    have hm1' : (u : ℂ) * ((-1 - (c : ℂ)) / (1 + starRingEnd ℂ (c : ℂ))) = -1 := by
      simpa [sub_eq_add_neg, mul_neg] using hm1
    rw [mul_div_assoc', div_eq_iff hdm1] at hm1'
    linear_combination -hm1'
  have hu : (u : ℂ) = 1 := by
    have h2 : (2 : ℂ) * (u : ℂ) = 2 * 1 := by linear_combination heq1 + heqm1
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2
  have hc_conj : starRingEnd ℂ (c : ℂ) = (c : ℂ) := by
    have hsum : 1 + (c : ℂ) = 1 + starRingEnd ℂ (c : ℂ) := by simpa [hu] using heqm1
    exact (add_left_cancel hsum).symm
  have hc_im : (c : ℂ).im = 0 := Complex.conj_eq_iff_im.mp hc_conj
  set r : ℝ := (c : ℂ).re
  have hc_real : (c : ℂ) = (r : ℂ) := Complex.ext rfl (by simpa using hc_im)
  have hr_abs : |r| < 1 := by
    have : ‖(r : ℂ)‖ < 1 := hc_real ▸ hc_lt
    simpa [Complex.norm_real, Real.norm_eq_abs] using this
  have hr1 : 0 < 1 - r := by linarith [(abs_lt.mp hr_abs).2]
  have hr2 : 0 < 1 + r := by linarith [(abs_lt.mp hr_abs).1]
  refine ⟨hu, hc_real, div_pos hr1 hr2, fun z hz => ?_⟩
  have hzu : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
  set w : ℂ := (z - I) / (z + I)
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp
    (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz)
  have hden : 1 - (r : ℂ) * w ≠ 0 := by
    intro h
    have hnorm : ‖(r : ℂ) * w‖ = 1 := by simpa using congrArg norm (sub_eq_zero.mp h).symm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
    nlinarith [hr_abs, hw_lt, norm_nonneg w]
  have hw1 : 1 - w ≠ 0 := by
    intro h
    have hw_eq : w = 1 := (sub_eq_zero.mp h).symm
    rw [hw_eq, norm_one] at hw_lt
    exact lt_irrefl _ hw_lt
  have hr2c : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast hr2.ne'
  have hnum1 : 1 + (w - (r : ℂ)) / (1 - (r : ℂ) * w) =
      (1 - (r : ℂ)) * (1 + w) / (1 - (r : ℂ) * w) := by
    rw [one_add_div hden]
    ring
  have hden1 : 1 - (w - (r : ℂ)) / (1 - (r : ℂ) * w) =
      (1 + (r : ℂ)) * (1 - w) / (1 - (r : ℂ) * w) := by
    rw [one_sub_div hden]
    ring
  have hK : I * (1 + w) / (1 - w) = z := TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hzu
  dsimp only
  rw [hu, hc_real, Complex.conj_ofReal]
  simp only [one_mul]
  rw [hnum1, hden1, ← hK]
  push_cast
  field_simp [hden, hw1, hr2c]

/-- **Symmetric upper-half-plane Carathéodory map.** Given a conjugation-symmetric Jordan domain
`V ⊆ ℂ` and two distinct real frontier points `a ≠ b` of `V`, there exists a map `G : ℂ → ℂ`
continuous on `{0 ≤ z.im}`, holomorphic on `ℍ`, mapping `ℍ` bijectively onto `V`, `{0 ≤ z.im}`
bijectively onto `closure V \ {(a : ℂ)}`, and `ℝ` bijectively onto `frontier V \ {(a : ℂ)}`,
with `G 0 = (b : ℂ)`, `G(z) → (a : ℂ)` at infinity along `{0 ≤ z.im}`, satisfying the reflection
symmetry `G (-conj z) = conj (G z)` on `{0 ≤ z.im}`, and mapping the positive imaginary ray `i ℝ₊`
onto `V ∩ ℝ`. Consequently `{x : ℝ | (x : ℂ) ∈ V}` is connected. -/
theorem exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain {V : Set ℂ}
    (hV : TauCeti.IsJordanDomain V) (hVs : MapsTo (starRingEnd ℂ) V V)
    {a b : ℝ} (hab : a ≠ b) (ha : (a : ℂ) ∈ frontier V) (hb : (b : ℂ) ∈ frontier V) :
    ∃ G : ℂ → ℂ,
      ContinuousOn G {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet ∧
      BijOn G UpperHalfPlane.upperHalfPlaneSet V ∧
      BijOn G {z : ℂ | 0 ≤ z.im} (closure V \ {(a : ℂ)}) ∧
      BijOn G {z : ℂ | z.im = 0} (frontier V \ {(a : ℂ)}) ∧
      G 0 = (b : ℂ) ∧
      Tendsto G (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (a : ℂ)) ∧
      (∀ z : ℂ, 0 ≤ z.im → G (-(starRingEnd ℂ z)) = starRingEnd ℂ (G z)) ∧
      G '' ((fun y : ℝ => (y : ℂ) * I) '' Ioi 0) = {z ∈ V | z.im = 0} ∧
      IsConnected {x : ℝ | (x : ℂ) ∈ V} := by
  -- Step 1: Carathéodory map sending `∞` to `a`, shifted by a real translation so `G 0 = b`.
  obtain ⟨G₀, hG₀c, hG₀d, hG₀H, hG₀cl, hG₀R, hG₀lim⟩ :=
    TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier
      hV.isOpen hV.isConnected hV.isBounded hV.isJordanCurve_frontier ha
  have hba : (b : ℂ) ∈ frontier V \ {(a : ℂ)} :=
    ⟨hb, fun h => hab (Complex.ofReal_injective (mem_singleton_iff.mp h).symm)⟩
  obtain ⟨w₀, hw₀_im, hw₀_eq⟩ := hG₀R.surjOn hba
  set x₀ : ℝ := w₀.re
  have hw₀_re : (x₀ : ℂ) = w₀ := Complex.ext rfl (mem_ofPred_eq ▸ hw₀_im).symm
  let G : ℂ → ℂ := fun z => G₀ (z + (x₀ : ℂ))
  obtain ⟨hshH, hshcl, hshR⟩ := bijOn_add_ofReal x₀
  have hGc : ContinuousOn G {z : ℂ | 0 ≤ z.im} :=
    hG₀c.comp (continuousOn_id.add continuousOn_const) hshcl.mapsTo
  have hGd : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet :=
    hG₀d.comp (differentiableOn_id.add (differentiableOn_const _)) hshH.mapsTo
  have hGH : BijOn G UpperHalfPlane.upperHalfPlaneSet V := hG₀H.comp hshH
  have hGcl : BijOn G {z : ℂ | 0 ≤ z.im} (closure V \ {(a : ℂ)}) := hG₀cl.comp hshcl
  have hGR : BijOn G {z : ℂ | z.im = 0} (frontier V \ {(a : ℂ)}) := hG₀R.comp hshR
  have hG0 : G 0 = (b : ℂ) := by
    simp only [G, zero_add, hw₀_re, hw₀_eq]
  have hGlim : Tendsto G (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (a : ℂ)) := by
    refine hG₀lim.comp (tendsto_inf.mpr ⟨?_, ?_⟩)
    · exact (tendsto_add_const_cobounded (x₀ : ℂ)).mono_left inf_le_left
    · exact tendsto_principal.mpr (eventually_inf_principal.mpr
        (Eventually.of_forall fun z hz => hshcl.mapsTo hz))
  -- Step 2: Reflected map `H z := conj (G (-conj z))` with matching boundary and limit data.
  let H : ℂ → ℂ := fun z => starRingEnd ℂ (G (-(starRingEnd ℂ z)))
  obtain ⟨hrH, hrcl, _⟩ := bijOn_neg_conj
  obtain ⟨hcV, _, _⟩ := bijOn_conj_symm hVs a
  have hHc : ContinuousOn H {z : ℂ | 0 ≤ z.im} :=
    Complex.continuous_conj.continuousOn.comp
      (hGc.comp (Complex.continuous_conj.neg.continuousOn) hrcl.mapsTo) (mapsTo_univ _ _)
  have hHd : DifferentiableOn ℂ H UpperHalfPlane.upperHalfPlaneSet := by
    have hconjG : DifferentiableOn ℂ (fun w => starRingEnd ℂ (G (starRingEnd ℂ w)))
        (starRingEnd ℂ '' UpperHalfPlane.upperHalfPlaneSet) :=
      TauCeti.differentiableOn_conj_conj hGd
    have hneg_maps : MapsTo (fun z : ℂ => -z) UpperHalfPlane.upperHalfPlaneSet
        (starRingEnd ℂ '' UpperHalfPlane.upperHalfPlaneSet) := fun z hz =>
      ⟨-(starRingEnd ℂ z), hrH.mapsTo hz, by simp⟩
    have hcomp := hconjG.comp differentiable_neg.differentiableOn hneg_maps
    refine hcomp.congr fun z _ => ?_
    simp [H, Function.comp_apply]
  have hHH : BijOn H UpperHalfPlane.upperHalfPlaneSet V := hcV.comp (hGH.comp hrH)
  have hH0 : H 0 = (b : ℂ) := by simp [H, hG0]
  have hHlim : Tendsto H (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (a : ℂ)) := by
    have hcob : Tendsto (fun z : ℂ => -(starRingEnd ℂ z))
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
      refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (eventually_inf_principal.mpr
        (Eventually.of_forall fun z hz => hrcl.mapsTo hz))⟩
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
    have hc_tend : Tendsto (starRingEnd ℂ) (𝓝 (a : ℂ)) (𝓝 (a : ℂ)) := by
      simpa using Complex.continuous_conj.tendsto (a : ℂ)
    exact hc_tend.comp (hGlim.comp hcob)
  -- Step 3: Transport to `ball 0 1` via Cayley coordinates and extract the disc automorphism `M`.
  let C : ℂ → ℂ := fun z => (z - I) / (z + I)
  let K : ℂ → ℂ := fun w => I * (1 + w) / (1 - w)
  have hC_bij : BijOn C UpperHalfPlane.upperHalfPlaneSet (ball (0 : ℂ) 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
  have hC_diff : DifferentiableOn ℂ C UpperHalfPlane.upperHalfPlaneSet :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono
      (ofPred_subset_ofPred.mpr fun _ => le_of_lt)
  have hGinv_diff : DifferentiableOn ℂ (Function.invFunOn G UpperHalfPlane.upperHalfPlaneSet) V :=
    (DifferentiableOn.invFunOn hGd UpperHalfPlane.isOpen_upperHalfPlaneSet hGH.injOn).mono
      hGH.surjOn
  have hHinv_diff : DifferentiableOn ℂ (Function.invFunOn H UpperHalfPlane.upperHalfPlaneSet) V :=
    (DifferentiableOn.invFunOn hHd UpperHalfPlane.isOpen_upperHalfPlaneSet hHH.injOn).mono
      hHH.surjOn
  have hGinv_bij : BijOn (Function.invFunOn G UpperHalfPlane.upperHalfPlaneSet) V
      UpperHalfPlane.upperHalfPlaneSet :=
    hGH.symm ⟨hGH.surjOn.rightInvOn_invFunOn, hGH.injOn.leftInvOn_invFunOn⟩
  have hHinv_bij : BijOn (Function.invFunOn H UpperHalfPlane.upperHalfPlaneSet) V
      UpperHalfPlane.upperHalfPlaneSet :=
    hHH.symm ⟨hHH.surjOn.rightInvOn_invFunOn, hHH.injOn.leftInvOn_invFunOn⟩
  have hf_bij : BijOn (C ∘ Function.invFunOn H UpperHalfPlane.upperHalfPlaneSet) V
      (ball (0 : ℂ) 1) := hC_bij.comp hHinv_bij
  have hg_bij : BijOn (C ∘ Function.invFunOn G UpperHalfPlane.upperHalfPlaneSet) V
      (ball (0 : ℂ) 1) := hC_bij.comp hGinv_bij
  obtain ⟨u, c, hM_eqOn⟩ := TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp
    hV.isOpen (hC_diff.comp hHinv_diff hHinv_bij.mapsTo)
    (hC_diff.comp hGinv_diff hGinv_bij.mapsTo) hf_bij.injOn hg_bij.injOn
    hf_bij.image_eq hg_bij.image_eq
  let M : ℂ → ℂ := fun w =>
    (u : ℂ) * ((w - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * w))
  have hM_maps : MapsTo M (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_of_forall_unitDisc_coe_eq
      (e := TauCeti.unitDiscStandardAutomorphismEquiv u c)
      fun z => TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply u c z
  have hHM_eq : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, H z = G (K (M (C z))) := by
    intro z hz
    have hHzV : H z ∈ V := hHH.mapsTo hz
    have hM_eq := hM_eqOn hHzV
    simp only [Function.comp_apply, hHH.injOn.leftInvOn_invFunOn hz] at hM_eq
    have hMC_mem : M (C z) ∈ ball (0 : ℂ) 1 := hM_maps (hC_bij.mapsTo hz)
    have hK_mem : K (M (C z)) ∈ UpperHalfPlane.upperHalfPlaneSet :=
      TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hMC_mem
    have hGinv_mem : Function.invFunOn G UpperHalfPlane.upperHalfPlaneSet (H z) ∈
        UpperHalfPlane.upperHalfPlaneSet := hGinv_bij.mapsTo hHzV
    have hK_eq : Function.invFunOn G UpperHalfPlane.upperHalfPlaneSet (H z) = K (M (C z)) := by
      have h1 := TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hGinv_mem))
      change K (C (Function.invFunOn G UpperHalfPlane.upperHalfPlaneSet (H z))) = _ at h1
      rw [← h1, hM_eq]
    calc H z = G (Function.invFunOn G UpperHalfPlane.upperHalfPlaneSet (H z)) :=
          (hGH.surjOn.rightInvOn_invFunOn hHzV).symm
      _ = G (K (M (C z))) := congrArg G hK_eq
  -- Step 4: Identify `M (-1) = -1` and `M 1 = 1` via imaginary-axis limits (`t → 0⁺`, `t → +∞`).
  have hM_contAt : ∀ {w₀ : ℂ}, ‖w₀‖ ≤ 1 → ContinuousAt M w₀ := fun {w₀} hw₀ => by
    have hden : 1 - starRingEnd ℂ (c : ℂ) * w₀ ≠ 0 := by
      intro h
      have hnorm : ‖starRingEnd ℂ (c : ℂ) * w₀‖ = 1 := by
        simpa using congrArg norm (sub_eq_zero.mp h).symm
      rw [norm_mul, Complex.norm_conj] at hnorm
      have hle : ‖(c : ℂ)‖ * ‖w₀‖ ≤ ‖(c : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left hw₀ (norm_nonneg _)
      linarith [c.norm_lt_one]
    exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden)
  have hray_mem : ∀ {t : ℝ}, 0 < t → (t : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet :=
    fun {t} ht => by simpa [UpperHalfPlane.upperHalfPlaneSet] using ht
  have hM_neg_one : M (-1) = -1 := by
    have hray0 : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] (0 : ℝ))
        (𝓝[{z : ℂ | 0 ≤ z.im}] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => (t : ℂ) * I) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht => by simpa using (le_of_lt ht)
    have hH0_lim : Tendsto (fun t : ℝ => H ((t : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 (b : ℂ)) :=
      hH0 ▸ (hHc 0 (by simp)).tendsto.comp hray0
    have hC0_lim : Tendsto (fun t : ℝ => C ((t : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      have hcC : ContinuousAt C 0 := by
        simpa [C] using TauCeti.continuousAt_sub_I_div_add_I 0
      have hC0 : C 0 = -1 := by simp [C]
      rw [← hC0]
      exact (hcC.tendsto.comp ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * I).tendsto 0 |>
        fun h => by simpa using h)).mono_left nhdsWithin_le_nhds
    have hMC0_lim : Tendsto (fun t : ℝ => M (C ((t : ℂ) * I))) (𝓝[>] (0 : ℝ)) (𝓝 (M (-1))) :=
      (hM_contAt (by norm_num)).tendsto.comp hC0_lim
    have hMC0_ball : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), M (C ((t : ℂ) * I)) ∈ ball (0 : ℂ) 1 :=
      eventually_nhdsWithin_of_forall fun t ht => hM_maps (hC_bij.mapsTo (hray_mem ht))
    have hMm1_mem : M (-1) ∈ closedBall (0 : ℂ) 1 :=
      isClosed_closedBall.mem_of_tendsto hMC0_lim
        (hMC0_ball.mono fun _ h => ball_subset_closedBall h)
    have hMm1_ne_one : M (-1) ≠ 1 := by
      intro h1
      have hMC_in : Tendsto (fun t : ℝ => M (C ((t : ℂ) * I))) (𝓝[>] (0 : ℝ))
          (𝓝[ball (0 : ℂ) 1] 1) :=
        tendsto_nhdsWithin_iff.mpr ⟨h1 ▸ hMC0_lim, hMC0_ball⟩
      have hK_lim : Tendsto (fun t : ℝ => K (M (C ((t : ℂ) * I)))) (𝓝[>] (0 : ℝ))
          (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) :=
        (TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsWithin_one.mono_right
          (inf_le_inf_left _ (principal_mono.mpr
            (ofPred_subset_ofPred.mpr fun _ => le_of_lt)))).comp hMC_in
      have hGK_lim : Tendsto (fun t : ℝ => G (K (M (C ((t : ℂ) * I))))) (𝓝[>] (0 : ℝ))
          (𝓝 (a : ℂ)) := hGlim.comp hK_lim
      have hGK_eq : (fun t : ℝ => G (K (M (C ((t : ℂ) * I))))) =ᶠ[𝓝[>] (0 : ℝ)]
          fun t : ℝ => H ((t : ℂ) * I) :=
        eventually_nhdsWithin_of_forall fun t ht => (hHM_eq _ (hray_mem ht)).symm
      have hab_eq : (a : ℂ) = (b : ℂ) :=
        tendsto_nhds_unique (hGK_lim.congr' hGK_eq) hH0_lim
      exact hab (Complex.ofReal_injective hab_eq)
    have hMm1_sdiff : M (-1) ∈ closedBall (0 : ℂ) 1 \ {1} := ⟨hMm1_mem, hMm1_ne_one⟩
    have hK_cont : ContinuousAt K (M (-1)) :=
      continuousAt_const.mul (continuousAt_const.add continuousAt_id) |>.div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hMm1_ne_one.symm)
    have hK_im : K (M (-1)) ∈ {z : ℂ | 0 ≤ z.im} :=
      TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hMm1_sdiff
    have hKM_lim : Tendsto (fun t : ℝ => K (M (C ((t : ℂ) * I)))) (𝓝[>] (0 : ℝ))
        (𝓝[{z : ℂ | 0 ≤ z.im}] (K (M (-1)))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hK_cont.tendsto.comp hMC0_lim,
        eventually_nhdsWithin_of_forall fun t ht =>
          le_of_lt (show 0 < (K (M (C ((t : ℂ) * I)))).im from
            TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
              (hM_maps (hC_bij.mapsTo (hray_mem ht))))⟩
    have hGK_eq : (fun t : ℝ => G (K (M (C ((t : ℂ) * I))))) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ => H ((t : ℂ) * I) :=
      eventually_nhdsWithin_of_forall fun t ht => (hHM_eq _ (hray_mem ht)).symm
    have hGK_eq_b : G (K (M (-1))) = (b : ℂ) :=
      tendsto_nhds_unique (((hGc _ hK_im).tendsto.comp hKM_lim).congr' hGK_eq) hH0_lim
    have hKM_zero : K (M (-1)) = 0 := hGcl.injOn hK_im (by simp) (hGK_eq_b.trans hG0.symm)
    have h1m : 1 - M (-1) ≠ 0 := sub_ne_zero.mpr hMm1_ne_one.symm
    have hnum : I * (1 + M (-1)) = 0 := by
      have := congrArg (· * (1 - M (-1))) hKM_zero
      simpa [K, div_mul_cancel₀ _ h1m] using this
    have h1add : 1 + M (-1) = 0 := (mul_eq_zero.mp hnum).resolve_left I_ne_zero
    exact eq_neg_of_add_eq_zero_right h1add
  have hM_one : M 1 = 1 := by
    have hray_inf : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
      refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp (by simpa using
        tendsto_abs_atTop_atTop), tendsto_principal.mpr ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simpa using ht.le
    have hHinf_lim : Tendsto (fun t : ℝ => H ((t : ℂ) * I)) atTop (𝓝 (a : ℂ)) :=
      hHlim.comp hray_inf
    have hCinf_lim : Tendsto (fun t : ℝ => C ((t : ℂ) * I)) atTop (𝓝 1) :=
      TauCeti.tendsto_sub_I_div_add_I_cobounded.comp (hray_inf.mono_right inf_le_left)
    have hMCinf_lim : Tendsto (fun t : ℝ => M (C ((t : ℂ) * I))) atTop (𝓝 (M 1)) :=
      (hM_contAt (by norm_num)).tendsto.comp hCinf_lim
    have hMCinf_ball : ∀ᶠ t : ℝ in atTop, M (C ((t : ℂ) * I)) ∈ ball (0 : ℂ) 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact hM_maps (hC_bij.mapsTo (hray_mem ht))
    have hM1_mem : M 1 ∈ closedBall (0 : ℂ) 1 :=
      isClosed_closedBall.mem_of_tendsto hMCinf_lim
        (hMCinf_ball.mono fun _ h => ball_subset_closedBall h)
    by_contra hM1_ne
    have hM1_sdiff : M 1 ∈ closedBall (0 : ℂ) 1 \ {1} := ⟨hM1_mem, hM1_ne⟩
    have hK_cont : ContinuousAt K (M 1) :=
      continuousAt_const.mul (continuousAt_const.add continuousAt_id) |>.div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr (Ne.symm hM1_ne))
    have hK_im : K (M 1) ∈ {z : ℂ | 0 ≤ z.im} :=
      TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hM1_sdiff
    have hKM_lim : Tendsto (fun t : ℝ => K (M (C ((t : ℂ) * I)))) atTop
        (𝓝[{z : ℂ | 0 ≤ z.im}] (K (M 1))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hK_cont.tendsto.comp hMCinf_lim, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact le_of_lt (show 0 < (K (M (C ((t : ℂ) * I)))).im from
        TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
          (hM_maps (hC_bij.mapsTo (hray_mem ht))))
    have hGK_eq : (fun t : ℝ => G (K (M (C ((t : ℂ) * I))))) =ᶠ[atTop]
        fun t : ℝ => H ((t : ℂ) * I) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hHM_eq _ (hray_mem ht)).symm
    have hGK_eq_a : G (K (M 1)) = (a : ℂ) :=
      tendsto_nhds_unique (((hGc _ hK_im).tendsto.comp hKM_lim).congr' hGK_eq) hHinf_lim
    exact (hGcl.mapsTo hK_im).2 (mem_singleton_iff.mpr hGK_eq_a)
  -- Step 5: `M 1 = 1` and `M (-1) = -1` force `H z = G (lam * z)` on `ℍ` for `lam > 0`.
  obtain ⟨-, -, hlam_pos, hKMC_eq⟩ := discAuto_cayley_eq_smul_of_fix_pm_one hM_one hM_neg_one
  set lam : ℝ := (1 - (c : ℂ).re) / (1 + (c : ℂ).re)
  have hH_scale : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, H z = G ((lam : ℂ) * z) := by
    intro z hz
    rw [hHM_eq z hz]
    exact congrArg G (hKMC_eq z hz)
  -- Step 6: Iterate reflection twice and test injectivity at `z = I` to force `lam = 1`.
  have hlam_mul : ∀ {z : ℂ}, z ∈ UpperHalfPlane.upperHalfPlaneSet →
      (lam : ℂ) * z ∈ UpperHalfPlane.upperHalfPlaneSet := fun {z} hz => by
    change 0 < ((lam : ℂ) * z).im
    simpa [mul_im] using mul_pos hlam_pos hz
  have hGG_id : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      G ((lam : ℂ) * ((lam : ℂ) * z)) = G z := by
    intro z hz
    have h1 : H (-(starRingEnd ℂ z)) = G ((lam : ℂ) * (-(starRingEnd ℂ z))) :=
      hH_scale _ (hrH.mapsTo hz)
    have h2 : H ((lam : ℂ) * z) = G ((lam : ℂ) * ((lam : ℂ) * z)) :=
      hH_scale _ (hlam_mul hz)
    have h3 : (lam : ℂ) * (-(starRingEnd ℂ z)) = -(starRingEnd ℂ ((lam : ℂ) * z)) := by
      simp [Complex.conj_ofReal]
    rw [h3] at h1
    have h1' : starRingEnd ℂ (G z) = starRingEnd ℂ (H ((lam : ℂ) * z)) := by
      simpa [H] using h1
    have h4 : G z = H ((lam : ℂ) * z) := starRingEnd_self_apply (G z) ▸
      starRingEnd_self_apply (H ((lam : ℂ) * z)) ▸ congrArg (starRingEnd ℂ) h1'
    exact (h4.trans h2).symm
  have hI_mem : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [UpperHalfPlane.upperHalfPlaneSet]
  have hlam_sq_eq : (lam : ℂ) * ((lam : ℂ) * I) = I :=
    hGH.injOn (hlam_mul (hlam_mul hI_mem)) hI_mem (hGG_id I hI_mem)
  have hlam_sq : lam * lam = 1 := by
    simpa using congrArg Complex.im hlam_sq_eq
  have hlam_one : lam = 1 := by nlinarith
  have hHG_H : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, H z = G z := by
    intro z hz
    simpa [hlam_one] using hH_scale z hz
  have hHG_cl : ∀ z : ℂ, 0 ≤ z.im → H z = G z := by
    intro z hz
    have hpath : Tendsto (fun t : ℝ => z + (t : ℂ) * I) (𝓝[>] (0 : ℝ))
        (𝓝[{w : ℂ | 0 ≤ w.im}] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => z + (t : ℂ) * I) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht => by
          change 0 ≤ (z + (t : ℂ) * I).im
          simpa using add_nonneg hz (le_of_lt ht)
    have hev : (fun t : ℝ => H (z + (t : ℂ) * I)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ => G (z + (t : ℂ) * I) :=
      eventually_nhdsWithin_of_forall fun t ht =>
        hHG_H _ (by change 0 < (z + (t : ℂ) * I).im; simpa using add_pos_of_nonneg_of_pos hz ht)
    exact tendsto_nhds_unique (((hHc z hz).tendsto.comp hpath).congr' hev)
      ((hGc z hz).tendsto.comp hpath)
  have hG_symm : ∀ z : ℂ, 0 ≤ z.im → G (-(starRingEnd ℂ z)) = starRingEnd ℂ (G z) := by
    intro z hz
    have hstep : starRingEnd ℂ (H z) = starRingEnd ℂ (G z) :=
      congrArg (starRingEnd ℂ) (hHG_cl z hz)
    simpa [H] using hstep
  -- Step 7: Image of `i ℝ₊` is `V ∩ ℝ`, yielding connectedness of `{x : ℝ | (x : ℂ) ∈ V}`.
  have him_ray : G '' ((fun y : ℝ => (y : ℂ) * I) '' Ioi 0) = {z ∈ V | z.im = 0} := by
    ext w
    constructor
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨hGH.mapsTo (hray_mem hy), ?_⟩
      rw [← Complex.conj_eq_iff_im, ← hG_symm _ (by simpa using le_of_lt hy)]
      congr 1
      simp
    · rintro ⟨hwV, hwim⟩
      obtain ⟨z, hz, rfl⟩ := hGH.surjOn hwV
      have hz_eq : -(starRingEnd ℂ z) = z := hGH.injOn (hrH.mapsTo hz) hz <| by
        rw [hG_symm z (le_of_lt hz), Complex.conj_eq_iff_im.mpr hwim]
      have hz_re : z.re = 0 := by
        have := congrArg Complex.re hz_eq
        rw [neg_re, Complex.conj_re] at this
        linarith
      refine ⟨z, ⟨z.im, hz, Complex.ext (by simp [hz_re]) (by simp)⟩, rfl⟩
  have hreal_conn : IsConnected {x : ℝ | (x : ℂ) ∈ V} := by
    have hray_conn : IsConnected ((fun y : ℝ => (y : ℂ) * I) '' Ioi 0) :=
      isConnected_Ioi.image _ (by fun_prop : Continuous fun y : ℝ => (y : ℂ) * I).continuousOn
    have hV_real_conn : IsConnected {z ∈ V | z.im = 0} := by
      rw [← him_ray]
      exact hray_conn.image G (hGc.mono fun z ⟨y, hy, hz⟩ => hz ▸ (by simpa using le_of_lt hy))
    have hre_img : Complex.re '' {z ∈ V | z.im = 0} = {x : ℝ | (x : ℂ) ∈ V} := by
      ext x
      constructor
      · rintro ⟨z, ⟨hzV, hzim⟩, rfl⟩
        have hxz : (z.re : ℂ) = z := Complex.ext rfl hzim.symm
        exact hxz.symm ▸ hzV
      · intro hx
        exact ⟨(x : ℂ), ⟨hx, by simp⟩, by simp⟩
    rw [← hre_img]
    exact hV_real_conn.image Complex.re Complex.continuous_re.continuousOn
  exact ⟨G, hGc, hGd, hGH, hGcl, hGR, hG0, hGlim, hG_symm, him_ray, hreal_conn⟩

/-! ### Real-slice and component-interval identification -/

/-- For a conjugation-symmetric Jordan domain `V` with distinct real frontier points `a ≠ b`,
the real part of `frontier V` consists solely of `{a, b}`. -/
theorem frontier_inter_real_eq_pair_of_isJordanDomain_conj_symm {V : Set ℂ}
    (hV : TauCeti.IsJordanDomain V) (hVs : MapsTo (starRingEnd ℂ) V V)
    {a b : ℝ} (hab : a ≠ b) (ha : (a : ℂ) ∈ frontier V) (hb : (b : ℂ) ∈ frontier V) :
    {x : ℝ | (x : ℂ) ∈ frontier V} = {a, b} := by
  obtain ⟨G, -, -, -, hGcl, hGR, hG0, -, hG_symm, -, -⟩ :=
    exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain hV hVs hab ha hb
  ext c
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hc
    by_cases hca : c = a
    · exact Or.inl hca
    · right
      have hcmem : (c : ℂ) ∈ frontier V \ {(a : ℂ)} :=
        ⟨hc, fun h => hca (Complex.ofReal_injective (mem_singleton_iff.mp h))⟩
      obtain ⟨z, hzim, hGz⟩ := hGR.surjOn hcmem
      have hz_im0 : z.im = 0 := hzim
      have hz_neg : -(starRingEnd ℂ z) = -z := by
        rw [Complex.conj_eq_iff_im.mpr hz_im0]
      have hGneg : G (-z) = G z := by
        rw [← hz_neg, hG_symm z hz_im0.ge, hGz, Complex.conj_ofReal]
      have hz0 : z = 0 := by
        have hnz : -z = z := hGcl.injOn (by simp [hz_im0]) hz_im0.ge hGneg
        have : z + z = 0 := by linear_combination -hnz
        simpa [← two_mul] using this
      rw [hz0, hG0] at hGz
      exact Complex.ofReal_injective hGz.symm
  · rintro (rfl | rfl) <;> assumption

/-- Any open connected set of reals whose real coercion lies in a bounded set `V ⊆ ℂ` equals the
open interval `(sInf S, sSup S)` with `sInf S < sSup S`. -/
private lemma eq_Ioo_sInf_sSup_of_isOpen_isConnected_sub {S : Set ℝ} {V : Set ℂ}
    (hSopen : IsOpen S) (hSconn : IsConnected S) (hVb : IsBounded V)
    (hSV : ∀ x ∈ S, (x : ℂ) ∈ V) :
    S = Set.Ioo (sInf S) (sSup S) ∧ sInf S < sSup S := by
  obtain ⟨R, hR⟩ := hVb.subset_closedBall (0 : ℂ)
  have hSbdd_above : BddAbove S := ⟨R, fun x hx => by
    have := mem_closedBall_zero_iff.mp (hR (hSV x hx))
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact (abs_le.mp this).2⟩
  have hSbdd_below : BddBelow S := ⟨-R, fun x hx => by
    have := mem_closedBall_zero_iff.mp (hR (hSV x hx))
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact (abs_le.mp this).1⟩
  have hS_Ioo : S = Set.Ioo (sInf S) (sSup S) := by
    refine Subset.antisymm (fun x hx => ?_) (hSconn.Ioo_csInf_csSup_subset hSbdd_below hSbdd_above)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSopen x hx
    have hm : x - ε / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have hp : x + ε / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
        abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    exact ⟨lt_of_le_of_lt (csInf_le hSbdd_below hm) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hSbdd_above hp)⟩
  obtain ⟨x₀, hx₀⟩ := hSconn.nonempty
  have hx₀' := hS_Ioo ▸ hx₀
  exact ⟨hS_Ioo, hx₀'.1.trans hx₀'.2⟩

/-- For a conjugation-symmetric Jordan domain `V` with real frontier points `a < b`, the real
slice `{x : ℝ | (x : ℂ) ∈ V}` is the open interval `Set.Ioo a b`. -/
theorem inter_real_eq_Ioo_of_isJordanDomain_conj_symm {V : Set ℂ}
    (hV : TauCeti.IsJordanDomain V) (hVs : MapsTo (starRingEnd ℂ) V V)
    {a b : ℝ} (hab : a < b) (ha : (a : ℂ) ∈ frontier V) (hb : (b : ℂ) ∈ frontier V) :
    {x : ℝ | (x : ℂ) ∈ V} = Set.Ioo a b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hconn⟩ :=
    exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain hV hVs hab.ne ha hb
  let S : Set ℝ := {x : ℝ | (x : ℂ) ∈ V}
  obtain ⟨hS_Ioo, hlt⟩ := eq_Ioo_sInf_sSup_of_isOpen_isConnected_sub (S := S)
    (hV.isOpen.preimage Complex.continuous_ofReal) hconn hV.isBounded fun _ hx => hx
  have hend_fr : ∀ c : ℝ, c ∈ ({sInf S, sSup S} : Set ℝ) → (c : ℂ) ∈ frontier V := by
    intro c hc
    have hc_not : c ∉ S := by
      rw [hS_Ioo]
      rcases hc with rfl | rfl <;> simp
    have hc_cl_S : c ∈ closure S := by
      rw [hS_Ioo, closure_Ioo hlt.ne]
      rcases hc with rfl | rfl
      · exact ⟨le_rfl, hlt.le⟩
      · exact ⟨hlt.le, le_rfl⟩
    have hcl_sub : closure S ⊆ Complex.ofReal ⁻¹' closure V :=
      closure_minimal (fun _ hx => subset_closure hx)
        ((isClosed_closure : IsClosed (closure V)).preimage Complex.continuous_ofReal)
    rw [hV.isOpen.frontier_eq]
    exact ⟨hcl_sub hc_cl_S, hc_not⟩
  have hpair := frontier_inter_real_eq_pair_of_isJordanDomain_conj_symm hV hVs hab.ne ha hb
  have hinf_mem : sInf S = a ∨ sInf S = b := by
    have hmem : sInf S ∈ {x : ℝ | (x : ℂ) ∈ frontier V} := hend_fr (sInf S) (Or.inl rfl)
    rw [hpair] at hmem
    exact hmem
  have hsup_mem : sSup S = a ∨ sSup S = b := by
    have hmem : sSup S ∈ {x : ℝ | (x : ℂ) ∈ frontier V} := hend_fr (sSup S) (Or.inr rfl)
    rw [hpair] at hmem
    exact hmem
  have hinf_eq : sInf S = a := by
    rcases hinf_mem with h | rfl
    · exact h
    · rcases hsup_mem with h | h <;> linarith
  have hsup_eq : sSup S = b := by
    rcases hsup_mem with h | h
    · linarith
    · exact h
  change S = Set.Ioo a b
  rw [hS_Ioo, hinf_eq, hsup_eq]

/-- Any conjugation-symmetric Jordan domain `V` has connected real slice
`{x : ℝ | (x : ℂ) ∈ V}`. -/
theorem isConnected_inter_real_of_isJordanDomain_conj_symm {V : Set ℂ}
    (hV : TauCeti.IsJordanDomain V) (hVs : MapsTo (starRingEnd ℂ) V V) :
    IsConnected {x : ℝ | (x : ℂ) ∈ V} := by
  let S : Set ℝ := {x : ℝ | (x : ℂ) ∈ V}
  have hSne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hV_sub : V ⊆ {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im < 0} := fun z hz => by
      rcases lt_trichotomy z.im 0 with hlt | heq | hgt
      · exact Or.inr hlt
      · have hzr : (z.re : ℂ) = z := Complex.ext rfl heq.symm
        exact absurd (hzr ▸ hz : z.re ∈ S) (h ▸ notMem_empty _)
      · exact Or.inl hgt
    have hdisj : Disjoint {z : ℂ | 0 < z.im} {z : ℂ | z.im < 0} :=
      disjoint_left.mpr fun z (h1 : 0 < z.im) (h2 : z.im < 0) => lt_asymm h1 h2
    obtain ⟨z₀, hz₀⟩ := hV.nonempty
    rcases hV.isConnected.isPreconnected.subset_or_subset
        (isOpen_lt continuous_const Complex.continuous_im)
        (isOpen_lt Complex.continuous_im continuous_const) hdisj hV_sub with hpos | hneg
    · have h1 := hpos hz₀
      have h2 := hpos (hVs hz₀)
      simp only [mem_ofPred_eq, Complex.conj_im] at h1 h2
      linarith
    · have h1 := hneg hz₀
      have h2 := hneg (hVs hz₀)
      simp only [mem_ofPred_eq, Complex.conj_im] at h1 h2
      linarith
  obtain ⟨x₀, hx₀⟩ := hSne
  let C : Set ℝ := connectedComponentIn S x₀
  have hSopen : IsOpen S := hV.isOpen.preimage Complex.continuous_ofReal
  have hCopen : IsOpen C := hSopen.connectedComponentIn
  obtain ⟨hC_Ioo, hlt⟩ := eq_Ioo_sInf_sSup_of_isOpen_isConnected_sub (S := C)
    hCopen (isConnected_connectedComponentIn_iff.mpr hx₀) hV.isBounded
    fun _ hx => connectedComponentIn_subset S x₀ hx
  have hend_fr : ∀ c : ℝ, c ∈ ({sInf C, sSup C} : Set ℝ) → (c : ℂ) ∈ frontier V := by
    intro c hc
    have hc_notC : c ∉ C := by
      rw [hC_Ioo]
      rcases hc with rfl | rfl <;> simp
    have hc_cl_C : c ∈ closure C := by
      rw [hC_Ioo, closure_Ioo hlt.ne]
      rcases hc with rfl | rfl
      · exact ⟨le_rfl, hlt.le⟩
      · exact ⟨hlt.le, le_rfl⟩
    have hc_notS : c ∉ S := fun hcS =>
      TauCeti.frontier_connectedComponentIn_subset_compl hSopen x₀
        ⟨hc_cl_C, by rw [hCopen.interior_eq]; exact hc_notC⟩ hcS
    have hc_cl_S : c ∈ closure S := closure_mono (connectedComponentIn_subset S x₀) hc_cl_C
    have hcl_sub : closure S ⊆ Complex.ofReal ⁻¹' closure V :=
      closure_minimal (fun _ hx => subset_closure hx)
        ((isClosed_closure : IsClosed (closure V)).preimage Complex.continuous_ofReal)
    rw [hV.isOpen.frontier_eq]
    exact ⟨hcl_sub hc_cl_S, hc_notS⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hconn⟩ :=
    exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain hV hVs hlt.ne
      (hend_fr (sInf C) (Or.inl rfl)) (hend_fr (sSup C) (Or.inr rfl))
  exact hconn

/-- **Component-interval identification helper.** If `V ⊆ Ω` is a conjugation-symmetric Jordan
domain, `L ⊆ {x : ℝ | (x : ℂ) ∈ V}` is a connected component of `{x : ℝ | (x : ℂ) ∈ Ω}`, and `a < b`
are distinct real points in `frontier V`, then `{x : ℝ | (x : ℂ) ∈ V} = L` (and in fact
`L = Set.Ioo a b`). -/
theorem inter_real_eq_of_isJordanDomain_conj_symm {Ω V : Set ℂ} {L : Set ℝ} {a b : ℝ}
    (hVΩ : V ⊆ Ω) (hV : TauCeti.IsJordanDomain V) (hVs : MapsTo (starRingEnd ℂ) V V)
    (hL : ∃ x₀ : ℝ, (x₀ : ℂ) ∈ Ω ∧ L = connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} x₀)
    (hLV : L ⊆ {x : ℝ | (x : ℂ) ∈ V})
    (hab : a < b) (ha : (a : ℂ) ∈ frontier V) (hb : (b : ℂ) ∈ frontier V) :
    {x : ℝ | (x : ℂ) ∈ V} = L := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hconn⟩ :=
    exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain hV hVs hab.ne ha hb
  obtain ⟨x₀, hx₀, rfl⟩ := hL
  have hx₀V : x₀ ∈ {x : ℝ | (x : ℂ) ∈ V} := hLV (mem_connectedComponentIn hx₀)
  have hsub : {x : ℝ | (x : ℂ) ∈ V} ⊆ {x : ℝ | (x : ℂ) ∈ Ω} := fun _ hx => hVΩ hx
  exact Subset.antisymm (hconn.isPreconnected.subset_connectedComponentIn hx₀V hsub) hLV

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness for `Complex.isSimplyConnected_connectedComponentIn_inter`:
the connected component of `0` in `Metric.ball (0 : ℂ) 2 ∩ Metric.ball (1 : ℂ) 2` is simply
connected. -/
theorem isSimplyConnected_connectedComponentIn_inter_ball_witness :
    IsSimplyConnected (connectedComponentIn (Metric.ball (0 : ℂ) 2 ∩ Metric.ball (1 : ℂ) 2) 0) :=
  isSimplyConnected_connectedComponentIn_inter
    isOpen_ball (TauCeti.isJordanDomain_ball 0 two_pos).isSimplyConnected
    isOpen_ball (TauCeti.isJordanDomain_ball 1 two_pos).isSimplyConnected
    ⟨by simp [Metric.mem_ball], by simp [Metric.mem_ball]⟩

/-- Non-vacuity witness for `Complex.isJordanDomain_conj`: the conjugate image of
`Metric.ball Complex.I 1` is a Jordan domain. -/
theorem isJordanDomain_conj_ball_witness :
    TauCeti.IsJordanDomain (starRingEnd ℂ '' Metric.ball Complex.I 1) :=
  isJordanDomain_conj (TauCeti.isJordanDomain_ball Complex.I one_pos)

/-- Non-vacuity witness for `Complex.exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain`,
explicitly verifying all hypotheses on `V = Metric.ball (0 : ℂ) 1` with `a = -1` and `b = 1` (and
recording the real-slice identification `{x : ℝ | (x : ℂ) ∈ Metric.ball (0 : ℂ) 1} = Set.Ioo (-1) 1`
inside a disconnected real-slice ambient set `Metric.ball (0 : ℂ) 1 ∪ Metric.ball (3 : ℂ) 1`). -/
theorem exists_symmetric_upperHalfPlane_bijOn_unitBall_witness :
    (∃ G : ℂ → ℂ,
      ContinuousOn G {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet ∧
      BijOn G UpperHalfPlane.upperHalfPlaneSet (Metric.ball (0 : ℂ) 1) ∧
      BijOn G {z : ℂ | 0 ≤ z.im} (closure (Metric.ball (0 : ℂ) 1) \ {((-1 : ℝ) : ℂ)}) ∧
      BijOn G {z : ℂ | z.im = 0} (frontier (Metric.ball (0 : ℂ) 1) \ {((-1 : ℝ) : ℂ)}) ∧
      G 0 = ((1 : ℝ) : ℂ) ∧
      Tendsto G (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 ((-1 : ℝ) : ℂ)) ∧
      (∀ z : ℂ, 0 ≤ z.im → G (-(starRingEnd ℂ z)) = starRingEnd ℂ (G z)) ∧
      G '' ((fun y : ℝ => (y : ℂ) * I) '' Ioi 0) = {z ∈ Metric.ball (0 : ℂ) 1 | z.im = 0} ∧
      IsConnected {x : ℝ | (x : ℂ) ∈ Metric.ball (0 : ℂ) 1}) ∧
      {x : ℝ | (x : ℂ) ∈ Metric.ball (0 : ℂ) 1} = Set.Ioo (-1) 1 := by
  have hV : TauCeti.IsJordanDomain (Metric.ball (0 : ℂ) 1) :=
    TauCeti.isJordanDomain_ball 0 one_pos
  have hVs : MapsTo (starRingEnd ℂ) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz => by simpa [Metric.mem_ball, Complex.norm_conj] using hz
  have hab : (-1 : ℝ) < (1 : ℝ) := by norm_num
  have ha : ((-1 : ℝ) : ℂ) ∈ frontier (Metric.ball (0 : ℂ) 1) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    simp
  have hb : ((1 : ℝ) : ℂ) ∈ frontier (Metric.ball (0 : ℂ) 1) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    simp
  refine ⟨exists_symmetric_upperHalfPlane_bijOn_of_isJordanDomain hV hVs hab.ne ha hb, ?_⟩
  let Ω : Set ℂ := Metric.ball (0 : ℂ) 1 ∪ Metric.ball (3 : ℂ) 1
  have hL : ∃ x₀ : ℝ, (x₀ : ℂ) ∈ Ω ∧
      Set.Ioo (-1 : ℝ) 1 = connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} x₀ := by
    refine ⟨0, Or.inl (by simp), ?_⟩
    refine Subset.antisymm (isPreconnected_Ioo.subset_connectedComponentIn (by norm_num)
      fun x hx => Or.inl (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact hx)) ?_
    intro x hx
    have hdisj : Disjoint (Set.Ioo (-1 : ℝ) 1) (Set.Ioo (2 : ℝ) 4) :=
      disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.2, ht2.1]
    have hsub : connectedComponentIn {x : ℝ | (x : ℂ) ∈ Ω} 0 ⊆
        Set.Ioo (-1 : ℝ) 1 ∪ Set.Ioo (2 : ℝ) 4 := fun t ht => by
      rcases connectedComponentIn_subset _ _ ht with ht1 | ht2
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] at ht1
        exact Or.inl ht1
      · rw [Metric.mem_ball, Complex.dist_eq,
          show (t : ℂ) - 3 = ((t - 3 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_lt] at ht2
        exact Or.inr ⟨by linarith, by linarith⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_Ioo isOpen_Ioo
      hdisj hsub ⟨0, mem_connectedComponentIn (Or.inl (by simp)), by norm_num⟩ hx
  exact inter_real_eq_of_isJordanDomain_conj_symm subset_union_left hV hVs hL
    (fun x hx => by
      change (x : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hx) hab ha hb

end Complex
