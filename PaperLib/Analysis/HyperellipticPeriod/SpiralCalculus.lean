/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HyperellipticPeriod.Basic
public import PaperLib.Analysis.HyperellipticPeriod.PeriodMatrix

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spiral-Polar Differential Calculus and Rectangle Cauchy–Green Identities

Building on `PaperLib.Analysis.HyperellipticPeriod.Basic` and
`PaperLib.Analysis.HyperellipticPeriod.PeriodMatrix`, this module develops the differential
and integral calculus of the spiral-polar chart `spiralPolar r`, proves global Lipschitz and local
angular continuity bounds for `spiralAngle` and `spiralPolarAngle`, constructs uniform
$L^1(0, \infty)$ radial dominators across all branch-point moduli, establishes the holomorphic
Cauchy and anti-holomorphic Green identities on compact spiral-polar rectangles, proves circle
integral continuity and vanishing boundary limits at $0$ and $\infty$, and provides the radial
telescoping induction across branch-point radii.

## Main declarations

- `Hyperelliptic.spiralAngleDeriv`, `Hyperelliptic.spiralPolarRadDeriv`,
  `Hyperelliptic.spiralPolarAngle`: piecewise-constant angular slope, radial velocity, and
  canonical angular inverse of `spiralPolar`.
- `Hyperelliptic.spiralPolar_norm_spiralPolarAngle`, `Hyperelliptic.spiralPolarAngle_mem_Ioo`,
  `Hyperelliptic.spiralPolarAngle_spiralPolar`, `Hyperelliptic.isClosed_spiralSlit`,
  `Hyperelliptic.isOpen_compl_spiralSlit`, `Hyperelliptic.spiralAngle_eq_affine_on_Ioo`,
  `Hyperelliptic.hasDerivAt_spiralPolar_angle`, `Hyperelliptic.hasDerivAt_spiralPolar_rad`,
  `Hyperelliptic.norm_spiralPolarRadDeriv_le`, `Hyperelliptic.spiralPolar_seg_eq`,
  `Hyperelliptic.spiralPolarRadDeriv_seg_eq`, `Hyperelliptic.spiralPolar_two_pi`,
  `Hyperelliptic.spiralPolarRadDeriv_two_pi`, `Hyperelliptic.spiralSqrt_bd_eq_of_notMem`,
  `Hyperelliptic.notMem_spiralBranchCuts_of_lt_first`, `Hyperelliptic.sqrt_evalPoly_ge_of_large`:
  spiral-polar geometry, derivatives, periodicity, and asymptotic branch-cut estimates.
- `Hyperelliptic.exists_radial_dominator`: uniform $L^1(0, \infty)$ radial dominator.
- `Hyperelliptic.rect_cauchy_green`: rectangle Cauchy and Green identities.
- `Hyperelliptic.circleIntegral_eq_spiralPolar_integral`,
  `Hyperelliptic.circleIntegral_continuous_and_limits`,
  `Hyperelliptic.telescoping_strip_integral`: circle-integral representation, continuity, limits
  at $0$ and $\infty$, and radial telescoping across branch radii.
- `Hyperelliptic.abs_spiralAngle_sub_le`, `Hyperelliptic.continuousAt_spiralPolarAngle`,
  `Hyperelliptic.isBigO_spiralPolarAngle_sub`: Lipschitz continuity of `spiralAngle` and local
  regularity of `spiralPolarAngle` off `spiralSlit r`.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate Interval Real

noncomputable section

namespace Hyperelliptic

/-! ### 1. Spiral-polar radial derivatives, angular coordinate, and uniform dominators -/

section SpiralPolarCalculus

/-- Piecewise-constant radial derivative of `spiralAngle r`: equals
`(spiralArg r k.succ - spiralArg r k.castSucc) / (‖r k.succ‖ - ‖r k.castSucc‖)` on each open
annulus `(‖r k.castSucc‖, ‖r k.succ‖)` and `0` elsewhere. -/
def spiralAngleDeriv {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) : ℝ :=
  ∑ k : Fin (2 * g),
    if ‖r k.castSucc‖ < ρ ∧ ρ < ‖r k.succ‖ then
      (spiralArg r k.succ - spiralArg r k.castSucc) / (‖r k.succ‖ - ‖r k.castSucc‖)
    else 0

/-- Unfolding identity for `Hyperelliptic.spiralAngleDeriv`. -/
theorem spiralAngleDeriv_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) :
    spiralAngleDeriv r ρ =
      ∑ k : Fin (2 * g),
        if ‖r k.castSucc‖ < ρ ∧ ρ < ‖r k.succ‖ then
          (spiralArg r k.succ - spiralArg r k.castSucc) / (‖r k.succ‖ - ‖r k.castSucc‖)
        else 0 := rfl

/-- Radial velocity `∂_ρ (spiralPolar r ρ φ)` away from branch-point moduli. -/
def spiralPolarRadDeriv {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ φ : ℝ) : ℂ :=
  ((1 : ℂ) + Complex.I * (ρ : ℂ) * (spiralAngleDeriv r ρ : ℂ)) *
    Complex.exp (Complex.I * ((spiralAngle r ρ + φ : ℝ) : ℂ))

/-- Unfolding identity for `Hyperelliptic.spiralPolarRadDeriv`. -/
theorem spiralPolarRadDeriv_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ φ : ℝ) :
    spiralPolarRadDeriv r ρ φ =
      ((1 : ℂ) + Complex.I * (ρ : ℂ) * (spiralAngleDeriv r ρ : ℂ)) *
        Complex.exp (Complex.I * ((spiralAngle r ρ + φ : ℝ) : ℂ)) := rfl

/-- Canonical angular coordinate in `[0, 2π)` relative to `spiralAngle r ‖x‖`. -/
def spiralPolarAngle {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (x : ℂ) : ℝ :=
  let δ := Complex.arg x - spiralAngle r ‖x‖
  δ - (⌊δ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)

/-- Unfolding identity for `Hyperelliptic.spiralPolarAngle`. -/
theorem spiralPolarAngle_def {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    spiralPolarAngle r x =
      (Complex.arg x - spiralAngle r ‖x‖) -
        (⌊(Complex.arg x - spiralAngle r ‖x‖) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := rfl

private lemma norm_polar_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ = ρ := by
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hρ]

private lemma pow_le_finset_prod {ι : Type*} (s : Finset ι) {δ : ℝ} (hδ : 0 ≤ δ) {f : ι → ℝ}
    (hf : ∀ j ∈ s, δ ≤ f j) : δ ^ s.card ≤ ∏ j ∈ s, f j := by
  rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ ↦ hδ) hf

private lemma ae_eq_of_subset_sdiff_null {s t : Set ℝ} (hts : t ⊆ s) (hnull : volume (s \ t) = 0) :
    (s : Set ℝ) =ᵐ[volume] t := by
  rw [ae_eq_set]; exact ⟨hnull, by rw [Set.sdiff_eq_empty.mpr hts]; simp⟩

private lemma exists_pos_min_finset {ι : Type*} [Finite ι] (p : ι → Prop)
    (f : ι → ℝ) (hf : ∀ i, p i → 0 < f i) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ η > 0, η ≤ c₀ ∧ ∀ i, p i → η ≤ f i := by
  classical
  have := Fintype.ofFinite ι
  let S := Finset.univ.filter p
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image f hS
    exact ⟨min c₀ (f i₀), lt_min hc₀ (hf i₀ (Finset.mem_filter.mp hi₀).2), min_le_left _ _,
      fun i hi ↦ (min_le_right _ _).trans (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))⟩
  · exact ⟨c₀, hc₀, le_rfl, fun i hi ↦ absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ hS⟩

/-- Reconstructing `x` from its modulus `‖x‖` and spiral-polar angle `spiralPolarAngle r x`. -/
@[simp]
theorem spiralPolar_norm_spiralPolarAngle {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (x : ℂ) :
    spiralPolar r ‖x‖ (spiralPolarAngle r x) = x := by
  set δ := Complex.arg x - spiralAngle r ‖x‖; set m : ℤ := ⌊δ / (2 * Real.pi)⌋
  rw [spiralPolar_def, spiralPolarAngle_def,
    show spiralAngle r ‖x‖ + (δ - (m : ℝ) * (2 * Real.pi)) =
      Complex.arg x - (m : ℝ) * (2 * Real.pi) by dsimp only [δ]; ring,
    ofReal_sub, mul_sub, Complex.exp_sub,
    show Complex.exp (Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 from
      Complex.exp_eq_one_iff.mpr ⟨m, by push_cast; ring⟩, div_one, mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I x

/-- Off `spiralSlit r`, `spiralPolarAngle r x` lies strictly in `(0, 2π)`. -/
theorem spiralPolarAngle_mem_Ioo {g : ℕ} (r : Fin (2 * g + 1) → ℂ) {x : ℂ}
    (hx : x ∉ spiralSlit r) : spiralPolarAngle r x ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
  rw [mem_spiralSlit_iff] at hx; push Not at hx
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set δ := Complex.arg x - spiralAngle r ‖x‖
  have hnn : 0 ≤ spiralPolarAngle r x := by
    rw [spiralPolarAngle_def]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (δ / (2 * Real.pi)))]
  have hlt : spiralPolarAngle r x < 2 * Real.pi := by
    rw [spiralPolarAngle_def]
    linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (δ / (2 * Real.pi)))]
  exact ⟨hnn.lt_of_ne' fun h0 ↦ hx.2 ‖x‖ (norm_pos_iff.mpr hx.1) <|
    (spiralPolar_norm_spiralPolarAngle r x).symm.trans (by rw [spiralPolar_def, h0, add_zero]), hlt⟩

/-- Left inverse of `spiralPolar r ρ` on `(0, 2π)` for `ρ > 0`. -/
theorem spiralPolarAngle_spiralPolar {g : ℕ} (r : Fin (2 * g + 1) → ℂ) {ρ φ : ℝ}
    (hρ : 0 < ρ) (hφ : φ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    spiralPolarAngle r (spiralPolar r ρ φ) = φ := by
  have hnot : spiralPolar r ρ φ ∉ spiralSlit r :=
    ((bijOn_spiralPolar r).mapsTo (x := (ρ, φ)) ⟨hρ, hφ⟩).2
  have heq : spiralPolar r ρ (spiralPolarAngle r (spiralPolar r ρ φ)) = spiralPolar r ρ φ := by
    calc spiralPolar r ρ (spiralPolarAngle r (spiralPolar r ρ φ))
        = spiralPolar r ‖spiralPolar r ρ φ‖ (spiralPolarAngle r (spiralPolar r ρ φ)) := by
          rw [norm_spiralPolar r hρ.le φ]
      _ = spiralPolar r ρ φ := spiralPolar_norm_spiralPolarAngle r _
  exact congrArg Prod.snd ((bijOn_spiralPolar r).injOn
    (x₁ := (ρ, spiralPolarAngle r (spiralPolar r ρ φ))) (x₂ := (ρ, φ))
    ⟨mem_Ioi.mpr hρ, spiralPolarAngle_mem_Ioo r hnot⟩ ⟨mem_Ioi.mpr hρ, hφ⟩ heq)

/-- `spiralSlit r` is a closed subset of `ℂ`. -/
theorem isClosed_spiralSlit {g : ℕ} (r : Fin (2 * g + 1) → ℂ) : IsClosed (spiralSlit r) := by
  have heq : spiralSlit r =
      {x : ℂ | x = (‖x‖ : ℂ) * Complex.exp (Complex.I * (spiralAngle r ‖x‖ : ℂ))} := by
    ext x; simp only [mem_spiralSlit_iff, Set.mem_ofPred_eq]; constructor
    · rintro (rfl | ⟨ρ, hρ, rfl⟩); · simp
      · rw [norm_polar_eq hρ.le]
    · intro hx; by_cases h0 : x = 0
      · exact Or.inl h0
      · exact Or.inr ⟨‖x‖, norm_pos_iff.mpr h0, hx⟩
  rw [heq]
  exact isClosed_eq continuous_id ((Complex.continuous_ofReal.comp continuous_norm).mul
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_spiralAngle r).comp continuous_norm))).cexp))

/-- The slit plane `Set.univ \ spiralSlit r` is open in `ℂ`. -/
theorem isOpen_compl_spiralSlit {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    IsOpen (Set.univ \ spiralSlit r) := by
  rw [← Set.compl_eq_univ_sdiff]; exact (isClosed_spiralSlit r).isOpen_compl

private lemma spiralAngleDeriv_of_lt_first {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {ρ : ℝ} (hρ : ρ < ‖r 0‖) : spiralAngleDeriv r ρ = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by
    linarith [hr.monotone (Fin.zero_le k.castSucc), h.1]

private lemma spiralAngleDeriv_of_last_lt {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {ρ : ℝ} (hρ : ‖r (Fin.last (2 * g))‖ < ρ) :
    spiralAngleDeriv r ρ = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by
    linarith [hr.monotone (Fin.le_last k.succ), h.2]

private lemma spiralAngleDeriv_of_mem_Ioo {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (k : Fin (2 * g)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo ‖r k.castSucc‖ ‖r k.succ‖) :
    spiralAngleDeriv r ρ =
      (spiralArg r k.succ - spiralArg r k.castSucc) / (‖r k.succ‖ - ‖r k.castSucc‖) := by
  rw [spiralAngleDeriv_def, Finset.sum_eq_single k]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hρ h
  · intro j _ hjk; rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact ite_eq_right_iff.mpr fun h ↦ by
        linarith [hr.monotone (Fin.succ_le_castSucc_iff.mpr hlt), h.2, hρ.1]
    · exact ite_eq_right_iff.mpr fun h ↦ by
        linarith [hr.monotone (Fin.succ_le_castSucc_iff.mpr hgt), h.1, hρ.2]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- On any open interval `(a, b)` avoiding branch-point moduli, `spiralAngle r` is affine with
slope equal to `spiralAngleDeriv r`. -/
theorem spiralAngle_eq_affine_on_Ioo {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {a b : ℝ} (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Ioo a b) :
    ∃ α₀ c_θ : ℝ, ∀ ρ ∈ Ioo a b,
      spiralAngle r ρ = α₀ + c_θ * ρ ∧ spiralAngleDeriv r ρ = c_θ := by
  by_cases h0 : b ≤ ‖r 0‖
  · exact ⟨spiralArg r 0, 0, fun ρ hρ ↦ by
      rw [zero_mul, add_zero]
      exact ⟨spiralAngle_of_le_first hr (hρ.2.le.trans h0),
        spiralAngleDeriv_of_lt_first hr (hρ.2.trans_le h0)⟩⟩
  · by_cases hlast : ‖r (Fin.last (2 * g))‖ ≤ a
    · exact ⟨spiralArg r (Fin.last (2 * g)), 0, fun ρ hρ ↦ by
        rw [zero_mul, add_zero]
        exact ⟨spiralAngle_of_last_le hr (hlast.trans hρ.1.le),
          spiralAngleDeriv_of_last_lt hr (hlast.trans_lt hρ.1)⟩⟩
    · push Not at h0 hlast
      have ha_ge0 : ‖r 0‖ ≤ a := by by_contra h; push Not at h; exact havoid 0 ⟨h, h0⟩
      let S := Finset.univ.filter fun k : Fin (2 * g + 1) ↦ ‖r k‖ ≤ a
      have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ge0⟩⟩
      let k₀ := S.max' hS
      have hk₀_le : ‖r k₀‖ ≤ a := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hk₀_lt : k₀.val < 2 * g := by
        by_contra hge
        have : k₀ = Fin.last (2 * g) := Fin.ext (by have := k₀.isLt; simp; omega)
        rw [this] at hk₀_le; linarith
      let k : Fin (2 * g) := ⟨k₀.val, hk₀_lt⟩
      have hk_succ_ge : b ≤ ‖r k.succ‖ := by
        by_contra hlt; push Not at hlt
        by_cases ha_lt : a < ‖r k.succ‖
        · exact havoid k.succ ⟨ha_lt, hlt⟩
        · push Not at ha_lt
          have hval : k.succ.val ≤ k₀.val :=
            Finset.le_max' S k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt⟩)
          simp only [k, Fin.val_succ] at hval; omega
      have hΔ : 0 < ‖r k.succ‖ - ‖r k.castSucc‖ := sub_pos.mpr (hr Fin.castSucc_lt_succ)
      set c_θ := (spiralArg r k.succ - spiralArg r k.castSucc) / (‖r k.succ‖ - ‖r k.castSucc‖)
      refine ⟨spiralArg r k.castSucc - c_θ * ‖r k.castSucc‖, c_θ, fun ρ hρ ↦ ?_⟩
      have hk_eq : k.castSucc = k₀ := Fin.ext rfl
      have hρm : ρ ∈ Ioo ‖r k.castSucc‖ ‖r k.succ‖ :=
        ⟨(hk_eq ▸ hk₀_le).trans_lt hρ.1, hρ.2.trans_le hk_succ_ge⟩
      have ht : (ρ - ‖r k.castSucc‖) / (‖r k.succ‖ - ‖r k.castSucc‖) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hρm.1.le) hΔ.le, (div_le_one hΔ).mpr (by linarith [hρm.2])⟩
      have hi := spiralAngle_interp hr k ht
      rw [show (1 - (ρ - ‖r k.castSucc‖) / (‖r k.succ‖ - ‖r k.castSucc‖)) * ‖r k.castSucc‖ +
          (ρ - ‖r k.castSucc‖) / (‖r k.succ‖ - ‖r k.castSucc‖) * ‖r k.succ‖ = ρ by
        field_simp [hΔ.ne']; ring] at hi
      exact ⟨by rw [hi]; dsimp only [c_θ]; field_simp [hΔ.ne']; ring,
        spiralAngleDeriv_of_mem_Ioo hr k hρm⟩

/-- Angular derivative `∂_φ (spiralPolar r ρ φ) = I * spiralPolar r ρ φ`. -/
theorem hasDerivAt_spiralPolar_angle {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ φ : ℝ) :
    HasDerivAt (fun ψ ↦ spiralPolar r ρ ψ) (Complex.I * spiralPolar r ρ φ) φ :=
  ((((hasDerivAt_const φ (spiralAngle r ρ)).add (hasDerivAt_id φ)).ofReal_comp.const_mul
    Complex.I).cexp.const_mul (ρ : ℂ)).congr_deriv (by
      change (ρ : ℂ) * (Complex.exp (Complex.I * ((spiralAngle r ρ + φ : ℝ) : ℂ)) *
        (Complex.I * ((0 + 1 : ℝ) : ℂ))) = _; rw [spiralPolar_def]; push_cast; ring)

/-- Radial derivative `∂_ρ (spiralPolar r ρ φ) = spiralPolarRadDeriv r ρ φ` on any open interval
`(a, b)` avoiding branch-point moduli. -/
theorem hasDerivAt_spiralPolar_rad {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {a b ρ : ℝ} (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Ioo a b)
    (hρ : ρ ∈ Ioo a b) (φ : ℝ) :
    HasDerivAt (fun s ↦ spiralPolar r s φ) (spiralPolarRadDeriv r ρ φ) ρ := by
  obtain ⟨α₀, c_θ, haff⟩ := spiralAngle_eq_affine_on_Ioo hr havoid
  have hev : (fun s ↦ spiralPolar r s φ) =ᶠ[𝓝 ρ]
      fun s ↦ (s : ℂ) * Complex.exp (Complex.I * ((α₀ + c_θ * s + φ : ℝ) : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with s hs; rw [spiralPolar_def, (haff s hs).1]
  have hlin : HasDerivAt (fun s : ℝ ↦ α₀ + c_θ * s + φ) c_θ ρ := by
    simpa using ((hasDerivAt_const ρ α₀).add ((hasDerivAt_id ρ).const_mul c_θ)).add_const φ
  exact (((Complex.ofRealCLM.hasDerivAt (x := ρ)).fun_mul
    ((hlin.ofReal_comp.const_mul Complex.I).cexp)).congr_of_eventuallyEq hev).congr_deriv (by
      rw [spiralPolarRadDeriv_def, (haff ρ hρ).1, (haff ρ hρ).2]
      simp only [Complex.ofRealCLM_apply]; push_cast; ring)

/-- Uniform bounds on `|spiralAngleDeriv r ρ|` and `‖spiralPolarRadDeriv r ρ φ‖` for `ρ ≥ 0`. -/
theorem norm_spiralPolarRadDeriv_le {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) :
    ∃ C_θ M_θ : ℝ, 0 ≤ C_θ ∧ 1 ≤ M_θ ∧
      (∀ ρ : ℝ, |spiralAngleDeriv r ρ| ≤ C_θ) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → ∀ φ : ℝ, ‖spiralPolarRadDeriv r ρ φ‖ ≤ M_θ) := by
  let C_θ : ℝ := ∑ k : Fin (2 * g),
    |(spiralArg r k.succ - spiralArg r k.castSucc) / (‖r k.succ‖ - ‖r k.castSucc‖)|
  have hC : 0 ≤ C_θ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdl : ∀ ρ : ℝ, |spiralAngleDeriv r ρ| ≤ C_θ := fun ρ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      split_ifs; · exact le_rfl
      · simp)
  refine ⟨C_θ, 1 + ‖r (Fin.last (2 * g))‖ * C_θ, hC,
    by nlinarith [norm_nonneg (r (Fin.last (2 * g)))], hdl, fun ρ hρ φ ↦ ?_⟩
  rw [spiralPolarRadDeriv_def, norm_mul, mul_comm Complex.I ((spiralAngle r ρ + φ : ℝ) : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hgt : ‖r (Fin.last (2 * g))‖ < ρ
  · rw [spiralAngleDeriv_of_last_lt hr hgt, ofReal_zero, mul_zero, add_zero, norm_one]
    nlinarith [norm_nonneg (r (Fin.last (2 * g)))]
  · push Not at hgt
    have htri : ‖(1 : ℂ) + Complex.I * (ρ : ℂ) * (spiralAngleDeriv r ρ : ℂ)‖ ≤
        1 + ρ * |spiralAngleDeriv r ρ| :=
      (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ])
    exact htri.trans (by nlinarith [hdl ρ])

/-- Change-of-variables relation between `spiralPolarRadDeriv` at `φ = 0` and `spiralSegDeriv`. -/
theorem spiralPolarRadDeriv_seg_eq {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (k : Fin (2 * g)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    spiralPolarRadDeriv r ((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖) 0 *
        ((‖r k.succ‖ - ‖r k.castSucc‖ : ℝ) : ℂ) = spiralSegDeriv r k t := by
  have hΔ : 0 < ‖r k.succ‖ - ‖r k.castSucc‖ := sub_pos.mpr (hr Fin.castSucc_lt_succ)
  rw [spiralPolarRadDeriv_def,
    spiralAngleDeriv_of_mem_Ioo hr k ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩,
    spiralAngle_interp hr k (Ioo_subset_Icc_self ht), add_zero, spiralSegDeriv_def, ofReal_div]
  have hΔ_ne : ((‖r k.succ‖ - ‖r k.castSucc‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  field_simp [hΔ_ne]

/-- Evaluation of `spiralPolar` at `φ = 0` along the `k`-th spiral segment. -/
theorem spiralPolar_seg_eq {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (k : Fin (2 * g)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    spiralPolar r ((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖) 0 = spiralSeg r k t := by
  rw [spiralPolar_def, spiralAngle_interp hr k ht, add_zero, spiralSeg_def]

/-- `2π`-periodicity of `spiralPolar r ρ` at `φ = 2π`. -/
@[simp]
theorem spiralPolar_two_pi {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) :
    spiralPolar r ρ (2 * Real.pi) = spiralPolar r ρ 0 := by
  rw [spiralPolar_def, spiralPolar_def, add_zero, ofReal_add, mul_add, Complex.exp_add,
    show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

/-- `2π`-periodicity of `spiralPolarRadDeriv r ρ` at `φ = 2π`. -/
@[simp]
theorem spiralPolarRadDeriv_two_pi {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (ρ : ℝ) :
    spiralPolarRadDeriv r ρ (2 * Real.pi) = spiralPolarRadDeriv r ρ 0 := by
  rw [spiralPolarRadDeriv_def, spiralPolarRadDeriv_def, add_zero, ofReal_add, mul_add,
    Complex.exp_add,
    show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma spiralPolar_notMem_spiralBranchCuts' {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {ρ : ℝ} (hρ : 0 < ρ) {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * Real.pi)) :
    spiralPolar r ρ φ ∉ spiralBranchCuts r := fun hmem ↦
  ((bijOn_spiralPolar r).mapsTo (x := (ρ, φ)) ⟨hρ, hφ⟩).2
    (spiralBranchCuts_subset_spiralSlit hr hmem)

private lemma norm_spiralSqrt_bd_sq {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : 0 < ρ) (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ) :
    ‖spiralSqrtPlus c r ρ‖ ^ 2 = ‖evalPoly c r (spiralPolar r ρ 0)‖ ∧
    ‖spiralSqrtMinus c r ρ‖ ^ 2 = ‖evalPoly c r (spiralPolar r ρ 0)‖ := by
  have hc0 : Continuous (fun ε : ℝ ↦ ‖evalPoly c r (spiralPolar r ρ ε)‖) :=
    ((continuous_evalPoly c r).comp ((continuous_spiralPolar r).comp
      (continuous_const.prodMk continuous_id))).norm
  constructor
  · have h1 : Tendsto (fun ε : ℝ ↦ ‖evalPoly c r (spiralPolar r ρ ε)‖) (𝓝[>] 0)
        (𝓝 (‖spiralSqrtPlus c r ρ‖ ^ 2)) :=
      ((tendsto_spiralSqrt_spiralSqrtPlus hc hr hρ havoid).norm.pow 2).congr' (by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
        rw [← norm_pow, spiralSqrt_sq c hr (spiralPolar_notMem_spiralBranchCuts' hr hρ hε),
          evalPoly_def])
    have h2 : Tendsto (fun ε : ℝ ↦ ‖evalPoly c r (spiralPolar r ρ ε)‖) (𝓝[>] 0)
        (𝓝 ‖evalPoly c r (spiralPolar r ρ 0)‖) :=
      (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 h2
  · have h1 : Tendsto (fun ε : ℝ ↦ ‖evalPoly c r (spiralPolar r ρ (2 * Real.pi - ε))‖) (𝓝[>] 0)
        (𝓝 (‖spiralSqrtMinus c r ρ‖ ^ 2)) :=
      ((tendsto_spiralSqrt_spiralSqrtMinus hc hr hρ havoid).norm.pow 2).congr' (by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
        rw [← norm_pow, spiralSqrt_sq c hr
          (spiralPolar_notMem_spiralBranchCuts' hr hρ ⟨by linarith [hε.2], by linarith [hε.1]⟩),
          evalPoly_def])
    have hc1 : Continuous (fun ε : ℝ ↦ ‖evalPoly c r (spiralPolar r ρ (2 * Real.pi - ε))‖) :=
      hc0.comp (continuous_const.sub continuous_id)
    have h2 : Tendsto (fun ε : ℝ ↦ ‖evalPoly c r (spiralPolar r ρ (2 * Real.pi - ε))‖) (𝓝[>] 0)
        (𝓝 ‖evalPoly c r (spiralPolar r ρ 0)‖) := by
      simpa only [sub_zero, spiralPolar_two_pi] using
        (hc1.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact tendsto_nhds_unique h1 h2

/-- Away from `spiralBranchCuts r`, both boundary limits `spiralSqrtPlus` and `spiralSqrtMinus`
agree with `spiralSqrt c r (spiralPolar r ρ 0)`. -/
theorem spiralSqrt_bd_eq_of_notMem {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {ρ : ℝ} (hρ : 0 < ρ) (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ)
    (hnot : spiralPolar r ρ 0 ∉ spiralBranchCuts r) :
    spiralSqrtPlus c r ρ = spiralSqrt c r (spiralPolar r ρ 0) ∧
    spiralSqrtMinus c r ρ = spiralSqrt c r (spiralPolar r ρ 0) := by
  have hd := (differentiableAt_spiralSqrt c r hnot).continuousAt
  refine ⟨tendsto_nhds_unique (tendsto_spiralSqrt_spiralSqrtPlus hc hr hρ havoid)
    ((hd.comp (((continuous_spiralPolar r).comp
      (continuous_const.prodMk continuous_id)).continuousAt)).tendsto.mono_left nhdsWithin_le_nhds),
    tendsto_nhds_unique (tendsto_spiralSqrt_spiralSqrtMinus hc hr hρ havoid) ?_⟩
  have hp : ContinuousAt (fun ε : ℝ ↦ spiralPolar r ρ (2 * Real.pi - ε)) 0 :=
    ((continuous_spiralPolar r).comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousAt
  have h2pi : spiralPolar r ρ (2 * Real.pi - 0) = spiralPolar r ρ 0 := by
    rw [sub_zero]; exact spiralPolar_two_pi r ρ
  simpa only [Function.comp_def, sub_zero, spiralPolar_two_pi] using
    ((ContinuousAt.comp (g := spiralSqrt c r)
      (f := fun ε : ℝ ↦ spiralPolar r ρ (2 * Real.pi - ε))
      (h2pi.symm ▸ hd) hp).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

/-- Every point inside the open disk `‖z‖ < ‖r 0‖` avoids `spiralBranchCuts r`. -/
theorem notMem_spiralBranchCuts_of_lt_first {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) {z : ℂ} (hz : ‖z‖ < ‖r 0‖) : z ∉ spiralBranchCuts r := by
  rw [spiralBranchCuts_def, Set.mem_union, not_or]; constructor
  · rw [Set.mem_iUnion, not_exists]; rintro j ⟨t, ht, rfl⟩
    rw [norm_spiralSeg_eq r _ ht] at hz
    have := hr.monotone (Fin.zero_le (⟨2 * j.val, by omega⟩ : Fin (2 * g)).castSucc)
    have := hr.monotone (Fin.zero_le (⟨2 * j.val, by omega⟩ : Fin (2 * g)).succ)
    nlinarith [ht.1, ht.2]
  · rintro ⟨t, ht, rfl⟩; rw [norm_spiralRay_eq r ht] at hz
    have : 0 ≤ t := ht; linarith [hr.monotone (Fin.zero_le (Fin.last (2 * g)))]

/-- Asymptotic lower bound on `Real.sqrt (‖c‖ * ∏ k, |s - ‖r k‖|)` for large radius `s`. -/
theorem sqrt_evalPoly_ge_of_large {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) {s : ℝ}
    (hs : 2 * ‖r (Fin.last (2 * g))‖ + 1 < s) :
    Real.sqrt ‖c‖ * (s / 2) ^ ((2 * g + 1 : ℝ) / 2) ≤
      Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |s - ‖r k‖|) := by
  have hC : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hs0 : 0 < s := by linarith [norm_nonneg (r (Fin.last (2 * g)))]
  have hden : ‖c‖ * (s / 2) ^ (2 * g + 1) ≤ ‖c‖ * ∏ k : Fin (2 * g + 1), |s - ‖r k‖| := by
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    simpa using pow_le_finset_prod Finset.univ (by positivity : 0 ≤ s / 2)
      (f := fun k : Fin (2 * g + 1) ↦ |s - ‖r k‖|) fun k _ ↦ by
        have := hr.monotone (Fin.le_last k)
        rw [abs_of_pos (by linarith [norm_nonneg (r (Fin.last (2 * g)))])]; linarith
  have h1 : Real.sqrt (‖c‖ * (s / 2) ^ (2 * g + 1)) =
      Real.sqrt ‖c‖ * (s / 2) ^ ((2 * g + 1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hC.le, Real.sqrt_eq_rpow ((s / 2) ^ (2 * g + 1)), ← Real.rpow_natCast (s / 2),
      ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring
  exact h1 ▸ Real.sqrt_le_sqrt hden

private lemma integrableOn_inv_sqrt_abs_sub (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun s : ℝ ↦ (Real.sqrt |s - a|)⁻¹) (Ioo (a - δ) (a + δ)) volume := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h1 : IntegrableOn (fun s : ℝ ↦ (Real.sqrt |s - a|)⁻¹) (Ioo a (a + δ)) volume := by
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ (-(1 / 2 : ℝ))) volume a (a + δ) := by
      simpa only [zero_add, add_comm δ a] using hi.comp_sub_right a
    exact (hi1.1.mono_set Ioo_subset_Ioc_self).congr_fun (fun s hs ↦ by
      rw [abs_of_pos (sub_pos.mpr hs.1), Real.sqrt_eq_rpow,
        ← Real.rpow_neg (sub_pos.mpr hs.1).le]) measurableSet_Ioo
  have h2 : IntegrableOn (fun s : ℝ ↦ (Real.sqrt |s - a|)⁻¹) (Ioo (a - δ) a) volume := by
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ (a - s) ^ (-(1 / 2 : ℝ))) volume (a - δ) a := by
      simpa only [sub_zero, sub_sub_cancel] using (hi.comp_sub_left a).symm
    exact (hi2.1.mono_set Ioo_subset_Ioc_self).congr_fun (fun s hs ↦ by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2), Real.sqrt_eq_rpow,
        ← Real.rpow_neg (sub_pos.mpr hs.2).le]) measurableSet_Ioo
  refine (h2.union h1).congr_set_ae (ae_eq_of_subset_sdiff_null
    (Set.union_subset (Ioo_subset_Ioo_right (by linarith)) (Ioo_subset_Ioo_left (by linarith)))
    (measure_mono_null (fun s hs ↦ ?_) (measure_singleton a)))
  rcases lt_trichotomy s a with h | rfl | h
  · exact absurd (Or.inl ⟨hs.1.1, h⟩) hs.2
  · rfl
  · exact absurd (Or.inr ⟨h, hs.1.2⟩) hs.2

private lemma integrableOn_inv_sqrt_prod_Ioo {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : IsOrderedModuli r) (a b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (Real.sqrt (∏ k : Fin (2 * g + 1), |s - ‖r k‖|))⁻¹) (Ioo a b) := by
  obtain ⟨δ, hδ_pos, _, hsep⟩ := exists_pos_min_finset
    (fun p : Fin (2 * g + 1) × Fin (2 * g + 1) ↦ p.1 ≠ p.2)
    (fun p ↦ |‖r p.1‖ - ‖r p.2‖| / 2)
    (fun p hp ↦ half_pos (abs_pos.mpr (sub_ne_zero.mpr fun h ↦
      (lt_or_gt_of_ne hp).elim (fun h1 ↦ (hr h1).ne h) (fun h1 ↦ (hr h1).ne' h)))) 1 one_pos
  let f : ℝ → ℝ := fun s ↦ (Real.sqrt (∏ k : Fin (2 * g + 1), |s - ‖r k‖|))⁻¹
  have hf_meas : Measurable f := (Finset.measurable_prod _ fun k _ ↦
    continuous_abs.measurable.comp (measurable_id.sub measurable_const)).sqrt.inv
  have hint_ball : ∀ k : Fin (2 * g + 1), IntegrableOn f (Ioo (‖r k‖ - δ) (‖r k‖ + δ)) := fun k ↦ by
    refine ((integrableOn_inv_sqrt_abs_sub ‖r k‖ hδ_pos).const_mul
      (Real.sqrt (δ ^ (2 * g)))⁻¹).mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    by_cases hsk : s = ‖r k‖
    · subst hsk
      have h0 : ∏ j : Fin (2 * g + 1), |‖r k‖ - ‖r j‖| = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      simp [h0]
    · have hp : 0 < |s - ‖r k‖| := abs_pos.mpr (sub_ne_zero.mpr hsk)
      have hprod : |s - ‖r k‖| * δ ^ (2 * g) ≤ ∏ j : Fin (2 * g + 1), |s - ‖r j‖| := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        refine mul_le_mul_of_nonneg_left ?_ hp.le
        simpa using pow_le_finset_prod (Finset.univ.erase k) hδ_pos.le
          (f := fun j ↦ |s - ‖r j‖|) fun j hj ↦ by
            have h2 := hsep (j, k) (Finset.mem_erase.mp hj).1
            have h1 : |s - ‖r k‖| < δ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have htri : |‖r j‖ - ‖r k‖| ≤ |s - ‖r j‖| + |s - ‖r k‖| := by
              simpa [abs_sub_comm ‖r j‖ s] using abs_add_le (‖r j‖ - s) (s - ‖r k‖)
            linarith
      rw [← mul_inv, mul_comm (Real.sqrt (δ ^ (2 * g))), ← Real.sqrt_mul hp.le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hp (pow_pos hδ_pos _))) (Real.sqrt_le_sqrt hprod)
  let U : Set ℝ := ⋃ k : Fin (2 * g + 1), Ioo (‖r k‖ - δ) (‖r k‖ + δ)
  have hint_U : IntegrableOn f U := by
    simpa only [U, Set.iUnion_coe_set, Finset.mem_univ, Set.iUnion_true] using
      (integrableOn_finset_iUnion (s := Finset.univ)).mpr fun k _ ↦ hint_ball k
  have hint_rem : IntegrableOn f (Ioo a b \ U) := by
    refine (integrableOn_const (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
        measure_Ioo_lt_top).ne :
        IntegrableOn (fun _ : ℝ ↦ (Real.sqrt (δ ^ (2 * g + 1)))⁻¹) (Ioo a b \ U)).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff (isOpen_iUnion fun _ ↦
      isOpen_Ioo).measurableSet)] with s ⟨_, hsU⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hprod : δ ^ (2 * g + 1) ≤ ∏ k : Fin (2 * g + 1), |s - ‖r k‖| := by
      simpa using pow_le_finset_prod Finset.univ hδ_pos.le (f := fun k ↦ |s - ‖r k‖|) fun k _ ↦ by
        by_contra hlt; push Not at hlt
        exact hsU (mem_iUnion.mpr ⟨k,
          by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩)
    exact inv_anti₀ (Real.sqrt_pos.mpr (pow_pos hδ_pos _)) (Real.sqrt_le_sqrt hprod)
  exact (hint_U.union hint_rem).mono_set fun s hs ↦ by by_cases h : s ∈ U <;> tauto

/-- Existence of a single nonnegative `L¹(0, ∞)` radial dominator `B` bounding
`‖ω_i(spiralPolar r s φ) * spiralPolarRadDeriv r s φ‖` uniformly over all `φ ∈ (0, 2π)` as well
as both boundary limits `spiralSqrtPlus` and `spiralSqrtMinus`. -/
theorem exists_radial_dominator {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi (0 : ℝ)) volume ∧ (∀ s, 0 ≤ B s) ∧
      (∀ s > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s) → ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi),
        ‖(spiralPolar r s φ) ^ i.val / spiralSqrt c r (spiralPolar r s φ) *
          spiralPolarRadDeriv r s φ‖ ≤ B s) ∧
      (∀ s > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s) →
        ‖(spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s *
          spiralPolarRadDeriv r s 0‖ ≤ B s ∧
        ‖(spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s *
          spiralPolarRadDeriv r s 0‖ ≤ B s) := by
  obtain ⟨_, M_θ, _, hM_θ_ge, _, hrad_le⟩ := norm_spiralPolarRadDeriv_le hr
  have hM_pos : 0 < M_θ := by linarith
  have hC_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let B : ℝ → ℝ := fun s ↦
    if 0 < s then s ^ i.val * M_θ / Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |s - ‖r k‖|) else 0
  have hB_nn : ∀ s, 0 ≤ B s := fun s ↦ by dsimp only [B]; split_ifs <;> positivity
  have hB_meas : Measurable B := Measurable.ite measurableSet_Ioi
    (((measurable_id.pow_const i.val).mul measurable_const).div
      (measurable_const.mul (Finset.measurable_prod _ fun k _ ↦
        continuous_abs.measurable.comp (measurable_id.sub measurable_const))).sqrt) measurable_const
  have hbound_aux : ∀ s > 0, (∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s) → ∀ φ : ℝ, ∀ y : ℂ,
      ‖y‖ ^ 2 = ‖evalPoly c r (spiralPolar r s φ)‖ →
      ‖(spiralPolar r s φ) ^ i.val / y * spiralPolarRadDeriv r s φ‖ ≤ B s := by
    intro s hs havoid φ y hy
    have hprod_ge :
        ‖c‖ * ∏ k : Fin (2 * g + 1), |s - ‖r k‖| ≤ ‖evalPoly c r (spiralPolar r s φ)‖ := by
      rw [norm_evalPoly]; refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          simpa [norm_spiralPolar r hs.le φ] using abs_norm_sub_norm_le (spiralPolar r s φ) (r k))
        hC_pos.le
    rw [div_mul_eq_mul_div, norm_div]; dsimp only [B]; simp only [hs, ↓reduceIte]
    refine div_le_div₀ (by positivity) ?_
      (Real.sqrt_pos.mpr (mul_pos hC_pos (Finset.prod_pos fun k _ ↦
        abs_pos.mpr (sub_ne_zero.mpr (havoid k).symm)))) ?_
    · rw [norm_mul, norm_pow, norm_spiralPolar r hs.le φ]
      exact mul_le_mul_of_nonneg_left (hrad_le s hs.le φ) (pow_nonneg hs.le _)
    · rw [← Real.sqrt_sq (norm_nonneg y), hy]; exact Real.sqrt_le_sqrt hprod_ge
  set R₀ : ℝ := 2 * ‖r (Fin.last (2 * g))‖ + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [norm_nonneg (r (Fin.last (2 * g)))]
  have hint_tail : IntegrableOn B (Ioi R₀) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hR₀_pos).const_mul
      (M_θ * (2 : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / Real.sqrt ‖c‖)).mono'
      hB_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_R₀ : R₀ < s := hs
    have hs_pos : 0 < s := hR₀_pos.trans hs_R₀
    have hnum : s ^ i.val ≤ s ^ ((g : ℝ) - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le
        (by dsimp [R₀] at hs_R₀; linarith [norm_nonneg (r (Fin.last (2 * g)))])
        (by have := i.isLt; exact_mod_cast (by omega : (i.val : ℤ) ≤ (g : ℤ) - 1))
    rw [Real.norm_of_nonneg (hB_nn s)]; dsimp only [B]; simp only [hs_pos, ↓reduceIte]
    calc s ^ i.val * M_θ / Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |s - ‖r k‖|)
        ≤ s ^ ((g : ℝ) - 1) * M_θ / (Real.sqrt ‖c‖ * (s / 2) ^ ((2 * g + 1 : ℝ) / 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum hM_pos.le)
            (by positivity) (sqrt_evalPoly_ge_of_large hc hr hs_R₀)
      _ = (M_θ * (2 : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / Real.sqrt ‖c‖) *
            (s ^ ((g : ℝ) - 1) / s ^ ((2 * g + 1 : ℝ) / 2)) := by
          rw [Real.div_rpow hs_pos.le (by positivity)]; field_simp [(Real.sqrt_pos.mpr hC_pos).ne']
      _ = (M_θ * (2 : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / Real.sqrt ‖c‖) * s ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_sub hs_pos]; congr 2; ring
  have hint_bdd : IntegrableOn B (Ioo 0 R₀) volume := by
    refine ((integrableOn_inv_sqrt_prod_Ioo hr 0 R₀).const_mul
      (R₀ ^ i.val * M_θ / Real.sqrt ‖c‖)).mono' hB_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (hB_nn s)]; dsimp only [B]; simp only [hs.1, ↓reduceIte]
    rw [Real.sqrt_mul hC_pos.le, div_mul_eq_div_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hs.1.le hs.2.le _) hM_pos.le) (Real.sqrt_nonneg _))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo 0 R₀ ∪ Ioi R₀ : Set ℝ) :=
    ae_eq_of_subset_sdiff_null (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ hR₀_pos.trans h))
      (measure_mono_null (fun s hs ↦ by
        rcases lt_trichotomy s R₀ with h | rfl | h
        · exact absurd (Or.inl ⟨hs.1, h⟩) hs.2
        · rfl
        · exact absurd (Or.inr h) hs.2) (measure_singleton R₀))
  refine ⟨B, (hint_bdd.union hint_tail).congr_set_ae hae, hB_nn, fun s hs havoid φ hφ ↦ ?_,
    fun s hs havoid ↦ ⟨hbound_aux s hs havoid 0 _ (norm_spiralSqrt_bd_sq hc hr hs havoid).1,
      hbound_aux s hs havoid 0 _ (norm_spiralSqrt_bd_sq hc hr hs havoid).2⟩⟩
  exact hbound_aux s hs havoid φ _ (by
    rw [← norm_pow, spiralSqrt_sq c hr (spiralPolar_notMem_spiralBranchCuts' hr hs hφ),
      evalPoly_def])

private lemma rect_ftc_swap {P Q F : ℝ → ℝ → ℂ} {ρ₁ ρ₂ φ₁ φ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hφ : φ₁ ≤ φ₂)
    (hQ_cont : ContinuousOn (Function.uncurry Q) (Icc ρ₁ ρ₂ ×ˢ Icc φ₁ φ₂))
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc ρ₁ ρ₂ ×ˢ Icc φ₁ φ₂))
    (hQ_d : ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ φ ∈ Icc φ₁ φ₂,
      HasDerivAt (fun s ↦ Q s φ) (F ρ φ + deriv (fun ψ ↦ P ρ ψ) φ) ρ)
    (hP_d : ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ φ ∈ Icc φ₁ φ₂, DifferentiableAt ℝ (fun ψ ↦ P ρ ψ) φ)
    (hP'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ψ ↦ P p.1 ψ) p.2)
      (Icc ρ₁ ρ₂ ×ˢ Icc φ₁ φ₂)) :
    ((∫ φ in φ₁..φ₂, Q ρ₂ φ) - ∫ φ in φ₁..φ₂, Q ρ₁ φ) -
      ∫ ρ in ρ₁..ρ₂, (P ρ φ₂ - P ρ φ₁) =
      ∫ ρ in ρ₁..ρ₂, ∫ φ in φ₁..φ₂, F ρ φ := by
  have hcomp := hF_cont.add hP'_cont
  have hslice : ∀ {G : ℝ → ℝ → ℂ}, ContinuousOn (Function.uncurry G) (Icc ρ₁ ρ₂ ×ˢ Icc φ₁ φ₂) →
      ∀ ρ ∈ Icc ρ₁ ρ₂, IntervalIntegrable (G ρ) volume φ₁ φ₂ := fun hG ρ hρm ↦
    (hG.comp (continuousOn_const.prodMk continuousOn_id)
      fun φ hφm ↦ ⟨hρm, hφm⟩).intervalIntegrable_of_Icc hφ
  have hprod_int :
      ∀ {G : ℝ → ℝ → ℂ}, ContinuousOn (Function.uncurry G) (Icc ρ₁ ρ₂ ×ˢ Icc φ₁ φ₂) →
      IntervalIntegrable (fun ρ ↦ ∫ φ in φ₁..φ₂, G ρ φ) volume ρ₁ ρ₂ := fun {G} hG ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hρ]
    have hi : Integrable (Function.uncurry G)
        ((volume.restrict (Ioc ρ₁ ρ₂)).prod (volume.restrict (Ioc φ₁ φ₂))) := by
      rw [Measure.prod_restrict]
      exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hφ, Function.uncurry_apply_pair] using
      hi.integral_prod_left
  have hQ_sub : (∫ φ in φ₁..φ₂, Q ρ₂ φ) - ∫ φ in φ₁..φ₂, Q ρ₁ φ =
      ∫ φ in φ₁..φ₂, ∫ ρ in ρ₁..ρ₂, (F ρ φ + deriv (fun ψ ↦ P ρ ψ) φ) := by
    rw [← intervalIntegral.integral_sub (hslice hQ_cont ρ₂ ⟨hρ, le_rfl⟩)
      (hslice hQ_cont ρ₁ ⟨le_rfl, hρ⟩)]
    refine intervalIntegral.integral_congr fun φ hφm ↦ ?_
    rw [uIcc_of_le hφ] at hφm
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ρ hρm ↦ hQ_d ρ (by rwa [uIcc_of_le hρ] at hρm) φ hφm)
      ((hcomp.comp (continuousOn_id.prodMk continuousOn_const)
        fun ρ hρm ↦ ⟨hρm, hφm⟩).intervalIntegrable_of_Icc hρ)).symm
  have hP'_u : ContinuousOn (Function.uncurry fun ρ φ ↦ deriv (fun ψ ↦ P ρ ψ) φ)
      (Icc ρ₁ ρ₂ ×ˢ Icc φ₁ φ₂) := hP'_cont
  have hP_sub : (∫ ρ in ρ₁..ρ₂, (P ρ φ₂ - P ρ φ₁)) =
      ∫ ρ in ρ₁..ρ₂, ∫ φ in φ₁..φ₂, deriv (fun ψ ↦ P ρ ψ) φ :=
    intervalIntegral.integral_congr fun ρ hρm ↦ by
      rw [uIcc_of_le hρ] at hρm
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun φ hφm ↦ (hP_d ρ hρm φ (by rwa [uIcc_of_le hφ] at hφm)).hasDerivAt)
        (hslice hP'_u ρ hρm)).symm
  have hswap : (∫ φ in φ₁..φ₂, ∫ ρ in ρ₁..ρ₂, (F ρ φ + deriv (fun ψ ↦ P ρ ψ) φ)) =
      ∫ ρ in ρ₁..ρ₂, ∫ φ in φ₁..φ₂, (F ρ φ + deriv (fun ψ ↦ P ρ ψ) φ) := by
    simp only [intervalIntegral.integral_of_le hρ, intervalIntegral.integral_of_le hφ]
    refine MeasureTheory.integral_integral_swap ?_
    rw [Measure.prod_restrict]
    have hsw : ContinuousOn (fun p : ℝ × ℝ ↦ F p.2 p.1 + deriv (fun ψ ↦ P p.2 ψ) p.1)
        (Icc φ₁ φ₂ ×ˢ Icc ρ₁ ρ₂) :=
      hcomp.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    exact (hsw.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hsplit : (∫ ρ in ρ₁..ρ₂, ∫ φ in φ₁..φ₂, (F ρ φ + deriv (fun ψ ↦ P ρ ψ) φ)) =
      ∫ ρ in ρ₁..ρ₂, ((∫ φ in φ₁..φ₂, F ρ φ) + ∫ φ in φ₁..φ₂, deriv (fun ψ ↦ P ρ ψ) φ) :=
    intervalIntegral.integral_congr fun ρ hρm ↦ by
      rw [uIcc_of_le hρ] at hρm
      exact intervalIntegral.integral_add (hslice hF_cont ρ hρm) (hslice hP'_u ρ hρm)
  rw [hQ_sub, hswap, hP_sub, hsplit,
    intervalIntegral.integral_add (hprod_int hF_cont) (hprod_int hP'_u), add_sub_cancel_right]

/-- Holomorphic Cauchy and anti-holomorphic Green identities on a compact spiral-polar rectangle
`[ρ₁, ρ₂] × [φ₁, φ₂]` inside an annulus `(a, b)` avoiding branch-point moduli. -/
theorem rect_cauchy_green {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {a b ρ₁ ρ₂ φ₁ φ₂ : ℝ} (ha : 0 ≤ a) (hρ₁ : a < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < b)
    (hφ₁ : 0 < φ₁) (hφ : φ₁ ≤ φ₂) (hφ₂ : φ₂ < 2 * Real.pi)
    (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Ioo a b)
    {F h : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Set.univ \ spiralSlit r))
    (hh : DifferentiableOn ℂ h (Set.univ \ spiralSlit r)) :
    (((∫ φ in φ₁..φ₂, F (spiralPolar r ρ₂ φ) * h (spiralPolar r ρ₂ φ) *
        (Complex.I * spiralPolar r ρ₂ φ)) -
      ∫ φ in φ₁..φ₂, F (spiralPolar r ρ₁ φ) * h (spiralPolar r ρ₁ φ) *
        (Complex.I * spiralPolar r ρ₁ φ)) -
      ∫ ρ in ρ₁..ρ₂,
        (F (spiralPolar r ρ φ₂) * h (spiralPolar r ρ φ₂) * spiralPolarRadDeriv r ρ φ₂ -
          F (spiralPolar r ρ φ₁) * h (spiralPolar r ρ φ₁) * spiralPolarRadDeriv r ρ φ₁) = 0) ∧
    (((∫ φ in φ₁..φ₂, F (spiralPolar r ρ₂ φ) *
        conj (h (spiralPolar r ρ₂ φ) * (Complex.I * spiralPolar r ρ₂ φ))) -
      ∫ φ in φ₁..φ₂, F (spiralPolar r ρ₁ φ) *
        conj (h (spiralPolar r ρ₁ φ) * (Complex.I * spiralPolar r ρ₁ φ))) -
      ∫ ρ in ρ₁..ρ₂,
        (F (spiralPolar r ρ φ₂) * conj (h (spiralPolar r ρ φ₂) * spiralPolarRadDeriv r ρ φ₂) -
          F (spiralPolar r ρ φ₁) * conj (h (spiralPolar r ρ φ₁) * spiralPolarRadDeriv r ρ φ₁)) =
      (-2 * Complex.I) * ∫ ρ in ρ₁..ρ₂, ∫ φ in φ₁..φ₂,
        (ρ : ℂ) * deriv F (spiralPolar r ρ φ) * conj (h (spiralPolar r ρ φ))) := by
  obtain ⟨α₀, c_θ, haff⟩ := spiralAngle_eq_affine_on_Ioo hr havoid
  have hopen := isOpen_compl_spiralSlit r
  let K := Icc ρ₁ ρ₂ ×ˢ Icc φ₁ φ₂
  have hIcc_sub : Icc ρ₁ ρ₂ ⊆ Ioo a b := fun ρ h ↦ ⟨hρ₁.trans_le h.1, h.2.trans_lt hρ₂⟩
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ spiralPolar r p.1 p.2) K (Set.univ \ spiralSlit r) := by
    rintro ⟨ρ, φ⟩ ⟨h1, h2⟩
    exact (bijOn_spiralPolar r).mapsTo
      ⟨ha.trans_lt (hρ₁.trans_le h1.1), hφ₁.trans_le h2.1, h2.2.trans_lt hφ₂⟩
  have hdpr_φ : ∀ ρ φ : ℝ,
      HasDerivAt (fun ψ ↦ spiralPolarRadDeriv r ρ ψ) (Complex.I * spiralPolarRadDeriv r ρ φ) φ :=
    fun ρ φ ↦ ((((hasDerivAt_const φ (spiralAngle r ρ)).add
      (hasDerivAt_id φ)).ofReal_comp.const_mul Complex.I).cexp.const_mul _).congr_deriv (by
        change ((1 : ℂ) + Complex.I * (ρ : ℂ) * (spiralAngleDeriv r ρ : ℂ)) *
          (Complex.exp (Complex.I * ((spiralAngle r ρ + φ : ℝ) : ℂ)) *
            (Complex.I * ((0 + 1 : ℝ) : ℂ))) = _; rw [spiralPolarRadDeriv_def]; push_cast; ring)
  have hp_c : ContinuousOn (fun p : ℝ × ℝ ↦ spiralPolar r p.1 p.2) K :=
    (continuous_spiralPolar r).continuousOn
  have hpr_c : ContinuousOn (fun p : ℝ × ℝ ↦ spiralPolarRadDeriv r p.1 p.2) K :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      ((1 : ℂ) + Complex.I * (p.1 : ℂ) * (c_θ : ℂ)) *
        Complex.exp (Complex.I * ((α₀ + c_θ * p.1 + p.2 : ℝ) : ℂ))).continuousOn.congr
      fun p hp ↦ by
        rw [spiralPolarRadDeriv_def, (haff p.1 (hIcc_sub hp.1)).1, (haff p.1 (hIcc_sub hp.1)).2]
  have hFc := hF.continuousOn.comp hp_c hmaps
  have hhc := hh.continuousOn.comp hp_c hmaps
  have hF'c := (hF.deriv hopen).continuousOn.comp hp_c hmaps
  have hh'c := (hh.deriv hopen).continuousOn.comp hp_c hmaps
  have hF_at : ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ φ ∈ Icc φ₁ φ₂,
      HasDerivAt F (deriv F (spiralPolar r ρ φ)) (spiralPolar r ρ φ) := fun ρ hρm φ hφm ↦
    (hF.differentiableAt (hopen.mem_nhds (hmaps (x := (ρ, φ)) ⟨hρm, hφm⟩))).hasDerivAt
  have hh_at : ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ φ ∈ Icc φ₁ φ₂,
      HasDerivAt h (deriv h (spiralPolar r ρ φ)) (spiralPolar r ρ φ) := fun ρ hρm φ hφm ↦
    (hh.differentiableAt (hopen.mem_nhds (hmaps (x := (ρ, φ)) ⟨hρm, hφm⟩))).hasDerivAt
  constructor
  · let P : ℝ → ℝ → ℂ := fun ρ φ ↦
      F (spiralPolar r ρ φ) * h (spiralPolar r ρ φ) * spiralPolarRadDeriv r ρ φ
    let Q : ℝ → ℝ → ℂ := fun ρ φ ↦
      F (spiralPolar r ρ φ) * h (spiralPolar r ρ φ) * (Complex.I * spiralPolar r ρ φ)
    have hP_d : ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ φ ∈ Icc φ₁ φ₂, HasDerivAt (fun ψ ↦ P ρ ψ)
        (((deriv F (spiralPolar r ρ φ) * h (spiralPolar r ρ φ) +
            F (spiralPolar r ρ φ) * deriv h (spiralPolar r ρ φ)) *
            (Complex.I * spiralPolar r ρ φ)) * spiralPolarRadDeriv r ρ φ +
          F (spiralPolar r ρ φ) * h (spiralPolar r ρ φ) *
            (Complex.I * spiralPolarRadDeriv r ρ φ)) φ := fun ρ hρm φ hφm ↦
      ((((hF_at ρ hρm φ hφm).comp φ (hasDerivAt_spiralPolar_angle r ρ φ)).fun_mul
        ((hh_at ρ hρm φ hφm).comp φ (hasDerivAt_spiralPolar_angle r ρ φ))).fun_mul
        (hdpr_φ ρ φ)).congr_deriv (by simp only [Function.comp_def]; ring)
    have hQ_d : ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ φ ∈ Icc φ₁ φ₂,
        HasDerivAt (fun s ↦ Q s φ) (0 + deriv (fun ψ ↦ P ρ ψ) φ) ρ := fun ρ hρm φ hφm ↦ by
      rw [zero_add, (hP_d ρ hρm φ hφm).deriv]
      have hdr := hasDerivAt_spiralPolar_rad hr havoid (hIcc_sub hρm) φ
      exact ((((hF_at ρ hρm φ hφm).comp ρ hdr).fun_mul
        ((hh_at ρ hρm φ hφm).comp ρ hdr)).fun_mul (hdr.const_mul _)).congr_deriv
        (by simp only [Function.comp_def]; ring)
    have hQ_c : ContinuousOn (Function.uncurry Q) K :=
      (hFc.mul hhc).mul (continuousOn_const.mul hp_c)
    have hP'_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ψ ↦ P p.1 ψ) p.2) K :=
      ((((hF'c.mul hhc).add (hFc.mul hh'c)).mul (continuousOn_const.mul hp_c)).mul hpr_c |>.add
        ((hFc.mul hhc).mul (continuousOn_const.mul hpr_c))).congr
        fun p hp ↦ (hP_d p.1 hp.1 p.2 hp.2).deriv
    have h0_c : ContinuousOn (Function.uncurry fun _ _ : ℝ ↦ (0 : ℂ)) K := continuousOn_const
    simpa [P, Q] using rect_ftc_swap hρ hφ hQ_c h0_c hQ_d
      (fun ρ hρm φ hφm ↦ (hP_d ρ hρm φ hφm).differentiableAt) hP'_c
  · let P : ℝ → ℝ → ℂ := fun ρ φ ↦
      F (spiralPolar r ρ φ) * conj (h (spiralPolar r ρ φ) * spiralPolarRadDeriv r ρ φ)
    let Q : ℝ → ℝ → ℂ := fun ρ φ ↦
      F (spiralPolar r ρ φ) * conj (h (spiralPolar r ρ φ) * (Complex.I * spiralPolar r ρ φ))
    let G : ℝ → ℝ → ℂ := fun ρ φ ↦
      (-2 * Complex.I) * ((ρ : ℂ) * deriv F (spiralPolar r ρ φ) * conj (h (spiralPolar r ρ φ)))
    have hcd : ∀ {u : ℝ → ℂ} {u' : ℂ} {t : ℝ},
        HasDerivAt u u' t → HasDerivAt (fun s ↦ conj (u s)) (conj u') t := fun {u u' t} hd ↦
      ((Complex.conjCLE.hasFDerivAt.comp t hd.hasFDerivAt).hasDerivAt).congr_deriv (by simp)
    have hP_d : ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ φ ∈ Icc φ₁ φ₂, HasDerivAt (fun ψ ↦ P ρ ψ)
        (deriv F (spiralPolar r ρ φ) * (Complex.I * spiralPolar r ρ φ) *
            conj (h (spiralPolar r ρ φ) * spiralPolarRadDeriv r ρ φ) +
          F (spiralPolar r ρ φ) *
            conj (deriv h (spiralPolar r ρ φ) * (Complex.I * spiralPolar r ρ φ) *
                spiralPolarRadDeriv r ρ φ +
              h (spiralPolar r ρ φ) * (Complex.I * spiralPolarRadDeriv r ρ φ))) φ :=
      fun ρ hρm φ hφm ↦
        (((hF_at ρ hρm φ hφm).comp φ (hasDerivAt_spiralPolar_angle r ρ φ)).fun_mul
          (hcd (((hh_at ρ hρm φ hφm).comp φ (hasDerivAt_spiralPolar_angle r ρ φ)).fun_mul
            (hdpr_φ ρ φ)))).congr_deriv (by
              simp only [Function.comp_def, map_add, map_mul])
    have hjac : ∀ ρ ∈ Ioo a b, ∀ φ : ℝ,
        spiralPolarRadDeriv r ρ φ * (conj Complex.I * conj (spiralPolar r ρ φ)) -
          (Complex.I * spiralPolar r ρ φ) * conj (spiralPolarRadDeriv r ρ φ) =
        (-2 * Complex.I) * (ρ : ℂ) := fun ρ hρm φ ↦ by
      rw [spiralPolar_def, spiralPolarRadDeriv_def, (haff ρ hρm).1, (haff ρ hρm).2]
      set u := Complex.exp (Complex.I * ((α₀ + c_θ * ρ + φ : ℝ) : ℂ))
      have hu : u * conj u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖u‖ = 1 from by
          dsimp only [u]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _]; norm_num
      simp only [map_mul, map_add, map_one, Complex.conj_I, Complex.conj_ofReal]
      linear_combination ((-2 * Complex.I) * (ρ : ℂ)) * hu
    have hQ_d : ∀ ρ ∈ Icc ρ₁ ρ₂, ∀ φ ∈ Icc φ₁ φ₂,
        HasDerivAt (fun s ↦ Q s φ) (G ρ φ + deriv (fun ψ ↦ P ρ ψ) φ) ρ := fun ρ hρm φ hφm ↦ by
      rw [(hP_d ρ hρm φ hφm).deriv]
      have hdr := hasDerivAt_spiralPolar_rad hr havoid (hIcc_sub hρm) φ
      refine (((hF_at ρ hρm φ hφm).comp ρ hdr).fun_mul
        (hcd (((hh_at ρ hρm φ hφm).comp ρ hdr).fun_mul (hdr.const_mul _)))).congr_deriv ?_
      simp only [Function.comp_def, map_add, map_mul, G]
      linear_combination (deriv F (spiralPolar r ρ φ) * conj (h (spiralPolar r ρ φ))) *
        hjac ρ (hIcc_sub hρm) φ
    have hconjC := Complex.conjCLE.continuous
    have hQ_c : ContinuousOn (Function.uncurry Q) K :=
      hFc.mul (hconjC.comp_continuousOn (hhc.mul (continuousOn_const.mul hp_c)))
    have hG_c : ContinuousOn (Function.uncurry G) K :=
      continuousOn_const.mul (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        hF'c).mul (hconjC.comp_continuousOn hhc))
    have hP'_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun ψ ↦ P p.1 ψ) p.2) K :=
      (((hF'c.mul (continuousOn_const.mul hp_c)).mul (hconjC.comp_continuousOn (hhc.mul hpr_c))).add
        (hFc.mul (hconjC.comp_continuousOn
          (((hh'c.mul (continuousOn_const.mul hp_c)).mul hpr_c).add
            (hhc.mul (continuousOn_const.mul hpr_c)))))).congr
        fun p hp ↦ (hP_d p.1 hp.1 p.2 hp.2).deriv
    simpa [P, Q, G, intervalIntegral.integral_const_mul] using
      rect_ftc_swap hρ hφ hQ_c hG_c hQ_d
        (fun ρ hρm φ hφm ↦ (hP_d ρ hρm φ hφm).differentiableAt) hP'_c

/-- Rewriting a circle integral `∮ x in C(0, ρ), f x` in spiral-polar angle `φ ∈ [0, 2π]`. -/
theorem circleIntegral_eq_spiralPolar_integral {g : ℕ} (r : Fin (2 * g + 1) → ℂ)
    (ρ : ℝ) (f : ℂ → ℂ) :
    (∮ x in C(0, ρ), f x) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f (spiralPolar r ρ φ) * (Complex.I * spiralPolar r ρ φ) := by
  rw [circleIntegral]
  have hper : Function.Periodic
      (fun θ : ℝ ↦ deriv (circleMap 0 ρ) θ • f (circleMap 0 ρ θ)) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [(hasDerivAt_circleMap 0 ρ (θ + 2 * Real.pi)).deriv,
      (hasDerivAt_circleMap 0 ρ θ).deriv, periodic_circleMap 0 ρ θ]
  have hshift := hper.intervalIntegral_add_eq (spiralAngle r ρ) 0
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun θ : ℝ ↦ deriv (circleMap 0 ρ) θ • f (circleMap 0 ρ θ)) (spiralAngle r ρ)
    (a := 0) (b := 2 * Real.pi)
  rw [zero_add] at hshift; rw [add_zero] at hcomp; rw [← hshift, ← hcomp]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  have hcm : circleMap 0 ρ (spiralAngle r ρ + φ) = spiralPolar r ρ φ := by
    rw [circleMap, spiralPolar_def, zero_add, mul_comm Complex.I]
  rw [(hasDerivAt_circleMap 0 ρ (spiralAngle r ρ + φ)).deriv, hcm, smul_eq_mul,
    mul_comm Complex.I, mul_comm]

private lemma norm_polar_sub_ge_sin {ρ ρ₀ ψ : ℝ} (hρ : ρ₀ / 2 ≤ ρ) (hρ₀ : 0 < ρ₀)
    (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) (θ₀ : ℝ) :
    (ρ₀ / Real.pi) * |ψ| ≤
      ‖(ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ)) -
        (ρ₀ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))‖ := by
  have hfac : (ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ)) -
      (ρ₀ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) =
      Complex.exp (Complex.I * (θ₀ : ℂ)) * ((ρ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) - ρ₀) := by
    rw [ofReal_add, mul_add, Complex.exp_add]; ring
  rw [hfac, norm_mul, mul_comm Complex.I (θ₀ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  set z := (ρ : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) - ρ₀
  have hz_im : z.im = ρ * Real.sin ψ := by
    simp [z, mul_comm Complex.I (ψ : ℂ), Complex.exp_mul_I, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re]
  have hz_re : z.re = ρ * Real.cos ψ - ρ₀ := by
    simp [z, mul_comm Complex.I (ψ : ℂ), Complex.exp_mul_I, Complex.cos_ofReal_re,
      Complex.sin_ofReal_im]
  have hψ_pi : |ψ| ≤ Real.pi := abs_le.mpr ⟨hψ.1.le, hψ.2.le⟩
  by_cases hhalf : |ψ| ≤ Real.pi / 2
  · have hsin : 2 / Real.pi * |ψ| ≤ |Real.sin ψ| := by
      have hlb := Real.mul_le_sin (abs_nonneg ψ) hhalf
      rcases le_total 0 ψ with hnn | hnp
      · rw [abs_of_nonneg hnn] at hψ_pi hlb ⊢
        rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn hψ_pi)]
      · rw [abs_of_nonpos hnp] at hψ_pi hlb ⊢
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hnp) hψ_pi
        rw [Real.sin_neg] at hsn hlb; rw [abs_of_nonpos (by linarith)]; linarith
    calc (ρ₀ / Real.pi) * |ψ| = (ρ₀ / 2) * (2 / Real.pi * |ψ|) := by ring
      _ ≤ ρ * |Real.sin ψ| := mul_le_mul hρ hsin (by positivity) (by linarith)
      _ = |z.im| := by rw [hz_im, abs_mul, abs_of_nonneg (show 0 ≤ ρ by linarith)]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  · push Not at hhalf
    have hcos : Real.cos ψ ≤ 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hhalf.le (by linarith [Real.pi_pos])
    calc (ρ₀ / Real.pi) * |ψ| ≤ (ρ₀ / Real.pi) * Real.pi :=
          mul_le_mul_of_nonneg_left hψ_pi (by positivity)
      _ = ρ₀ := div_mul_cancel₀ _ Real.pi_ne_zero
      _ ≤ -(ρ * Real.cos ψ - ρ₀) := by nlinarith
      _ ≤ |z.re| := by rw [hz_re]; exact neg_le_abs _
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z

private lemma polar_mem_spiralSlit_iff {g : ℕ} (r : Fin (2 * g + 1) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (θ₀ ψ : ℝ) :
    (ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ)) ∈ spiralSlit r ↔
      ∃ m : ℤ, ψ = spiralAngle r ρ - θ₀ + (m : ℝ) * (2 * Real.pi) := by
  constructor
  · intro hmem; rw [mem_spiralSlit_iff] at hmem
    rcases hmem with h0 | ⟨ρ', hρ', heq'⟩
    · exact absurd h0 (mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _))
    · have hnorm : ρ = ρ' := by
        simpa only [norm_polar_eq hρ.le, norm_polar_eq hρ'.le] using congrArg norm heq'
      subst hnorm
      have hexp := mul_left_cancel₀ (ofReal_ne_zero.mpr hρ.ne') heq'
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by
        rw [ofReal_sub, mul_sub, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)] :
        Complex.exp (Complex.I * (((θ₀ + ψ) - spiralAngle r ρ : ℝ) : ℂ)) = 1)
      have him := congrArg Complex.im hm
      simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add,
        mul_assoc, mul_re, sub_zero, intCast_re, intCast_im, re_ofNat, im_ofNat] at him
      exact ⟨m, by linarith⟩
  · rintro ⟨m, rfl⟩; rw [mem_spiralSlit_iff]; right; refine ⟨ρ, hρ, ?_⟩
    rw [show θ₀ + (spiralAngle r ρ - θ₀ + (m : ℝ) * (2 * Real.pi)) =
        spiralAngle r ρ + (m : ℝ) * (2 * Real.pi) by ring,
      ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = m * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma circleIntegral_continuousOn {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (j : Fin g)
    {H : ℂ → ℂ} (hH_cont : ContinuousOn H (Set.univ \ spiralSlit r))
    {M : ℝ} (hM : 0 ≤ M)
    (hH_eval : ∀ x ∉ spiralSlit r, ‖H x‖ ≤ M * ‖x‖ ^ (j.val + 1) / Real.sqrt ‖evalPoly c r x‖) :
    ContinuousOn (fun ρ : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ)) (Ioi 0) := by
  have hopen := isOpen_compl_spiralSlit r
  have hC_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hshift_eq : ∀ (ρ θ₀ : ℝ),
      (∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ)) =
        ∫ ψ in (-Real.pi)..Real.pi,
          H ((ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ))) := fun ρ θ₀ ↦ by
    let q : ℝ → ℂ := fun α ↦ H ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ)))
    have hper : Function.Periodic q (2 * Real.pi) := fun α ↦ by
      dsimp only [q]; rw [ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ)) =
        ∫ α in (spiralAngle r ρ)..(spiralAngle r ρ + 2 * Real.pi), q α := by
      simpa [q, spiralPolar_def] using
        intervalIntegral.integral_comp_add_left q (spiralAngle r ρ) (a := 0) (b := 2 * Real.pi)
    have h2 : (∫ ψ in (-Real.pi)..Real.pi, q (θ₀ + ψ)) =
        ∫ α in (θ₀ - Real.pi)..(θ₀ - Real.pi + 2 * Real.pi), q α := by
      have hsub := intervalIntegral.integral_comp_add_left q θ₀ (a := -Real.pi) (b := Real.pi)
      rwa [show θ₀ + -Real.pi = θ₀ - Real.pi by ring,
        show θ₀ + Real.pi = θ₀ - Real.pi + 2 * Real.pi by ring] at hsub
    rw [h1, h2]; exact hper.intervalIntegral_add_eq (spiralAngle r ρ) (θ₀ - Real.pi)
  intro ρ₀ hρ₀
  have hρ₀_pos : 0 < ρ₀ := hρ₀
  refine ContinuousAt.continuousWithinAt ?_
  set θ₀ := spiralAngle r ρ₀
  obtain ⟨η, hη_pos, hη_half, hη_sep⟩ := exists_pos_min_finset
    (fun k : Fin (2 * g + 1) ↦ ‖r k‖ ≠ ρ₀) (fun k ↦ |‖r k‖ - ρ₀| / 2)
    (fun k hk ↦ half_pos (abs_pos.mpr (sub_ne_zero.mpr hk))) (ρ₀ / 2) (half_pos hρ₀_pos)
  rw [ContinuousAt, hshift_eq ρ₀ θ₀,
    show (fun ρ : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ)) =
      fun ρ : ℝ ↦ ∫ ψ in (-Real.pi)..Real.pi,
        H ((ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ))) from
    funext fun ρ ↦ hshift_eq ρ θ₀]
  set c_sin := min η (ρ₀ / Real.pi)
  have hc_sin_pos : 0 < c_sin := lt_min hη_pos (by positivity)
  let bound : ℝ → ℝ := fun ψ ↦
    M * (ρ₀ + η) ^ (j.val + 1) / Real.sqrt (‖c‖ * η ^ (2 * g) * (c_sin / Real.pi)) *
      (Real.sqrt |ψ|)⁻¹
  have hbound_int : IntervalIntegrable bound volume (-Real.pi) Real.pi := by
    have h0 := integrableOn_inv_sqrt_abs_sub 0 Real.pi_pos
    simp only [sub_zero, zero_sub, zero_add] at h0
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    exact h0.const_mul _
  have hE_null : ∀ ρ : ℝ, 0 < ρ →
      volume {ψ : ℝ | (ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ)) ∈
        spiralSlit r} = 0 := fun ρ hρ_pos ↦
    measure_mono_null (fun ψ h ↦ by
      obtain ⟨m, hm⟩ := (polar_mem_spiralSlit_iff r hρ_pos θ₀ ψ).mp h; exact ⟨m, hm.symm⟩)
      ((Set.countable_range _).measure_zero volume)
  have hsep_z : ∀ {ρ : ℝ}, ρ ∈ Ioo (ρ₀ - η) (ρ₀ + η) → ∀ {z : ℂ}, ‖z‖ = ρ →
      ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ ρ₀ → η ≤ ‖z - r k‖ := fun {ρ} hρ {z} hz k hne ↦ by
    have h1 : |ρ - ρ₀| < η := abs_lt.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have h3 := abs_norm_sub_norm_le z (r k); rw [hz] at h3
    have htri : |‖r k‖ - ρ₀| ≤ |ρ - ‖r k‖| + |ρ - ρ₀| := by
      simpa [abs_sub_comm ‖r k‖ ρ] using abs_add_le (‖r k‖ - ρ) (ρ - ρ₀)
    linarith [hη_sep k hne]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (ι := ℝ) (l := 𝓝 ρ₀)
    (F := fun ρ ψ ↦ H ((ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ))))
    bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhds (show ρ₀ - η < ρ₀ by linarith) (show ρ₀ < ρ₀ + η by linarith)]
      with ρ hρ
    let E : Set ℝ :=
      {ψ : ℝ | (ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ)) ∈ spiralSlit r}
    rw [Measure.restrict_congr_set (ae_eq_of_subset_sdiff_null Set.sdiff_subset
      (measure_mono_null (fun x hx ↦ by
        simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1)
        (hE_null ρ (by linarith [hρ.1, hη_half]))))]
    exact ((hH_cont.comp (by fun_prop : Continuous _).continuousOn
      (s := Ι (-Real.pi) Real.pi \ E) fun ψ hψ ↦ ⟨mem_univ _, hψ.2⟩)).aestronglyMeasurable
      (measurableSet_uIoc.diff ((isClosed_spiralSlit r).preimage (by fun_prop)).measurableSet)
  · filter_upwards [Ioo_mem_nhds (show ρ₀ - η < ρ₀ by linarith) (show ρ₀ < ρ₀ + η by linarith)]
      with ρ hρ
    have hρ_pos : 0 < ρ := by linarith [hρ.1, hη_half]
    filter_upwards [compl_mem_ae_iff.mpr (hE_null ρ hρ_pos),
      compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with ψ hz_not hψ0 hψpi hψu
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hψu
    have hψ_ioo : ψ ∈ Ioo (-Real.pi) Real.pi := ⟨hψu.1, lt_of_le_of_ne hψu.2 hψpi⟩
    set z := (ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ))
    have hz_norm : ‖z‖ = ρ := norm_polar_eq hρ_pos.le _
    have hprod_ge : η ^ (2 * g) * (c_sin / Real.pi * |ψ|) ≤
        ∏ k : Fin (2 * g + 1), ‖z - r k‖ := by
      have hψ_pos : 0 < |ψ| := abs_pos.mpr hψ0
      by_cases hex : ∃ k₀ : Fin (2 * g + 1), ‖r k₀‖ = ρ₀
      · obtain ⟨k₀, hk₀⟩ := hex
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖z - r k‖) (Finset.mem_univ k₀),
          mul_comm ‖z - r k₀‖]
        refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        · simpa using pow_le_finset_prod (Finset.univ.erase k₀) hη_pos.le
            (f := fun k ↦ ‖z - r k‖) fun k hk ↦ hsep_z hρ hz_norm k fun heq ↦
              (Finset.mem_erase.mp hk).1 (hr.injective (by
                rcases lt_trichotomy k k₀ with h1 | h2 | h3
                · exact absurd (heq.trans hk₀.symm) (hr h1).ne
                · exact congrArg r h2
                · exact absurd (heq.trans hk₀.symm) (hr h3).ne'))
        · have hrk₀ : r k₀ = (ρ₀ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) := by
            rw [eq_norm_mul_exp_spiralArg r k₀, hk₀]
            congr 3; dsimp only [θ₀]; rw [← hk₀, spiralAngle_norm_eq hr k₀]
          rw [hrk₀]
          exact (mul_le_mul_of_nonneg_right ((div_le_self hc_sin_pos.le
            (by linarith [Real.two_le_pi])).trans (min_le_right _ _)) hψ_pos.le).trans
            (norm_polar_sub_ge_sin (by linarith [hρ.1, hη_half]) hρ₀_pos hψ_ioo θ₀)
      · push Not at hex
        have hall : η ^ (2 * g + 1) ≤ ∏ k : Fin (2 * g + 1), ‖z - r k‖ := by
          simpa using pow_le_finset_prod Finset.univ hη_pos.le (f := fun k ↦ ‖z - r k‖)
            fun k _ ↦ hsep_z hρ hz_norm k (hex k)
        refine le_trans ?_ hall; rw [pow_succ]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hη_pos.le _)
        calc c_sin / Real.pi * |ψ| ≤ η / Real.pi * Real.pi :=
              mul_le_mul (div_le_div_of_nonneg_right (min_le_left _ _) Real.pi_pos.le)
                (abs_le.mpr ⟨hψ_ioo.1.le, hψ_ioo.2.le⟩) hψ_pos.le (by positivity)
          _ = η := div_mul_cancel₀ _ Real.pi_ne_zero
    have hden_ge : Real.sqrt (‖c‖ * η ^ (2 * g) * (c_sin / Real.pi)) * Real.sqrt |ψ| ≤
        Real.sqrt ‖evalPoly c r z‖ := by
      rw [← Real.sqrt_mul (by positivity), norm_evalPoly]
      exact Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hprod_ge hC_pos.le])
    calc ‖H z‖ ≤ M * ‖z‖ ^ (j.val + 1) / Real.sqrt ‖evalPoly c r z‖ := hH_eval z hz_not
      _ ≤ M * (ρ₀ + η) ^ (j.val + 1) /
            (Real.sqrt (‖c‖ * η ^ (2 * g) * (c_sin / Real.pi)) * Real.sqrt |ψ|) :=
          div_le_div₀ (by positivity)
            (by rw [hz_norm]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ.2.le _) hM)
            (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (abs_pos.mpr hψ0)))
            hden_ge
      _ = bound ψ := by dsimp only [bound]; rw [div_mul_eq_div_div, div_eq_mul_inv]
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with ψ hψ0 hψpi hψu
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hψu
    have hψ_ioo : ψ ∈ Ioo (-Real.pi) Real.pi := ⟨hψu.1, lt_of_le_of_ne hψu.2 hψpi⟩
    have hz₀_not : (ρ₀ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ)) ∉ spiralSlit r := by
      intro hmem; obtain ⟨m, hm⟩ := (polar_mem_spiralSlit_iff r hρ₀_pos θ₀ ψ).mp hmem
      simp only [θ₀, sub_self, zero_add] at hm
      have hm1 : m < 1 := by exact_mod_cast (by nlinarith [hψ_ioo.2, Real.pi_pos] : (m : ℝ) < 1)
      have hm2 : -1 < m := by
        exact_mod_cast (by nlinarith [hψ_ioo.1, Real.pi_pos] : (-1 : ℝ) < (m : ℝ))
      have hm0 : m = 0 := by omega
      rw [hm0, Int.cast_zero, zero_mul] at hm; exact hψ0 hm
    exact (ContinuousAt.comp (g := H)
      (f := fun ρ : ℝ ↦ (ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ)))
      (hH_cont.continuousAt (hopen.mem_nhds ⟨mem_univ _, hz₀_not⟩))
      (by fun_prop : Continuous fun ρ : ℝ ↦
        (ρ : ℂ) * Complex.exp (Complex.I * ((θ₀ + ψ : ℝ) : ℂ))).continuousAt).tendsto

private lemma circleIntegral_tendsto_zero {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (j : Fin g)
    {H : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hH_eval : ∀ x ∉ spiralSlit r, ‖H x‖ ≤ M * ‖x‖ ^ (j.val + 1) / Real.sqrt ‖evalPoly c r x‖) :
    Tendsto (fun ρ : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ))
      (𝓝[>] 0) (𝓝 0) := by
  have hC_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hvol_2pi : volume.real (Ioo (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
    rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 j
  set δ₀ := if ‖r 0‖ = 0 then ‖r ⟨1, by omega⟩‖ / 2 else min (‖r 0‖ / 2) (‖r ⟨1, by omega⟩‖ / 2)
  have hδ₀_pos : 0 < δ₀ := by
    have h1 := half_pos (hr.norm_pos_of_ne_zero (k := ⟨1, by omega⟩)
      (by intro h; simp [Fin.ext_iff] at h))
    dsimp only [δ₀]; split_ifs with h0; · exact h1
    · exact lt_min (half_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))) h1
  set K₀ := M / Real.sqrt (‖c‖ * δ₀ ^ (2 * g))
  have hlim0 : Tendsto (fun ρ : ℝ ↦ K₀ * Real.sqrt ρ * (2 * Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun ρ : ℝ ↦ K₀ * Real.sqrt ρ * (2 * Real.pi)) 0 := by fun_prop
    simpa only [Real.sqrt_zero, mul_zero, zero_mul] using
      h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos one_pos)] with ρ ⟨hρ_pos, hρ_lt⟩
  have hρ_δ₀ : ρ < δ₀ := hρ_lt.trans_le (min_le_left _ _)
  have hρ_1 : ρ < 1 := hρ_lt.trans_le (min_le_right _ _)
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume) (hs := measure_Ioo_lt_top)
    fun φ hφ ↦ ?_).trans_eq (by rw [hvol_2pi])
  have hnot : spiralPolar r ρ φ ∉ spiralSlit r :=
    ((bijOn_spiralPolar r).mapsTo (x := (ρ, φ)) ⟨hρ_pos, hφ⟩).2
  have hprod_ge : ρ * δ₀ ^ (2 * g) ≤ ∏ k : Fin (2 * g + 1), ‖spiralPolar r ρ φ - r k‖ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]
    refine mul_le_mul ?_ ?_ (pow_nonneg hδ₀_pos.le _) (norm_nonneg _)
    · by_cases h0 : ‖r 0‖ = 0
      · rw [norm_eq_zero.mp h0, sub_zero, norm_spiralPolar r hρ_pos.le φ]
      · have hδ_le : δ₀ ≤ ‖r 0‖ / 2 := by
          dsimp only [δ₀]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h0]; exact min_le_left _ _
        have h1 := norm_sub_norm_le (r 0) (spiralPolar r ρ φ)
        rw [norm_sub_rev, norm_spiralPolar r hρ_pos.le φ] at h1; linarith
    · simpa using pow_le_finset_prod (Finset.univ.erase (0 : Fin (2 * g + 1))) hδ₀_pos.le
        (f := fun k ↦ ‖spiralPolar r ρ φ - r k‖) fun k hk ↦ by
          have hle := hr.monotone (show (⟨1, by omega⟩ : Fin (2 * g + 1)) ≤ k from by
            change 1 ≤ k.val
            have : k.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h); omega)
          have hδ_le : δ₀ ≤ ‖r ⟨1, by omega⟩‖ / 2 := by
            dsimp only [δ₀]; split_ifs; · exact le_rfl
            · exact min_le_right _ _
          have h1 := norm_sub_norm_le (r k) (spiralPolar r ρ φ)
          rw [norm_sub_rev, norm_spiralPolar r hρ_pos.le φ] at h1; linarith
  have hden_ge : Real.sqrt (‖c‖ * δ₀ ^ (2 * g)) * Real.sqrt ρ ≤
      Real.sqrt ‖evalPoly c r (spiralPolar r ρ φ)‖ := by
    rw [← Real.sqrt_mul (by positivity), norm_evalPoly]
    exact Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hprod_ge hC_pos.le])
  have hpow : ρ ^ (j.val + 1) ≤ ρ := by
    calc ρ ^ (j.val + 1) = ρ ^ j.val * ρ := pow_succ ρ j.val
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right (pow_le_one₀ hρ_pos.le hρ_1.le) hρ_pos.le
      _ = ρ := one_mul ρ
  calc ‖H (spiralPolar r ρ φ)‖
      ≤ M * ρ ^ (j.val + 1) / Real.sqrt ‖evalPoly c r (spiralPolar r ρ φ)‖ := by
        simpa [norm_spiralPolar r hρ_pos.le φ] using hH_eval _ hnot
    _ ≤ M * ρ / (Real.sqrt (‖c‖ * δ₀ ^ (2 * g)) * Real.sqrt ρ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hM) (by positivity) hden_ge
    _ = K₀ * Real.sqrt ρ := by
        have h1 : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
        have h2 : Real.sqrt (‖c‖ * δ₀ ^ (2 * g)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hC_pos (pow_pos hδ₀_pos _))).ne'
        dsimp only [K₀]; field_simp [h1, h2]; rw [Real.sq_sqrt hρ_pos.le]

private lemma circleIntegral_tendsto_atTop {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (j : Fin g)
    {H : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hH_eval : ∀ x ∉ spiralSlit r, ‖H x‖ ≤ M * ‖x‖ ^ (j.val + 1) / Real.sqrt ‖evalPoly c r x‖) :
    Tendsto (fun ρ : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ))
      atTop (𝓝 0) := by
  have hC_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hvol_2pi : volume.real (Ioo (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
    rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  set R₀ := 2 * ‖r (Fin.last (2 * g))‖ + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [norm_nonneg (r (Fin.last (2 * g)))]
  set K_inf := M * (2 : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / Real.sqrt ‖c‖
  have hlim_inf : Tendsto (fun ρ : ℝ ↦ K_inf * ρ ^ (-(1 / 2 : ℝ)) * (2 * Real.pi))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K_inf).mul_const
        (2 * Real.pi)
  refine squeeze_zero_norm' ?_ hlim_inf
  filter_upwards [Ioi_mem_atTop R₀] with ρ hρ
  have hρ_R₀ : R₀ < ρ := hρ
  have hρ_pos : 0 < ρ := hR₀_pos.trans hρ_R₀
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume) (hs := measure_Ioo_lt_top)
    fun φ hφ ↦ ?_).trans_eq (by rw [hvol_2pi])
  have hnot : spiralPolar r ρ φ ∉ spiralSlit r :=
    ((bijOn_spiralPolar r).mapsTo (x := (ρ, φ)) ⟨hρ_pos, hφ⟩).2
  have hsqrt_ge : Real.sqrt ‖c‖ * (ρ / 2) ^ ((2 * g + 1 : ℝ) / 2) ≤
      Real.sqrt ‖evalPoly c r (spiralPolar r ρ φ)‖ :=
    (sqrt_evalPoly_ge_of_large hc hr hρ_R₀).trans (Real.sqrt_le_sqrt (by
      rw [norm_evalPoly]; exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          simpa [norm_spiralPolar r hρ_pos.le φ] using
            abs_norm_sub_norm_le (spiralPolar r ρ φ) (r k)) hC_pos.le))
  have hpow : ρ ^ (j.val + 1) ≤ ρ ^ (g : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (by dsimp [R₀] at hρ_R₀; linarith [norm_nonneg (r (Fin.last (2 * g)))])
      (Nat.cast_le.mpr j.isLt)
  calc ‖H (spiralPolar r ρ φ)‖
      ≤ M * ρ ^ (j.val + 1) / Real.sqrt ‖evalPoly c r (spiralPolar r ρ φ)‖ := by
        simpa [norm_spiralPolar r hρ_pos.le φ] using hH_eval _ hnot
    _ ≤ M * ρ ^ (g : ℝ) / (Real.sqrt ‖c‖ * (ρ / 2) ^ ((2 * g + 1 : ℝ) / 2)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hM) (by positivity) hsqrt_ge
    _ = K_inf * (ρ ^ (g : ℝ) / ρ ^ ((2 * g + 1 : ℝ) / 2)) := by
        dsimp only [K_inf]; rw [Real.div_rpow hρ_pos.le (by positivity)]
        field_simp [(Real.sqrt_pos.mpr hC_pos).ne']
    _ = K_inf * ρ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_sub hρ_pos]; congr 2; ring

/-- Continuity on `(0, ∞)` and vanishing limits as `ρ → 0⁺` and `ρ → ∞` for spiral-polar circle
integrals dominated by `M * ‖x‖^(j + 1) / ‖spiralSqrt c r x‖`. -/
theorem circleIntegral_continuous_and_limits {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (j : Fin g)
    {H : ℂ → ℂ} (hH_cont : ContinuousOn H (Set.univ \ spiralSlit r))
    {M : ℝ} (hM : 0 ≤ M)
    (hH_le : ∀ x ∉ spiralSlit r, ‖H x‖ ≤ M * ‖x‖ ^ (j.val + 1) / ‖spiralSqrt c r x‖) :
    ContinuousOn (fun ρ : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ)) (Ioi 0) ∧
    Tendsto (fun ρ : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ρ : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), H (spiralPolar r ρ φ)) atTop (𝓝 0) := by
  have hH_eval : ∀ x ∉ spiralSlit r,
      ‖H x‖ ≤ M * ‖x‖ ^ (j.val + 1) / Real.sqrt ‖evalPoly c r x‖ := fun x hx ↦ by
    have hsq : ‖spiralSqrt c r x‖ ^ 2 = ‖evalPoly c r x‖ := by
      rw [← norm_pow, spiralSqrt_sq c hr fun h ↦ hx (spiralBranchCuts_subset_spiralSlit hr h),
        evalPoly_def]
    simpa only [← hsq, Real.sqrt_sq (norm_nonneg _)] using hH_le x hx
  exact ⟨circleIntegral_continuousOn hc hr j hH_cont hM hH_eval,
    circleIntegral_tendsto_zero hc hr j hM hH_eval,
    circleIntegral_tendsto_atTop hc hr j hM hH_eval⟩

/-- Telescoping a strip-level radial increment identity `I ρ₂ - I ρ₁ = ∫_{ρ₁}^{ρ₂} J` across all
branch-point radii `‖r k‖`. -/
theorem telescoping_strip_integral {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    {I J : ℝ → ℂ} (hI : ContinuousOn I (Ioi 0)) (hJ : IntegrableOn J (Ioi 0) volume)
    (hstrip : ∀ a b : ℝ, 0 ≤ a → a < b → (∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Ioo a b) →
      ∀ ρ₁ ρ₂ : ℝ, a < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < b → I ρ₂ - I ρ₁ = ∫ s in ρ₁..ρ₂, J s) :
    ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ ≤ ρ₂ → I ρ₂ - I ρ₁ = ∫ s in ρ₁..ρ₂, J s := by
  have hclosed : ∀ a b : ℝ, 0 < a → a ≤ b → (∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Ioo a b) →
      I b - I a = ∫ s in a..b, J s := by
    intro a b ha hab havoid; rcases hab.eq_or_lt with rfl | hlt; · simp
    set m := (a + b) / 2
    have hm1 : a < m := by dsimp [m]; linarith
    have hm2 : m < b := by dsimp [m]; linarith
    have hJ_int : IntervalIntegrable J volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
        (hJ.mono_set fun s hs ↦ ha.trans hs.1)
    have hprim : ContinuousOn (fun x : ℝ ↦ ∫ s in m..x, J s) (Icc a b) := by
      simpa only [uIcc_of_le hlt.le] using
        intervalIntegral.continuousOn_primitive_interval' hJ_int
          (by rw [uIcc_of_le hlt.le]; exact ⟨hm1.le, hm2.le⟩)
    have hright : I b - I m = ∫ s in m..b, J s := tendsto_nhds_unique
      ((((hI.continuousAt (isOpen_Ioi.mem_nhds (ha.trans hlt))).tendsto.mono_left
          nhdsWithin_le_nhds).sub tendsto_const_nhds).congr' (by
        filter_upwards [Ioo_mem_nhdsLT hm2] with ρ₂ hρ₂
        exact hstrip a b ha.le hlt havoid m ρ₂ hm1 hρ₂.1.le hρ₂.2))
      ((hprim b ⟨hlt.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT hlt) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)))
    have hneg : ContinuousOn (fun x : ℝ ↦ -(∫ s in m..x, J s)) (Icc a b) := hprim.neg
    have hleft : I m - I a = ∫ s in a..m, J s := tendsto_nhds_unique
      ((tendsto_const_nhds.sub ((hI.continuousAt (isOpen_Ioi.mem_nhds ha)).tendsto.mono_left
          nhdsWithin_le_nhds)).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hm1] with ρ₁ hρ₁
        exact hstrip a b ha.le hlt havoid ρ₁ m hρ₁.1 hρ₁.2.le hm2))
      (by simpa only [← intervalIntegral.integral_symm] using
        ((hneg a ⟨le_rfl, hlt.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsGT hlt) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩))))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hJ_int.mono_set (by
        rw [uIcc_of_le hm1.le, uIcc_of_le hlt.le]; exact Icc_subset_Icc_right hm2.le))
      (hJ_int.mono_set (by
        rw [uIcc_of_le hm2.le, uIcc_of_le hlt.le]; exact Icc_subset_Icc_left hm1.le))
    linear_combination hleft + hright + hadd
  suffices h : ∀ n : ℕ, n ≤ 2 * g + 1 → ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ ≤ ρ₂ →
      (∀ k : Fin (2 * g + 1), n ≤ k.val → ‖r k‖ ∉ Ioo ρ₁ ρ₂) →
      I ρ₂ - I ρ₁ = ∫ s in ρ₁..ρ₂, J s from
    fun ρ₁ ρ₂ h1 h2 ↦ h (2 * g + 1) le_rfl ρ₁ ρ₂ h1 h2 fun k hk ↦ absurd k.isLt (not_lt.mpr hk)
  intro n hn; induction n with
  | zero => exact fun ρ₁ ρ₂ h1 h2 hav ↦ hclosed ρ₁ ρ₂ h1 h2 fun k ↦ hav k (Nat.zero_le _)
  | succ n ih =>
    intro ρ₁ ρ₂ h1 h2 hav; let kn : Fin (2 * g + 1) := ⟨n, hn⟩
    by_cases hmem : ‖r kn‖ ∈ Ioo ρ₁ ρ₂
    · have hL := ih (by omega) ρ₁ ‖r kn‖ h1 hmem.1.le fun k hk hm ↦
        (eq_or_lt_of_le hk).elim (fun h ↦ hm.2.ne (congrArg (fun j ↦ ‖r j‖) (Fin.ext h.symm)))
          (fun h ↦ hav k h ⟨hm.1, hm.2.trans hmem.2⟩)
      have hR := ih (by omega) ‖r kn‖ ρ₂ (h1.trans hmem.1) hmem.2.le fun k hk hm ↦
        (eq_or_lt_of_le hk).elim (fun h ↦ hm.1.ne (congrArg (fun j ↦ ‖r j‖) (Fin.ext h)))
          (fun h ↦ hav k h ⟨hmem.1.trans hm.1, hm.2⟩)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hmem.1.le).mpr
          (hJ.mono_set fun s hs ↦ h1.trans hs.1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hmem.2.le).mpr
          (hJ.mono_set fun s hs ↦ (h1.trans hmem.1).trans hs.1))
      linear_combination hL + hR + hadd
    · exact ih (by omega) ρ₁ ρ₂ h1 h2 fun k hk ↦
        (eq_or_lt_of_le hk).elim (fun hEq ↦ (show k = kn from Fin.ext hEq.symm) ▸ hmem) (hav k)

/-- Global Lipschitz bound for `spiralAngle r` on `ℝ`. -/
theorem abs_spiralAngle_sub_le {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    ∃ C_θ : ℝ, 0 ≤ C_θ ∧
      ∀ ρ₁ ρ₂ : ℝ, |spiralAngle r ρ₂ - spiralAngle r ρ₁| ≤ C_θ * |ρ₂ - ρ₁| := by
  obtain ⟨C_θ, _, hC_nn, _, hdl, _⟩ := norm_spiralPolarRadDeriv_le hr
  have hseg : ∀ a b : ℝ, a ≤ b → (∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Ioo a b) →
      |spiralAngle r b - spiralAngle r a| ≤ C_θ * (b - a) := fun a b hab hav ↦ by
    rcases hab.eq_or_lt with rfl | hlt; · simp
    obtain ⟨α₀, c_θ, haff⟩ := spiralAngle_eq_affine_on_Ioo hr hav
    have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hc_le : |c_θ| ≤ C_θ := by rw [← (haff _ hm).2]; exact hdl _
    have hlim : ∀ {x : ℝ} (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 x → (∀ᶠ t in l, t ∈ Ioo a b) →
        spiralAngle r x = α₀ + c_θ * x := fun {x} l _ hl hev ↦ tendsto_nhds_unique
      (((continuous_spiralAngle r).continuousAt.tendsto.mono_left hl).congr'
        (hev.mono fun t ht ↦ (haff t ht).1))
      ((by fun_prop : Continuous fun t : ℝ ↦ α₀ + c_θ * t).continuousAt.tendsto.mono_left hl)
    have ha := hlim (𝓝[>] a) nhdsWithin_le_nhds (Ioo_mem_nhdsGT hlt)
    have hb := hlim (𝓝[<] b) nhdsWithin_le_nhds (Ioo_mem_nhdsLT hlt)
    rw [ha, hb, show α₀ + c_θ * b - (α₀ + c_θ * a) = c_θ * (b - a) by ring, abs_mul,
      abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right hc_le (sub_nonneg.mpr hlt.le)
  have hle_all : ∀ n : ℕ, n ≤ 2 * g + 1 → ∀ a b : ℝ, a ≤ b →
      (∀ k : Fin (2 * g + 1), n ≤ k.val → ‖r k‖ ∉ Ioo a b) →
      |spiralAngle r b - spiralAngle r a| ≤ C_θ * (b - a) := by
    intro n hn; induction n with
    | zero => exact fun a b hab hav ↦ hseg a b hab fun k ↦ hav k (Nat.zero_le _)
    | succ n ih =>
      intro a b hab hav; let kn : Fin (2 * g + 1) := ⟨n, hn⟩
      by_cases hmem : ‖r kn‖ ∈ Ioo a b
      · have hL := ih (by omega) a ‖r kn‖ hmem.1.le fun k hk hm ↦
          (eq_or_lt_of_le hk).elim (fun h ↦ hm.2.ne (congrArg (fun j ↦ ‖r j‖) (Fin.ext h.symm)))
            (fun h ↦ hav k h ⟨hm.1, hm.2.trans hmem.2⟩)
        have hR := ih (by omega) ‖r kn‖ b hmem.2.le fun k hk hm ↦
          (eq_or_lt_of_le hk).elim (fun h ↦ hm.1.ne (congrArg (fun j ↦ ‖r j‖) (Fin.ext h)))
            (fun h ↦ hav k h ⟨hmem.1.trans hm.1, hm.2⟩)
        calc |spiralAngle r b - spiralAngle r a|
            = |(spiralAngle r b - spiralAngle r ‖r kn‖) +
                (spiralAngle r ‖r kn‖ - spiralAngle r a)| := by ring_nf
          _ ≤ |spiralAngle r b - spiralAngle r ‖r kn‖| +
                |spiralAngle r ‖r kn‖ - spiralAngle r a| := abs_add_le _ _
          _ ≤ C_θ * (b - ‖r kn‖) + C_θ * (‖r kn‖ - a) := add_le_add hR hL
          _ = C_θ * (b - a) := by ring
      · exact ih (by omega) a b hab fun k hk ↦
          (eq_or_lt_of_le hk).elim (fun hEq ↦ (show k = kn from Fin.ext hEq.symm) ▸ hmem) (hav k)
  refine ⟨C_θ, hC_nn, fun ρ₁ ρ₂ ↦ ?_⟩
  rcases le_total ρ₁ ρ₂ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle_all (2 * g + 1) le_rfl ρ₁ ρ₂ h fun k hk ↦ absurd k.isLt (not_lt.mpr hk)
  · rw [abs_sub_comm, abs_sub_comm ρ₂ ρ₁, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle_all (2 * g + 1) le_rfl ρ₂ ρ₁ h fun k hk ↦ absurd k.isLt (not_lt.mpr hk)

private lemma spiralPolarAngle_eventuallyEq {g : ℕ} (r : Fin (2 * g + 1) → ℂ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ spiralSlit r) :
    spiralPolarAngle r =ᶠ[𝓝 z₀]
      fun z ↦ spiralPolarAngle r z₀ + spiralAngle r ‖z₀‖ - spiralAngle r ‖z‖ +
        Complex.arg (z / z₀) := by
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hz₀ ((mem_spiralSlit_iff r z₀).mpr (Or.inl h))
  let ψ : ℂ → ℝ := fun z ↦
    spiralPolarAngle r z₀ + spiralAngle r ‖z₀‖ - spiralAngle r ‖z‖ + Complex.arg (z / z₀)
  have harg_cont : ContinuousAt (fun z : ℂ ↦ Complex.arg (z / z₀)) z₀ :=
    ContinuousAt.comp (g := Complex.arg) (f := fun z ↦ z / z₀)
      (by rw [div_self hz₀_ne]; exact Complex.continuousAt_arg (Or.inl zero_lt_one))
      (continuousAt_id.div_const z₀)
  have hψ_cont : ContinuousAt ψ z₀ :=
    ((continuousAt_const.sub ((continuous_spiralAngle r).continuousAt.comp
      continuous_norm.continuousAt)).add harg_cont)
  have hψ_val : ψ z₀ = spiralPolarAngle r z₀ := by
    simp only [ψ, div_self hz₀_ne, Complex.arg_one]; ring
  have hmem_ioo : ∀ᶠ z in 𝓝 z₀, ψ z ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
    hψ_cont.eventually (isOpen_Ioo.mem_nhds (hψ_val ▸ spiralPolarAngle_mem_Ioo r hz₀))
  have hne_ev : ∀ᶠ z in 𝓝 z₀, z ≠ 0 := isOpen_ne.mem_nhds hz₀_ne
  filter_upwards [hmem_ioo, hne_ev] with z hz_ioo hz_ne
  have hrec : spiralPolar r ‖z‖ (ψ z) = z := by
    rw [spiralPolar_def, show spiralAngle r ‖z‖ + ψ z =
        (spiralAngle r ‖z₀‖ + spiralPolarAngle r z₀) + Complex.arg (z / z₀) by dsimp [ψ]; ring,
      ofReal_add, mul_add, Complex.exp_add]
    have hz₀_n : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀_ne)
    set e₀ := Complex.exp (Complex.I * ((spiralAngle r ‖z₀‖ + spiralPolarAngle r z₀ : ℝ) : ℂ))
    have hz₀_eq : (‖z₀‖ : ℂ) * e₀ = z₀ := by
      simpa [spiralPolar_def, e₀] using spiralPolar_norm_spiralPolarAngle r z₀
    calc (‖z‖ : ℂ) * (e₀ * Complex.exp (Complex.I * (Complex.arg (z / z₀) : ℂ)))
        = ((‖z₀‖ : ℂ) * e₀) *
            (((‖z‖ : ℂ) / (‖z₀‖ : ℂ)) * Complex.exp ((Complex.arg (z / z₀) : ℂ) * Complex.I)) := by
          rw [mul_comm Complex.I (Complex.arg (z / z₀) : ℂ)]; field_simp [hz₀_n]
      _ = z₀ * ((‖z / z₀‖ : ℂ) * Complex.exp ((Complex.arg (z / z₀) : ℂ) * Complex.I)) := by
          rw [hz₀_eq, norm_div, Complex.ofReal_div]
      _ = z₀ * (z / z₀) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = z := mul_div_cancel₀ z hz₀_ne
  exact (hrec ▸ (spiralPolarAngle_spiralPolar r (norm_pos_iff.mpr hz_ne) hz_ioo).symm).symm

/-- Continuity of `spiralPolarAngle r` at every point off `spiralSlit r`. -/
theorem continuousAt_spiralPolarAngle {g : ℕ} (r : Fin (2 * g + 1) → ℂ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ spiralSlit r) : ContinuousAt (spiralPolarAngle r) z₀ := by
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hz₀ ((mem_spiralSlit_iff r z₀).mpr (Or.inl h))
  have harg_cont : ContinuousAt (fun z : ℂ ↦ Complex.arg (z / z₀)) z₀ :=
    ContinuousAt.comp (g := Complex.arg) (f := fun z ↦ z / z₀)
      (by rw [div_self hz₀_ne]; exact Complex.continuousAt_arg (Or.inl zero_lt_one))
      (continuousAt_id.div_const z₀)
  have hψ_cont : ContinuousAt (fun z ↦
      spiralPolarAngle r z₀ + spiralAngle r ‖z₀‖ - spiralAngle r ‖z‖ + Complex.arg (z / z₀)) z₀ :=
    (continuousAt_const.sub ((continuous_spiralAngle r).continuousAt.comp
      continuous_norm.continuousAt)).add harg_cont
  exact hψ_cont.congr (spiralPolarAngle_eventuallyEq r hz₀).symm

/-- Local Lipschitz estimate `spiralPolarAngle r z - spiralPolarAngle r z₀ = O(z - z₀)` at every
point `z₀ ∉ spiralSlit r`. -/
theorem isBigO_spiralPolarAngle_sub {g : ℕ} {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r)
    {z₀ : ℂ} (hz₀ : z₀ ∉ spiralSlit r) :
    (fun z ↦ spiralPolarAngle r z - spiralPolarAngle r z₀) =O[𝓝 z₀] (fun z ↦ z - z₀) := by
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hz₀ ((mem_spiralSlit_iff r z₀).mpr (Or.inl h))
  obtain ⟨C_θ, hC_nn, hlip⟩ := abs_spiralAngle_sub_le hr
  have h1 : (fun z ↦ spiralAngle r ‖z₀‖ - spiralAngle r ‖z‖) =O[𝓝 z₀] (fun z ↦ z - z₀) :=
    Asymptotics.IsBigO.of_bound C_θ (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact (hlip ‖z‖ ‖z₀‖).trans (mul_le_mul_of_nonneg_left
        (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le z z₀) hC_nn))
  have hlog_d : HasDerivAt (fun z : ℂ ↦ Complex.log (z / z₀)) (1 / z₀) z₀ := by
    have h := (Complex.hasDerivAt_log (by simp [hz₀_ne])).comp z₀
      ((hasDerivAt_id z₀).div_const z₀)
    simpa [Function.comp_def, div_self hz₀_ne] using h
  have h2 : (fun z ↦ Complex.arg (z / z₀)) =O[𝓝 z₀] (fun z ↦ z - z₀) := by
    have him := (Complex.imCLM.hasFDerivAt.comp z₀
      (hlog_d.hasFDerivAt.restrictScalars ℝ)).isBigO_sub
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im, div_self hz₀_ne,
      Complex.arg_one, sub_zero] using him
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [spiralPolarAngle_eventuallyEq r hz₀] with z hz
  rw [hz]; ring

end SpiralPolarCalculus

end Hyperelliptic

end
