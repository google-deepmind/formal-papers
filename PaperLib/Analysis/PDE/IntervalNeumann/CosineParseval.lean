/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Fourier-Cosine Parseval and Higher-Mode Neumann Poincaré Inequalities on `[0, L]`

Establishes the `L²` Fourier-cosine Parseval identity, its polarized inner-product form, the
Dirichlet-energy (`H¹`) cosine Parseval identity, and the higher-mode orthogonal Neumann Poincaré
inequality on `[0, L]` (`0 < L`) under standard Lean axioms.

## Main results

* `PaperLib.PDE.hasSum_sq_intervalCosCoeff`: `L²` Fourier-cosine Parseval identity on `[0, L]`.
* `PaperLib.PDE.hasSum_mul_intervalCosCoeff`: polarized `L²` Fourier-cosine Parseval identity on
  `[0, L]`.
* `PaperLib.PDE.hasSum_dirichlet_intervalCosCoeff`: Dirichlet-energy cosine Parseval identity for
  `v ∈ C²([0, L])`.
* `PaperLib.PDE.interval_neumann_poincare_of_cos_ortho`: higher-mode Neumann Poincaré inequality
  for functions orthogonal to the first `N + 1` cosine modes.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PaperLib.PDE

open MeasureTheory Filter Metric Real Set Topology Complex TauCeti intervalIntegral
open scoped Real Interval

/-! ### Section 1: Fourier-Cosine Parseval Identities on `[0, L]` -/

section CosineParseval

private abbrev IccZ (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

private lemma ae_ne (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by rw [ae_iff]; simp

private lemma ii_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := (hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable

private def evenReflZero (g : ℝ → ℝ) : ℝ → ℂ := by
  classical exact (Ioi (0 : ℝ)).piecewise (fun x ↦ (g x : ℂ)) fun x ↦ (g (-x) : ℂ)

private lemma evenReflZero_of_pos {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    evenReflZero g x = (g x : ℂ) := by
  classical rw [evenReflZero, Set.piecewise_eq_of_mem _ _ _ (by simpa using hx)]

private lemma evenReflZero_of_nonpos {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    evenReflZero g x = (g (-x) : ℂ) := by
  classical rw [evenReflZero, Set.piecewise_eq_of_notMem _ _ _ (by simpa using hx)]

private def oddReflZero (g : ℝ → ℝ) : ℝ → ℂ := by
  classical exact (Ioi (0 : ℝ)).piecewise (fun x ↦ (g x : ℂ)) fun x ↦ -(g (-x) : ℂ)

private lemma oddReflZero_of_pos {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    oddReflZero g x = (g x : ℂ) := by
  classical rw [oddReflZero, Set.piecewise_eq_of_mem _ _ _ (by simpa using hx)]

private lemma oddReflZero_of_nonpos {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    oddReflZero g x = -(g (-x) : ℂ) := by
  classical rw [oddReflZero, Set.piecewise_eq_of_notMem _ _ _ (by simpa using hx)]

private lemma memLp_and_integral_sq_reflZero {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioc 0 L))) {F : ℝ → ℂ} {s : ℂ} (hs : ‖s‖ = 1)
    (hgt : ∀ x, 0 < x → F x = (h x : ℂ)) (hle : ∀ x, x ≤ 0 → F x = s * (h (-x) : ℂ)) :
    MemLp F 2 (volume.restrict (Ioc (-L) L)) ∧
      ∫ x in (-L)..L, ‖F x‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..L, h x ^ 2 := by
  classical
  have hF_pw : F = (Ioi (0 : ℝ)).piecewise (fun x ↦ (h x : ℂ)) fun x ↦ s * (h (-x) : ℂ) :=
    funext fun x ↦ by
      by_cases hx : 0 < x
      · rw [Set.piecewise_eq_of_mem _ _ _ (by simpa using hx), hgt x hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ (by simpa using hx), hle x (not_lt.mp hx)]
  have hset1 : Ioi (0 : ℝ) ∩ Ioc (-L) L = Ioc 0 L := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.1], hx.2⟩⟩
  have hset2 : (Ioi (0 : ℝ))ᶜ ∩ Ioc (-L) L = Ioc (-L) 0 := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) (volume.restrict (Ioc (-L) 0))
      (volume.restrict (Ico 0 L)) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ico 0 L = Ioc (-L) 0 := by
      ext x; simp only [mem_preimage, mem_Ico, mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    simpa [hpre] using (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Ico (a := (0 : ℝ)) (b := L))
  have hh' : MemLp h 2 (volume.restrict (Ico 0 L)) := by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hMemLp : MemLp F 2 (volume.restrict (Ioc (-L) L)) := by
    rw [hF_pw]; refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
    · rw [Measure.restrict_restrict measurableSet_Ioi, hset1]; exact hh.ofReal
    · rw [Measure.restrict_restrict measurableSet_Ioi.compl, hset2]
      exact (hh'.ofReal.comp_measurePreserving hmp).const_mul s
  have hhi : IntervalIntegrable (fun x ↦ h x ^ 2) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 hh.integrable_sq
  have hhi_refl : IntervalIntegrable (fun x ↦ h (-x) ^ 2) volume (-L) 0 := by
    simpa [zero_sub] using (hhi.comp_sub_left 0).symm
  have hnorm_l : ∀ x ≤ 0, ‖F x‖ ^ 2 = h (-x) ^ 2 := fun x hx ↦ by
    rw [hle x hx, norm_mul, hs, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_r : ∀ x, 0 < x → ‖F x‖ ^ 2 = h x ^ 2 := fun x hx ↦ by
    rw [hgt x hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hleft : ∫ x in (-L)..0, ‖F x‖ ^ 2 = ∫ y in (0 : ℝ)..L, h y ^ 2 := by
    have hsub := integral_comp_neg (fun x ↦ h (-x) ^ 2) (a := (0 : ℝ)) (b := L)
    simp only [neg_neg, neg_zero] at hsub
    rw [integral_congr (g := fun x ↦ h (-x) ^ 2) fun x hx ↦ by
      rw [uIcc_of_le (by linarith)] at hx; exact hnorm_l x hx.2, ← hsub]
  have hright : ∫ x in (0 : ℝ)..L, ‖F x‖ ^ 2 = ∫ y in (0 : ℝ)..L, h y ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hL.le] at hx; exact hnorm_r x hx.1)
  have hintL : IntervalIntegrable (fun x ↦ ‖F x‖ ^ 2) volume (-L) 0 :=
    hhi_refl.congr_ae (by
      rw [uIoc_of_le (by linarith)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using (hnorm_l x hx.2).symm)
  have hintR : IntervalIntegrable (fun x ↦ ‖F x‖ ^ 2) volume 0 L :=
    hhi.congr_ae (by
      rw [uIoc_of_le hL.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using (hnorm_r x hx.1).symm)
  exact ⟨hMemLp, by rw [← integral_add_adjacent_intervals hintL hintR, hleft, hright, two_mul]⟩

private lemma fourier_add_fourier_neg {L : ℝ} (hL : 0 < L) (n : ℤ) (y : ℝ) :
    AddCircle.fourier (-n) (y : AddCircle (L - (-L))) +
      AddCircle.fourier (-n) ((-y : ℝ) : AddCircle (L - (-L))) =
      2 * (Real.cos ((n : ℝ) * π * y / L) : ℂ) := by
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set Y : ℂ := (((n : ℝ) * π * y / L : ℝ) : ℂ)
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ofReal_cos, Complex.cos,
    show 2 * ((Complex.exp (Y * I) + Complex.exp (-Y * I)) / 2) =
      Complex.exp (-Y * I) + Complex.exp (Y * I) by ring]
  congr 2 <;> (simp only [Y]; push_cast; rw [show (L : ℂ) - -(L : ℂ) = 2 * L by ring]; field_simp)

private lemma fourierCoeffOn_evenReflZero {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioc 0 L))) (n : ℤ) :
    AddCircle.fourierCoeffOn (by linarith : -L < L) (evenReflZero h) n =
      ((L⁻¹ * ∫ x in (0 : ℝ)..L, h x * Real.cos ((n : ℝ) * π * x / L) : ℝ) : ℂ) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) := isFiniteMeasure_restrict.2 (by simp)
  have hhi : IntervalIntegrable (fun x ↦ (h x : ℂ)) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 (hh.ofReal.integrable one_le_two)
  have hhi' : IntervalIntegrable (fun x ↦ (h (-x) : ℂ)) volume (-L) 0 := by
    simpa [zero_sub] using (hhi.comp_sub_left 0).symm
  let F : ℝ → ℂ := fun x ↦ AddCircle.fourier (-n) (x : AddCircle (L - (-L)))
  have hFc : Continuous F := (AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
  have hleft : ∫ x in (-L)..0, F x * evenReflZero h x = ∫ y in (0 : ℝ)..L, F (-y) * (h y : ℂ) := by
    have hsub := integral_comp_neg (fun x ↦ F x * (h (-x) : ℂ)) (a := (0 : ℝ)) (b := L)
    simp only [neg_neg, neg_zero] at hsub; rw [hsub]
    exact integral_congr fun x hx ↦ by
      rw [uIcc_of_le (by linarith)] at hx; rw [evenReflZero_of_nonpos hx.2]
  have hright : ∫ x in (0 : ℝ)..L, F x * evenReflZero h x = ∫ y in (0 : ℝ)..L, F y * (h y : ℂ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hL.le] at hx; rw [evenReflZero_of_pos hx.1])
  have hint1 : IntervalIntegrable (fun y ↦ F y * (h y : ℂ)) volume 0 L :=
    hhi.continuousOn_mul hFc.continuousOn
  have hint2 : IntervalIntegrable (fun y ↦ F (-y) * (h y : ℂ)) volume 0 L :=
    hhi.continuousOn_mul (hFc.comp continuous_neg).continuousOn
  have hintL : IntervalIntegrable (fun x ↦ F x * evenReflZero h x) volume (-L) 0 :=
    (hhi'.continuousOn_mul hFc.continuousOn).congr_ae (by
      rw [uIoc_of_le (by linarith)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [evenReflZero_of_nonpos hx.2])
  have hintR : IntervalIntegrable (fun x ↦ F x * evenReflZero h x) volume 0 L :=
    hint1.congr_ae (by
      rw [uIoc_of_le hL.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [evenReflZero_of_pos hx.1])
  rw [AddCircle.fourierCoeffOn_eq_integral, Complex.real_smul]
  change ((1 / (L - -L) : ℝ) : ℂ) * (∫ x in (-L)..L, F x * evenReflZero h x) = _
  rw [← integral_add_adjacent_intervals hintL hintR, hleft, hright, ← integral_add hint2 hint1]
  have hpt : ∀ y : ℝ, F (-y) * (h y : ℂ) + F y * (h y : ℂ) =
      2 * ((h y * Real.cos ((n : ℝ) * π * y / L) : ℝ) : ℂ) := fun y ↦ by
    rw [← add_mul, add_comm (F (-y)) (F y), fourier_add_fourier_neg hL n y, ofReal_mul]; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul, integral_ofReal]
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast; rw [show (L : ℂ) - -(L : ℂ) = 2 * L by ring]; field_simp

private lemma hasSum_tendsto_Icc_neg {f : ℤ → ℝ} {s : ℝ} (h : HasSum f s) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ IccZ N, f n) atTop (𝓝 s) :=
  h.comp <| tendsto_atTop_atTop.mpr fun b ↦ ⟨b.sup Int.natAbs, fun N hN x hx ↦ by
    rw [Finset.mem_Icc]
    have h1 : (x.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr ((Finset.le_sup (f :=
      Int.natAbs) hx).trans hN)
    exact ⟨by omega, by omega⟩⟩

/-- **Fourier-cosine Parseval identity on `[0, L]`.**
For `0 < L` and `h ∈ L²(0, L)`, the cosine coefficients
`c_n = ∫_0^L h(x) cos (n π x / L) dx` (`n ∈ ℤ`) satisfy
`∑_{n : ℤ} L⁻¹ * c_n ^ 2 = ∫_0^L h(x) ^ 2 dx`. -/
theorem hasSum_sq_intervalCosCoeff {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) :
    HasSum
      (fun n : ℤ ↦ L⁻¹ * (∫ x in (0 : ℝ)..L, h x * Real.cos ((n : ℝ) * Real.pi * x / L)) ^ 2)
      (∫ x in (0 : ℝ)..L, h x ^ 2) := by
  obtain ⟨hg_L2, hg_sq⟩ := memLp_and_integral_sq_reflZero hL hh (s := (1 : ℂ)) (by simp)
    (fun x hx ↦ evenReflZero_of_pos hx) (fun x hx ↦ by simpa using evenReflZero_of_nonpos hx)
  have hP := (AddCircle.hasSum_sq_fourierCoeffOn (by linarith : -L < L) hg_L2).mul_left L
  have hL_ne : L ≠ 0 := hL.ne'
  rw [show L * ((L - -L)⁻¹ • ∫ x in (-L)..L, ‖evenReflZero h x‖ ^ 2) =
      ∫ x in (0 : ℝ)..L, h x ^ 2 by
        rw [smul_eq_mul, hg_sq, show L - -L = 2 * L by ring]; field_simp] at hP
  refine hP.congr_fun fun n ↦ ?_
  rw [fourierCoeffOn_evenReflZero hL hh n, Complex.norm_real, Real.norm_eq_abs, sq_abs]; field_simp

/-- **Polarized Fourier-cosine Parseval identity on `[0, L]`.**
For `0 < L` and `h₁, h₂ ∈ L²(0, L)`,
`∑_{n : ℤ} L⁻¹ * (∫_0^L h₁ cos_n) * (∫_0^L h₂ cos_n) = ∫_0^L h₁ * h₂`. -/
theorem hasSum_mul_intervalCosCoeff {L : ℝ} (hL : 0 < L) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : MeasureTheory.MemLp h₁ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L)))
    (hh₂ : MeasureTheory.MemLp h₂ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 L))) :
    HasSum
      (fun n : ℤ ↦
        L⁻¹ * (∫ x in (0 : ℝ)..L, h₁ x * Real.cos ((n : ℝ) * Real.pi * x / L)) *
          (∫ x in (0 : ℝ)..L, h₂ x * Real.cos ((n : ℝ) * Real.pi * x / L)))
      (∫ x in (0 : ℝ)..L, h₁ x * h₂ x) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) := isFiniteMeasure_restrict.2 (by simp)
  have hi₁ : IntervalIntegrable h₁ volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 (hh₁.integrable one_le_two)
  have hi₂ : IntervalIntegrable h₂ volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 (hh₂.integrable one_le_two)
  have hdiff := ((hasSum_sq_intervalCosCoeff hL (hh₁.add hh₂)).sub
    (hasSum_sq_intervalCosCoeff hL (hh₁.sub hh₂))).mul_left (1 / 4 : ℝ)
  have hsum : (1 / 4 : ℝ) * ((∫ x in (0 : ℝ)..L, (h₁ + h₂) x ^ 2) -
      ∫ x in (0 : ℝ)..L, (h₁ - h₂) x ^ 2) = ∫ x in (0 : ℝ)..L, h₁ x * h₂ x := by
    rw [← integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 (hh₁.add hh₂).integrable_sq)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 (hh₁.sub hh₂).integrable_sq),
      ← intervalIntegral.integral_const_mul]
    exact integral_congr fun x _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hsum] at hdiff; refine hdiff.congr_fun fun n ↦ ?_
  have hcos : ContinuousOn (fun x : ℝ ↦ Real.cos ((n : ℝ) * π * x / L)) [[0, L]] :=
    (Real.continuous_cos.comp (by fun_prop)).continuousOn
  have hc1 := hi₁.mul_continuousOn hcos; have hc2 := hi₂.mul_continuousOn hcos
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [show (∫ x in (0 : ℝ)..L, (h₁ x + h₂ x) * Real.cos ((n : ℝ) * π * x / L)) =
        (∫ x in (0 : ℝ)..L, h₁ x * Real.cos ((n : ℝ) * π * x / L)) +
          ∫ x in (0 : ℝ)..L, h₂ x * Real.cos ((n : ℝ) * π * x / L) by
        simp_rw [add_mul]; exact integral_add hc1 hc2,
    show (∫ x in (0 : ℝ)..L, (h₁ x - h₂ x) * Real.cos ((n : ℝ) * π * x / L)) =
        (∫ x in (0 : ℝ)..L, h₁ x * Real.cos ((n : ℝ) * π * x / L)) -
          ∫ x in (0 : ℝ)..L, h₂ x * Real.cos ((n : ℝ) * π * x / L) by
        simp_rw [sub_mul]; exact integral_sub hc1 hc2]; ring

private lemma contDiffOn_two_deriv_props {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc 0 L)) :
    ContinuousOn v (Icc 0 L) ∧ ContinuousOn (derivWithin v (Icc 0 L)) (Icc 0 L) ∧
      ContinuousOn (derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L)) (Icc 0 L) ∧
      (∀ x ∈ Ioo 0 L, HasDerivAt v (derivWithin v (Icc 0 L) x) x ∧
        derivWithin v (Icc 0 L) x = deriv v x) ∧
      (∀ x ∈ Ioo 0 L, HasDerivAt (derivWithin v (Icc 0 L)) (deriv (deriv v) x) x ∧
        derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) x = deriv (deriv v) x) := by
  have hu : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hv1 : ContDiffOn ℝ 1 (derivWithin v (Icc 0 L)) (Icc 0 L) :=
    hv.derivWithin hu (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd1 : ∀ x ∈ Ioo 0 L, HasDerivAt v (derivWithin v (Icc 0 L) x) x ∧
      derivWithin v (Icc 0 L) x = deriv v x := fun x hx ↦ by
    have hda := (hv.differentiableOn (by norm_num) x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact ⟨hda, hda.deriv.symm⟩
  have hd2 : ∀ x ∈ Ioo 0 L, HasDerivAt (derivWithin v (Icc 0 L)) (deriv (deriv v) x) x ∧
      derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) x = deriv (deriv v) x := fun x hx ↦ by
    have hda := (hv1.differentiableOn (by norm_num) x
      (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hev : derivWithin v (Icc 0 L) =ᶠ[𝓝 x] deriv v :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hd1 y hy).2
    have heq : derivWithin (derivWithin v (Icc 0 L)) (Icc 0 L) x = deriv (deriv v) x := by
      rw [← hda.deriv, hev.deriv_eq]
    exact ⟨heq ▸ hda, heq⟩
  exact ⟨hv.continuousOn, hv1.continuousOn,
    (hv1.derivWithin hu (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn, hd1, hd2⟩

/-- **Dirichlet-energy Fourier-cosine Parseval identity on `[0, L]`.**
For `0 < L` and `v ∈ C²([0, L])`,
`∑_{n : ℤ} L⁻¹ * (n π / L) ^ 2 * (∫_0^L v(x) cos (n π x / L) dx) ^ 2 = ∫_0^L v'(x) ^ 2 dx`. -/
theorem hasSum_dirichlet_intervalCosCoeff {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Set.Icc 0 L)) :
    HasSum
      (fun n : ℤ ↦
        L⁻¹ * ((n : ℝ) * Real.pi / L) ^ 2 *
          (∫ x in (0 : ℝ)..L, v x * Real.cos ((n : ℝ) * Real.pi * x / L)) ^ 2)
      (∫ x in (0 : ℝ)..L, derivWithin v (Set.Icc 0 L) x ^ 2) := by
  set v' : ℝ → ℝ := derivWithin v (Icc 0 L)
  obtain ⟨hv_cont, hv'_cont, _, hvd1, _⟩ := contDiffOn_two_deriv_props hL hv
  have hv_L2 : MemLp v 2 (volume.restrict (Ioc 0 L)) :=
    hv_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  have hv'_L2 : MemLp v' 2 (volume.restrict (Ioc 0 L)) :=
    hv'_cont.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  have hv_ac : AbsolutelyContinuousOnInterval v 0 L :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (by simpa only [uIcc_of_le hL.le] using hv_cont) countable_empty
      (fun t ht ↦ (hvd1 t (by simpa only [min_eq_left hL.le, max_eq_right hL.le] using ht.1)).1)
      (ii_Icc hL.le hv'_cont)
  have hv'_ae : ∀ᵐ x, x ∈ uIoc 0 L → HasDerivAt v (v' x) x := by
    filter_upwards [ae_ne L] with x hxL hx
    rw [uIoc_of_le hL.le] at hx; exact (hvd1 x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩).1
  set g : ℝ → ℂ := evenReflZero v; set g' : ℝ → ℂ := oddReflZero v'
  have hg_ac : AbsolutelyContinuousOnInterval g (-L) L := by
    have hright : AbsolutelyContinuousOnInterval g 0 L :=
      (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hv_ac).congr
        fun x hx ↦ by
          rw [uIcc_of_le hL.le] at hx; dsimp only [g, Function.comp_apply, Complex.ofRealCLM_apply]
          rcases hx.1.eq_or_lt with hx0 | hpos
          · rw [← hx0, evenReflZero_of_nonpos le_rfl, neg_zero]
          · rw [evenReflZero_of_pos hpos]
    have hleft : AbsolutelyContinuousOnInterval g (-L) 0 :=
      (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
        (hv_ac.comp_affine (-1) 0 fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; rw [uIcc_of_le hL.le]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)).congr fun x hx ↦ by
        rw [uIcc_of_le (by linarith)] at hx; dsimp only [g, Function.comp_apply,
          Complex.ofRealCLM_apply]
        rw [evenReflZero_of_nonpos hx.2, show (-1 : ℝ) * x + 0 = -x by ring]
    exact hleft.trans hright
  have hg_deriv : ∀ᵐ x, x ∈ uIoc (-L) L → HasDerivAt g (g' x) x := by
    have hv'_refl :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hv'_ae
    filter_upwards [hv'_ae, hv'_refl, ae_ne 0] with x hx hx_refl hx0 hmem
    rw [uIoc_of_le (by linarith)] at hmem
    rcases lt_or_gt_of_ne hx0.symm with hpos | hneg
    · dsimp only [g, g']; rw [oddReflZero_of_pos hpos]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hx (by rw [uIoc_of_le hL.le]; exact ⟨hpos, hmem.2⟩))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun y hy ↦ evenReflZero_of_pos hy)
    · have hd_u := ((hx_refl (by rw [uIoc_of_le hL.le]; exact ⟨by linarith,
          by linarith [hmem.1]⟩)).comp x (hasDerivAt_neg x)).congr_deriv
            (show v' (-x) * -1 = -(v' (-x)) by ring)
      dsimp only [g, g']; rw [oddReflZero_of_nonpos hneg.le]
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_u).congr_deriv
        (by simp)).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hneg) fun y hy ↦
          evenReflZero_of_nonpos (le_of_lt hy))
  obtain ⟨hg'_L2, hg'_sq⟩ := memLp_and_integral_sq_reflZero hL hv'_L2 (s := (-1 : ℂ)) (by simp)
    (fun x hx ↦ oddReflZero_of_pos hx) (fun x hx ↦ by simpa using oddReflZero_of_nonpos hx)
  have hE := (TauCeti.hasSum_sq_frequency_mul_sq_fourierCoeffOn (by linarith : -L < L) hg_ac
    hg_deriv (by simp only [g]; rw [evenReflZero_of_nonpos (by linarith), evenReflZero_of_pos hL,
      neg_neg]) hg'_L2).mul_left L
  have hL_ne : L ≠ 0 := hL.ne'
  rw [show L * ((L - -L)⁻¹ * ∫ x in (-L)..L, ‖g' x‖ ^ 2) = ∫ x in (0 : ℝ)..L, v' x ^ 2 by
    rw [hg'_sq, show L - -L = 2 * L by ring]; field_simp] at hE
  refine hE.congr_fun fun n ↦ ?_
  rw [fourierCoeffOn_evenReflZero hL hv_L2 n, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show L - -L = 2 * L by ring]; field_simp

/-- Higher-mode Neumann Poincaré inequality on `[0, L]`: if `v ∈ C²([0, L])` is orthogonal to the
first `N + 1` cosine modes `cos (j π x / L)` (`j ≤ N`), then
`∫_0^L v(x)^2 dx ≤ (L / ((N + 1) π))^2 ∫_0^L (v'(x))^2 dx`. -/
theorem interval_neumann_poincare_of_cos_ortho {L : ℝ} (hL : 0 < L) (N : ℕ) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Set.Icc 0 L))
    (hortho : ∀ j ≤ N, ∫ x in (0 : ℝ)..L, v x * Real.cos ((j : ℝ) * π * x / L) = 0) :
    ∫ x in (0 : ℝ)..L, v x ^ 2 ≤
      (L / ((N + 1 : ℝ) * π)) ^ 2 * ∫ x in (0 : ℝ)..L, derivWithin v (Set.Icc 0 L) x ^ 2 := by
  have hv_L2 : MemLp v 2 (volume.restrict (Ioc 0 L)) :=
    hv.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  refine hasSum_le (fun n ↦ ?_) (hasSum_sq_intervalCosCoeff hL hv_L2)
    ((hasSum_dirichlet_intervalCosCoeff hL hv).mul_left ((L / ((N + 1 : ℝ) * π)) ^ 2))
  by_cases hn : n.natAbs ≤ N
  · have hcos : (fun x ↦ v x * Real.cos ((n : ℝ) * π * x / L)) =
        fun x ↦ v x * Real.cos ((n.natAbs : ℝ) * π * x / L) := funext fun x ↦ by
      rcases Int.natAbs_eq n with h | h
      · rw [show (n : ℝ) = (n.natAbs : ℝ) by rw [h]; simp]
      · rw [show (n : ℝ) = -(n.natAbs : ℝ) by rw [h]; simp,
          show (-(n.natAbs : ℝ)) * π * x / L = -((n.natAbs : ℝ) * π * x / L) by ring, Real.cos_neg]
    rw [hcos, hortho n.natAbs hn]; simp
  · have hge : (N + 1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast Nat.succ_le_of_lt (not_le.mp hn)
    have hsq : ((N + 1 : ℝ) * π / L) ^ 2 ≤ ((n : ℝ) * π / L) ^ 2 :=
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hge Real.pi_pos.le) hL.le)
        2).trans_eq (by rw [mul_div_assoc, mul_pow, sq_abs, ← mul_pow, ← mul_div_assoc])
    have hcoeff : 1 ≤ (L / ((N + 1 : ℝ) * π)) ^ 2 * ((n : ℝ) * π / L) ^ 2 :=
      (show (1 : ℝ) = (L / ((N + 1 : ℝ) * π)) ^ 2 * ((N + 1 : ℝ) * π / L) ^ 2 by
        field_simp [hL.ne', Real.pi_ne_zero]).le.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
    linarith [mul_le_mul_of_nonneg_right hcoeff
      (show 0 ≤ L⁻¹ * (∫ x in (0 : ℝ)..L, v x * Real.cos ((n : ℝ) * π * x / L)) ^ 2 by positivity)]

end CosineParseval

end PaperLib.PDE

end
