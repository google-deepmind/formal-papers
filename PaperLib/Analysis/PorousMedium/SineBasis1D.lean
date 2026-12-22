module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dirichlet Sine Basis, Smooth Cutoffs, and Elliptic Regularization Helpers in 1D

Reusable 1D Fourier-sine orthonormal basis on `[-L, L]`, smooth spatial cutoffs, regularized
diffusivity weights, and interval-integral Cauchy–Schwarz bounds supporting Brézis–Crandall
elliptic and parabolic uniqueness proofs.

## Main declarations

- `PorousMedium.sineFreq`, `PorousMedium.sineBasis`: `L²([-L, L])`-normalized Dirichlet sine basis.
- `PorousMedium.hasSum_sq_integral_mul_sineBasis`: Parseval identity for the sine basis.
- `PorousMedium.sineProj`: `N`-mode Dirichlet sine projection and `L²` / `H¹` energy bounds.
- `PorousMedium.smoothCutoff`: smooth radial cutoff on `[-2R, 2R]` equal to `1` on `[-R, R]`.
- `PorousMedium.regDiffusivityPoint`: uniformly elliptic truncated ratio `min(q/w, 1/ε) + ε`.
- `PorousMedium.intervalIntegral_sq_mul_le`, `PorousMedium.abs_intervalIntegral_mul_le_sqrt`:
  interval-integral Cauchy–Schwarz inequalities.

## References

* Louigi Addario-Berry, Erin Beckman, Jessica Lin, *Symmetric cooperative motion in one
  dimension*, arXiv:2204.03689 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Orthonormal Sine Basis and Energy Identities on `[-L, L]` -/

section SineBasis

/-- Helper: higher derivatives of a `C^∞` function on `ℝ` are `C^∞`. -/
theorem contDiff_deriv_of_contDiff_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  contDiff_infty.2 fun n ↦
    (contDiff_succ_iff_deriv.1 (contDiff_infty.1 hf (n + 1))).2.2

/-- Dirichlet Laplacian frequency `(k + 1) π / (2 L)` on `[-L, L]`. -/
def sineFreq (L : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * Real.pi / (2 * L)

theorem sineFreq_def (L : ℝ) (k : ℕ) :
    sineFreq L k = ((k : ℝ) + 1) * Real.pi / (2 * L) := rfl

theorem sineFreq_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < sineFreq L k := by
  unfold sineFreq; positivity

/-- `L²([-L, L])`-normalized Dirichlet sine mode `L^{-1/2} sin ((k + 1) π (x + L) / (2 L))`. -/
def sineBasis (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt L) * Real.sin (sineFreq L k * (x + L))

theorem sineBasis_def (L : ℝ) (k : ℕ) (x : ℝ) :
    sineBasis L k x = (1 / Real.sqrt L) * Real.sin (sineFreq L k * (x + L)) := rfl

theorem contDiff_sineBasis (L : ℝ) (k : ℕ) : ContDiff ℝ ∞ (sineBasis L k) := by
  unfold sineBasis
  exact contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))

theorem continuous_sineBasis (L : ℝ) (k : ℕ) : Continuous (sineBasis L k) :=
  (contDiff_sineBasis L k).continuous

@[simp]
theorem sineBasis_neg_endpoint (L : ℝ) (k : ℕ) : sineBasis L k (-L) = 0 := by
  simp [sineBasis]

@[simp]
theorem sineBasis_pos_endpoint {L : ℝ} (hL : 0 < L) (k : ℕ) : sineBasis L k L = 0 := by
  simp only [sineBasis, sineFreq]
  have harg : (((k : ℝ) + 1) * Real.pi / (2 * L)) * (L + L) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp [hL.ne']; ring
  rw [harg, Real.sin_nat_mul_pi, mul_zero]

theorem hasDerivAt_sineBasis (L : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (sineBasis L k)
      ((sineFreq L k / Real.sqrt L) * Real.cos (sineFreq L k * (x + L))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ sineFreq L k * (y + L)) (sineFreq L k) x := by
    simpa using ((hasDerivAt_id x).add_const L).const_mul (sineFreq L k)
  have h2 := ((Real.hasDerivAt_sin (sineFreq L k * (x + L))).comp x h1).const_mul
    (1 / Real.sqrt L)
  have heq : (fun y ↦ 1 / Real.sqrt L * (Real.sin ∘ fun y ↦ sineFreq L k * (y + L)) y) =
      sineBasis L k := rfl
  rw [heq] at h2
  exact h2.congr_deriv (by ring)

theorem deriv_sineBasis (L : ℝ) (k : ℕ) (x : ℝ) :
    deriv (sineBasis L k) x = (sineFreq L k / Real.sqrt L) * Real.cos (sineFreq L k * (x + L)) :=
  (hasDerivAt_sineBasis L k x).deriv

theorem hasDerivAt_deriv_sineBasis (L : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (sineBasis L k)) (-(sineFreq L k) ^ 2 * sineBasis L k x) x := by
  have heq : deriv (sineBasis L k) =
      fun y ↦ (sineFreq L k / Real.sqrt L) * Real.cos (sineFreq L k * (y + L)) :=
    funext (deriv_sineBasis L k)
  rw [heq]
  have h1 : HasDerivAt (fun y : ℝ ↦ sineFreq L k * (y + L)) (sineFreq L k) x := by
    simpa using ((hasDerivAt_id x).add_const L).const_mul (sineFreq L k)
  have h2 := ((Real.hasDerivAt_cos (sineFreq L k * (x + L))).comp x h1).const_mul
    (sineFreq L k / Real.sqrt L)
  exact h2.congr_deriv (by simp only [sineBasis]; ring)

theorem deriv_deriv_sineBasis (L : ℝ) (k : ℕ) (x : ℝ) :
    deriv (deriv (sineBasis L k)) x = -(sineFreq L k) ^ 2 * sineBasis L k x :=
  (hasDerivAt_deriv_sineBasis L k x).deriv

private lemma integral_cos_int_mul_pi_div_twoL {L : ℝ} (hL : 0 < L) (m : ℤ) (hm : m ≠ 0) :
    ∫ x in (-L)..L, Real.cos ((m : ℝ) * Real.pi / (2 * L) * (x + L)) = 0 := by
  set c : ℝ := (m : ℝ) * Real.pi / (2 * L)
  have hc : c ≠ 0 := by
    have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    exact mul_ne_zero (mul_ne_zero hm' Real.pi_ne_zero) (inv_ne_zero (by linarith))
  have hder : ∀ x ∈ uIcc (-L) L,
      HasDerivAt (fun y ↦ Real.sin (c * (y + L)) / c) (Real.cos (c * (x + L))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ c * (y + L)) c x := by
      simpa using ((hasDerivAt_id x).add_const L).const_mul c
    simpa [mul_div_cancel_right₀ _ hc] using
      ((Real.hasDerivAt_sin (c * (x + L))).comp x h1).div_const c
  have hcont : Continuous (fun x : ℝ ↦ Real.cos (c * (x + L))) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.add continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  have hL_arg : c * (L + L) = (m : ℝ) * Real.pi := by
    simp only [c]; field_simp [hL.ne']; ring
  rw [neg_add_cancel, mul_zero, Real.sin_zero, zero_div, sub_zero, hL_arg, Real.sin_int_mul_pi,
    zero_div]

theorem integral_sineBasis_mul_sineBasis {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    ∫ x in (-L)..L, sineBasis L j x * sineBasis L k x = if j = k then 1 else 0 := by
  have hprod : ∀ x : ℝ, sineBasis L j x * sineBasis L k x =
      (1 / (2 * L)) * (Real.cos (((j : ℤ) - (k : ℤ)) * Real.pi / (2 * L) * (x + L)) -
        Real.cos (((j : ℤ) + (k : ℤ) + 2) * Real.pi / (2 * L) * (x + L))) := fun x ↦ by
    have hsq : (1 / Real.sqrt L) * (1 / Real.sqrt L) = 1 / L := by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hL.le]
    have htrig := Real.two_mul_sin_mul_sin (sineFreq L j * (x + L)) (sineFreq L k * (x + L))
    have hsub : sineFreq L j * (x + L) - sineFreq L k * (x + L) =
        ((j : ℤ) - (k : ℤ)) * Real.pi / (2 * L) * (x + L) := by
      simp only [sineFreq]; push_cast; ring
    have hadd : sineFreq L j * (x + L) + sineFreq L k * (x + L) =
        ((j : ℤ) + (k : ℤ) + 2) * Real.pi / (2 * L) * (x + L) := by
      simp only [sineFreq]; push_cast; ring
    calc sineBasis L j x * sineBasis L k x
        = (1 / (2 * L)) * (2 * Real.sin (sineFreq L j * (x + L)) *
            Real.sin (sineFreq L k * (x + L))) := by
          simp only [sineBasis]; rw [mul_mul_mul_comm, hsq]; ring
      _ = (1 / (2 * L)) * (Real.cos (((j : ℤ) - (k : ℤ)) * Real.pi / (2 * L) * (x + L)) -
            Real.cos (((j : ℤ) + (k : ℤ) + 2) * Real.pi / (2 * L) * (x + L))) := by
          rw [htrig, hsub, hadd]
  simp_rw [hprod]
  have hi1 : IntervalIntegrable
      (fun x ↦ Real.cos (((j : ℤ) - (k : ℤ)) * Real.pi / (2 * L) * (x + L))) volume (-L) L :=
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.add continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun x ↦ Real.cos (((j : ℤ) + (k : ℤ) + 2) * Real.pi / (2 * L) * (x + L)))
      volume (-L) L :=
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.add continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2]
  have h2 : ∫ x in (-L)..L,
      Real.cos (((j : ℤ) + (k : ℤ) + 2) * Real.pi / (2 * L) * (x + L)) = 0 := by
    simpa only [Int.cast_add, Int.cast_ofNat] using
      integral_cos_int_mul_pi_div_twoL hL ((j : ℤ) + (k : ℤ) + 2) (by omega)
  rw [h2, sub_zero]
  split_ifs with hjk
  · subst hjk
    simp only [sub_self, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp [hL.ne']; ring
  · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    have h1 : ∫ x in (-L)..L, Real.cos (((j : ℤ) - (k : ℤ)) * Real.pi / (2 * L) * (x + L)) =
        0 := by
      simpa only [Int.cast_sub] using integral_cos_int_mul_pi_div_twoL hL ((j : ℤ) - (k : ℤ)) hne
    rw [h1, mul_zero]

theorem integral_deriv_sineBasis_mul_deriv_sineBasis {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    ∫ x in (-L)..L, deriv (sineBasis L j) x * deriv (sineBasis L k) x =
      if j = k then (sineFreq L j) ^ 2 else 0 := by
  have hcj : IntervalIntegrable (deriv (sineBasis L j)) volume (-L) L :=
    ((contDiff_sineBasis L j).continuous_deriv (by simp)).intervalIntegrable (-L) L
  have hck : IntervalIntegrable (fun x ↦ -(sineFreq L k) ^ 2 * sineBasis L k x) volume (-L) L :=
    (continuous_const.mul (continuous_sineBasis L k)).intervalIntegrable (-L) L
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ ((contDiff_sineBasis L j).differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_deriv_sineBasis L k x) hcj hck
  rw [sineBasis_pos_endpoint hL j, sineBasis_neg_endpoint L j, zero_mul, zero_mul, sub_self]
    at hibp
  have h2 : ∫ x in (-L)..L, sineBasis L j x * (-(sineFreq L k) ^ 2 * sineBasis L k x) =
      -(sineFreq L k) ^ 2 * ∫ x in (-L)..L, sineBasis L j x * sineBasis L k x := by
    have hfn : (fun x ↦ sineBasis L j x * (-(sineFreq L k) ^ 2 * sineBasis L k x)) =
        fun x ↦ -(sineFreq L k) ^ 2 * (sineBasis L j x * sineBasis L k x) := funext fun _ ↦ by ring
    rw [hfn, intervalIntegral.integral_const_mul]
  rw [h2, integral_sineBasis_mul_sineBasis hL j k] at hibp
  split_ifs with hjk
  · subst hjk; simp only [ite_true] at hibp; linarith
  · simp only [hjk, ite_false] at hibp; linarith

private lemma fourier_sub_fourier_reflect_twoL {L : ℝ} (hL : 0 < L) (n : ℤ) (y : ℝ) :
    AddCircle.fourier (-n) (y : AddCircle (L - (-3 * L))) -
        AddCircle.fourier (-n) ((-2 * L - y : ℝ) : AddCircle (L - (-3 * L))) =
      -2 * Complex.I * Complex.exp (-(Real.pi * Complex.I * n * (-L) / (2 * L))) *
        (Real.sin (n * Real.pi * (y + L) / (2 * L)) : ℂ) := by
  have h2L : (2 * L : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 * L : ℝ) ≠ 0)
  set C : ℂ := -(Real.pi * Complex.I * n * (-L) / (2 * L))
  set Y : ℂ := ((n * Real.pi * (y + L) / (2 * L) : ℝ) : ℂ)
  have hrhs : -2 * Complex.I * Complex.exp C *
      ((Complex.exp (-Y * Complex.I) - Complex.exp (Y * Complex.I)) * Complex.I / 2) =
      Complex.exp (C + -Y * Complex.I) - Complex.exp (C + Y * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_add]
    linear_combination (-(Complex.exp C * Complex.exp (-Y * Complex.I) -
      Complex.exp C * Complex.exp (Y * Complex.I))) * Complex.I_sq
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, Complex.ofReal_sin, Complex.sin,
      hrhs]
  congr 2 <;>
  · simp only [C, Y]; push_cast
    rw [show (L : ℂ) - -3 * L = 4 * L by ring]
    field_simp; ring

private noncomputable def oddExtTwoL (L : ℝ) (g : ℝ → ℝ) : ℝ → ℂ := by
  classical
  exact (Ioi (-L)).piecewise (fun x ↦ (g x : ℂ)) fun x ↦ -(g (-2 * L - x) : ℂ)

private lemma oddExtTwoL_of_lt {L : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : -L < x) :
    oddExtTwoL L g x = g x := by
  classical
  rw [oddExtTwoL, Set.piecewise_eq_of_mem _ _ _ (by simpa using hx)]

private lemma oddExtTwoL_of_le {L : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ -L) :
    oddExtTwoL L g x = -(g (-2 * L - x) : ℂ) := by
  classical
  rw [oddExtTwoL, Set.piecewise_eq_of_notMem _ _ _ (by simpa using hx)]

private lemma memLp_oddExtTwoL {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-L) L))) :
    MemLp (oddExtTwoL L g) 2 (volume.restrict (Ioc (-3 * L) L)) := by
  classical
  have hset1 : Ioi (-L) ∩ Ioc (-3 * L) L = Ioc (-L) L := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.1], hx.2⟩⟩
  have hset2 : (Ioi (-L))ᶜ ∩ Ioc (-3 * L) L = Ioc (-3 * L) (-L) := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
  refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Ioi, hset1]; exact hg.ofReal
  · rw [Measure.restrict_restrict measurableSet_Ioi.compl, hset2]
    have hmp : MeasurePreserving (fun x ↦ -2 * L - x) (volume.restrict (Ioc (-3 * L) (-L)))
        (volume.restrict (Ico (-L) L)) := by
      have := ((volume : Measure ℝ).measurePreserving_sub_left (-2 * L)).restrict_preimage
        (measurableSet_Ico (a := -L) (b := L))
      rwa [preimage_const_sub_Ico, show -2 * L - L = -3 * L by ring,
        show -2 * L - -L = -L by ring] at this
    have hg' : MemLp g 2 (volume.restrict (Ico (-L) L)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact (hg'.ofReal.comp_measurePreserving hmp).neg

private lemma integral_sq_oddExtTwoL {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-L) L))) :
    ∫ x in (-3 * L)..L, ‖oddExtTwoL L g x‖ ^ 2 = 2 * ∫ x in (-L)..L, g x ^ 2 := by
  have hg_sq : IntervalIntegrable (fun x ↦ g x ^ 2) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hpow := hg.integrable_norm_pow' (p := 2)
    exact hpow.congr (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have h1 : IntervalIntegrable (fun x ↦ ‖oddExtTwoL L g x‖ ^ 2) volume (-3 * L) (-L) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hsub : Integrable (fun x ↦ g (-2 * L - x) ^ 2) (volume.restrict (Ioc (-3 * L) (-L))) := by
      have hi := (hg_sq.comp_sub_left (-2 * L)).symm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hi
      change Integrable (fun x ↦ g (-2 * L - x) ^ 2)
        (volume.restrict (Ioc (-2 * L - L) (-2 * L - -L))) at hi
      rwa [show -2 * L - L = -3 * L by ring, show -2 * L - -L = -L by ring] at hi
    refine hsub.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [oddExtTwoL_of_le hx.2, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : IntervalIntegrable (fun x ↦ ‖oddExtTwoL L g x‖ ^ 2) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine hg_sq.1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [oddExtTwoL_of_lt hx.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hL_int : ∫ x in (-3 * L)..(-L), ‖oddExtTwoL L g x‖ ^ 2 = ∫ x in (-L)..L, g x ^ 2 := by
    have hcongr : ∫ x in (-3 * L)..(-L), ‖oddExtTwoL L g x‖ ^ 2 =
        ∫ x in (-3 * L)..(-L), g (-2 * L - x) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le (by linarith)] at hx
      rw [oddExtTwoL_of_le hx.2, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcongr]
    convert intervalIntegral.integral_comp_sub_left (fun y ↦ g y ^ 2) (-2 * L)
      (a := -3 * L) (b := -L) using 2 <;> ring
  have hR_int : ∫ x in (-L)..L, ‖oddExtTwoL L g x‖ ^ 2 = ∫ x in (-L)..L, g x ^ 2 := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le (by linarith)] at hx
    rw [oddExtTwoL_of_lt hx.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hL_int, hR_int, two_mul]

/-- Parseval identity for the Dirichlet sine basis on `[-L, L]`. -/
theorem hasSum_sq_integral_mul_sineBasis {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-L) L))) :
    HasSum (fun k : ℕ ↦ (∫ x in (-L)..L, g x * sineBasis L k x) ^ 2)
      (∫ x in (-L)..L, g x ^ 2) := by
  have hab : -3 * L < L := by linarith
  have hG_mem : MemLp (oddExtTwoL L g) 2 (volume.restrict (Ioc (-3 * L) L)) :=
    memLp_oddExtTwoL hL hg
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn hab hG_mem
  simp only [smul_eq_mul] at hparseval
  have hrhs : (L - -3 * L)⁻¹ * ∫ x in (-3 * L)..L, ‖oddExtTwoL L g x‖ ^ 2 =
      (1 / (2 * L)) * ∫ x in (-L)..L, g x ^ 2 := by
    rw [integral_sq_oddExtTwoL hL hg, show L - -3 * L = 4 * L by ring]
    field_simp [hL.ne']; ring
  rw [hrhs] at hparseval
  have hgi : IntervalIntegrable (fun x ↦ (g x : ℂ)) volume (-L) L := by
    have : IsFiniteMeasure (volume.restrict (Ioc (-L) L)) := isFiniteMeasure_restrict.2 (by simp)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (hg.ofReal.integrable one_le_two)
  have hcoeff_norm : ∀ n : ℤ, ‖AddCircle.fourierCoeffOn hab (oddExtTwoL L g) n‖ ^ 2 =
      (1 / (4 * L)) * (∫ x in (-L)..L, g x * ((1 / Real.sqrt L) *
        Real.sin (n * Real.pi * (x + L) / (2 * L)))) ^ 2 := fun n ↦ by
    set F : ℝ → ℂ := fun x ↦ AddCircle.fourier (-n) (x : AddCircle (L - -3 * L))
    have hFc : Continuous F := (AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
    have hfold : ∫ x in (-3 * L)..L, F x * oddExtTwoL L g x =
        ∫ y in (-L)..L, (F y - F (-2 * L - y)) * (g y : ℂ) := by
      have hgi' : IntervalIntegrable (fun x ↦ (g (-2 * L - x) : ℂ)) volume (-3 * L) (-L) := by
        convert (hgi.comp_sub_left (-2 * L)).symm using 1 <;> ring
      have hleft : ∫ x in (-3 * L)..(-L), F x * oddExtTwoL L g x =
          ∫ y in (-L)..L, F (-2 * L - y) * -(g y : ℂ) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun x ↦ F x * -(g (-2 * L - x) : ℂ)) (-2 * L) (a := -L) (b := L)
        simp only [sub_sub_cancel, show -2 * L - -L = -L by ring,
          show -2 * L - L = -3 * L by ring] at hsub
        rw [hsub]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by linarith)] at hx
        rw [oddExtTwoL_of_le hx.2]
      have hright : ∫ x in (-L)..L, F x * oddExtTwoL L g x = ∫ y in (-L)..L, F y * (g y : ℂ) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
        rw [uIoc_of_le (by linarith)] at hx
        rw [oddExtTwoL_of_lt hx.1]
      have hint1 : IntervalIntegrable (fun y ↦ F y * (g y : ℂ)) volume (-L) L :=
        hgi.continuousOn_mul hFc.continuousOn
      have hint2 : IntervalIntegrable (fun y ↦ F (-2 * L - y) * -(g y : ℂ)) volume (-L) L :=
        hgi.neg.continuousOn_mul (hFc.comp (continuous_const.sub continuous_id)).continuousOn
      have hintL : IntervalIntegrable (fun x ↦ F x * oddExtTwoL L g x) volume (-3 * L) (-L) := by
        refine (hgi'.neg.continuousOn_mul hFc.continuousOn).congr_ae ?_
        rw [uIoc_of_le (by linarith)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Pi.neg_apply, oddExtTwoL_of_le hx.2]
      have hintR : IntervalIntegrable (fun x ↦ F x * oddExtTwoL L g x) volume (-L) L := by
        refine hint1.congr_ae ?_
        rw [uIoc_of_le (by linarith)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [oddExtTwoL_of_lt hx.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
        ← intervalIntegral.integral_add hint2 hint1]
      congr 1 with y; ring
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp_rw [smul_eq_mul]
    rw [hfold]
    have hpt : ∀ y : ℝ, (F y - F (-2 * L - y)) * (g y : ℂ) =
        (-2 * Complex.I * Complex.exp (-(Real.pi * Complex.I * n * (-L) / (2 * L)))) *
          ((g y * Real.sin (n * Real.pi * (y + L) / (2 * L)) : ℝ) : ℂ) := fun y ↦ by
      rw [fourier_sub_fourier_reflect_twoL hL n y, Complex.ofReal_mul]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hexp_eq : -(Real.pi * Complex.I * (n : ℂ) * (-L : ℂ) / (2 * (L : ℂ))) =
        (((n : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      have hL_c : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
      push_cast; field_simp [hL_c]
    rw [show (L - -3 * L : ℝ) = 4 * L by ring, hexp_eq]
    simp only [norm_smul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (4 * L)), mul_pow, sq_abs]
    have hscale : ∫ x in (-L)..L, g x * ((1 / Real.sqrt L) *
          Real.sin (n * Real.pi * (x + L) / (2 * L))) =
        (1 / Real.sqrt L) * ∫ x in (-L)..L, g x * Real.sin (n * Real.pi * (x + L) / (2 * L)) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1 with x; ring
    rw [hscale, mul_pow]
    simp only [div_pow, one_pow, Real.sq_sqrt hL.le]
    field_simp [hL.ne']; ring
  set a : ℕ → ℝ := fun k ↦ (1 / (4 * L)) * (∫ x in (-L)..L, g x * sineBasis L k x) ^ 2
  have h0 : ‖AddCircle.fourierCoeffOn hab (oddExtTwoL L g) 0‖ ^ 2 = 0 := by
    rw [hcoeff_norm 0]; simp
  have hpos : ∀ k : ℕ, ‖AddCircle.fourierCoeffOn hab (oddExtTwoL L g) ((k + 1 : ℕ) : ℤ)‖ ^ 2 =
    a k :=
    fun k ↦ by
      rw [hcoeff_norm ((k + 1 : ℕ) : ℤ)]
      dsimp only [a]
      congr 2
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [sineBasis, sineFreq]
      rw [mul_assoc]; congr 2; rw [← mul_assoc]; congr 1; push_cast; ring
  have hneg : ∀ k : ℕ, ‖AddCircle.fourierCoeffOn hab (oddExtTwoL L g) (Int.negSucc k)‖ ^ 2 = a k :=
    fun k ↦ by
      rw [hcoeff_norm (Int.negSucc k)]
      have hsin : ∀ x : ℝ,
          Real.sin (((Int.negSucc k : ℤ) : ℝ) * Real.pi * (x + L) / (2 * L)) =
            -Real.sin (sineFreq L k * (x + L)) := fun x ↦ by
        simp only [Int.cast_negSucc, sineFreq, Nat.cast_add, Nat.cast_one]
        rw [← Real.sin_neg]; congr 1; ring
      have hint_eq : ∫ x in (-L)..L, g x * ((1 / Real.sqrt L) *
            Real.sin (((Int.negSucc k : ℤ) : ℝ) * Real.pi * (x + L) / (2 * L))) =
          -(∫ x in (-L)..L, g x * sineBasis L k x) := by
        simp_rw [hsin, sineBasis]
        rw [← intervalIntegral.integral_neg]
        congr 1 with x; ring
      rw [hint_eq, neg_sq]
  have hsymm_sum : ∀ N : ℕ, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      ‖AddCircle.fourierCoeffOn hab (oddExtTwoL L g) n‖ ^ 2 =
        2 * ∑ k ∈ Finset.range N, a k := fun N ↦ by
    induction N with
    | zero =>
      simp only [CharP.cast_eq_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, h0,
        Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ N ih =>
      have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert ((N + 1 : ℕ) : ℤ) (insert (Int.negSucc N) (Finset.Icc (-(N : ℤ)) N)) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert, Int.negSucc_eq]
        omega
      have hne1 : ((N + 1 : ℕ) : ℤ) ∉ insert (Int.negSucc N) (Finset.Icc (-(N : ℤ)) N) := by
        simp only [Finset.mem_insert, Finset.mem_Icc, Int.negSucc_eq]; omega
      have hne2 : Int.negSucc N ∉ Finset.Icc (-(N : ℤ)) N := by
        simp only [Finset.mem_Icc, Int.negSucc_eq]; omega
      rw [hsplit, Finset.sum_insert hne1, Finset.sum_insert hne2, ih, hpos N, hneg N,
        Finset.sum_range_succ]
      ring
  have hcofinal : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun s ↦ by
      refine ⟨s.sup Int.natAbs, fun N hN n hn ↦ Finset.mem_Icc.2 ?_⟩
      have hle : n.natAbs ≤ N := (Finset.le_sup hn).trans hN
      omega
  have htend_symm : Tendsto (fun N : ℕ ↦ 2 * ∑ k ∈ Finset.range N, a k) atTop
      (𝓝 ((1 / (2 * L)) * ∫ x in (-L)..L, g x ^ 2)) := by
    simp_rw [← hsymm_sum]
    exact hparseval.comp hcofinal
  have htend_a : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (∫ x in (-L)..L, g x * sineBasis L k x) ^ 2) atTop
      (𝓝 (∫ x in (-L)..L, g x ^ 2)) := by
    have h2a : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          (∫ x in (-L)..L, g x * sineBasis L k x) ^ 2) atTop
        (𝓝 ((2 * L) * ((1 / (2 * L)) * ∫ x in (-L)..L, g x ^ 2))) := by
      refine (htend_symm.const_mul (2 * L)).congr fun N ↦ ?_
      simp only [a, ← Finset.mul_sum]
      field_simp [hL.ne']; ring
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at h2a
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).2 htend_a

/-- Integrability and linearity of finite sums under `intervalIntegral`. -/
theorem intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    obtain ⟨his, hsum⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert hi]; exact hfi.add his
    · simp only [Finset.sum_insert hi]; rw [intervalIntegral.integral_add hfi his, hsum]

/-- `N`-mode Dirichlet sine projection on `[-L, L]`. -/
def sineProj (L : ℝ) (N : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (∫ y in (-L)..L, g y * sineBasis L k y) * sineBasis L k x

theorem sineProj_def (L : ℝ) (N : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    sineProj L N g x =
      ∑ k ∈ Finset.range N, (∫ y in (-L)..L, g y * sineBasis L k y) * sineBasis L k x := rfl

@[simp]
theorem sineProj_apply (L : ℝ) (N : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    sineProj L N g x =
      ∑ k ∈ Finset.range N, (∫ y in (-L)..L, g y * sineBasis L k y) * sineBasis L k x := rfl

theorem contDiff_sineProj (L : ℝ) (N : ℕ) (g : ℝ → ℝ) :
    ContDiff ℝ ∞ (sineProj L N g) :=
  ContDiff.sum (f := fun k x ↦ (∫ y in (-L)..L, g y * sineBasis L k y) * sineBasis L k x)
    fun k _ ↦ contDiff_const.mul (contDiff_sineBasis L k)

theorem sineProj_neg_endpoint (L : ℝ) (N : ℕ) (g : ℝ → ℝ) : sineProj L N g (-L) = 0 := by
  simp

theorem sineProj_pos_endpoint {L : ℝ} (hL : 0 < L) (N : ℕ) (g : ℝ → ℝ) :
    sineProj L N g L = 0 := by
  simp [hL]

theorem deriv_sineProj (L : ℝ) (N : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    deriv (sineProj L N g) x =
      ∑ k ∈ Finset.range N, (∫ y in (-L)..L, g y * sineBasis L k y) * deriv (sineBasis L k) x := by
  have hsum : HasDerivAt (sineProj L N g)
      (∑ k ∈ Finset.range N,
        (∫ y in (-L)..L, g y * sineBasis L k y) * deriv (sineBasis L k) x) x :=
    HasDerivAt.fun_sum (u := Finset.range N) fun k _ ↦
      (((contDiff_sineBasis L k).differentiable (by simp) x).hasDerivAt).const_mul _
  exact hsum.deriv

theorem integral_sq_sub_sineProj {L : ℝ} (hL : 0 < L) (N : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-L) L))) :
    ∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2 =
      (∫ x in (-L)..L, g x ^ 2) -
        ∑ k ∈ Finset.range N, (∫ y in (-L)..L, g y * sineBasis L k y) ^ 2 := by
  set c : ℕ → ℝ := fun k ↦ ∫ y in (-L)..L, g y * sineBasis L k y
  have hgi : IntervalIntegrable g volume (-L) L := by
    have : IsFiniteMeasure (volume.restrict (Ioc (-L) L)) := isFiniteMeasure_restrict.2 (by simp)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 (hg.integrable one_le_two)
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (hg.integrable_norm_pow' (p := 2)).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have hp : Continuous (sineProj L N g) := (contDiff_sineProj L N g).continuous
  have hgp : IntervalIntegrable (fun x ↦ 2 * (g x * sineProj L N g x)) volume (-L) L :=
    (hgi.mul_continuousOn hp.continuousOn).const_mul 2
  have hp2 : IntervalIntegrable (fun x ↦ sineProj L N g x ^ 2) volume (-L) L :=
    (hp.pow 2).intervalIntegrable (-L) L
  have hexp : (fun x ↦ (g x - sineProj L N g x) ^ 2) =
      fun x ↦ g x ^ 2 - 2 * (g x * sineProj L N g x) + sineProj L N g x ^ 2 := by
    ext x; ring
  have hcross : ∫ x in (-L)..L, 2 * (g x * sineProj L N g x) =
      2 * ∑ k ∈ Finset.range N, c k ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hfn : (fun x ↦ g x * sineProj L N g x) =
        fun x ↦ ∑ k ∈ Finset.range N, (c k * (g x * sineBasis L k x)) := by
      ext x; simp only [sineProj, c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [hfn, (intervalIntegral_finset_sum (f := fun k x ↦ c k * (g x * sineBasis L k x))
      fun k _ ↦ ((hgi.mul_continuousOn (continuous_sineBasis L k).continuousOn).const_mul
        (c k))).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, sq]
  have hnorm2 : ∫ x in (-L)..L, sineProj L N g x ^ 2 = ∑ k ∈ Finset.range N, c k ^ 2 := by
    have hfn : (fun x ↦ sineProj L N g x ^ 2) =
        fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (c j * c k) * (sineBasis L j x * sineBasis L k x) := by
      ext x; simp only [sineProj, c, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hsum_j : ∀ j ∈ Finset.range N, IntervalIntegrable
        (fun x ↦ ∑ k ∈ Finset.range N, (c j * c k) * (sineBasis L j x * sineBasis L k x))
        volume (-L) L := fun j _ ↦
      (intervalIntegral_finset_sum
        (f := fun k x ↦ (c j * c k) * (sineBasis L j x * sineBasis L k x))
        fun k _ ↦ (continuous_const.mul
          ((continuous_sineBasis L j).mul (continuous_sineBasis L k))).intervalIntegrable
            (-L) L).1
    rw [hfn, (intervalIntegral_finset_sum hsum_j).2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(intervalIntegral_finset_sum
      (f := fun k x ↦ (c j * c k) * (sineBasis L j x * sineBasis L k x))
      fun k _ ↦ (continuous_const.mul
        ((continuous_sineBasis L j).mul (continuous_sineBasis L k))).intervalIntegrable
          (-L) L).2]
    have hinner : ∑ k ∈ Finset.range N, ∫ x in (-L)..L,
          (c j * c k) * (sineBasis L j x * sineBasis L k x) =
        ∑ k ∈ Finset.range N, if j = k then c j * c k else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_sineBasis_mul_sineBasis hL j k]
      split_ifs <;> ring
    rw [hinner, Finset.sum_ite_eq]
    simp [hj, sq]
  rw [hexp, intervalIntegral.integral_add (hg2.sub hgp) hp2, intervalIntegral.integral_sub hg2 hgp,
    hcross, hnorm2]
  ring

theorem tendsto_integral_sq_sub_sineProj {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-L) L))) :
    Tendsto (fun N : ℕ ↦ ∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2) atTop (𝓝 0) := by
  simp_rw [integral_sq_sub_sineProj hL _ hg]
  have hsum := (hasSum_sq_integral_mul_sineBasis hL hg).tendsto_sum_nat
  have hsub := (tendsto_const_nhds (x := ∫ x in (-L)..L, g x ^ 2)).sub hsum
  rwa [sub_self] at hsub

theorem integral_deriv_sineProj_sq {L : ℝ} (hL : 0 < L) (N : ℕ) (θ : ℝ → ℝ) :
    ∫ x in (-L)..L, (deriv (sineProj L N θ) x) ^ 2 =
      ∑ k ∈ Finset.range N, (sineFreq L k) ^ 2 * (∫ y in (-L)..L, θ y * sineBasis L k y) ^ 2 := by
  set c : ℕ → ℝ := fun k ↦ ∫ y in (-L)..L, θ y * sineBasis L k y
  have hfn : (fun x ↦ (deriv (sineProj L N θ) x) ^ 2) =
      fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x) := by
    ext x; simp only [deriv_sineProj, c, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hsum_j : ∀ j ∈ Finset.range N, IntervalIntegrable
      (fun x ↦ ∑ k ∈ Finset.range N,
        (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x)) volume (-L) L :=
    fun j _ ↦ (intervalIntegral_finset_sum
      (f := fun k x ↦ (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x))
      fun k _ ↦ (continuous_const.mul (((contDiff_sineBasis L j).continuous_deriv (by simp)).mul
        ((contDiff_sineBasis L k).continuous_deriv (by simp)))).intervalIntegrable (-L) L).1
  rw [hfn, (intervalIntegral_finset_sum hsum_j).2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(intervalIntegral_finset_sum
    (f := fun k x ↦ (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x))
    fun k _ ↦ (continuous_const.mul (((contDiff_sineBasis L j).continuous_deriv (by simp)).mul
      ((contDiff_sineBasis L k).continuous_deriv (by simp)))).intervalIntegrable (-L) L).2]
  have hinner : ∑ k ∈ Finset.range N, ∫ x in (-L)..L,
        (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x) =
      ∑ k ∈ Finset.range N, if j = k then (c j * c k) * (sineFreq L j) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_deriv_sineBasis_mul_deriv_sineBasis hL j k]
    split_ifs <;> ring
  rw [hinner, Finset.sum_ite_eq]
  simp only [hj, ite_true, sq]; ring

theorem sineProj_deriv_energy_le {L : ℝ} (hL : 0 < L) (N : ℕ) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ_supp : ∀ x, L ≤ |x| → θ x = 0) :
    ∫ x in (-L)..L, (deriv (sineProj L N θ) x) ^ 2 ≤ ∫ x in (-L)..L, (deriv θ x) ^ 2 := by
  set c : ℕ → ℝ := fun k ↦ ∫ y in (-L)..L, θ y * sineBasis L k y
  have hθd : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  have hcoeff : ∀ k : ℕ,
      ∫ x in (-L)..L, deriv θ x * deriv (sineBasis L k) x = (sineFreq L k) ^ 2 * c k := fun k ↦ by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ (hθ.differentiable (by simp) x).hasDerivAt)
      (fun x _ ↦ hasDerivAt_deriv_sineBasis L k x)
      (hθd.intervalIntegrable (-L) L)
      ((continuous_const.mul (continuous_sineBasis L k)).intervalIntegrable (-L) L)
    have hL1 : θ L = 0 := hθ_supp L (by simp [abs_of_pos hL])
    have hL2 : θ (-L) = 0 := hθ_supp (-L) (by simp [abs_of_pos hL])
    rw [hL1, hL2, zero_mul, zero_mul, sub_self] at hibp
    have h2 : ∫ x in (-L)..L, θ x * (-(sineFreq L k) ^ 2 * sineBasis L k x) =
        -(sineFreq L k) ^ 2 * c k := by
      have hfn : (fun x ↦ θ x * (-(sineFreq L k) ^ 2 * sineBasis L k x)) =
          fun x ↦ -(sineFreq L k) ^ 2 * (θ x * sineBasis L k x) := funext fun _ ↦ by ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [h2] at hibp
    linarith
  have hp : Continuous (deriv (sineProj L N θ)) :=
    (contDiff_sineProj L N θ).continuous_deriv (by simp)
  have hcross : ∫ x in (-L)..L, deriv θ x * deriv (sineProj L N θ) x =
      ∑ k ∈ Finset.range N, (sineFreq L k) ^ 2 * c k ^ 2 := by
    have hfn : (fun x ↦ deriv θ x * deriv (sineProj L N θ) x) =
        fun x ↦ ∑ k ∈ Finset.range N, c k * (deriv θ x * deriv (sineBasis L k) x) := by
      ext x; simp only [deriv_sineProj, c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [hfn, (intervalIntegral_finset_sum
      (f := fun k x ↦ c k * (deriv θ x * deriv (sineBasis L k) x))
      fun k _ ↦ ((hθd.mul ((contDiff_sineBasis L k).continuous_deriv (by simp))).const_mul
        (c k)).intervalIntegrable (-L) L).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hcoeff k, sq]; ring
  have hnorm2 := integral_deriv_sineProj_sq hL N θ
  have hnonneg : 0 ≤ ∫ x in (-L)..L, (deriv θ x - deriv (sineProj L N θ) x) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (deriv θ x - deriv (sineProj L N θ) x) ^ 2) =
      fun x ↦ (deriv θ x) ^ 2 - 2 * (deriv θ x * deriv (sineProj L N θ) x) +
        (deriv (sineProj L N θ) x) ^ 2 := by
    ext x; ring
  have h1 : IntervalIntegrable (fun x ↦ (deriv θ x) ^ 2) volume (-L) L :=
    (hθd.pow 2).intervalIntegrable (-L) L
  have h2 : IntervalIntegrable (fun x ↦ 2 * (deriv θ x * deriv (sineProj L N θ) x))
      volume (-L) L :=
    ((hθd.mul hp).const_mul 2).intervalIntegrable (-L) L
  have h3 : IntervalIntegrable (fun x ↦ (deriv (sineProj L N θ) x) ^ 2) volume (-L) L :=
    (hp.pow 2).intervalIntegrable (-L) L
  rw [hexp, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, hcross, hnorm2] at hnonneg
  rw [hnorm2]; linarith

end SineBasis

/-! ### 2. Smooth Spatial Cutoffs, Regularized Diffusivity, and Cauchy–Schwarz -/

section CutoffAndHelpers

/-- Smooth unit radial cutoff `Real.smoothTransition ((4 - y^2) / 3)` equal to `1` on `[-1, 1]`
and `0` outside `(-2, 2)`. -/
def unitSmoothCutoff (y : ℝ) : ℝ :=
  Real.smoothTransition ((4 - y ^ 2) / 3)

theorem unitSmoothCutoff_def (y : ℝ) :
    unitSmoothCutoff y = Real.smoothTransition ((4 - y ^ 2) / 3) := rfl

theorem contDiff_unitSmoothCutoff : ContDiff ℝ ∞ unitSmoothCutoff :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

theorem unitSmoothCutoff_eq_one {y : ℝ} (hy : |y| ≤ 1) : unitSmoothCutoff y = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have hsq : y ^ 2 ≤ 1 := by
      rw [← sq_abs y]
      nlinarith [abs_nonneg y]
    linarith)

theorem unitSmoothCutoff_eq_zero {y : ℝ} (hy : 2 ≤ |y|) : unitSmoothCutoff y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have hsq : 4 ≤ y ^ 2 := by
      rw [← sq_abs y]
      nlinarith [abs_nonneg y]
    linarith)

/-- Smooth cutoff `χ_R(x)` supported in `[-2R, 2R]` and equal to `1` on `[-R, R]`. -/
def smoothCutoff (R x : ℝ) : ℝ :=
  unitSmoothCutoff (x / R)

theorem smoothCutoff_def (R x : ℝ) : smoothCutoff R x = unitSmoothCutoff (x / R) := rfl

@[simp]
theorem smoothCutoff_apply (R x : ℝ) : smoothCutoff R x = unitSmoothCutoff (x / R) := rfl

theorem contDiff_smoothCutoff (R : ℝ) : ContDiff ℝ ∞ (smoothCutoff R) :=
  contDiff_unitSmoothCutoff.comp (contDiff_id.div_const R)

theorem smoothCutoff_nonneg (R x : ℝ) : 0 ≤ smoothCutoff R x :=
  Real.smoothTransition.nonneg _

theorem smoothCutoff_le_one (R x : ℝ) : smoothCutoff R x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem smoothCutoff_eq_one_of_abs_le {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    smoothCutoff R x = 1 :=
  unitSmoothCutoff_eq_one (by rw [abs_div, abs_of_pos hR, div_le_one hR]; exact hx)

theorem smoothCutoff_eq_zero_of_two_mul_le {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    smoothCutoff R x = 0 :=
  unitSmoothCutoff_eq_zero (by rw [abs_div, abs_of_pos hR]; exact (le_div_iff₀ hR).2 hx)

private lemma deriv_smoothCutoff_eq (R x : ℝ) :
    deriv (smoothCutoff R) x = (1 / R) * deriv unitSmoothCutoff (x / R) := by
  have h1 : HasDerivAt (fun y ↦ y / R) (1 / R) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const R
  have h2 := ((contDiff_unitSmoothCutoff.differentiable (by simp) (x / R)).hasDerivAt).comp x h1
  exact h2.deriv.trans (by ring)

private lemma deriv_deriv_smoothCutoff_eq (R x : ℝ) :
    deriv (deriv (smoothCutoff R)) x = (1 / R ^ 2) * deriv (deriv unitSmoothCutoff) (x / R) := by
  have heq : deriv (smoothCutoff R) = fun y ↦ (1 / R) * deriv unitSmoothCutoff (y / R) :=
    funext (deriv_smoothCutoff_eq R)
  rw [heq]
  have h1 : HasDerivAt (fun y ↦ y / R) (1 / R) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const R
  have hd : ContDiff ℝ ∞ (deriv unitSmoothCutoff) :=
    contDiff_deriv_of_contDiff_infty contDiff_unitSmoothCutoff
  have h2 := (((hd.differentiable (by simp) (x / R)).hasDerivAt).comp x h1).const_mul (1 / R)
  exact h2.deriv.trans (by ring)

theorem exists_bound_deriv_smoothCutoff :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ R : ℝ, 0 < R →
      (∀ x, |deriv (smoothCutoff R) x| ≤ C₁ / R) ∧
      (∀ x, |deriv (deriv (smoothCutoff R)) x| ≤ C₂ / R ^ 2) := by
  have hcd1 : ContDiff ℝ ∞ (deriv unitSmoothCutoff) :=
    contDiff_deriv_of_contDiff_infty contDiff_unitSmoothCutoff
  have hcd2 : ContDiff ℝ ∞ (deriv (deriv unitSmoothCutoff)) :=
    contDiff_deriv_of_contDiff_infty hcd1
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd1.continuous.continuousOn (s := Icc (-3) 3))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd2.continuous.continuousOn (s := Icc (-3) 3))
  refine ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _,
      fun R hR ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [deriv_smoothCutoff_eq R, abs_mul, abs_of_pos (one_div_pos.2 hR), one_div,
      mul_comm R⁻¹, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hR.le
    by_cases hy : |x / R| ≤ 3
    · have hb : |deriv unitSmoothCutoff (x / R)| ≤ C₁ := by
        simpa [Real.norm_eq_abs] using hC₁ (x / R) (abs_le.1 hy)
      exact hb.trans (le_max_left _ _)
    · have h0 : deriv unitSmoothCutoff (x / R) = 0 := by
        have hnhds : unitSmoothCutoff =ᶠ[𝓝 (x / R)] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
            (show 2 < |x / R| by linarith)] with z hz
          exact unitSmoothCutoff_eq_zero hz.le
        simpa [deriv_const] using hnhds.deriv_eq
      rw [h0, abs_zero]; exact le_max_right _ _
  · rw [deriv_deriv_smoothCutoff_eq R, abs_mul, abs_of_pos (one_div_pos.2 (sq_pos_of_pos hR)),
      one_div, mul_comm (R ^ 2)⁻¹, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
    by_cases hy : |x / R| ≤ 3
    · have hb : |deriv (deriv unitSmoothCutoff) (x / R)| ≤ C₂ := by
        simpa [Real.norm_eq_abs] using hC₂ (x / R) (abs_le.1 hy)
      exact hb.trans (le_max_left _ _)
    · have h0 : deriv (deriv unitSmoothCutoff) (x / R) = 0 := by
        have hnhds : deriv unitSmoothCutoff =ᶠ[𝓝 (x / R)] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
            (show 2 < |x / R| by linarith)] with z hz
          have hz0 : unitSmoothCutoff =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
              (show 2 < |z| from hz)] with w hw
            exact unitSmoothCutoff_eq_zero hw.le
          simpa [deriv_const] using hz0.deriv_eq
        simpa [deriv_const] using hnhds.deriv_eq
      rw [h0, abs_zero]; exact le_max_right _ _

/-- Regularized pointwise diffusivity `min (q / w) (1 / ε) + ε` (vanishing ratio set to `0` when
`w = 0`). -/
def regDiffusivityPoint (w q ε : ℝ) : ℝ :=
  min (if w = 0 then 0 else q / w) (1 / ε) + ε

theorem regDiffusivityPoint_def (w q ε : ℝ) :
    regDiffusivityPoint w q ε = min (if w = 0 then 0 else q / w) (1 / ε) + ε := rfl

@[simp]
theorem regDiffusivityPoint_apply (w q ε : ℝ) :
    regDiffusivityPoint w q ε = min (if w = 0 then 0 else q / w) (1 / ε) + ε := rfl

theorem measurable_regDiffusivityPoint (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ regDiffusivityPoint p.1 p.2 ε) := by
  unfold regDiffusivityPoint
  exact (Measurable.min (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const (measurable_snd.div measurable_fst)) measurable_const).add measurable_const

theorem regDiffusivityPoint_ge {w q ε : ℝ} (hε : 0 < ε) (hmon : 0 ≤ w * q) :
    ε ≤ regDiffusivityPoint w q ε := by
  unfold regDiffusivityPoint
  have hmin : 0 ≤ min (if w = 0 then 0 else q / w) (1 / ε) := by
    refine le_min ?_ (by positivity)
    split_ifs with hw
    · exact le_rfl
    · have hdiv : q / w = (w * q) / w ^ 2 := by field_simp [hw]
      rw [hdiv]
      exact div_nonneg hmon (sq_nonneg w)
  linarith

theorem regDiffusivityPoint_le {w q ε : ℝ} :
    regDiffusivityPoint w q ε ≤ 1 / ε + ε := by
  unfold regDiffusivityPoint
  linarith [min_le_right (if w = 0 then 0 else q / w) (1 / ε)]

theorem sq_sub_mul_div_regDiffusivityPoint_le {w q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hmon : 0 ≤ w * q) (hzero : w = 0 → q = 0) :
    (q - regDiffusivityPoint w q ε * w) ^ 2 / regDiffusivityPoint w q ε ≤
      2 * ε * (w ^ 2 + q ^ 2) := by
  by_cases hw : w = 0
  · have hq : q = 0 := hzero hw
    simp only [hw, hq, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero]
    positivity
  · set p : ℝ := q / w
    have hp : 0 ≤ p := by
      have hdiv : q / w = (w * q) / w ^ 2 := by field_simp [hw]
      simp only [p]; rw [hdiv]; exact div_nonneg hmon (sq_nonneg w)
    have hq : q = p * w := by simp only [p]; field_simp [hw]
    have ha_pos : 0 < regDiffusivityPoint w q ε :=
      lt_of_lt_of_le hε (regDiffusivityPoint_ge hε hmon)
    by_cases hle : p ≤ 1 / ε
    · have ha : regDiffusivityPoint w q ε = p + ε := by
        simp only [regDiffusivityPoint, hw, ite_false, p, min_eq_left hle]
      have hdiff : q - regDiffusivityPoint w q ε * w = -(ε * w) := by
        rw [ha, hq]; ring
      rw [hdiff, neg_sq, mul_pow, div_le_iff₀ ha_pos]
      have ha_ge : ε ≤ regDiffusivityPoint w q ε := regDiffusivityPoint_ge hε hmon
      calc ε ^ 2 * w ^ 2 = ε * (ε * w ^ 2) := by ring
        _ ≤ ε * (regDiffusivityPoint w q ε * w ^ 2) := by gcongr
        _ ≤ 2 * ε * (w ^ 2 + q ^ 2) * regDiffusivityPoint w q ε := by
            have hnn : 0 ≤ ε * (w ^ 2 + 2 * q ^ 2) * regDiffusivityPoint w q ε := by positivity
            linarith
    · have hgt : 1 / ε < p := lt_of_not_ge hle
      have ha : regDiffusivityPoint w q ε = 1 / ε + ε := by
        simp only [regDiffusivityPoint, hw, ite_false, p, min_eq_right hgt.le]
      have ha_ge : 1 / ε ≤ regDiffusivityPoint w q ε := by linarith
      have hrem : |(p - 1 / ε) * w| ≤ |q| := by
        rw [abs_mul, hq, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg w)
        rw [abs_of_nonneg (by linarith : 0 ≤ p - 1 / ε), abs_of_nonneg hp]
        linarith [one_div_pos.2 hε]
      have hnum : (q - regDiffusivityPoint w q ε * w) ^ 2 ≤ 2 * q ^ 2 + 2 * ε ^ 2 * w ^ 2 := by
        have hdiff : q - regDiffusivityPoint w q ε * w = (p - 1 / ε) * w - ε * w := by
          rw [ha, hq]; ring
        rw [hdiff]
        have h1 : ((p - 1 / ε) * w - ε * w) ^ 2 ≤
            2 * ((p - 1 / ε) * w) ^ 2 + 2 * (ε * w) ^ 2 := by
          nlinarith [sq_nonneg ((p - 1 / ε) * w + ε * w)]
        have h2 : ((p - 1 / ε) * w) ^ 2 ≤ q ^ 2 :=
          sq_le_sq.2 (by simpa only [abs_abs] using hrem)
        linarith [show (ε * w) ^ 2 = ε ^ 2 * w ^ 2 by ring]
      have hdiv_le : (q - regDiffusivityPoint w q ε * w) ^ 2 / regDiffusivityPoint w q ε ≤
          ε * (q - regDiffusivityPoint w q ε * w) ^ 2 := by
        rw [div_le_iff₀ ha_pos]
        calc (q - regDiffusivityPoint w q ε * w) ^ 2
            = (q - regDiffusivityPoint w q ε * w) ^ 2 * (ε * (1 / ε)) := by
              field_simp [hε.ne']
          _ ≤ (q - regDiffusivityPoint w q ε * w) ^ 2 * (ε * regDiffusivityPoint w q ε) := by
              gcongr
          _ = ε * (q - regDiffusivityPoint w q ε * w) ^ 2 * regDiffusivityPoint w q ε := by ring
      refine hdiv_le.trans ?_
      have hε3 : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
      calc ε * (q - regDiffusivityPoint w q ε * w) ^ 2
          ≤ ε * (2 * q ^ 2 + 2 * ε ^ 2 * w ^ 2) := by gcongr
        _ = 2 * ε * q ^ 2 + 2 * ε ^ 3 * w ^ 2 := by ring
        _ ≤ 2 * ε * q ^ 2 + 2 * ε * w ^ 2 := by gcongr
        _ = 2 * ε * (w ^ 2 + q ^ 2) := by ring

/-- Cauchy–Schwarz inequality for `intervalIntegral`. -/
theorem intervalIntegral_sq_mul_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  set A := ∫ x in a..b, f x ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, g x ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * f x + g x) ^ 2) =
        fun x ↦ t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by ext x; ring
    rw [hexp, intervalIntegral.integral_add
      ((hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))) hg2,
      intervalIntegral.integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB_ne
      have hq := hquad (-(C + 1) / (2 * B))
      have hmul : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB_ne]
      rw [← hA_eq, mul_zero, zero_add, hmul] at hq
      linarith
    rw [hB0, ← hA_eq]; norm_num
  · have hq := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hcalc] at hq
    exact ((div_le_iff₀ hA_pos).1 (sub_nonneg.1 hq)).trans_eq (mul_comm C A)

/-- `L²` Cauchy–Schwarz bound for `|∫ x in a..b, f x * g x|`. -/
theorem abs_intervalIntegral_mul_le_sqrt {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    |∫ x in a..b, f x * g x| ≤
      Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have hA : 0 ≤ ∫ x in a..b, f x ^ 2 := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hcs := intervalIntegral_sq_mul_le hab hf2 hg2 hfg
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt hcs

end CutoffAndHelpers

end PorousMedium
