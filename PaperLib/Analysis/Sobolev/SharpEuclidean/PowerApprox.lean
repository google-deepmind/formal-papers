/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.UnifTight

/-!
# CENV Calibration Identity and Smooth Compact-Support Approximations in `D^{1,p}_0(ℝⁿ)`

This module provides the auxiliary analytic machinery for the Cordero-Erausquin--Nazaret--Villani
(2004) mass-transport proof of the sharp Euclidean `W^{1,p}` Sobolev inequality:

* the critical exponent relation `(p*)⁻¹ + n⁻¹ = p⁻¹` in `ℝ≥0∞` and the CENV trace-integration
  exponent `q = (n - 1) p / (n - p)`;
* the exact Beta-function calibration identity linking `∫ V^q`, `sharpSobolevConst n p`, and the
  `p'`-moment `∫ V^{p*} ‖y‖^{p'}` of the Talenti profile `V`;
* simultaneous `L^{p*/q}` and `W^{1,1}` smooth compactly supported approximation of
  `v = max u 0 ^ q` for any `u ∈ D^{1,p}_0(ℝⁿ)`, together with `C¹` compact-support approximation
  in `L^r × L^s` and smooth compact-support `L^{p*} × L^p` approximation of Talenti bubbles.

## Main declarations

* `TauCeti.inv_sobolevConjugate_add_inv_finrank`: `(p*)⁻¹ + n⁻¹ = p⁻¹` in `ℝ≥0∞`.
* `TauCeti.cenvExp`: the CENV trace exponent `q = (n - 1) p / (n - p)`.
* `TauCeti.integral_talentiProfile_rpow_cenvExp_eq`: exact CENV Beta calibration identity for the
  Talenti profile.
* `TauCeti.exists_testFunction_close_in_Lp_and_grad_Lp`: `L^r × L^s` approximation of a compactly
  supported `C¹` function by test functions in `𝓓(⊤, ℝ)`.
* `TauCeti.exists_testFunction_approx_rpow_d1p0`: simultaneous `L^{p*/q}` and `L¹`-gradient
  test-function approximation of `max u 0 ^ q` for `u ∈ D^{1,p}_0(ℝⁿ)`.
* `TauCeti.exists_testFunction_approx_talentiBubble`: simultaneous `L^{p*}` and `L^p`-gradient
  test-function approximation of every Talenti bubble `talentiBubble p c lam y₀`.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace LineDeriv MeasureTheory Metric Module ProbabilityTheory
  Real Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. Critical exponent, `D^{1,p}_0(ℝⁿ)` measure helpers, and CENV auxiliary exponents -/

section Exponents

/-- Exponent relation `(p*)⁻¹ + n⁻¹ = p⁻¹` in `ℝ≥0∞` for `1 < p < n`. -/
theorem inv_sobolevConjugate_add_inv_finrank (n : ℕ) {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
        (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ =
      (ENNReal.ofReal p)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hpstar_pos, ← ENNReal.ofReal_inv_of_pos hn0,
    ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpstar_pos.le) (inv_nonneg.mpr hn0.le)]
  congr 1; simpa only [one_div] using one_div_sobolevConjugate_add_one_div hp0 hpn

/-- Convert an a.e. property on `volume.restrict (⊤ : Opens _)` to `volume`. -/
theorem ae_volume_of_restrict_top {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))), P x) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n), P x := by
  rw [ae_restrict_iff' (⊤ : Opens _).isOpen.measurableSet] at h
  exact h.mono fun x hx ↦ hx trivial

/-- Convert a.e. equality on `volume.restrict (⊤ : Opens _)` to `volume`. -/
theorem ae_eq_volume_of_restrict_top {n : ℕ} {F : Type*} {f g : EuclideanSpace ℝ (Fin n) → F}
    (h : f =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))] g) :
    f =ᵐ[volume] g :=
  ae_volume_of_restrict_top h

/-- Convert `MemLp` on `volume.restrict (⊤ : Opens _)` to `volume`. -/
theorem memLp_volume_of_restrict_top {n : ℕ} {F : Type*} [NormedAddCommGroup F] {qE : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → F}
    (h : MemLp f qE ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp f qE volume := by
  rw [MemLp, Opens.coe_top, Measure.restrict_univ] at h
  exact h

/-- `‖D1p0.sobolevEmbeddingL hexp u‖ ^ p` equals the `((n - p) / n)`-th power of the Bochner
integral `∫ y, |u y| ^ p*`. -/
theorem norm_sobolevEmbeddingL_rpow_eq_integral {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u‖ ^ p =
      (∫ y : EuclideanSpace ℝ (Fin n),
        |(D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) u :
          EuclideanSpace ℝ (Fin n) → ℝ) y| ^ sobolevConjugate n p) ^
        (((n : ℝ) - p) / (n : ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  let hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
  let uLp := D1p0.sobolevEmbeddingL hexp u
  have hmem : MemLp (uLp : EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    memLp_volume_of_restrict_top (Lp.memLp uLp)
  have hnorm_eq : ‖uLp‖ =
      (∫ y : EuclideanSpace ℝ (Fin n), |(uLp : EuclideanSpace ℝ (Fin n) → ℝ) y| ^
        sobolevConjugate n p) ^ (1 / sobolevConjugate n p) := by
    rw [Lp.norm_def,
      congrArg (fun μ ↦ eLpNorm (uLp : EuclideanSpace ℝ (Fin n) → ℝ) _ μ)
        (by rw [Opens.coe_top, Measure.restrict_univ]),
      hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpstar_pos.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp only [Real.norm_eq_abs, one_div]
  rw [hnorm_eq, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  congr 1
  rw [sobolevConjugate_def]; field_simp [hp0.ne', hn0.ne', (sub_pos.mpr hpn).ne']

/-- `‖u‖ ^ p` equals the Bochner integral `∫ y, ‖∇u y‖ ^ p` for `u ∈ D^{1,p}_0(ℝⁿ)`. -/
theorem norm_d1p0_rpow_eq_integral {n : ℕ} {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ‖u‖ ^ p =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ‖(u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmem : MemLp (u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (ENNReal.ofReal p) volume :=
    memLp_volume_of_restrict_top (Lp.memLp u.val)
  have hnorm_eq : ‖u‖ =
      (∫ y : EuclideanSpace ℝ (Fin n),
        ‖(u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y‖ ^ p) ^ (1 / p) := by
    rw [← Submodule.norm_coe, Lp.norm_def,
      congrArg (fun μ ↦ eLpNorm (u.val : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) _ μ)
        (by rw [Opens.coe_top, Measure.restrict_univ]),
      hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
      one_div]
  rw [hnorm_eq, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- The CENV trace-integration exponent `q = p* (1 - 1 / n) = (n - 1) p / (n - p)`. -/
def cenvExp (n : ℕ) (p : ℝ) : ℝ := ((n : ℝ) - 1) * p / ((n : ℝ) - p)

/-- Unfolding identity for `TauCeti.cenvExp`. -/
theorem cenvExp_def (n : ℕ) (p : ℝ) :
    cenvExp n p = ((n : ℝ) - 1) * p / ((n : ℝ) - p) := by rfl

theorem cenvExp_eq_mul_one_sub_inv {n : ℕ} {p : ℝ} (hn : 1 ≤ n) :
    cenvExp n p = sobolevConjugate n p * (1 - 1 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rw [cenvExp, sobolevConjugate_def]; field_simp [hn0]

theorem one_lt_cenvExp {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hpn : p < n) :
    1 < cenvExp n p := by
  have hsub : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [cenvExp, one_lt_div hsub]; nlinarith

theorem cenvExp_sub_one {n : ℕ} {p : ℝ} (hpn : p < n) :
    cenvExp n p - 1 = (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
  have hsub : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  rw [cenvExp]; field_simp [hsub]; ring

theorem cenvExp_sub_one_mul_conj {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    (cenvExp n p - 1) * (p / (p - 1)) = sobolevConjugate n p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hsub : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  rw [cenvExp_sub_one hpn, sobolevConjugate_def]; field_simp [hp1, hsub]

theorem cenvExp_add_div_n {n : ℕ} {p : ℝ} (hn : 1 ≤ n) :
    cenvExp n p + sobolevConjugate n p / (n : ℝ) = sobolevConjugate n p := by
  rw [cenvExp_eq_mul_one_sub_inv hn]; ring

/-! ### 2. Exact CENV Beta identity for the Talenti profile -/

/-- Pointwise expansion of `V(y) ^ q` in radial Beta form for `V = talentiProfile p`. -/
private theorem talentiProfile_rpow_cenvExp_eq {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (y : EuclideanSpace ℝ (Fin n)) :
    talentiProfile p y ^ cenvExp n p =
      talentiNormConst n p ^ cenvExp n p *
        (‖y‖ ^ (0 : ℝ) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  rw [Real.rpow_zero, one_mul, talentiProfile_def,
    Real.mul_rpow (talentiNormConst_pos hp hpn).le (talentiRaw_nonneg n p (norm_nonneg y)),
    talentiRaw_def,
    ← Real.rpow_mul (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)).le]
  congr 2; rw [cenvExp]; field_simp [hp0.ne', hnp.ne']

/-- Integrability of `V ^ q` for the Talenti profile `V = talentiProfile p`. -/
theorem integrable_talentiProfile_rpow_cenvExp {n : ℕ} {p : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hpn : p < n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ talentiProfile p y ^ cenvExp n p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by omega
  have hr : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  have hτ : ((n : ℝ) + 0) / (p / (p - 1)) < (n : ℝ) - 1 := by
    rw [add_zero, show (n : ℝ) / (p / (p - 1)) = (n : ℝ) * (p - 1) / p by field_simp,
      div_lt_iff₀ hp0]
    nlinarith
  exact ((integrable_norm_rpow_mul_one_add_rpow_neg hn1 hr (by linarith) hτ).const_mul
    (talentiNormConst n p ^ cenvExp n p)).congr
    (.of_forall fun y ↦ (talentiProfile_rpow_cenvExp_eq hp hpn y).symm)

/-- Integrability of `V ^ p* * ‖y‖ ^ (p / (p - 1))` for `V = talentiProfile p`. -/
theorem integrable_talentiProfile_rpow_mul_norm_rpow {n : ℕ} {p : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hpn : p < n) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ (p / (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by omega
  set r := p / (p - 1)
  have hr : 0 < r := div_pos hp0 (sub_pos.mpr hp)
  have hτ : ((n : ℝ) + r) / r < n := by
    have h1 : ((n : ℝ) + r) / r = (n : ℝ) * (p - 1) / p + 1 := by dsimp [r]; field_simp
    have h2 : (n : ℝ) - ((n : ℝ) * (p - 1) / p + 1) = ((n : ℝ) - p) / p := by field_simp; ring
    linarith [div_pos (sub_pos.mpr hpn) hp0]
  exact ((integrable_norm_rpow_mul_one_add_rpow_neg hn1 hr (by positivity) hτ).const_mul
    (talentiNormConst n p ^ sobolevConjugate n p)).congr (.of_forall fun y ↦ by
    dsimp only; rw [talentiProfile_rpow_sobolevConjugate hp hpn y]; ring)

/-- Exact CENV calibration identity for `V = talentiProfile p`:
`∫ V^q = (q / n) * S_{n,p}⁻¹ * (∫ V^{p*} ‖y‖^{p'})^{1/p'}` and `0 < ∫ V^q`. -/
theorem integral_talentiProfile_rpow_cenvExp_eq {n : ℕ} {p : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hpn : p < n) :
    0 < (∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ cenvExp n p) ∧
    (∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ cenvExp n p) =
      cenvExp n p / (n : ℝ) * (sharpSobolevConst n p)⁻¹ *
        (∫ y : EuclideanSpace ℝ (Fin n),
          talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ (p / (p - 1))) ^
          ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set r := p / (p - 1)
  have hr : 0 < r := div_pos hp0 hp1
  set q := cenvExp n p
  have hpointL : ∀ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ q =
        talentiNormConst n p ^ q *
          (‖y‖ ^ (0 : ℝ) * (1 + ‖y‖ ^ r) ^ (-((n : ℝ) - 1))) :=
    talentiProfile_rpow_cenvExp_eq hp hpn
  have hτL : ((n : ℝ) + 0) / r < (n : ℝ) - 1 := by
    rw [add_zero, show (n : ℝ) / r = (n : ℝ) * (p - 1) / p by dsimp [r]; field_simp,
      div_lt_iff₀ hp0]
    nlinarith
  have hLHS : (∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ q) =
      talentiNormConst n p ^ q * (roundSphereVolume (n - 1) * ((p - 1) / p) *
        beta ((n : ℝ) * (p - 1) / p) (((n : ℝ) - p) / p)) := by
    simp_rw [hpointL, integral_const_mul,
      integral_norm_rpow_mul_one_add_rpow_neg hn1 hr (by linarith) hτL, add_zero]
    congr 1
    rw [show r⁻¹ = (p - 1) / p from inv_div p (p - 1)]
    congr 1
    have h1 : (n : ℝ) / r = (n : ℝ) * (p - 1) / p := by dsimp [r]; field_simp
    rw [h1]; congr 1; field_simp; ring
  have ha : 0 < (n : ℝ) * (p - 1) / p := by positivity
  have hb_pos : 0 < ((n : ℝ) - p) / p := div_pos hnp hp0
  have hLHS_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ q := by
    rw [hLHS]
    have hκ := talentiNormConst_pos hp hpn
    have hs := roundSphereVolume_pos (n - 1)
    have hB := beta_pos ha hb_pos
    positivity
  refine ⟨hLHS_pos, ?_⟩
  have hbeta_L : beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p) =
      (((n : ℝ) - p) / (((n : ℝ) - 1) * p)) *
        beta ((n : ℝ) * (p - 1) / p) (((n : ℝ) - p) / p) := by
    have hb1 : ((n : ℝ) - p) / p + 1 = (n : ℝ) / p := by field_simp; ring
    have hba : ((n : ℝ) - p) / p + (n : ℝ) * (p - 1) / p = (n : ℝ) - 1 := by field_simp; ring
    have hstep := beta_add_one_left hb_pos.ne' (by rw [hba]; linarith)
    rw [hb1, hba, beta_comm ((n : ℝ) / p), beta_comm (((n : ℝ) - p) / p)] at hstep
    rw [hstep]; field_simp
  have hgrad_rel : ∀ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ r =
        talentiNormConst n p ^ (sobolevConjugate n p - p) * (((p - 1) / ((n : ℝ) - p)) ^ p) *
          ‖fderiv ℝ (talentiProfile p) y‖ ^ p := fun y ↦ by
    have hκ := talentiNormConst_pos hp hpn
    rw [talentiProfile_rpow_sobolevConjugate hp hpn y,
      norm_fderiv_talentiProfile_rpow_self hp hpn y,
      Real.mul_rpow hκ.le (by positivity)]
    have hc1 : ((p - 1) / ((n : ℝ) - p)) ^ p * (((n : ℝ) - p) / (p - 1)) ^ p = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show (p - 1) / ((n : ℝ) - p) * (((n : ℝ) - p) / (p - 1)) = 1 by field_simp,
        Real.one_rpow]
    have hc2 : talentiNormConst n p ^ (sobolevConjugate n p - p) * talentiNormConst n p ^ p =
        talentiNormConst n p ^ sobolevConjugate n p := by
      rw [← Real.rpow_add hκ, sub_add_cancel]
    calc talentiNormConst n p ^ sobolevConjugate n p *
            (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ)) * ‖y‖ ^ r
        = (talentiNormConst n p ^ (sobolevConjugate n p - p) * talentiNormConst n p ^ p) *
            (((p - 1) / ((n : ℝ) - p)) ^ p * (((n : ℝ) - p) / (p - 1)) ^ p) *
            (‖y‖ ^ (p / (p - 1)) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ))) := by
          rw [hc1, hc2]; dsimp [r]; ring
      _ = _ := by ring
  have hIntR : (∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ r) =
      talentiNormConst n p ^ (sobolevConjugate n p - p) * (((p - 1) / ((n : ℝ) - p)) ^ p) *
        sharpSobolevConst n p ^ (-p) := by
    simp_rw [hgrad_rel, integral_const_mul, integral_norm_fderiv_talentiProfile_rpow hp hpn]
  set M := roundSphereVolume (n - 1) * ((p - 1) / p) *
    beta ((n : ℝ) * (p - 1) / p) ((n : ℝ) / p)
  have hM_pos : 0 < M := by
    have hs := roundSphereVolume_pos (n - 1)
    have hB := beta_pos ha (div_pos hn0 hp0)
    dsimp [M]; positivity
  have hκ_eq : talentiNormConst n p = M ^ (-((n : ℝ) - p) / ((n : ℝ) * p)) := rfl
  have hLHS_M : (∫ y : EuclideanSpace ℝ (Fin n), talentiProfile p y ^ q) =
      q * M ^ (1 / (n : ℝ)) := by
    rw [hLHS]
    have hM_rel : roundSphereVolume (n - 1) * ((p - 1) / p) *
        beta ((n : ℝ) * (p - 1) / p) (((n : ℝ) - p) / p) = q * M := by
      dsimp [M, q]; rw [cenvExp, hbeta_L]
      have hn1_pos : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn1_pos, hp0.ne', hnp.ne']
    rw [hM_rel, hκ_eq, ← Real.rpow_mul hM_pos.le]
    have hexp_M : -((n : ℝ) - p) / ((n : ℝ) * p) * q + 1 = 1 / (n : ℝ) := by
      dsimp [q]; rw [cenvExp]; field_simp [hn0.ne', hp0.ne', hnp.ne']; ring
    calc M ^ (-((n : ℝ) - p) / ((n : ℝ) * p) * q) * (q * M)
        = q * (M ^ (-((n : ℝ) - p) / ((n : ℝ) * p) * q) * M) := by ring
      _ = q * M ^ (1 / (n : ℝ)) := by rw [← Real.rpow_add_one hM_pos.ne', hexp_M]
  have hIntR_M : (∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ sobolevConjugate n p * ‖y‖ ^ r) =
      (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    rw [hIntR]
    have hS_pos := sharpSobolevConst_pos hp hpn
    have hκ_pos := talentiNormConst_pos hp hpn
    have hrel := sharpSobolevConst_rpow_mul_normConst_rpow hp hpn
    rw [Real.mul_rpow hκ_pos.le (by positivity)] at hrel
    rw [Real.rpow_neg hS_pos.le, Real.rpow_sub hκ_pos]
    have hSp : sharpSobolevConst n p ^ p ≠ 0 := (Real.rpow_pos_of_pos hS_pos p).ne'
    have hκp : talentiNormConst n p ^ p ≠ 0 := (Real.rpow_pos_of_pos hκ_pos p).ne'
    have hαp : (((n : ℝ) - p) / (p - 1)) ^ p ≠ 0 := (Real.rpow_pos_of_pos (div_pos hnp hp1) p).ne'
    have hc1 : ((p - 1) / ((n : ℝ) - p)) ^ p * (((n : ℝ) - p) / (p - 1)) ^ p = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show (p - 1) / ((n : ℝ) - p) * (((n : ℝ) - p) / (p - 1)) = 1 by field_simp,
        Real.one_rpow]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hSp hκp) hαp)
    calc sharpSobolevConst n p ^ p * talentiNormConst n p ^ p * (((n : ℝ) - p) / (p - 1)) ^ p *
            (talentiNormConst n p ^ sobolevConjugate n p / talentiNormConst n p ^ p *
              ((p - 1) / ((n : ℝ) - p)) ^ p * (sharpSobolevConst n p ^ p)⁻¹)
        = (sharpSobolevConst n p ^ p * (sharpSobolevConst n p ^ p)⁻¹) *
            (talentiNormConst n p ^ p *
              (talentiNormConst n p ^ sobolevConjugate n p / talentiNormConst n p ^ p)) *
            (((p - 1) / ((n : ℝ) - p)) ^ p * (((n : ℝ) - p) / (p - 1)) ^ p) := by ring
      _ = talentiNormConst n p ^ sobolevConjugate n p := by
          rw [mul_inv_cancel₀ hSp, mul_div_cancel₀ _ hκp, hc1]; ring
      _ = (sharpSobolevConst n p ^ p *
            (talentiNormConst n p ^ p * (((n : ℝ) - p) / (p - 1)) ^ p)) *
            ((n : ℝ) * (p - 1) / ((n : ℝ) - p)) := by
          rw [hrel]; field_simp [hn0.ne', hp1.ne', hnp.ne']
      _ = _ := by ring
  rw [hLHS_M, hIntR_M, sharpSobolevConst_def]
  change q * M ^ (1 / (n : ℝ)) =
    q / (n : ℝ) *
      ((p - 1) / ((n : ℝ) - p) * (((n : ℝ) - p) / ((n : ℝ) * (p - 1))) ^ (1 / p) *
        M ^ (-(1 / (n : ℝ))))⁻¹ *
      ((n : ℝ) * (p - 1) / ((n : ℝ) - p)) ^ ((p - 1) / p)
  rw [mul_inv, mul_inv, ← Real.rpow_neg hM_pos.le, neg_neg, inv_div]
  set A := (n : ℝ) * (p - 1) / ((n : ℝ) - p)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA_inv : ((n : ℝ) - p) / ((n : ℝ) * (p - 1)) = A⁻¹ := by dsimp [A]; field_simp
  rw [hA_inv, Real.inv_rpow hA.le, inv_inv]
  have hA_comb : A ^ (1 / p) * A ^ ((p - 1) / p) = A := by
    rw [← Real.rpow_add hA, show 1 / p + (p - 1) / p = 1 by field_simp; ring, Real.rpow_one]
  calc q * M ^ (1 / (n : ℝ))
      = q / (n : ℝ) * (((n : ℝ) - p) / (p - 1) * A) * M ^ (1 / (n : ℝ)) := by
        dsimp [A]; field_simp [hn0.ne', hp1.ne', hnp.ne']
    _ = q / (n : ℝ) * (((n : ℝ) - p) / (p - 1) * (A ^ (1 / p) * A ^ ((p - 1) / p))) *
          M ^ (1 / (n : ℝ)) := by rw [hA_comb]
    _ = _ := by ring

end Exponents

/-! ### 3. Power-nonlinearity approximation in `D^{1,p}_0(ℝⁿ)` -/

section PowerApprox

/-- Smooth `C¹` power nonlinearity `t ↦ (max t 0) ^ q` for `1 < q`. -/
private def posPartRpow (q t : ℝ) : ℝ := max t 0 ^ q

private theorem posPartRpow_of_nonpos {q : ℝ} (hq : 1 < q) {t : ℝ} (ht : t ≤ 0) :
    posPartRpow q t = 0 := by
  rw [posPartRpow, max_eq_right ht, Real.zero_rpow (zero_lt_one.trans hq).ne']

private theorem posPartRpow_of_nonneg (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    posPartRpow q t = t ^ q := by
  rw [posPartRpow, max_eq_left ht]

private theorem hasDerivAt_posPartRpow {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (posPartRpow q) (q * max t 0 ^ (q - 1)) t := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posPartRpow q =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact posPartRpow_of_nonpos hq hs.le
    rw [max_eq_right ht.le, Real.zero_rpow hq1.ne', mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hq1.ne', mul_zero, hasDerivAt_iff_isLittleO]
    refine IsLittleO.of_bound fun ε hε ↦ ?_
    have hδ : 0 < ε ^ (1 / (q - 1)) := Real.rpow_pos_of_pos hε _
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    simp only [sub_zero, posPartRpow_of_nonpos hq (le_refl 0), smul_zero, Real.norm_eq_abs]
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [posPartRpow_of_nonpos hq hs0, abs_zero]
      exact mul_nonneg hε.le (abs_nonneg s)
    · rw [posPartRpow_of_nonneg q hs0.le, abs_of_pos (Real.rpow_pos_of_pos hs0 q), abs_of_pos hs0]
      have hsq : s ^ q = s ^ (q - 1) * s := by
        rw [← Real.rpow_add_one hs0.ne', sub_add_cancel]
      rw [hsq]
      refine mul_le_mul_of_nonneg_right ?_ hs0.le
      calc s ^ (q - 1) ≤ (ε ^ (1 / (q - 1))) ^ (q - 1) :=
            Real.rpow_le_rpow hs0.le (abs_of_pos hs0 ▸ hs.le) hq1.le
        _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hq1.ne', Real.rpow_one]
  · have hev : posPartRpow q =ᶠ[𝓝 t] fun s ↦ s ^ q := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact posPartRpow_of_nonneg q hs.le
    rw [max_eq_left ht.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq hev

private theorem contDiff_posPartRpow {q : ℝ} (hq : 1 < q) :
    ContDiff ℝ 1 (posPartRpow q) := by
  have hderiv : deriv (posPartRpow q) = fun t ↦ q * max t 0 ^ (q - 1) :=
    funext fun t ↦ (hasDerivAt_posPartRpow hq t).deriv
  rw [contDiff_one_iff_deriv, hderiv]
  refine ⟨fun t ↦ (hasDerivAt_posPartRpow hq t).differentiableAt, ?_⟩
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hq).le)

/-- For any compactly supported `C¹` function `f` on `ℝⁿ`, there exists a sequence of test functions
`ψ k ∈ 𝓓(⊤, ℝ)` with uniform compact support converging uniformly to `f` and `∇(ψ k) → ∇f`
uniformly. -/
private theorem exists_testFunction_approx_of_contDiff_one {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (1 : ℕ∞) f) (hfc : HasCompactSupport f) :
    ∃ (ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K ∧
      (∀ k, tsupport (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ K) ∧
      TendstoUniformly (fun k ↦ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ)) f atTop ∧
      TendstoUniformly (fun k ↦ gradient (ψ k : EuclideanSpace ℝ (Fin n) → ℝ))
        (gradient f) atTop := by
  obtain ⟨g, K, hK, _, hg, hlim⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hfc isOpen_univ
      (subset_univ _)
  let ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := fun k ↦
    ⟨g k, (hg k).1, HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport _).trans (hg k).2), subset_univ _⟩
  have h0 := hlim 0 (by decide : (0 : ℕ) ≤ (1 : ℕ∞))
  have h1 := hlim 1 (le_refl (1 : ℕ∞))
  refine ⟨ψ, K, hK, fun k ↦ (hg k).2, ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff] at h0 ⊢
    intro ε hε
    filter_upwards [h0 ε hε] with k hk x
    have hgk_cd : ContDiff ℝ (0 : ℕ) (g k) := (hg k).1.of_le (by simp)
    have hf_cd : ContDiff ℝ (0 : ℕ) f := hf.of_le (by simp)
    have hnorm :
        dist (f x) (g k x) = dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 (g k) x) := by
      rw [dist_eq_norm, dist_eq_norm, ← Pi.sub_apply,
        ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f - g k),
        iteratedFDeriv_sub_apply hf_cd.contDiffAt hgk_cd.contDiffAt]
    simpa only [ψ, TestFunction.coe_mk, hnorm] using hk x
  · rw [Metric.tendstoUniformly_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε] with k hk x
    have hgk_cd : ContDiff ℝ (1 : ℕ) (g k) := (hg k).1.of_le (by simp)
    have hf_cd : ContDiff ℝ (1 : ℕ) f := hf.of_le (by simp)
    have hnorm : dist (gradient f x) (gradient (g k) x) =
        dist (iteratedFDeriv ℝ 1 f x) (iteratedFDeriv ℝ 1 (g k) x) := by
      rw [dist_eq_norm, dist_eq_norm, gradient, gradient, ← map_sub,
        LinearIsometryEquiv.norm_map,
        ← fderiv_sub (hf_cd.differentiable one_ne_zero x) (hgk_cd.differentiable one_ne_zero x),
        ← norm_iteratedFDeriv_one (𝕜 := ℝ) (f - g k),
        iteratedFDeriv_sub_apply hf_cd.contDiffAt hgk_cd.contDiffAt]
    simpa only [ψ, TestFunction.coe_mk, hnorm] using hk x

/-- Every `u ∈ D^{1,p}_0(ℝⁿ)` admits a sequence of test functions `φ k ∈ 𝓓(⊤, ℝ)` converging to `u`
both a.e. and in `L^{p*}(ℝⁿ)`, with `∇(φ k)` converging to `∇u` both a.e. and in `L^p(ℝⁿ)`. -/
private theorem exists_testFunction_seq_d1p0_ae_and_eLpNorm {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    let hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
    let uFn : EuclideanSpace ℝ (Fin n) → ℝ :=
      (D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ)
    let DuFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      (u : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n)))))
    MemLp uFn (ENNReal.ofReal (sobolevConjugate n p)) volume ∧
    MemLp DuFn (ENNReal.ofReal p) volume ∧
    ∃ φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      (∀ k, MemLp (φ k : EuclideanSpace ℝ (Fin n) → ℝ)
        (ENNReal.ofReal (sobolevConjugate n p)) volume) ∧
      (∀ k, MemLp (gradient (φ k : EuclideanSpace ℝ (Fin n) → ℝ))
        (ENNReal.ofReal p) volume) ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin n),
        Tendsto (fun k ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop (𝓝 (uFn x))) ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin n),
        Tendsto (fun k ↦ gradient (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop (𝓝 (DuFn x))) ∧
      Tendsto (fun k ↦ eLpNorm ((φ k : EuclideanSpace ℝ (Fin n) → ℝ) - uFn)
        (ENNReal.ofReal (sobolevConjugate n p)) volume) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (gradient (φ k : EuclideanSpace ℝ (Fin n) → ℝ) - DuFn)
        (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  intro hexp uFn DuFn
  have hpstar1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  let pE := ENNReal.ofReal p
  let pStarE := ENNReal.ofReal (sobolevConjugate n p)
  have : Fact (1 ≤ pStarE) := ⟨ENNReal.one_le_ofReal.mpr hpstar1.le⟩
  obtain ⟨uSeq, huSeq_mem, huSeq_lim⟩ := mem_closure_iff_seq_limit.mp
    (D1p0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := pE) u)
  choose φ_raw hφ_raw using huSeq_mem
  have hgradLp_lim : Tendsto (fun k ↦ gradientTestFunctionLp (mu := volume) pE (φ_raw k))
      atTop (𝓝 u.val) := by
    refine (tendsto_subtype_rng.mp huSeq_lim).congr fun k ↦ ?_
    rw [← hφ_raw k, D1p0.coe_ofTestFunctionₗ]
  have hvalLp_lim : Tendsto (fun k ↦ testFunctionLp (mu := volume) pStarE (φ_raw k))
      atTop (𝓝 (D1p0.sobolevEmbeddingL hexp u)) := by
    have hemb := ((D1p0.sobolevEmbeddingL (mu := volume) (Omega := ⊤) hexp).continuous.tendsto
      u).comp huSeq_lim
    refine hemb.congr fun k ↦ ?_
    rw [Function.comp_apply, ← hφ_raw k,
      D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top hexp]
  obtain ⟨ns1, hns1, hae_val1⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hvalLp_lim).exists_seq_tendsto_ae
  obtain ⟨ns2, hns2, hae_grad2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hgradLp_lim.comp hns1.tendsto_atTop)).exists_seq_tendsto_ae
  set φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := fun k ↦ φ_raw (ns1 (ns2 k))
  have hφ_val_ae_all : ∀ k, (testFunctionLp (mu := volume) pStarE (φ k) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (φ k : EuclideanSpace ℝ (Fin n) → ℝ) :=
    fun k ↦ ae_volume_of_restrict_top (testFunctionLp_apply_ae (mu := volume) pStarE (φ k))
  have hφ_grad_ae_all : ∀ k, (gradientTestFunctionLp (mu := volume) pE (φ k) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      gradient (φ k : EuclideanSpace ℝ (Fin n) → ℝ) :=
    fun k ↦ ae_volume_of_restrict_top (gradientTestFunctionLp_apply_ae (mu := volume) pE (φ k))
  have hae_val : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop (𝓝 (uFn x)) := by
    filter_upwards [ae_volume_of_restrict_top hae_val1, ae_all_iff.mpr hφ_val_ae_all] with x hx hφx
    exact (hx.comp hns2.tendsto_atTop).congr fun k ↦ hφx k
  have hae_grad : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ gradient (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop (𝓝 (DuFn x)) := by
    filter_upwards [ae_volume_of_restrict_top hae_grad2,
      ae_all_iff.mpr hφ_grad_ae_all] with x hx hφx
    exact hx.congr fun k ↦ hφx k
  have huFn_mem : MemLp uFn pStarE volume :=
    memLp_volume_of_restrict_top (Lp.memLp (D1p0.sobolevEmbeddingL hexp u))
  have hDuFn_mem : MemLp DuFn pE volume := memLp_volume_of_restrict_top (Lp.memLp u.val)
  have hφ_mem_star : ∀ k, MemLp (φ k : EuclideanSpace ℝ (Fin n) → ℝ) pStarE volume := fun k ↦
    (memLp_volume_of_restrict_top
      (Lp.memLp (testFunctionLp (mu := volume) pStarE (φ k)))).ae_eq (hφ_val_ae_all k)
  have hφ_mem_grad : ∀ k, MemLp (gradient (φ k : EuclideanSpace ℝ (Fin n) → ℝ)) pE volume :=
    fun k ↦ (memLp_volume_of_restrict_top
      (Lp.memLp (gradientTestFunctionLp (mu := volume) pE (φ k)))).ae_eq (hφ_grad_ae_all k)
  have hμ : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hφ_eLp_val : Tendsto (fun k ↦ eLpNorm ((φ k : EuclideanSpace ℝ (Fin n) → ℝ) - uFn)
      pStarE volume) atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      ((hvalLp_lim.comp hns1.tendsto_atTop).comp hns2.tendsto_atTop)
    refine h1.congr fun k ↦ ?_
    have heq : eLpNorm (⇑(testFunctionLp (mu := volume) pStarE (φ k)) - uFn) pStarE
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) =
        eLpNorm (⇑(testFunctionLp (mu := volume) pStarE (φ k)) - uFn) pStarE volume :=
      congrArg (fun μ ↦ eLpNorm (⇑(testFunctionLp (mu := volume) pStarE (φ k)) - uFn) pStarE μ) hμ
    exact heq.trans (eLpNorm_congr_ae ((hφ_val_ae_all k).mono fun x hx ↦ by simp [uFn, hx]))
  have hφ_eLp_grad : Tendsto (fun k ↦ eLpNorm
      (gradient (φ k : EuclideanSpace ℝ (Fin n) → ℝ) - DuFn) pE volume) atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      ((hgradLp_lim.comp hns1.tendsto_atTop).comp hns2.tendsto_atTop)
    refine h1.congr fun k ↦ ?_
    have heq : eLpNorm (⇑(gradientTestFunctionLp (mu := volume) pE (φ k)) - DuFn) pE
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) =
        eLpNorm (⇑(gradientTestFunctionLp (mu := volume) pE (φ k)) - DuFn) pE volume :=
      congrArg (fun μ ↦ eLpNorm (⇑(gradientTestFunctionLp (mu := volume) pE (φ k)) - DuFn) pE μ) hμ
    exact heq.trans (eLpNorm_congr_ae ((hφ_grad_ae_all k).mono fun x hx ↦ by simp [DuFn, hx]))
  exact ⟨huFn_mem, hDuFn_mem, φ, hφ_mem_star, hφ_mem_grad, hae_val, hae_grad,
    hφ_eLp_val, hφ_eLp_grad⟩

/-- Power-map `L^{p*/α}` Vitali convergence: if `φ k → u` a.e. and in `L^{p*}(ℝⁿ)` with `1 < p*`
and `0 < α < p*`, then `max (φ k) 0 ^ α → max u 0 ^ α` in `L^{p*/α}(ℝⁿ)`. -/
private theorem tendsto_eLpNorm_max_zero_rpow {n : ℕ} {pStar α : ℝ}
    (hpStar1 : 1 < pStar) (hα0 : 0 < α) (hα_lt : α < pStar)
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_mem : MemLp u (ENNReal.ofReal pStar) volume)
    (hφ_mem : ∀ k, MemLp (φ k) (ENNReal.ofReal pStar) volume)
    (hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), Tendsto (fun k ↦ φ k x) atTop (𝓝 (u x)))
    (heLp : Tendsto (fun k ↦ eLpNorm (φ k - u) (ENNReal.ofReal pStar) volume) atTop (𝓝 0)) :
    MemLp (fun x ↦ max (u x) 0 ^ α) (ENNReal.ofReal (pStar / α)) volume ∧
    Tendsto (fun k ↦ eLpNorm ((fun x ↦ max (φ k x) 0 ^ α) - fun x ↦ max (u x) 0 ^ α)
      (ENNReal.ofReal (pStar / α)) volume) atTop (𝓝 0) := by
  have hpStar0 : 0 < pStar := zero_lt_one.trans hpStar1
  set r := pStar / α
  have hr1 : 1 < r := (one_lt_div hα0).mpr hα_lt
  have hr0 : 0 < r := zero_lt_one.trans hr1
  let pStarE := ENNReal.ofReal pStar
  let rE := ENNReal.ofReal r
  have hpStarE_ne0 : pStarE ≠ 0 := (ENNReal.ofReal_pos.mpr hpStar0).ne'
  have hrE_ne0 : rE ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hrE_one : 1 ≤ rE := ENNReal.one_le_ofReal.mpr hr1.le
  have hcont : Continuous (fun t : ℝ ↦ max t 0 ^ α) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα0.le
  have heLp_le : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
      (hf_m : AEStronglyMeasurable f μ),
      eLpNorm (fun x ↦ max (f x) 0 ^ α) rE μ ≤ eLpNorm f pStarE μ ^ α := by
    intro f μ hf_m
    have hm1 : AEStronglyMeasurable (fun x ↦ max (f x) 0 ^ α) μ :=
      hcont.comp_aestronglyMeasurable hf_m
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hrE_ne0 ENNReal.ofReal_ne_top hm1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpStarE_ne0 ENNReal.ofReal_ne_top hf_m,
      ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hpStar0.le,
      ← ENNReal.rpow_mul, show 1 / pStar * α = 1 / r by
        dsimp [r]; field_simp [hpStar0.ne', hα0.ne']]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity)
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (le_max_right _ _) _),
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpStar0.le,
      ← Real.rpow_mul (le_max_right _ _),
      show α * r = pStar by dsimp [r]; exact mul_div_cancel₀ _ hα0.ne']
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hpStar0.le)
  have hv_mem : MemLp (fun x ↦ max (u x) 0 ^ α) rE volume :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hr0)).mpr <|
      (heLp_le hu_mem.aestronglyMeasurable).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg hα0.le hu_mem.eLpNorm_ne_top)
  have hvitali := (tendstoInMeasure_iff_tendsto_Lp (ENNReal.one_le_ofReal.mpr hpStar1.le)
    ENNReal.ofReal_ne_top hφ_mem hu_mem).mpr heLp
  have hui : UnifIntegrable (fun k x ↦ max (φ k x) 0 ^ α) rE volume := by
    rw [unifIntegrable_iff]
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_lt
    · exact ⟨1, one_pos, fun _ _ _ ↦ le_top⟩
    have hε_a : (0 : ℝ≥0∞) < ε ^ (1 / α) := ENNReal.rpow_pos hε hε_lt.ne
    obtain ⟨δ, hδ, hδ_ui⟩ := unifIntegrable_iff.mp hvitali.2.1 (ε ^ (1 / α)) hε_a
    refine ⟨δ, hδ, fun k s hμs ↦ ?_⟩
    calc eLpNorm (fun x ↦ max (φ k x) 0 ^ α) rE (volume.restrict s)
        ≤ eLpNorm (φ k) pStarE (volume.restrict s) ^ α :=
          heLp_le (hφ_mem k).aestronglyMeasurable.restrict
      _ ≤ (ε ^ (1 / α)) ^ α := ENNReal.rpow_le_rpow (hδ_ui k s hμs) hα0.le
      _ = ε := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
  have hut : UnifTight (fun k x ↦ max (φ k x) 0 ^ α) rE volume := by
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_lt
    · exact ⟨∅, by simp⟩
    have hε_a : (0 : ℝ≥0∞) < ε ^ (1 / α) := ENNReal.rpow_pos hε hε_lt.ne
    obtain ⟨s, hs_meas, hs_fin, hs_ut⟩ := hvitali.2.2.exists_measurableSet_indicator hε_a.ne'
    refine ⟨s, hs_fin.ne, fun k ↦ ?_⟩
    have hind : (sᶜ.indicator fun x ↦ max (φ k x) 0 ^ α) =
        fun x ↦ max (sᶜ.indicator (φ k) x) 0 ^ α := by
      ext x; by_cases hx : x ∈ sᶜ <;> simp [hx, Real.zero_rpow hα0.ne']
    rw [hind]
    calc eLpNorm (fun x ↦ max (sᶜ.indicator (φ k) x) 0 ^ α) rE volume
        ≤ eLpNorm (sᶜ.indicator (φ k)) pStarE volume ^ α :=
          heLp_le ((hφ_mem k).aestronglyMeasurable.indicator hs_meas.compl)
      _ ≤ (ε ^ (1 / α)) ^ α := ENNReal.rpow_le_rpow (hs_ut k) hα0.le
      _ = ε := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
  refine ⟨hv_mem, tendsto_Lp_of_tendsto_ae hrE_one ENNReal.ofReal_ne_top
    (fun k ↦ hcont.comp_aestronglyMeasurable (hφ_mem k).aestronglyMeasurable) hv_mem hui hut
    (hae.mono fun x hx ↦ hcont.continuousAt.tendsto.comp hx)⟩

/-- For any compactly supported `C¹` function `g` on `ℝⁿ`, `1 ≤ r`, `1 ≤ s`, and `ε > 0`, there
exists `ψ ∈ 𝓓(⊤, ℝ)` within `ε` of `g` in `L^r(ℝⁿ)` and with `∇ψ` within `ε` of `∇g` in
`L^s(ℝⁿ)`. -/
theorem exists_testFunction_close_in_Lp_and_grad_Lp {n : ℕ} {r s ε : ℝ}
    (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c1 : ContDiff ℝ (1 : ℕ∞) g)
    (hg_cpt : HasCompactSupport g) :
    ∃ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      eLpNorm ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) - g) (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal ε ∧
      eLpNorm (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) - gradient g)
        (ENNReal.ofReal s) volume ≤ ENNReal.ofReal ε := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  let rE := ENNReal.ofReal r
  let sE := ENNReal.ofReal s
  have hrE_ne0 : rE ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hsE_ne0 : sE ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
  obtain ⟨ψs, K, hK, hsupp, hunif0, hunif1⟩ :=
    exists_testFunction_approx_of_contDiff_one hg_c1 hg_cpt
  set L : Set (EuclideanSpace ℝ (Fin n)) := K ∪ tsupport g
  have hL_comp : IsCompact L := hK.union hg_cpt.isCompact
  have hvolL : volume L < ⊤ := hL_comp.measure_lt_top
  set C1 : ℝ := (volume L).toReal ^ (1 / r) + 1
  set C2 : ℝ := (volume L).toReal ^ (1 / s) + 1
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hC2 : 0 < C2 := by dsimp [C2]; positivity
  set η : ℝ := min (ε / C1) (ε / C2)
  have hη : 0 < η := by positivity
  obtain ⟨m, hm0, hm1⟩ := ((Metric.tendstoUniformly_iff.mp hunif0 η hη).and
    (Metric.tendstoUniformly_iff.mp hunif1 η hη)).exists
  refine ⟨ψs m, ?_, ?_⟩
  · have hpt : ∀ x, ‖((ψs m : EuclideanSpace ℝ (Fin n) → ℝ) - g) x‖ₑ ≤
        ‖L.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ η) x‖ₑ := fun x ↦ by
      by_cases hxL : x ∈ L
      · rw [indicator_of_mem hxL, Real.eNorm_eq_ofReal hη.le, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (by rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]; exact (hm0 x).le)
      · have hx1 : x ∉ tsupport (ψs m : EuclideanSpace ℝ (Fin n) → ℝ) :=
          fun h ↦ hxL (Or.inl (hsupp m h))
        have hx2 : x ∉ tsupport g := fun h ↦ hxL (Or.inr h)
        simp [indicator_of_notMem hxL, image_eq_zero_of_notMem_tsupport hx1,
          image_eq_zero_of_notMem_tsupport hx2]
    calc eLpNorm ((ψs m : EuclideanSpace ℝ (Fin n) → ℝ) - g) rE volume
        ≤ eLpNorm (L.indicator fun _ : EuclideanSpace ℝ (Fin n) ↦ η) rE volume :=
          eLpNorm_mono_eNorm ((ψs m).continuous.aestronglyMeasurable.sub
            hg_c1.continuous.aestronglyMeasurable) hpt
      _ = ENNReal.ofReal η * volume L ^ (1 / r) := by
          rw [eLpNorm_indicator_const hL_comp.isClosed.measurableSet.nullMeasurableSet
            hrE_ne0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le,
            Real.eNorm_eq_ofReal hη.le]
      _ ≤ ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_toReal hvolL.ne,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ← ENNReal.ofReal_mul hη.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle1 : η ≤ ε / C1 := min_le_left _ _
          calc η * (volume L).toReal ^ (1 / r)
              ≤ η * C1 := mul_le_mul_of_nonneg_left (by dsimp [C1]; linarith) hη.le
            _ ≤ (ε / C1) * C1 := mul_le_mul_of_nonneg_right hle1 hC1.le
            _ = ε := div_mul_cancel₀ _ hC1.ne'
  · have hpt : ∀ x, ‖(gradient (ψs m : EuclideanSpace ℝ (Fin n) → ℝ) - gradient g) x‖ₑ ≤
        ‖L.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ η) x‖ₑ := fun x ↦ by
      by_cases hxL : x ∈ L
      · rw [indicator_of_mem hxL, Real.eNorm_eq_ofReal hη.le, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (by rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]; exact (hm1 x).le)
      · have hx1 : x ∉ tsupport (ψs m : EuclideanSpace ℝ (Fin n) → ℝ) :=
          fun h ↦ hxL (Or.inl (hsupp m h))
        have hx2 : x ∉ tsupport g := fun h ↦ hxL (Or.inr h)
        have hd1 : fderiv ℝ (ψs m : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h ↦ hx1 (tsupport_fderiv_subset ℝ h))
        have hd2 : fderiv ℝ g x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h ↦ hx2 (tsupport_fderiv_subset ℝ h))
        simp [indicator_of_notMem hxL, gradient, hd1, hd2]
    have hg_grad_meas : AEStronglyMeasurable (gradient g) volume :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hg_c1.of_le (by simp)).continuous_fderiv one_ne_zero)).aestronglyMeasurable
    have hψ_grad_meas : AEStronglyMeasurable
        (gradient (ψs m : EuclideanSpace ℝ (Fin n) → ℝ)) volume :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (((ψs m).contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)).aestronglyMeasurable
    calc eLpNorm (gradient (ψs m : EuclideanSpace ℝ (Fin n) → ℝ) - gradient g) sE volume
        ≤ eLpNorm (L.indicator fun _ : EuclideanSpace ℝ (Fin n) ↦ η) sE volume :=
          eLpNorm_mono_eNorm (hψ_grad_meas.sub hg_grad_meas) hpt
      _ = ENNReal.ofReal η * volume L ^ (1 / s) := by
          rw [eLpNorm_indicator_const hL_comp.isClosed.measurableSet.nullMeasurableSet
            hsE_ne0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs0.le,
            Real.eNorm_eq_ofReal hη.le]
      _ ≤ ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_toReal hvolL.ne,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ← ENNReal.ofReal_mul hη.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle2 : η ≤ ε / C2 := min_le_right _ _
          calc η * (volume L).toReal ^ (1 / s)
              ≤ η * C2 := mul_le_mul_of_nonneg_left (by dsimp [C2]; linarith) hη.le
            _ ≤ (ε / C2) * C2 := mul_le_mul_of_nonneg_right hle2 hC2.le
            _ = ε := div_mul_cancel₀ _ hC2.ne'

/-- Holder-type `L¹` convergence for `q * (wSeq k • ∇(φ k) - wLim • Du)` when `wSeq k → wLim` in
`L^{p'}` and `∇(φ k) → Du` in `L^p`. -/
private theorem tendsto_eLpNorm_one_smul_sub {n : ℕ} {p q : ℝ}
    (hp : 1 < p) (hq0 : 0 < q)
    {wSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {wLim : EuclideanSpace ℝ (Fin n) → ℝ}
    {GSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwLim_mem : MemLp wLim (ENNReal.ofReal (p / (p - 1))) volume)
    (hwSeq_meas : ∀ k, AEStronglyMeasurable (wSeq k) volume)
    (hDu_mem : MemLp Du (ENNReal.ofReal p) volume)
    (hGSeq_meas : ∀ k, AEStronglyMeasurable (GSeq k) volume)
    (hw_lim : Tendsto (fun k ↦ eLpNorm (wSeq k - wLim)
      (ENNReal.ofReal (p / (p - 1))) volume) atTop (𝓝 0))
    (hG_lim : Tendsto (fun k ↦ eLpNorm (GSeq k - Du) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Integrable (fun x ↦ (q * wLim x) • Du x) volume ∧
    Tendsto (fun k ↦ eLpNorm
      ((fun x ↦ (q * wSeq k x) • GSeq k x) - fun x ↦ (q * wLim x) • Du x) 1 volume)
      atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set pConj := p / (p - 1)
  have hpConj1 : 1 < pConj := by dsimp [pConj]; rw [one_lt_div hp1]; linarith
  have hpConj0 : 0 < pConj := zero_lt_one.trans hpConj1
  let pE := ENNReal.ofReal p
  let pConjE := ENNReal.ofReal pConj
  have : Fact (1 ≤ pConjE) := ⟨ENNReal.one_le_ofReal.mpr hpConj1.le⟩
  have : ENNReal.HolderTriple pConjE pE 1 := by
    refine ⟨?_⟩
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos hpConj0, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpConj0.le) (inv_nonneg.mpr hp0.le),
      ← ENNReal.ofReal_one]
    congr 1; dsimp [pConj]; field_simp [hp0.ne', hp1.ne']; ring
  have hDv_mem1 : MemLp (fun x ↦ (q * wLim x) • Du x) 1 volume :=
    (hwLim_mem.const_smul q).smul hDu_mem
  refine ⟨memLp_one_iff_integrable.mp hDv_mem1, ?_⟩
  have hwSeq_bdd : ∀ᶠ k in atTop, eLpNorm (wSeq k) pConjE volume ≤
      eLpNorm wLim pConjE volume + 1 := by
    filter_upwards [hw_lim.eventually (gt_mem_nhds zero_lt_one)] with k hk
    rw [show wSeq k = (wSeq k - wLim) + wLim from (sub_add_cancel _ _).symm]
    exact (eLpNorm_add_le Fact.out).trans (by rw [add_comm]; exact add_le_add le_rfl hk.le)
  set M_w : ℝ≥0∞ := eLpNorm wLim pConjE volume + 1
  have hMw_ne : M_w ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hwLim_mem.eLpNorm_ne_top, ENNReal.one_ne_top⟩
  have hDu_ne : eLpNorm Du pE volume ≠ ⊤ := hDu_mem.eLpNorm_ne_top
  have hterm1 : Tendsto (fun k ↦ eLpNorm (wSeq k - wLim) pConjE volume *
      eLpNorm Du pE volume) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hw_lim (Or.inr hDu_ne)
  have hterm2 : Tendsto (fun k ↦ M_w * eLpNorm (GSeq k - Du) pE volume) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hG_lim (Or.inr hMw_ne)
  have hsum_lim : Tendsto (fun k ↦ ENNReal.ofReal q *
      (eLpNorm (wSeq k - wLim) pConjE volume * eLpNorm Du pE volume +
        M_w * eLpNorm (GSeq k - Du) pE volume)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦
        eLpNorm (wSeq k - wLim) pConjE volume * eLpNorm Du pE volume +
        M_w * eLpNorm (GSeq k - Du) pE volume) atTop (𝓝 0) := by
      simpa only [add_zero] using hterm1.add hterm2
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hwSeq_bdd] with k hk_bdd
  have hdecomp : ((fun x ↦ (q * wSeq k x) • GSeq k x) - fun x ↦ (q * wLim x) • Du x) =
      q • (((wSeq k - wLim) • Du) + (wSeq k • (GSeq k - Du))) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply', sub_smul, smul_sub,
      smul_add, mul_smul]
    abel
  rw [hdecomp, eLpNorm_const_smul, Real.eNorm_eq_ofReal hq0.le]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
  · exact eLpNorm_smul_le_mul_eLpNorm ((hwSeq_meas k).sub hwLim_mem.aestronglyMeasurable)
      hDu_mem.aestronglyMeasurable
  · exact (eLpNorm_smul_le_mul_eLpNorm (hwSeq_meas k)
      ((hGSeq_meas k).sub hDu_mem.aestronglyMeasurable)).trans
      (mul_le_mul_of_nonneg_right hk_bdd bot_le)

/-- If `u ∈ D^{1,p}_0(ℝⁿ)`, then `v = max u 0 ^ q` (`q = cenvExp n p`) belongs to `L^{p*/q}(ℝⁿ)`
with integrable candidate gradient `Dv = q * (max u 0) ^ (q - 1) • ∇u ∈ L¹(ℝⁿ)`, and admits a
sequence of smooth compactly supported functions `wseq k ∈ 𝓓(⊤, ℝ)` converging to `v` in
`L^{p*/q}` with `∇(wseq k) → Dv` in `L¹`. -/
theorem exists_testFunction_approx_rpow_d1p0 {n : ℕ} {p : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hpn : p < n) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    let hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
    let uFn : EuclideanSpace ℝ (Fin n) → ℝ :=
      (D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ)
    let DuFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      (u : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n)))))
    let q := cenvExp n p
    let r := sobolevConjugate n p / q
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (uFn x) 0 ^ q
    let Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ (q * max (uFn x) 0 ^ (q - 1)) • DuFn x
    1 ≤ r ∧
    AEStronglyMeasurable v volume ∧
    Integrable (fun x ↦ |v x| ^ r) volume ∧
    Integrable Dv volume ∧
    ∃ wseq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖wseq k x - v x‖ₑ ^ r) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ‖gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) x - Dv x‖ₑ) atTop (𝓝 0) := by
  intro hexp uFn DuFn q r v Dv
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn1 : 1 ≤ n := by omega
  have hq1 : 1 < q := one_lt_cenvExp hn hp hpn
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  have hpstar1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  have hq_lt_pstar : q < sobolevConjugate n p := by
    have hadd := cenvExp_add_div_n (p := p) hn1
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn1
    have hdiv_pos : 0 < sobolevConjugate n p / (n : ℝ) := div_pos hpstar_pos hn0
    dsimp [q]; linarith
  have hr1 : 1 < r := (one_lt_div hq0).mpr hq_lt_pstar
  have hr0 : 0 < r := zero_lt_one.trans hr1
  let rE := ENNReal.ofReal r
  have hrE_ne0 : rE ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hrE_one : 1 ≤ rE := ENNReal.one_le_ofReal.mpr hr1.le
  have hseq := exists_testFunction_seq_d1p0_ae_and_eLpNorm hp hpn u
  dsimp only at hseq
  obtain ⟨huFn_mem, hDuFn_mem, φ, hφ_mem_star, hφ_mem_grad, hae_val, _,
    hφ_eLp_val, hφ_eLp_grad⟩ := hseq
  obtain ⟨hv_mem, hgSeq_lim⟩ := tendsto_eLpNorm_max_zero_rpow hpstar1 hq0 hq_lt_pstar
    huFn_mem hφ_mem_star hae_val hφ_eLp_val
  obtain ⟨hwLim_mem_raw, hwSeq_lim_raw⟩ := tendsto_eLpNorm_max_zero_rpow hpstar1 hq1_pos
    (by linarith) huFn_mem hφ_mem_star hae_val hφ_eLp_val
  have hpConj_eq : sobolevConjugate n p / (q - 1) = p / (p - 1) := by
    have hmul := cenvExp_sub_one_mul_conj hp hpn
    dsimp [q] at hmul ⊢
    rw [div_eq_iff hq1_pos.ne', mul_comm, hmul]
  have hwLim_mem : MemLp (fun x ↦ max (uFn x) 0 ^ (q - 1))
      (ENNReal.ofReal (p / (p - 1))) volume := by
    rwa [hpConj_eq] at hwLim_mem_raw
  have hwSeq_lim : Tendsto (fun k ↦ eLpNorm
      ((fun x ↦ max (φ k x) 0 ^ (q - 1)) - fun x ↦ max (uFn x) 0 ^ (q - 1))
      (ENNReal.ofReal (p / (p - 1))) volume) atTop (𝓝 0) := by
    rwa [hpConj_eq] at hwSeq_lim_raw
  have hv_int : Integrable (fun x ↦ |v x| ^ r) volume := by
    have h := hv_mem.integrable_norm_rpow hrE_ne0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr0.le] at h
    exact h.congr (.of_forall fun x ↦ by simp [v, uFn, Real.norm_eq_abs])
  have hcont_w : Continuous (fun t : ℝ ↦ max t 0 ^ (q - 1)) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hq1_pos.le
  obtain ⟨hDv_int, hDgSeq_lim_raw⟩ := tendsto_eLpNorm_one_smul_sub hp hq0 hwLim_mem
    (fun k ↦ (hcont_w.comp (φ k).continuous).aestronglyMeasurable) hDuFn_mem
    (fun k ↦ (hφ_mem_grad k).aestronglyMeasurable) hwSeq_lim hφ_eLp_grad
  let gSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k ↦ posPartRpow q ∘ (φ k : EuclideanSpace ℝ (Fin n) → ℝ)
  have hgrad_gSeq : ∀ k, gradient (gSeq k) =
      fun x ↦ (q * max (φ k x) 0 ^ (q - 1)) • gradient (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    fun k ↦ funext fun x ↦ by
      have hd1 := hasDerivAt_posPartRpow hq1 (φ k x)
      have hd2 := ((φ k).contDiff.of_le (by simp)).differentiable one_ne_zero x |>.hasGradientAt
      apply ext_inner_right ℝ; intro z
      rw [inner_gradient_left]
      dsimp only [gSeq]
      rw [(hd1.comp_hasFDerivAt x hd2.hasFDerivAt).fderiv]
      simp [real_inner_smul_left]
  have hDgSeq_lim : Tendsto (fun k ↦ eLpNorm (gradient (gSeq k) - Dv) 1 volume) atTop (𝓝 0) :=
    hDgSeq_lim_raw.congr fun k ↦ by rw [hgrad_gSeq k]; rfl
  choose wseq hw_val hw_grad_ofReal using fun k : ℕ ↦
    exists_testFunction_close_in_Lp_and_grad_Lp hr1.le le_rfl
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
      (g := gSeq k)
      ((contDiff_posPartRpow hq1).comp ((φ k).contDiff.of_le (by simp)))
      ((φ k).hasCompactSupport.comp_left (posPartRpow_of_nonpos hq1 (le_refl 0)))
  have hw_grad : ∀ k, eLpNorm (gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) -
      gradient (gSeq k)) 1 volume ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦ by
    simpa only [ENNReal.ofReal_one] using hw_grad_ofReal k
  have h1div : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have : Fact (1 ≤ rE) := ⟨hrE_one⟩
  have hgSeq_lim' : Tendsto (fun k ↦ eLpNorm (gSeq k - v) rE volume) atTop (𝓝 0) := hgSeq_lim
  have hwseq_eLp_r : Tendsto (fun k ↦ eLpNorm ((wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - v)
      rE volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h1div.add hgSeq_lim') (fun _ ↦ bot_le) fun k ↦ ?_
    have hsplit : ((wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - v) =
        ((wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - gSeq k) + (gSeq k - v) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [hsplit]
    exact (eLpNorm_add_le Fact.out).trans (add_le_add (hw_val k) le_rfl)
  have hwseq_eLp_1 : Tendsto (fun k ↦ eLpNorm
      (gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - Dv) 1 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h1div.add hDgSeq_lim) (fun _ ↦ bot_le) fun k ↦ ?_
    have hsplit : (gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - Dv) =
        (gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - gradient (gSeq k)) +
          (gradient (gSeq k) - Dv) := (sub_add_sub_cancel _ _ _).symm
    rw [hsplit]
    exact (eLpNorm_add_le le_rfl).trans (add_le_add (hw_grad k) le_rfl)
  refine ⟨hr1.le, hv_mem.aestronglyMeasurable, hv_int, hDv_int, wseq, ?_, ?_⟩
  · have hlim_pow : Tendsto (fun k ↦ eLpNorm ((wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - v)
        rE volume ^ r) atTop (𝓝 0) := by
      rw [← ENNReal.zero_rpow_of_pos hr0]
      exact (ENNReal.continuous_rpow_const.tendsto 0).comp hwseq_eLp_r
    refine hlim_pow.congr fun k ↦ ?_
    have hm : AEStronglyMeasurable ((wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - v) volume :=
      (wseq k).continuous.aestronglyMeasurable.sub hv_mem.aestronglyMeasurable
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hrE_ne0 ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal hr0.le] at heq
    rw [heq, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    rfl
  · refine hwseq_eLp_1.congr fun k ↦ ?_
    have hm : AEStronglyMeasurable
        (gradient (wseq k : EuclideanSpace ℝ (Fin n) → ℝ) - Dv) volume :=
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (((wseq k).contDiff.of_le (by simp)).continuous_fderiv
          one_ne_zero)).aestronglyMeasurable).sub hDv_int.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hm]
    rfl

end PowerApprox

/-! ### 4. Smooth compact-support `L^{p*} × L^p` approximation of Talenti bubbles -/

section BubbleApprox

/-- Convert Bochner integrability of `x ↦ ‖f x‖ ^ q` (`0 < q`) into `MemLp f (ENNReal.ofReal q) μ`.
-/
private theorem memLp_of_integrable_norm_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} {q : ℝ} (hq : 0 < q)
    (hf_meas : AEStronglyMeasurable f μ) (hf_int : Integrable (fun x ↦ ‖f x‖ ^ q) μ) :
    MemLp f (ENNReal.ofReal q) μ := by
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hq),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hq.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hcongr : (fun x ↦ ‖f x‖ₑ ^ q) = fun x ↦ ‖‖f x‖ ^ q‖ₑ := by
    ext x
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [hcongr]
  exact (hasFiniteIntegral_iff_eNorm.mp hf_int.2).ne

/-- **Smooth compactly supported `L^{p*} × L^p` approximation of Talenti bubbles (`1 < p < n`)**:
every Talenti bubble `U = talentiBubble p c lam y₀` (`0 < lam`) satisfies `U ∈ L^{p*}(ℝⁿ)` and
`∇U ∈ L^p(ℝⁿ)`, and admits a sequence `φ_seq : ℕ → 𝓓(⊤, ℝ)` of smooth compactly supported test
functions converging to `U` in `L^{p*}(ℝⁿ)` with `∇(φ_seq k) → ∇U` in `L^p(ℝⁿ)`. -/
theorem exists_testFunction_approx_talentiBubble {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ φ_seq : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      MemLp (talentiBubble p c lam y₀) (ENNReal.ofReal (sobolevConjugate n p)) volume ∧
      MemLp (gradient (talentiBubble p c lam y₀)) (ENNReal.ofReal p) volume ∧
      Tendsto (fun k ↦ eLpNorm ((φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) -
        talentiBubble p c lam y₀) (ENNReal.ofReal (sobolevConjugate n p)) volume)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (gradient (φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) -
        gradient (talentiBubble p c lam y₀)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hn_ne0 : n ≠ 0 := by intro h0; subst h0; simp at hn0
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  have hexp := inv_sobolevConjugate_add_inv_finrank n hp hpn
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  set pstarE : ℝ≥0∞ := ENNReal.ofReal (sobolevConjugate n p)
  have : Fact (1 ≤ pE) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have : Fact (1 ≤ pstarE) :=
    ⟨ENNReal.one_le_ofReal.mpr (one_lt_sobolevConjugate hp hpn).le⟩
  set U : EuclideanSpace ℝ (Fin n) → ℝ := talentiBubble p c lam y₀
  have hU_c1 : ContDiff ℝ 1 U := contDiff_talentiBubble hp c lam y₀
  have hgradU_cont : Continuous (gradient U) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hU_c1.continuous_fderiv one_ne_zero)
  have hnorm_gradU : ∀ x, ‖gradient U x‖ = ‖fderiv ℝ U x‖ := fun x ↦
    LinearIsometryEquiv.norm_map _ _
  have hU_abs_eq : ∀ x, |U x| = talentiBubble p |c| lam y₀ x := fun x ↦ by
    dsimp [U]
    rw [talentiBubble_def, talentiBubble_def, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hlam _),
      abs_of_pos (talentiProfile_pos hp hpn _)]
  have hU_pstar_int : Integrable (fun x ↦ ‖U x‖ ^ sobolevConjugate n p) volume := by
    have hprof := integrable_talentiProfile_rpow_sobolevConjugate hp hpn
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        |c| ^ sobolevConjugate n p * lam ^ (-(n : ℝ)) *
          talentiProfile p (lam⁻¹ • (x - y₀)) ^ sobolevConjugate n p) volume :=
      ((hprof.comp_smul (inv_ne_zero hlam.ne')).comp_sub_right y₀).const_mul _
    refine h1.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, hU_abs_eq x, talentiBubble_def,
      Real.mul_rpow (mul_nonneg (abs_nonneg c) (Real.rpow_nonneg hlam.le _))
        (talentiProfile_nonneg hp hpn _),
      Real.mul_rpow (abs_nonneg c) (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le,
      neg_div, neg_mul, sub_div_mul_sobolevConjugate hp0.ne' hpn]
  have hgradU_p_int : Integrable (fun x ↦ ‖gradient U x‖ ^ p) volume := by
    have hprof := integrable_norm_fderiv_talentiProfile_rpow hp hpn
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        |c| ^ p * lam ^ (-(n : ℝ)) *
          ‖fderiv ℝ (talentiProfile p) (lam⁻¹ • (x - y₀))‖ ^ p) volume :=
      ((hprof.comp_smul (inv_ne_zero hlam.ne')).comp_sub_right y₀).const_mul _
    refine h1.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hnorm_gradU x,
      show ‖fderiv ℝ U x‖ = ‖fderiv ℝ (talentiBubble p c lam y₀) x‖ from rfl,
      norm_fderiv_talentiBubble hp c hlam y₀ x,
      Real.mul_rpow (mul_nonneg (abs_nonneg c) (Real.rpow_nonneg hlam.le _)) (norm_nonneg _),
      Real.mul_rpow (abs_nonneg c) (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le,
      show -(n : ℝ) / p * p = -(n : ℝ) by field_simp [hp0.ne']]
  have hU_mem : MemLp U pstarE volume :=
    memLp_of_integrable_norm_rpow hpstar_pos hU_c1.continuous.aestronglyMeasurable hU_pstar_int
  have hgradU_mem : MemLp (gradient U) pE volume :=
    memLp_of_integrable_norm_rpow hp0 hgradU_cont.aestronglyMeasurable hgradU_p_int
  obtain ⟨C_cut, hC_cut, hcut⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  choose ψ hψ_cd hψ_range hψ_one hψ_supp hψ_grad _ using fun k : ℕ ↦
    hcut 0 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) + 1 < 2 * ((k : ℝ) + 1))
  have hψ_c1 : ∀ k, ContDiff ℝ (1 : ℕ∞) (ψ k) := fun k ↦ (hψ_cd k).of_le (by simp)
  set g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ ψ k x * U x
  have hg_c1 : ∀ k, ContDiff ℝ (1 : ℕ∞) (g k) := fun k ↦ (hψ_c1 k).mul hU_c1
  have hg_cpt : ∀ k, HasCompactSupport (g k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1))) fun x hx ↦
      hψ_supp k (subset_tsupport (ψ k) (Function.mem_support.mpr fun h0 ↦
        hx (by dsimp [g]; rw [h0, zero_mul])))
  have hgrad_g : ∀ k x, gradient (g k) x = ψ k x • gradient U x + U x • gradient (ψ k) x :=
    fun k x ↦ by
    have hdψ := ((hψ_c1 k).differentiable one_ne_zero x).hasGradientAt
    have hdU := (hU_c1.differentiable one_ne_zero x).hasGradientAt
    have hmul : HasGradientAt (g k) (ψ k x • gradient U x + U x • gradient (ψ k) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hdψ.hasFDerivAt.mul hdU.hasFDerivAt).congr_fderiv ?_
      ext v
      simp only [map_add, map_smul, add_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    exact hmul.gradient
  have hψ_mem01 : ∀ k x, ψ k x ∈ Icc (0 : ℝ) 1 := fun k x ↦ hψ_range k (mem_range_self x)
  have hψ_tendsto_one : ∀ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ ψ k x) atTop (𝓝 1) := fun x ↦ by
    obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    refine (hψ_one k ?_).symm
    rw [mem_closedBall_zero_iff]
    linarith [show (K : ℝ) ≤ k by exact_mod_cast hk]
  have hg_lim : Tendsto (fun k ↦ eLpNorm (g k - U) pstarE volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofReal_ne_top
      (.of_forall fun k ↦ (hg_c1 k).continuous.aestronglyMeasurable) hU_mem
      (.of_forall fun k ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ by
        simpa [g, one_mul] using (hψ_tendsto_one x).mul (tendsto_const_nhds (x := U x)))
    rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [g]
    have h01 := hψ_mem01 k x
    rw [show ψ k x * U x - U x = (ψ k x - 1) * U x by ring, abs_mul,
      abs_of_nonpos (by linarith [h01.2]), neg_sub]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [h01.1])
  have hgrad1_lim : Tendsto
      (fun k ↦ eLpNorm ((fun x ↦ ψ k x • gradient U x) - gradient U) pE volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofReal_ne_top
      (.of_forall fun k ↦
        (hψ_cd k).continuous.aestronglyMeasurable.smul hgradU_cont.aestronglyMeasurable)
      hgradU_mem (.of_forall fun k ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ by
        simpa [one_smul] using (hψ_tendsto_one x).smul (tendsto_const_nhds (x := gradient U x)))
    rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h01 := hψ_mem01 k x
    rw [show ψ k x • gradient U x - gradient U x = (ψ k x - 1) • gradient U x by
        rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [h01.2]), neg_sub]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h01.1])
  have hgrad2_lim : Tendsto
      (fun k ↦ eLpNorm (fun x ↦ U x • gradient (ψ k) x) pE volume) atTop (𝓝 0) := by
    set nE : ℝ≥0∞ := (n : ℝ≥0∞)
    have hnE_ne0 : nE ≠ 0 := Nat.cast_ne_zero.mpr hn_ne0
    have hnE_top : nE ≠ ∞ := ENNReal.natCast_ne_top n
    have hHolder : ENNReal.HolderTriple nE pstarE pE := by
      refine ⟨?_⟩
      rw [add_comm]
      simpa [nE, pstarE, pE, finrank_euclideanSpace_fin] using hexp
    have hgradψ_zero_ball : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) →
        gradient (ψ k) x = 0 := fun k x hx ↦ by
      have hev : ψ k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx)
          fun z hz ↦ hψ_one k (Metric.ball_subset_closedBall hz)
      have hf0 : fderiv ℝ (ψ k) x = 0 := by
        simpa [fderiv_const] using hev.fderiv_eq
      simp [gradient, hf0]
    have hgradψ_zero_ext : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1)) →
        gradient (ψ k) x = 0 := fun k x hx ↦ by
      have hts : x ∉ tsupport (ψ k) := fun h ↦ hx (hψ_supp k h)
      have hf0 : fderiv ℝ (ψ k) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hts (tsupport_fderiv_subset ℝ h)
      simp [gradient, hf0]
    set V₁ : ℝ≥0∞ := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    have hV₁_top : V₁ ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
    set K_ann : ℝ≥0∞ := ENNReal.ofReal (2 * C_cut) * V₁ ^ (1 / (n : ℝ))
    have hK_ann_top : K_ann ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hV₁_top)
    have hbound_k : ∀ k : ℕ,
        eLpNorm (fun x ↦ U x • gradient (ψ k) x) pE volume ≤
          K_ann * eLpNorm
            ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))ᶜ.indicator U)
            pstarE volume := fun k ↦ by
      set Rk : ℝ := (k : ℝ) + 1
      have hRk_pos : 0 < Rk := by dsimp [Rk]; positivity
      set B_out := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * Rk)
      set A_compl := (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Rk)ᶜ
      set φk : EuclideanSpace ℝ (Fin n) → ℝ := B_out.indicator fun _ ↦ C_cut / Rk
      set Uk : EuclideanSpace ℝ (Fin n) → ℝ := A_compl.indicator U
      have hgradψ_meas : AEStronglyMeasurable (gradient (ψ k)) volume :=
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          ((hψ_c1 k).continuous_fderiv one_ne_zero)).aestronglyMeasurable
      have hpt : ∀ x, ‖U x • gradient (ψ k) x‖ₑ ≤ ‖(φk • Uk) x‖ₑ := fun x ↦ by
        change ‖U x • gradient (ψ k) x‖ₑ ≤ ‖φk x * Uk x‖ₑ
        by_cases hx_in : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Rk
        · simp [hgradψ_zero_ball k x hx_in]
        · by_cases hx_out : x ∈ B_out
          · have h1 : φk x = C_cut / Rk := indicator_of_mem hx_out _
            have h2 : Uk x = U x := indicator_of_mem hx_in _
            rw [h1, h2, ← ofReal_norm, ← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [norm_smul, norm_mul, Real.norm_of_nonneg (div_nonneg hC_cut hRk_pos.le), mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (U x))
            have hgb := hψ_grad k x
            rwa [show 2 * ((k : ℝ) + 1) - ((k : ℝ) + 1) = Rk by dsimp [Rk]; ring] at hgb
          · simp [hgradψ_zero_ext k x hx_out]
      have hφk_meas : AEStronglyMeasurable φk volume :=
        aestronglyMeasurable_const.indicator measurableSet_closedBall
      have hUk_meas : AEStronglyMeasurable Uk volume :=
        hU_c1.continuous.aestronglyMeasurable.indicator measurableSet_ball.compl
      have hle_holder : eLpNorm (φk • Uk) pE volume ≤
          eLpNorm φk nE volume * eLpNorm Uk pstarE volume :=
        eLpNorm_smul_le_mul_eLpNorm hφk_meas hUk_meas
      have hφk_norm : eLpNorm φk nE volume = K_ann := by
        rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet hnE_ne0 hnE_top,
          ENNReal.toReal_natCast, Real.eNorm_eq_ofReal (div_nonneg hC_cut hRk_pos.le)]
        have hhaar : volume B_out = ENNReal.ofReal ((2 * Rk) ^ n) * V₁ := by
          have h1 := Measure.addHaar_closedBall (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (0 : EuclideanSpace ℝ (Fin n)) (r := 2 * Rk) (by positivity)
          have h2 := Measure.addHaar_closedBall (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
            (0 : EuclideanSpace ℝ (Fin n)) (r := 1) zero_le_one
          rw [one_pow, ENNReal.ofReal_one, one_mul] at h2
          rwa [finrank_euclideanSpace_fin, ← h2] at h1
        rw [hhaar, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, mul_one_div_cancel hn0.ne',
          ENNReal.rpow_one, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hC_cut hRk_pos.le),
          show C_cut / Rk * (2 * Rk) = 2 * C_cut by field_simp [hRk_pos.ne']]
      exact (eLpNorm_mono_eNorm (hU_c1.continuous.aestronglyMeasurable.smul hgradψ_meas)
        hpt).trans (hφk_norm ▸ hle_holder)
    have htail_lim : Tendsto (fun k : ℕ ↦
        eLpNorm ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))ᶜ.indicator U)
          pstarE volume) atTop (𝓝 0) := by
      simpa only [sub_zero] using (tendsto_eLpNorm_sub_of_ae_tendsto
        (g := (0 : EuclideanSpace ℝ (Fin n) → ℝ)) (C := 1)
        ENNReal.ofReal_ne_top
        (.of_forall fun k ↦
          hU_c1.continuous.aestronglyMeasurable.indicator measurableSet_ball.compl)
        hU_mem
        (.of_forall fun k ↦ .of_forall fun x ↦ by
          rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul]
          exact eNorm_indicator_le_eNorm_self _ x)
        (.of_forall fun x ↦ by
          obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop K] with k hk
          have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) := by
            rw [mem_ball_zero_iff]
            linarith [show (K : ℝ) ≤ k by exact_mod_cast hk]
          simp [hx_ball]))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul htail_lim (Or.inr hK_ann_top))
      (fun _ ↦ bot_le) hbound_k
  have hgradg_lim : Tendsto (fun k ↦ eLpNorm (gradient (g k) - gradient U) pE volume)
      atTop (𝓝 0) := by
    have hbound : ∀ k, eLpNorm (gradient (g k) - gradient U) pE volume ≤
        eLpNorm ((fun x ↦ ψ k x • gradient U x) - gradient U) pE volume +
          eLpNorm (fun x ↦ U x • gradient (ψ k) x) pE volume := fun k ↦ by
      have hid : gradient (g k) - gradient U =
          ((fun x ↦ ψ k x • gradient U x) - gradient U) +
            fun x ↦ U x • gradient (ψ k) x := by
        ext x; simp [hgrad_g k x, sub_add_eq_add_sub]
      rw [hid]
      exact eLpNorm_add_le Fact.out
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hgrad1_lim.add hgrad2_lim) (fun _ ↦ bot_le) hbound
  choose φ_seq hφ_val hφ_grad using fun k : ℕ ↦
    exists_testFunction_close_in_Lp_and_grad_Lp (one_lt_sobolevConjugate hp hpn).le hp.le
      (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)) (hg_c1 k) (hg_cpt k)
  have hinv_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa [one_div] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hφ_lim_val : Tendsto (fun k ↦ eLpNorm ((φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) - U)
      pstarE volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hinv_lim.add hg_lim) (fun _ ↦ bot_le) fun k ↦ ?_
    rw [show ((φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) - U) =
        ((φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) - g k) + (g k - U) by ext x; simp]
    exact (eLpNorm_add_le Fact.out).trans (add_le_add (hφ_val k) le_rfl)
  have hφ_lim_grad : Tendsto (fun k ↦ eLpNorm
      (gradient (φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) - gradient U) pE volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hinv_lim.add hgradg_lim) (fun _ ↦ bot_le) fun k ↦ ?_
    rw [show gradient (φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) - gradient U =
        (gradient (φ_seq k : EuclideanSpace ℝ (Fin n) → ℝ) - gradient (g k)) +
          (gradient (g k) - gradient U) by ext x; simp]
    exact (eLpNorm_add_le Fact.out).trans (add_le_add (hφ_grad k) le_rfl)
  exact ⟨φ_seq, hU_mem, hgradU_mem, hφ_lim_val, hφ_lim_grad⟩

end BubbleApprox

end TauCeti

