/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.CDF
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exponential Tilting, Cumulant Bounds, and Tilted Berry–Esseen for KMT

This module develops the exponential tilting and Cramér moderate-deviation toolkit for arbitrary
Borel probability measures `ν` on `ℝ` with mean `0`, variance `1`, and a finite exponential moment
`∫ x, exp (t₀ * |x|) ∂ν < ∞` (`t₀ > 0`), without assuming any density, lattice structure, or
Cramér characteristic-function condition.

## Main results

* `ProbabilityTheory.KmtTiltParams`: bundled uniform cumulant, variance, and third-moment constants
  on a symmetric tilting interval `[-h₁, h₁]` around `0`.
* `ProbabilityTheory.exists_kmtTiltParams`: constructs `KmtTiltParams ν` from mean `0`, variance
  `1`, and `∫ exp (t₀ * |x|) ∂ν < ∞`.
* `ProbabilityTheory.tilted_pi_sum`: identifies the exponentially tilted i.i.d. product measure
  `(Measure.pi fun _ : Fin m ↦ ν).tilted (fun x ↦ h * ∑ i, x i)` with the product of tilted
  marginals `Measure.pi (fun _ : Fin m ↦ ν.tilted (h * ·))`.
* `ProbabilityTheory.tilted_berry_esseen_le`: uniform Berry–Esseen rate `B₀ / √m` for i.i.d. sums
  under the exponentially tilted law `ν.tilted (h * ·)` for all `|h| ≤ h₁` and `m ≥ 1`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Basic integrability and MGF lower bound -/

section BasicTilt

lemma kmt_integrable_exp_mul_of_abs_le {ν : Measure ℝ} {t₀ h : ℝ}
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) (hh : |h| ≤ t₀) :
    Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν := by
  refine hexp.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc h * x ≤ |h * x| := le_abs_self _
    _ = |h| * |x| := abs_mul h x
    _ ≤ t₀ * |x| := mul_le_mul_of_nonneg_right hh (abs_nonneg x)

private lemma mem_integrableExpSet_id_of_abs_le {ν : Measure ℝ} {t₀ h : ℝ}
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) (hh : |h| ≤ t₀) :
    h ∈ integrableExpSet id ν := by
  simpa [integrableExpSet] using kmt_integrable_exp_mul_of_abs_le hexp hh

lemma Ioo_subset_interior_integrableExpSet_id {ν : Measure ℝ} {t₀ : ℝ}
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    Ioo (-t₀) t₀ ⊆ interior (integrableExpSet id ν) := by
  refine interior_maximal (fun h hh ↦ ?_) isOpen_Ioo
  exact mem_integrableExpSet_id_of_abs_le hexp (abs_le.mpr ⟨hh.1.le, hh.2.le⟩)

private lemma mem_interior_integrableExpSet_id_of_abs_lt {ν : Measure ℝ} {t₀ h : ℝ}
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) (hh : |h| < t₀) :
    h ∈ interior (integrableExpSet id ν) :=
  Ioo_subset_interior_integrableExpSet_id hexp (abs_lt.mp hh)

lemma integrable_id_of_exp_abs {ν : Measure ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    Integrable (fun x : ℝ ↦ x) ν := by
  refine (hexp.const_mul (1 / t₀)).mono' measurable_id'.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : t₀ * |x| ≤ Real.exp (t₀ * |x|) := by linarith [Real.add_one_le_exp (t₀ * |x|)]
  calc |x| = (1 / t₀) * (t₀ * |x|) := by field_simp [ht₀.ne']
    _ ≤ (1 / t₀) * Real.exp (t₀ * |x|) := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma one_le_mgf_id_of_mean_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) {t₀ h : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) (hh : |h| ≤ t₀) :
    1 ≤ mgf id ν h := by
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν :=
    kmt_integrable_exp_mul_of_abs_le hexp hh
  have hint_lin : Integrable (fun x : ℝ ↦ 1 + h * x) ν :=
    (integrable_const (1 : ℝ)).add ((integrable_id_of_exp_abs ht₀ hexp).const_mul h)
  have hmono : ∫ x, (1 + h * x) ∂ν ≤ ∫ x, Real.exp (h * x) ∂ν :=
    integral_mono hint_lin hint_exp fun x ↦ by linarith [Real.add_one_le_exp (h * x)]
  have hlin : ∫ x, (1 + h * x) ∂ν = 1 := by
    rw [integral_add (integrable_const (1 : ℝ)) ((integrable_id_of_exp_abs ht₀ hexp).const_mul h),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero, add_zero]
  simpa only [mgf, id_eq, hlin] using hmono

lemma integral_abs_pow_mul_exp_le {ν : Measure ℝ} {t₀ h : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) (hh : |h| ≤ t₀ / 2) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (h * x)) ν ∧
      ∫ x, |x| ^ k * Real.exp (h * x) ∂ν ≤
        ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) * ∫ x, Real.exp (t₀ * |x|) ∂ν := by
  have hhalf_pos : 0 < t₀ / 2 := half_pos ht₀
  have hC_nn : 0 ≤ (Nat.factorial k : ℝ) / (t₀ / 2) ^ k := by positivity
  have hpt : ∀ x : ℝ, |x| ^ k * Real.exp (h * x) ≤
      ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) * Real.exp (t₀ * |x|) := fun x ↦ by
    have hpow : ((t₀ / 2) * |x|) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((t₀ / 2) * |x|) :=
      Real.pow_div_factorial_le_exp ((t₀ / 2) * |x|) (by positivity) k
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have htp : (t₀ / 2) ^ k ≠ 0 := by positivity
    have hx_le : |x| ^ k ≤ ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) * Real.exp ((t₀ / 2) * |x|) := by
      calc |x| ^ k = ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) *
            (((t₀ / 2) * |x|) ^ k / (Nat.factorial k : ℝ)) := by
              rw [mul_pow]; field_simp [hfac, htp]
        _ ≤ ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) * Real.exp ((t₀ / 2) * |x|) :=
              mul_le_mul_of_nonneg_left hpow hC_nn
    have hexp_le : Real.exp ((t₀ / 2) * |x|) * Real.exp (h * x) ≤ Real.exp (t₀ * |x|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : h * x ≤ (t₀ / 2) * |x| := by
        calc h * x ≤ |h * x| := le_abs_self _
          _ = |h| * |x| := abs_mul h x
          _ ≤ (t₀ / 2) * |x| := mul_le_mul_of_nonneg_right hh (abs_nonneg x)
      linarith
    calc |x| ^ k * Real.exp (h * x)
        ≤ (((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) * Real.exp ((t₀ / 2) * |x|)) *
            Real.exp (h * x) := mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
      _ = ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) *
            (Real.exp ((t₀ / 2) * |x|) * Real.exp (h * x)) := by ring
      _ ≤ ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) * Real.exp (t₀ * |x|) :=
            mul_le_mul_of_nonneg_left hexp_le hC_nn
  have hint : Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (h * x)) ν :=
    (hexp.const_mul _).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k)
        (Real.exp_pos _).le)]
      exact hpt x)
  refine ⟨hint, ?_⟩
  calc ∫ x, |x| ^ k * Real.exp (h * x) ∂ν
      ≤ ∫ x, ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) * Real.exp (t₀ * |x|) ∂ν :=
        integral_mono hint (hexp.const_mul _) hpt
    _ = ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) * ∫ x, Real.exp (t₀ * |x|) ∂ν :=
        integral_const_mul _ _

end BasicTilt

/-! ### Uniform cumulant Taylor bounds on a symmetric interval `[-h₁, h₁]` -/

section CumulantBounds

/-- Bundled tilting constants for a standardized probability measure `ν` with exponential moment. -/
structure KmtTiltParams (ν : Measure ℝ) where
  /-- Half-width of the symmetric tilting window `[-h₁, h₁]` inside the integrable exp set. -/
  h₁ : ℝ
  /-- Uniform upper bound (`≥ 1`) on `|iteratedDeriv 3 (cgf id ν) h|` over `[-h₁, h₁]`. -/
  C₃ : ℝ
  /-- Uniform upper bound (`> 0`) on the tilted third central moment over `[-h₁, h₁]`. -/
  ρ₃ : ℝ
  h₁_pos : 0 < h₁
  C₃_ge_one : 1 ≤ C₃
  ρ₃_pos : 0 < ρ₃
  mem_interior : ∀ h : ℝ, |h| ≤ h₁ → h ∈ interior (integrableExpSet id ν)
  var_sub_one_le : ∀ h : ℝ, |h| ≤ h₁ → |iteratedDeriv 2 (cgf id ν) h - 1| ≤ C₃ * |h|
  var_ge_half : ∀ h : ℝ, |h| ≤ h₁ → 1 / 2 ≤ iteratedDeriv 2 (cgf id ν) h
  var_le_two : ∀ h : ℝ, |h| ≤ h₁ → iteratedDeriv 2 (cgf id ν) h ≤ 2
  mean_sub_le : ∀ h : ℝ, |h| ≤ h₁ → |deriv (cgf id ν) h - h| ≤ (C₃ / 2) * h ^ 2
  cgf_sub_le : ∀ h : ℝ, |h| ≤ h₁ → |cgf id ν h - h ^ 2 / 2| ≤ (C₃ / 6) * |h| ^ 3
  third_moment_le : ∀ h : ℝ, |h| ≤ h₁ →
    ∫ x, |x - deriv (cgf id ν) h| ^ 3 ∂(ν.tilted (h * ·)) ≤ ρ₃

private lemma abs_sub_le_of_abs_deriv_le {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hdiff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Icc (-a) a, |deriv f x| ≤ C) {h : ℝ} (hh : |h| ≤ a) :
    |f h - f 0| ≤ C * |h| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Icc (-a) a) (C := C)
    (fun x hx ↦ hdiff x hx)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hderiv x hx)
    (convex_Icc (-a) a) ⟨by linarith, ha.le⟩ (abs_le.mp hh)
  simpa [Real.norm_eq_abs, sub_zero] using hmvt

private lemma nonneg_pow_bound_of_deriv_le {g : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (hg0 : g 0 = 0)
    (hgdiff : ∀ x ∈ Icc 0 t, DifferentiableAt ℝ g x)
    (hgderiv : ∀ x ∈ Icc 0 t, deriv g x ≤ C * x ^ k) :
    g t ≤ C / ((k + 1 : ℕ) : ℝ) * t ^ (k + 1) := by
  let φ (x : ℝ) : ℝ := g x - C / ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)
  have hφ_mono : AntitoneOn φ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun x hx ↦ ((hgdiff x hx).sub (by fun_prop)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hgdiff x (interior_subset hx)).sub (by fun_prop)).differentiableWithinAt)
      (fun x hx ↦ ?_)
    have hx' : x ∈ Icc 0 t := interior_subset hx
    have hd : HasDerivAt φ (deriv g x - C * x ^ k) x := by
      have h1' := (hgdiff x hx').hasDerivAt
      have h2' : HasDerivAt (fun y : ℝ ↦ C / ((k + 1 : ℕ) : ℝ) * y ^ (k + 1)) (C * x ^ k) x := by
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hpow := (hasDerivAt_pow (k + 1) x).const_mul (C / ((k + 1 : ℕ) : ℝ))
        convert hpow using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hkpos]
      exact h1'.sub h2'
    rw [hd.deriv]; linarith [hgderiv x hx']
  have hle := hφ_mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  dsimp only [φ] at hle
  rw [hg0, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero] at hle
  linarith

private lemma abs_le_pow_of_abs_deriv_le {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (k : ℕ)
    (hf0 : f 0 = 0)
    (hdiff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Icc (-a) a, |deriv f x| ≤ C * |x| ^ k) {h : ℝ} (hh : |h| ≤ a) :
    |f h| ≤ C / ((k + 1 : ℕ) : ℝ) * |h| ^ (k + 1) := by
  have hderiv_neg (x : ℝ) (hx : x ∈ Icc (-a) a) :
      deriv (fun y ↦ -f y) x = -deriv f x :=
    ((hdiff x hx).hasDerivAt.neg).deriv
  have hderiv_comp_neg (x : ℝ) (hx : -x ∈ Icc (-a) a) :
      deriv (fun y ↦ f (-y)) x = -deriv f (-x) := by
    have hd : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x :=
      HasDerivAt.comp x (hdiff (-x) hx).hasDerivAt (hasDerivAt_neg x)
    simpa [mul_neg_one] using hd.deriv
  have hderiv_neg_comp_neg (x : ℝ) (hx : -x ∈ Icc (-a) a) :
      deriv (fun y ↦ -f (-y)) x = deriv f (-x) := by
    have hd : HasDerivAt (fun y ↦ -f (-y)) (-(deriv f (-x) * (-1))) x :=
      (HasDerivAt.comp x (hdiff (-x) hx).hasDerivAt (hasDerivAt_neg x)).neg
    simpa [mul_neg_one] using hd.deriv
  rcases le_total 0 h with h0 | h0
  · have hha : h ≤ a := (abs_le.mp hh).2
    rw [abs_of_nonneg h0]
    have hup : f h ≤ C / ((k + 1 : ℕ) : ℝ) * h ^ (k + 1) :=
      nonneg_pow_bound_of_deriv_le h0 k hf0
        (fun x hx ↦ hdiff x ⟨by linarith [hx.1], hx.2.trans hha⟩)
        (fun x hx ↦ (le_abs_self _).trans <|
          (hderiv x ⟨by linarith [hx.1], hx.2.trans hha⟩).trans_eq (by rw [abs_of_nonneg hx.1]))
    have hlo : -f h ≤ C / ((k + 1 : ℕ) : ℝ) * h ^ (k + 1) :=
      nonneg_pow_bound_of_deriv_le (g := fun y ↦ -f y) h0 k (by simp [hf0])
        (fun x hx ↦ (hdiff x ⟨by linarith [hx.1], hx.2.trans hha⟩).neg)
        (fun x hx ↦ by
          rw [hderiv_neg x ⟨by linarith [hx.1], hx.2.trans hha⟩]
          exact (neg_le_abs _).trans <|
            (hderiv x ⟨by linarith [hx.1], hx.2.trans hha⟩).trans_eq (by rw [abs_of_nonneg hx.1]))
    exact abs_le.mpr ⟨by linarith, hup⟩
  · have hnh0 : 0 ≤ -h := neg_nonneg.mpr h0
    have hnha : -h ≤ a := by linarith [(abs_le.mp hh).1]
    rw [abs_of_nonpos h0]
    have hup : f h ≤ C / ((k + 1 : ℕ) : ℝ) * (-h) ^ (k + 1) := by
      have := nonneg_pow_bound_of_deriv_le hnh0 k (g := fun y ↦ f (-y)) (by simp [hf0])
        (fun x hx ↦ (hdiff (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x (by fun_prop))
        (fun x hx ↦ by
          rw [hderiv_comp_neg x ⟨by linarith [hx.2], by linarith [hx.1]⟩]
          calc -deriv f (-x) ≤ |deriv f (-x)| := neg_le_abs _
            _ ≤ C * |-x| ^ k := hderiv (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
            _ = C * x ^ k := by rw [abs_neg, abs_of_nonneg hx.1])
      simpa using this
    have hlo : -f h ≤ C / ((k + 1 : ℕ) : ℝ) * (-h) ^ (k + 1) := by
      have := nonneg_pow_bound_of_deriv_le hnh0 k (g := fun y ↦ -f (-y)) (by simp [hf0])
        (fun x hx ↦ ((hdiff (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
          (by fun_prop)).neg)
        (fun x hx ↦ by
          rw [hderiv_neg_comp_neg x ⟨by linarith [hx.2], by linarith [hx.1]⟩]
          calc deriv f (-x) ≤ |deriv f (-x)| := le_abs_self _
            _ ≤ C * |-x| ^ k := hderiv (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
            _ = C * x ^ k := by rw [abs_neg, abs_of_nonneg hx.1])
      simpa using this
    exact abs_le.mpr ⟨by linarith, hup⟩

private lemma kmt_tilted_abs_cube_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) {t₀ h : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) (hha : |h| ≤ t₀ / 2) :
    Integrable (fun x : ℝ ↦ |x| ^ 3) (ν.tilted (h * ·)) ∧
      ∫ x, |x| ^ 3 ∂(ν.tilted (h * ·)) ≤
        ((Nat.factorial 3 : ℝ) / (t₀ / 2) ^ 3) * ∫ x, Real.exp (t₀ * |x|) ∂ν := by
  have hht₀ : |h| ≤ t₀ := hha.trans (by linarith)
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν :=
    kmt_integrable_exp_mul_of_abs_le hexp hht₀
  have hmgf_ge : 1 ≤ mgf id ν h := one_le_mgf_id_of_mean_zero hmean ht₀ hexp hht₀
  have hint3 := integral_abs_pow_mul_exp_le ht₀ hexp hha 3
  refine ⟨?_, ?_⟩
  · rw [integrable_tilted_iff hint_exp]
    have heq : (fun x : ℝ ↦ Real.exp (h * x) • |x| ^ 3) =
        fun x ↦ |x| ^ 3 * Real.exp (h * x) := by ext x; simp [smul_eq_mul, mul_comm]
    rw [heq]; exact hint3.1
  · rw [integral_tilted]
    have hZeq : (∫ y, Real.exp (h * y) ∂ν) = mgf id ν h := by simp [mgf]
    have heq : (fun x : ℝ ↦ (Real.exp (h * x) / ∫ y, Real.exp (h * y) ∂ν) • |x| ^ 3) =
        fun x ↦ (mgf id ν h)⁻¹ * (|x| ^ 3 * Real.exp (h * x)) := by
      ext x; rw [hZeq, smul_eq_mul]; ring
    rw [heq, integral_const_mul]
    calc (mgf id ν h)⁻¹ * ∫ x, |x| ^ 3 * Real.exp (h * x) ∂ν
        ≤ 1 * ∫ x, |x| ^ 3 * Real.exp (h * x) ∂ν :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hmgf_ge)
            (integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (abs_nonneg x) 3) (Real.exp_pos _).le)
      _ = ∫ x, |x| ^ 3 * Real.exp (h * x) ∂ν := one_mul _
      _ ≤ ((Nat.factorial 3 : ℝ) / (t₀ / 2) ^ 3) * ∫ x, Real.exp (t₀ * |x|) ∂ν := hint3.2

private lemma integral_abs_sub_cube_le_of_isProb {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {μh B M : ℝ} (hB : 0 ≤ B) (hμh : |μh| ≤ B)
    (hmem3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hx3 : ∫ x, |x| ^ 3 ∂μ ≤ M) :
    ∫ x, |x - μh| ^ 3 ∂μ ≤ 4 * M + 4 * B ^ 3 + 1 := by
  have hpt3 : ∀ x : ℝ, |x - μh| ^ 3 ≤ 4 * |x| ^ 3 + 4 * B ^ 3 := fun x ↦ by
    have htri : |x - μh| ≤ |x| + B := (abs_sub _ _).trans (by linarith)
    have h1 : |x - μh| ^ 3 ≤ (|x| + B) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) htri 3
    have hid : 4 * |x| ^ 3 + 4 * B ^ 3 - (|x| + B) ^ 3 =
        3 * (|x| - B) ^ 2 * (|x| + B) := by ring
    have hnn : 0 ≤ 3 * (|x| - B) ^ 2 * (|x| + B) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith [abs_nonneg x])
    linarith
  have hmem_c3 : Integrable (fun x : ℝ ↦ |x - μh| ^ 3) μ :=
    ((hmem3.const_mul 4).add (integrable_const (4 * B ^ 3))).mono'
      ((continuous_id.sub continuous_const).abs.pow 3).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact hpt3 x)
  calc ∫ x, |x - μh| ^ 3 ∂μ
      ≤ ∫ x, (4 * |x| ^ 3 + 4 * B ^ 3) ∂μ :=
        integral_mono hmem_c3 ((hmem3.const_mul 4).add (integrable_const _)) hpt3
    _ = 4 * (∫ x, |x| ^ 3 ∂μ) + 4 * B ^ 3 := by
        rw [integral_add (hmem3.const_mul 4) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 4 * M + 4 * B ^ 3 + 1 := by linarith

private lemma kmt_tilted_third_moment_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) {t₀ h₁ C₃ h μh : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν)
    (hh₁_le_a : h₁ ≤ t₀ / 2) (hh₁_le_C : h₁ ≤ 1 / (2 * C₃)) (hC₃_pos : 0 < C₃)
    (hmean_sub : |μh - h| ≤ (C₃ / 2) * h ^ 2) (hh : |h| ≤ h₁) :
    ∫ x, |x - μh| ^ 3 ∂(ν.tilted (h * ·)) ≤
      4 * (((Nat.factorial 3 : ℝ) / (t₀ / 2) ^ 3) * ∫ x, Real.exp (t₀ * |x|) ∂ν) +
        4 * (2 * h₁) ^ 3 + 1 := by
  have hha : |h| ≤ t₀ / 2 := hh.trans hh₁_le_a
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν :=
    kmt_integrable_exp_mul_of_abs_le hexp (hha.trans (by linarith))
  have hmu_le : |μh| ≤ 2 * h₁ := by
    have hCh : C₃ * |h| ≤ 1 / 2 := by
      have h1 : C₃ * |h| ≤ C₃ * (1 / (2 * C₃)) :=
        mul_le_mul_of_nonneg_left (hh.trans hh₁_le_C) hC₃_pos.le
      have h2 : C₃ * (1 / (2 * C₃)) = 1 / 2 := by
        rw [mul_one_div, mul_comm 2 C₃, div_mul_eq_div_div, div_self hC₃_pos.ne']
      exact h1.trans_eq h2
    have h2 : (C₃ / 2) * h ^ 2 ≤ |h| := by
      have hsq : (C₃ / 2) * h ^ 2 = (C₃ * |h|) * |h| / 2 := by rw [← sq_abs, sq]; ring
      rw [hsq]
      have h3 : (C₃ * |h|) * |h| ≤ (1 / 2) * |h| :=
        mul_le_mul_of_nonneg_right hCh (abs_nonneg h)
      linarith [abs_nonneg h]
    have htri : |μh| ≤ |μh - h| + |h| := by
      simpa only [sub_add_cancel] using abs_add_le (μh - h) h
    linarith
  obtain ⟨hmem3, hx3_le⟩ := kmt_tilted_abs_cube_le hmean ht₀ hexp hha
  exact @integral_abs_sub_cube_le_of_isProb (ν.tilted (h * ·))
    (isProbabilityMeasure_tilted hint_exp) μh (2 * h₁) _
    (by linarith [(abs_nonneg h).trans hh]) hmu_le hmem3 hx3_le

/-- Construction of uniform tilting and cumulant Taylor parameters `KmtTiltParams ν` from mean `0`,
variance `1`, and a finite exponential moment `∫ exp (t₀ * |x|) ∂ν < ∞`. -/
theorem exists_kmtTiltParams {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    Nonempty (KmtTiltParams ν) := by
  let a : ℝ := t₀ / 2
  have ha : 0 < a := half_pos ht₀
  have hsub : Icc (-a) a ⊆ interior (integrableExpSet id ν) := fun h hh ↦
    mem_interior_integrableExpSet_id_of_abs_lt hexp
      (lt_of_le_of_lt (abs_le.mpr hh) (by dsimp [a]; linarith))
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id ν) := hsub ⟨by linarith, ha.le⟩
  have hu : UniqueDiffOn ℝ (interior (integrableExpSet id ν)) := isOpen_interior.uniqueDiffOn
  have hcd : ContDiffOn ℝ ⊤ (cgf id ν) (interior (integrableExpSet id ν)) :=
    (analyticOnNhd_cgf (X := id) (μ := ν)).contDiffOn hu
  have heq_id (k : ℕ) :
      Set.EqOn (iteratedDerivWithin k (cgf id ν) (interior (integrableExpSet id ν)))
        (iteratedDeriv k (cgf id ν)) (interior (integrableExpSet id ν)) := fun x hx ↦
    iteratedDerivWithin_eq_iteratedDeriv hu
      ((hcd.contDiffAt (isOpen_interior.mem_nhds hx)).of_le (by simp)) hx
  have hcont3 : ContinuousOn (iteratedDeriv 3 (cgf id ν)) (Icc (-a) a) :=
    ((hcd.continuousOn_iteratedDerivWithin (by simp) hu).congr (heq_id 3).symm).mono hsub
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc.image_of_continuousOn hcont3.abs).bddAbove
  let C₃ : ℝ := max 1 M₃
  have hC₃_ge : 1 ≤ C₃ := le_max_left 1 M₃
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le zero_lt_one hC₃_ge
  have h3_le : ∀ x ∈ Icc (-a) a, |iteratedDeriv 3 (cgf id ν) x| ≤ C₃ := fun x hx ↦
    (hM₃ ⟨x, hx, rfl⟩).trans (le_max_right 1 M₃)
  let h₁ : ℝ := min a (1 / (2 * C₃))
  have hh₁_pos : 0 < h₁ := lt_min ha (by positivity)
  have hh₁_le_a : h₁ ≤ a := min_le_left _ _
  have hh₁_le_C : h₁ ≤ 1 / (2 * C₃) := min_le_right _ _
  have hmem_h₁ : ∀ h : ℝ, |h| ≤ h₁ → h ∈ interior (integrableExpSet id ν) := fun h hh ↦
    hsub (abs_le.mp (hh.trans hh₁_le_a))
  have hcgf0 : cgf id ν 0 = 0 := by simp [cgf, mgf]
  have hd1_0 : deriv (cgf id ν) 0 = 0 := by
    rw [deriv_cgf_zero h0_mem]; simp [hmean]
  have hd2_0 : iteratedDeriv 2 (cgf id ν) 0 = 1 := by
    rw [← variance_tilted_mul (X := id) h0_mem]
    have htz : (ν.tilted fun x ↦ (0 : ℝ) * id x) = ν := by simp
    rw [htz, variance_eq_integral (by fun_prop)]
    simp [hmean, hvar]
  have hd2_diff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ (iteratedDeriv 2 (cgf id ν)) x :=
    fun x hx ↦
      (((hcd.differentiableOn_iteratedDerivWithin (m := 2) (by decide) hu).congr
        (heq_id 2).symm) x (hsub hx)).differentiableAt (isOpen_interior.mem_nhds (hsub hx))
  have hd1_diff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ (deriv (cgf id ν)) x := fun x hx ↦ by
    have h := (((hcd.differentiableOn_iteratedDerivWithin (m := 1) (by decide) hu).congr
      (heq_id 1).symm) x (hsub hx)).differentiableAt (isOpen_interior.mem_nhds (hsub hx))
    rw [iteratedDeriv_one] at h
    exact h
  have hcgf_diff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ (cgf id ν) x := fun x hx ↦
    (analyticAt_cgf (X := id) (μ := ν) (hsub hx)).differentiableAt
  have hvar_sub : ∀ h : ℝ, |h| ≤ a → |iteratedDeriv 2 (cgf id ν) h - 1| ≤ C₃ * |h| :=
    fun h hh ↦ by
      have h3 : ∀ x ∈ Icc (-a) a, |deriv (iteratedDeriv 2 (cgf id ν)) x| ≤ C₃ := fun x hx ↦ by
        simpa [iteratedDeriv_succ] using h3_le x hx
      simpa [hd2_0] using abs_sub_le_of_abs_deriv_le ha hd2_diff h3 hh
  have hmean_sub : ∀ h : ℝ, |h| ≤ a → |deriv (cgf id ν) h - h| ≤ (C₃ / 2) * h ^ 2 :=
    fun h hh ↦ by
      have hbd := abs_le_pow_of_abs_deriv_le (f := fun y ↦ deriv (cgf id ν) y - y) ha 1
        (by simp [hd1_0])
        (fun x hx ↦ (hd1_diff x hx).sub differentiableAt_id)
        (fun x hx ↦ by
          have hd : HasDerivAt (fun y ↦ deriv (cgf id ν) y - y)
              (iteratedDeriv 2 (cgf id ν) x - 1) x := by
            have h1' := (hd1_diff x hx).hasDerivAt
            have h2' : deriv (deriv (cgf id ν)) x = iteratedDeriv 2 (cgf id ν) x := by
              rw [iteratedDeriv_succ, iteratedDeriv_one]
            rw [h2'] at h1'
            exact h1'.sub (hasDerivAt_id x)
          rw [hd.deriv, pow_one]
          exact hvar_sub x (abs_le.mpr hx))
        hh
      simpa [sq_abs] using hbd
  have hcgf_sub : ∀ h : ℝ, |h| ≤ a → |cgf id ν h - h ^ 2 / 2| ≤ (C₃ / 6) * |h| ^ 3 :=
    fun h hh ↦ by
      have hbd := abs_le_pow_of_abs_deriv_le (f := fun y ↦ cgf id ν y - y ^ 2 / 2) (C := C₃ / 2)
        ha 2 (by simp [hcgf0])
        (fun x hx ↦ (hcgf_diff x hx).sub (by fun_prop))
        (fun x hx ↦ by
          have hd : HasDerivAt (fun y ↦ cgf id ν y - y ^ 2 / 2) (deriv (cgf id ν) x - x) x := by
            have h1' := (hcgf_diff x hx).hasDerivAt
            have h2' : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
              have := (hasDerivAt_pow 2 x).div_const 2
              convert this using 1; ring
            exact h1'.sub h2'
          rw [hd.deriv, sq_abs]
          exact hmean_sub x (abs_le.mpr hx))
        hh
      refine hbd.trans_eq ?_
      push_cast
      ring
  let ρ₃ : ℝ := 4 * (((Nat.factorial 3 : ℝ) / a ^ 3) * ∫ x, Real.exp (t₀ * |x|) ∂ν) +
    4 * (2 * h₁) ^ 3 + 1
  have hMexp_nn : 0 ≤ ∫ x, Real.exp (t₀ * |x|) ∂ν := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hρ₃_pos : 0 < ρ₃ := by
    have : 0 ≤ ((Nat.factorial 3 : ℝ) / a ^ 3) * ∫ x, Real.exp (t₀ * |x|) ∂ν :=
      mul_nonneg (by positivity) hMexp_nn
    have : 0 ≤ (2 * h₁) ^ 3 := by positivity
    dsimp [ρ₃]; linarith
  refine ⟨⟨h₁, C₃, ρ₃, hh₁_pos, hC₃_ge, hρ₃_pos, hmem_h₁,
    fun h hh ↦ hvar_sub h (hh.trans hh₁_le_a),
    fun h hh ↦ ?_, fun h hh ↦ ?_,
    fun h hh ↦ hmean_sub h (hh.trans hh₁_le_a),
    fun h hh ↦ hcgf_sub h (hh.trans hh₁_le_a),
    fun h hh ↦ kmt_tilted_third_moment_le hmean ht₀ hexp hh₁_le_a hh₁_le_C hC₃_pos
      (hmean_sub h (hh.trans hh₁_le_a)) hh⟩⟩
  · have hCh : C₃ * |h| ≤ 1 / 2 := by
      calc C₃ * |h| ≤ C₃ * h₁ := mul_le_mul_of_nonneg_left hh hC₃_pos.le
        _ ≤ C₃ * (1 / (2 * C₃)) := mul_le_mul_of_nonneg_left hh₁_le_C hC₃_pos.le
        _ = 1 / 2 := by field_simp [hC₃_pos.ne']
    linarith [(abs_le.mp (hvar_sub h (hh.trans hh₁_le_a))).1]
  · have hCh : C₃ * |h| ≤ 1 / 2 := by
      calc C₃ * |h| ≤ C₃ * h₁ := mul_le_mul_of_nonneg_left hh hC₃_pos.le
        _ ≤ C₃ * (1 / (2 * C₃)) := mul_le_mul_of_nonneg_left hh₁_le_C hC₃_pos.le
        _ = 1 / 2 := by field_simp [hC₃_pos.ne']
    linarith [(abs_le.mp (hvar_sub h (hh.trans hh₁_le_a))).2]

end CumulantBounds

/-! ### Tilted i.i.d. product measure and uniform tilted Berry–Esseen bound -/

section TiltedBerryEsseen

/-- Exponentially tilting the `m`-fold i.i.d. product measure `ν^m` by `h * ∑ i, x i` produces the
`m`-fold product of the tilted marginal `ν.tilted (h * ·)`. -/
theorem tilted_pi_sum {ν : Measure ℝ} [IsProbabilityMeasure ν] (m : ℕ) {h : ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν) :
    (Measure.pi fun _ : Fin m ↦ ν).tilted (fun x : Fin m → ℝ ↦ h * ∑ i : Fin m, x i) =
      Measure.pi fun _ : Fin m ↦ ν.tilted (h * ·) := by
  let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  have hprob_t : IsProbabilityMeasure (ν.tilted (h * ·)) := isProbabilityMeasure_tilted hint
  have hind_eval : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) ↦ x i) μm :=
    iIndepFun_pi (μ := fun _ : Fin m ↦ ν) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hmp_eval (i : Fin m) : MeasurePreserving (fun x : Fin m → ℝ ↦ x i) μm ν :=
    measurePreserving_eval (fun _ : Fin m ↦ ν) i
  have hmgf_pos : 0 < ∫ x, Real.exp (h * x) ∂ν :=
    mgf_pos (X := id) (μ := ν) (t := h) hint
  have hprod_exp (x : Fin m → ℝ) :
      Real.exp (h * ∑ i : Fin m, x i) = ∏ i : Fin m, Real.exp (h * x i) := by
    rw [Finset.mul_sum, Real.exp_sum]
  have hZ : ∫ x, Real.exp (h * ∑ i : Fin m, x i) ∂μm = (∫ y, Real.exp (h * y) ∂ν) ^ m := by
    simp_rw [hprod_exp]
    have hlint : ∫⁻ x, ENNReal.ofReal (∏ i : Fin m, Real.exp (h * x i)) ∂μm =
        ENNReal.ofReal ((∫ y, Real.exp (h * y) ∂ν) ^ m) := by
      simp_rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      have hind_e : iIndepFun
          (fun (i : Fin m) (x : Fin m → ℝ) ↦ ENNReal.ofReal (Real.exp (h * x i))) μm :=
        hind_eval.comp (fun _ ↦ fun y : ℝ ↦ ENNReal.ofReal (Real.exp (h * y)))
          (fun _ ↦ by fun_prop)
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind_e (fun i ↦ by fun_prop)]
      have hterm (i : Fin m) :
          ∫⁻ x, ENNReal.ofReal (Real.exp (h * x i)) ∂μm =
            ENNReal.ofReal (∫ y, Real.exp (h * y) ∂ν) := by
        have hm : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (h * y))) := by fun_prop
        have hcomp := (hmp_eval i).lintegral_comp hm
        simpa only [Function.comp_apply] using
          hcomp.trans (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow hmgf_pos.le]
    have hint_prod : Integrable (fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (h * x i)) μm := by
      refine ⟨(Finset.measurable_prod _ fun i _ ↦ by fun_prop).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun x : Fin m → ℝ ↦ ‖∏ i : Fin m, Real.exp (h * x i)‖ₑ) =
          fun x ↦ ENNReal.ofReal (∏ i : Fin m, Real.exp (h * x i)) := by
        ext x; exact Real.eNorm_eq_ofReal (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      rw [heq, hlint]
      exact ENNReal.ofReal_lt_top
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      hint_prod.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal (pow_nonneg hmgf_pos.le m)]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hs_pi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [tilted_apply' _ _ hs_pi, hZ]
  have hind_ind : iIndepFun
      (fun (i : Fin m) (x : Fin m → ℝ) ↦
        (s i).indicator (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (h * y) / ∫ z, Real.exp (h * z) ∂ν))
          (x i)) μm :=
    hind_eval.comp
      (fun i ↦ (s i).indicator
        (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (h * y) / ∫ z, Real.exp (h * z) ∂ν)))
      (fun i ↦ (by fun_prop : Measurable _).indicator (hs i))
  have hfn_eq (x : Fin m → ℝ) :
      (Set.univ.pi s).indicator
        (fun x : Fin m → ℝ ↦
          ENNReal.ofReal (Real.exp (h * ∑ i : Fin m, x i) / (∫ y, Real.exp (h * y) ∂ν) ^ m)) x =
        ∏ i : Fin m,
          (s i).indicator
            (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (h * y) / ∫ z, Real.exp (h * z) ∂ν)) (x i) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, hprod_exp]
      have hdiv : (∏ i : Fin m, Real.exp (h * x i)) / (∫ y, Real.exp (h * y) ∂ν) ^ m =
          ∏ i : Fin m, (Real.exp (h * x i) / ∫ y, Real.exp (h * y) ∂ν) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hdiv, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ div_nonneg (Real.exp_pos _).le hmgf_pos.le]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [← lintegral_indicator hs_pi]
  simp_rw [hfn_eq]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind_ind
    (fun i ↦ ((by fun_prop : Measurable _).indicator (hs i)).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hm : Measurable ((s i).indicator
      (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (h * y) / ∫ z, Real.exp (h * z) ∂ν))) :=
    (by fun_prop : Measurable _).indicator (hs i)
  have hcomp := (hmp_eval i).lintegral_comp hm
  rw [tilted_apply' _ _ (hs i), ← lintegral_indicator (hs i)]
  simpa only [Function.comp_apply] using hcomp

/-- Uniform Berry–Esseen bound for `m`-fold i.i.d. sums under the exponentially tilted measure
`ν.tilted (h * ·)` across all `|h| ≤ p.h₁` and `m ≥ 1`. -/
theorem tilted_berry_esseen_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (p : KmtTiltParams ν) {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : |h| ≤ p.h₁) (y : ℝ) :
    let νh := ν.tilted (h * ·)
    let μh := deriv (cgf id ν) h
    let vh := iteratedDeriv 2 (cgf id ν) h
    |(Measure.pi fun _ : Fin m ↦ νh).real
        {x : Fin m → ℝ | ∑ i : Fin m, (x i - μh) ≤ y * Real.sqrt ((m : ℝ) * vh)} -
      cdf (gaussianReal 0 1) y| ≤ 27 * 2 ^ (3 / 2 : ℝ) * p.ρ₃ / Real.sqrt (m : ℝ) := by
  intro νh μh vh
  have hmem : h ∈ interior (integrableExpSet id ν) := p.mem_interior h hh
  have hint : Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν :=
    interior_subset hmem
  have hprob : IsProbabilityMeasure νh := isProbabilityMeasure_tilted hint
  have hvh_pos : 0 < vh := by linarith [p.var_ge_half h hh]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let P : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ νh
  let X : ℕ → (Fin m → ℝ) → ℝ := fun j x ↦
    if hj : j < m then x ⟨j, hj⟩ - μh else 0
  have hX_meas : ∀ j < m, AEMeasurable (X j) P := fun j hj ↦ by
    have heq : X j = fun x : Fin m → ℝ ↦ x ⟨j, hj⟩ - μh := by ext x; simp [X, hj]
    rw [heq]
    exact ((measurable_pi_apply (⟨j, hj⟩ : Fin m)).sub measurable_const).aemeasurable
  have hmp (i : Fin m) : MeasurePreserving (fun x : Fin m → ℝ ↦ x i) P νh :=
    measurePreserving_eval (fun _ : Fin m ↦ νh) i
  have hX_indep : iIndepFun ((Finset.range m).restrict X) P := by
    have hbase : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) ↦ x i - μh) P :=
      (iIndepFun_pi (μ := fun _ : Fin m ↦ νh) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ fun z : ℝ ↦ z - μh) (fun _ ↦ by fun_prop)
    let f : Finset.range m → Fin m := fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Subtype.ext (congrArg Fin.val hab)
    have hreidx : iIndepFun (fun (j : Finset.range m) (x : Fin m → ℝ) ↦ x (f j) - μh) P :=
      hbase.precomp hf_inj
    have heq : (Finset.range m).restrict X =
        fun (j : Finset.range m) (x : Fin m → ℝ) ↦ x (f j) - μh := by
      ext j x
      simp [Finset.restrict, X, f, Finset.mem_range.mp j.property]
    rwa [heq]
  have hX_mean : ∀ j < m, ∫ x, X j x ∂P = 0 := fun j hj ↦ by
    have heq (x : Fin m → ℝ) : X j x = (fun z : ℝ ↦ z - μh) (x ⟨j, hj⟩) := by simp [X, hj]
    simp_rw [heq]
    have hmap := integral_map (μ := P) (measurable_pi_apply (⟨j, hj⟩ : Fin m)).aemeasurable
      (by fun_prop : Continuous (fun z : ℝ ↦ z - μh)).aestronglyMeasurable
    rw [(hmp ⟨j, hj⟩).map_eq] at hmap
    rw [← hmap]
    have hid_int : Integrable (fun z : ℝ ↦ z) νh :=
      (memLp_tilted_mul (X := id) hmem 1).integrable le_rfl
    rw [integral_sub hid_int (integrable_const μh), integral_const, probReal_univ, one_smul]
    have hm1 := integral_tilted_mul_self (X := id) hmem
    simp only [id_eq] at hm1
    dsimp only [μh, νh]; linarith
  have hX_sq : ∀ j < m, ∫ x, X j x ^ 2 ∂P = vh := fun j hj ↦ by
    have heq (x : Fin m → ℝ) : X j x ^ 2 = (fun z : ℝ ↦ (z - μh) ^ 2) (x ⟨j, hj⟩) := by
      simp [X, hj]
    simp_rw [heq]
    have hmap := integral_map (μ := P) (measurable_pi_apply (⟨j, hj⟩ : Fin m)).aemeasurable
      (by fun_prop : Continuous (fun z : ℝ ↦ (z - μh) ^ 2)).aestronglyMeasurable
    rw [(hmp ⟨j, hj⟩).map_eq] at hmap
    rw [← hmap]
    have hvar_eq := variance_tilted_mul (X := id) hmem
    rw [variance_eq_integral (by fun_prop)] at hvar_eq
    have hm1 := integral_tilted_mul_self (X := id) hmem
    simp only [id_eq] at hm1 hvar_eq
    simpa only [μh, vh, νh, hm1] using hvar_eq
  have hX_int3 : ∀ j < m, Integrable (fun x ↦ |X j x| ^ 3) P := fun j hj ↦ by
    have hmem3 : MemLp (fun z : ℝ ↦ z - μh) 3 νh :=
      (memLp_tilted_mul (X := id) hmem 3).sub (memLp_const μh)
    have hmem3P : MemLp ((fun z : ℝ ↦ z - μh) ∘ fun x : Fin m → ℝ ↦ x ⟨j, hj⟩) 3 P :=
      hmem3.comp_measurePreserving (hmp ⟨j, hj⟩)
    have hnorm := hmem3P.integrable_norm_rpow (by norm_num) (by norm_num)
    have heq : (fun x : Fin m → ℝ ↦ |X j x| ^ (3 : ℕ)) =
        fun x ↦ ‖((fun z : ℝ ↦ z - μh) ∘ fun x : Fin m → ℝ ↦ x ⟨j, hj⟩) x‖ ^ (3 : ℝ≥0∞).toReal := by
      ext x
      simp only [Function.comp_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat, X, hj, dite_true]
      exact (Real.rpow_natCast _ 3).symm
    rwa [heq]
  have hX_abs3 : ∀ j < m, ∫ x, |X j x| ^ 3 ∂P ≤ p.ρ₃ := fun j hj ↦ by
    have heq (x : Fin m → ℝ) : |X j x| ^ 3 = (fun z : ℝ ↦ |z - μh| ^ 3) (x ⟨j, hj⟩) := by
      simp [X, hj]
    simp_rw [heq]
    have hmap := integral_map (μ := P) (measurable_pi_apply (⟨j, hj⟩ : Fin m)).aemeasurable
      (by fun_prop : Continuous (fun z : ℝ ↦ |z - μh| ^ 3)).aestronglyMeasurable
    rw [(hmp ⟨j, hj⟩).map_eq] at hmap
    rw [← hmap]
    exact p.third_moment_le h hh
  have hB_eq : ∑ j ∈ Finset.range m, ∫ x, X j x ^ 2 ∂P = (m : ℝ) * vh := by
    rw [Finset.sum_congr rfl fun j hj ↦ hX_sq j (Finset.mem_range.mp hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hB_pos : 0 < ∑ j ∈ Finset.range m, ∫ x, X j x ^ 2 ∂P := by
    rw [hB_eq]; positivity
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hX_meas hX_indep hX_int3 hX_mean hB_pos y
  have hsum_eq (x : Fin m → ℝ) :
      ∑ j ∈ Finset.range m, X j x = ∑ i : Fin m, (x i - μh) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j x)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [X, i.isLt]
  have hset_eq :
      {x : Fin m → ℝ | (Real.sqrt (∑ j ∈ Finset.range m, ∫ x', X j x' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ Finset.range m, X j x ≤ y} =
        {x : Fin m → ℝ | ∑ i : Fin m, (x i - μh) ≤ y * Real.sqrt ((m : ℝ) * vh)} := by
    ext x
    simp only [Set.mem_ofPred_eq, hB_eq, hsum_eq]
    have hs_pos : 0 < Real.sqrt ((m : ℝ) * vh) := Real.sqrt_pos.mpr (by positivity)
    rw [inv_mul_le_iff₀ hs_pos, mul_comm]
  rw [hset_eq, hB_eq] at hbe
  refine hbe.trans ?_
  have hsum3_le : ∑ j ∈ Finset.range m, ∫ x, |X j x| ^ 3 ∂P ≤ (m : ℝ) * p.ρ₃ := by
    calc ∑ j ∈ Finset.range m, ∫ x, |X j x| ^ 3 ∂P
        ≤ ∑ _j ∈ Finset.range m, p.ρ₃ :=
          Finset.sum_le_sum fun j hj ↦ hX_abs3 j (Finset.mem_range.mp hj)
      _ = (m : ℝ) * p.ρ₃ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hpow_le :
      ((m : ℝ) * vh) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.mul_rpow hm_pos.le hvh_pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm_pos.le _)
    have hvh_ge : (1 / 2 : ℝ) ≤ vh := p.var_ge_half h hh
    have h1 : vh ^ (-(3 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hvh_ge (by norm_num)
    refine h1.trans_eq ?_
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
  have hm_simp : (m : ℝ) ^ (-(3 / 2 : ℝ)) * (m : ℝ) = (Real.sqrt (m : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le, ← Real.rpow_add_one hm_pos.ne']
    norm_num
  calc 27 * ((m : ℝ) * vh) ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range m, ∫ x, |X j x| ^ 3 ∂P
      ≤ 27 * ((2 : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (-(3 / 2 : ℝ))) * ((m : ℝ) * p.ρ₃) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hsum3_le
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
          (by positivity)
    _ = 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃ * ((m : ℝ) ^ (-(3 / 2 : ℝ)) * (m : ℝ)) := by ring
    _ = 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃ / Real.sqrt (m : ℝ) := by
        rw [hm_simp, ← div_eq_mul_inv]

end TiltedBerryEsseen

/-! ### Mills ratio bounds and Laplace-tilted tail identities -/

section CramerTail

lemma inv_add_one_le_millsRatio {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + 1) ≤ millsRatio x := by
  have hsq : Real.sqrt (x ^ 2 + 4) ≤ x + 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hden : 0 < Real.sqrt (x ^ 2 + 4) + x := by
    have : 0 < Real.sqrt (x ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hle : 1 / (x + 1) ≤ 2 / (Real.sqrt (x ^ 2 + 4) + x) := by
    rw [div_le_div_iff₀ (by linarith) hden]; linarith
  exact hle.trans (two_div_sqrt_add_lt_millsRatio x).le

lemma millsRatio_le_three_div_add_one {x : ℝ} (hx : 0 ≤ x) :
    millsRatio x ≤ 3 / (x + 1) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : millsRatio x ≤ millsRatio 0 := antitone_millsRatio hx
    rw [millsRatio_zero] at h1
    have hpi : Real.sqrt (Real.pi / 2) ≤ 3 / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      linarith [Real.pi_lt_four]
    have h2 : (3 / 2 : ℝ) ≤ 3 / (x + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    exact h1.trans (hpi.trans h2)
  · have h1 : millsRatio x < x⁻¹ := millsRatio_lt_inv (by linarith)
    have h2 : x⁻¹ ≤ 3 / (x + 1) := by
      rw [← one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    exact h1.le.trans h2

lemma exp_mul_gaussianQ_eq_millsRatio_div (x : ℝ) :
    Real.exp (x ^ 2 / 2) * gaussianQ x = millsRatio x / Real.sqrt (2 * Real.pi) := by
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hcancel : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc Real.exp (x ^ 2 / 2) * (millsRatio x * ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-x ^ 2 / 2)))
      = millsRatio x * (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) := by ring
    _ = millsRatio x / Real.sqrt (2 * Real.pi) := by rw [hcancel, mul_one, div_eq_mul_inv]

private lemma hasDerivAt_neg_exp_neg_mul (h t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.exp (-h * s)) (h * Real.exp (-h * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-h * s)) (Real.exp (-h * t) * (-h)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-h)).exp
  have h2 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-h * s)) (-(Real.exp (-h * t) * (-h))) t := h1.neg
  exact h2.congr_deriv (by ring)

lemma integral_mul_exp_neg_Ioi {h : ℝ} (hh : 0 < h) :
    ∫ t in Ioi (0 : ℝ), h * Real.exp (-h * t) = 1 := by
  have hint : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -h < 0) 0).const_mul h
  have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-h * s)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ ↦ -h * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_neg_exp_neg_mul h t) hint htend]
  simp

lemma integral_mul_exp_neg_Ici {h a : ℝ} (hh : 0 < h) :
    ∫ t in Ici a, h * Real.exp (-h * t) = Real.exp (-h * a) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hint : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (by linarith : -h < 0) a).const_mul h
  have htend : Tendsto (fun s : ℝ ↦ -Real.exp (-h * s)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ ↦ -h * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_neg_exp_neg_mul h t) hint htend]
  ring

lemma integral_exp_mul_cdf_gaussianReal_sub_half {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), h * Real.exp (-h * t) * (cdf (gaussianReal 0 1) (t / σ) - 1 / 2) =
      Real.exp ((h * σ) ^ 2 / 2) * gaussianQ (h * σ) := by
  let g (t : ℝ) : ℝ := h * Real.exp (-h * t) * (cdf (gaussianReal 0 1) (t / σ) - 1 / 2)
  let r (t : ℝ) : ℝ := Real.exp (-h * t) * (gaussianPDFReal 0 1 (t / σ) / σ)
  have hint_exp : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -h < 0) 0).const_mul h
  have hcdf_meas : Measurable (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t / σ) - 1 / 2) :=
    ((cdf (gaussianReal 0 1)).mono.measurable.comp (measurable_id.div_const σ)).sub measurable_const
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hg_meas : Measurable g := (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_id))).mul hcdf_meas
    refine hint_exp.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hh (Real.exp_pos _))]
    have h0 := cdf_nonneg (gaussianReal 0 1) (t / σ)
    have h1 := cdf_le_one (gaussianReal 0 1) (t / σ)
    have habs : |cdf (gaussianReal 0 1) (t / σ) - 1 / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [mul_pos hh (Real.exp_pos (-h * t))]
  have hr_int : IntegrableOn r (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -h < 0) 0).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ / σ)).mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (gaussianPDFReal_nonneg _ _ _) hσ.le))]
    have hpdf : gaussianPDFReal 0 1 (t / σ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have harg : -(t / σ) ^ 2 / 2 ≤ 0 := by
        have : 0 ≤ (t / σ) ^ 2 := sq_nonneg _
        linarith
      have hexp : Real.exp (-(t / σ) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr harg
      nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))]
    have hdiv : gaussianPDFReal 0 1 (t / σ) / σ ≤ (Real.sqrt (2 * Real.pi))⁻¹ / σ :=
      div_le_div_of_nonneg_right hpdf hσ.le
    calc Real.exp (-h * t) * (gaussianPDFReal 0 1 (t / σ) / σ)
        ≤ Real.exp (-h * t) * ((Real.sqrt (2 * Real.pi))⁻¹ / σ) :=
          mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
      _ = (Real.sqrt (2 * Real.pi))⁻¹ / σ * Real.exp (-h * t) := by ring
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-h * s) * (cdf (gaussianReal 0 1) (s / σ) - 1 / 2))
        (g t - r t) t := fun t _ ↦ by
    have h1 := hasDerivAt_neg_exp_neg_mul h t
    have h2 : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (s / σ) - 1 / 2)
        (gaussianPDFReal 0 1 (t / σ) / σ) t := by
      have hc := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (t / σ)).comp t
        ((hasDerivAt_id t).div_const σ)
      simpa [div_eq_mul_inv] using hc.sub_const (1 / 2 : ℝ)
    exact (h1.mul h2).congr_deriv (by dsimp only [g, r]; ring)
  have htend : Tendsto
      (fun s : ℝ ↦ -Real.exp (-h * s) * (cdf (gaussianReal 0 1) (s / σ) - 1 / 2))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s ↦ Real.exp (-h * s)) (fun s ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have h0 := cdf_nonneg (gaussianReal 0 1) (s / σ)
      have h1 := cdf_le_one (gaussianReal 0 1) (s / σ)
      have habs : |cdf (gaussianReal 0 1) (s / σ) - 1 / 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [Real.exp_pos (-h * s)]
    · have hneg : Tendsto (fun s : ℝ ↦ -h * s) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      exact Real.tendsto_exp_atBot.comp hneg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hg_int.sub hr_int) htend
  have hzero_val : cdf (gaussianReal 0 1) (0 / σ) - 1 / 2 = 0 := by
    rw [zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; ring
  rw [hzero_val, mul_zero, sub_zero, integral_sub hg_int hr_int, sub_eq_zero] at hftc
  rw [hftc]
  have hscale : ∫ t in Ioi (0 : ℝ), r t =
      ∫ u in Ioi (0 : ℝ), Real.exp (-h * σ * u) * gaussianPDFReal 0 1 u := by
    have h1 := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ Real.exp (-h * t) * gaussianPDFReal 0 1 (t / σ)) (0 : ℝ) hσ
    simp only [mul_zero, smul_eq_mul] at h1
    have hrew2 : (fun u : ℝ ↦ Real.exp (-h * (σ * u)) * gaussianPDFReal 0 1 (σ * u / σ)) =
        fun u ↦ Real.exp (-h * σ * u) * gaussianPDFReal 0 1 u := by
      ext u; congr 1
      · congr 1; ring
      · rw [mul_div_cancel_left₀ u hσ.ne']
    rw [hrew2] at h1
    have hmul : ∫ t in Ioi (0 : ℝ), r t =
        σ⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-h * t) * gaussianPDFReal 0 1 (t / σ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [r]; ring
    rw [hmul, ← h1]
  rw [hscale]
  have hshift : (fun u : ℝ ↦ Real.exp (-h * σ * u) * gaussianPDFReal 0 1 u) =
      fun u ↦ Real.exp ((h * σ) ^ 2 / 2) * gaussianPDFReal 0 1 (u + h * σ) := by
    ext u
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [show Real.exp (-h * σ * u) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-h * σ * u) * Real.exp (-u ^ 2 / 2)) by ring,
      show Real.exp ((h * σ) ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(u + h * σ) ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp ((h * σ) ^ 2 / 2) *
          Real.exp (-(u + h * σ) ^ 2 / 2)) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [hshift, integral_const_mul]
  have htrans : ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (u + h * σ) =
      ∫ v in Ioi (h * σ), gaussianPDFReal 0 1 v := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self
        (fun v : ℝ ↦ (Ioi (h * σ)).indicator (gaussianPDFReal 0 1) v) (h * σ)]
    congr 1; ext u
    by_cases hu : 0 < u
    · have hu' : h * σ < u + h * σ := by linarith
      simp [Set.indicator_of_mem (mem_Ioi.mpr hu), Set.indicator_of_mem (mem_Ioi.mpr hu')]
    · have hu' : ¬ h * σ < u + h * σ := by linarith
      simp [Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu),
        Set.indicator_of_notMem (show u + h * σ ∉ Ioi (h * σ) from hu')]
  rw [htrans, ← gaussianQ_eq_integral_gaussianPDFReal]

lemma measureReal_Ioi_eq_exp_mul_integral_tilted {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ} (hh : 0 < h) (hmem : h ∈ integrableExpSet id μ) (a : ℝ) :
    μ.real (Ioi a) =
      Real.exp (cgf id μ h - h * a) *
        ∫ t in Ioi (0 : ℝ), h * Real.exp (-h * t) * (μ.tilted (h * ·)).real (Ioc a (a + t)) := by
  set μh : Measure ℝ := μ.tilted (h * ·)
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (h * x)) μ := hmem
  have hprob : IsProbabilityMeasure μh := isProbabilityMeasure_tilted hint_exp
  have hmgf_pos : 0 < mgf id μ h := mgf_pos' (IsProbabilityMeasure.ne_zero μ) hint_exp
  have hexp_cgf : Real.exp (cgf id μ h) = mgf id μ h := by
    rw [cgf, Real.exp_log hmgf_pos]
  have hdens : μ (Ioi a) =
      ENNReal.ofReal (mgf id μ h) *
        ∫⁻ y in Ioi a, ENNReal.ofReal (Real.exp (-h * y)) ∂μh := by
    rw [setLIntegral_tilted (h * ·) (fun y ↦ ENNReal.ofReal (Real.exp (-h * y))) (Ioi a),
      ← lintegral_const_mul _ (by fun_prop)]
    have hone (y : ℝ) : ENNReal.ofReal (mgf id μ h) *
        (ENNReal.ofReal (Real.exp (h * y) / ∫ x, Real.exp (h * x) ∂μ) *
          ENNReal.ofReal (Real.exp (-(h * y)))) = 1 := by
      have hmgf_eq : ∫ x, Real.exp (h * x) ∂μ = mgf id μ h := by simp [mgf]
      rw [hmgf_eq, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hmgf_pos.le),
        ← ENNReal.ofReal_mul hmgf_pos.le]
      have hval : mgf id μ h * (Real.exp (h * y) / mgf id μ h * Real.exp (-(h * y))) = 1 := by
        rw [show mgf id μ h * (Real.exp (h * y) / mgf id μ h * Real.exp (-(h * y))) =
          (mgf id μ h / mgf id μ h) * (Real.exp (h * y) * Real.exp (-(h * y))) by ring,
          div_self hmgf_pos.ne', one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hval, ENNReal.ofReal_one]
    have hcongr : ∫⁻ y in Ioi a, ENNReal.ofReal (mgf id μ h) *
        (ENNReal.ofReal (Real.exp (h * y) / ∫ x, Real.exp (h * x) ∂μ) *
          ENNReal.ofReal (Real.exp (-h * y))) ∂μ = ∫⁻ _ in Ioi a, (1 : ℝ≥0∞) ∂μ :=
      lintegral_congr fun y ↦ by simpa [neg_mul] using hone y
    rw [hcongr, setLIntegral_one]
  have htonelli : ∫⁻ y in Ioi a, ENNReal.ofReal (Real.exp (-h * (y - a))) ∂μh =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h * Real.exp (-h * t)) * μh (Ioc a (a + t)) := by
    let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      (Set.indicator {q : ℝ × ℝ | a < q.1 ∧ q.1 ≤ a + q.2}
        (fun q ↦ ENNReal.ofReal (h * Real.exp (-h * q.2)))) p
    have hF_meas : Measurable F := by
      refine Measurable.indicator (by fun_prop) ?_
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_const.add measurable_snd))
    have hswap := lintegral_lintegral_swap (μ := μh.restrict (Ioi a))
      (ν := volume.restrict (Ioi (0 : ℝ))) (f := fun y t ↦ F (y, t)) hF_meas.aemeasurable
    have hlhs : ∫⁻ y in Ioi a, (∫⁻ t in Ioi (0 : ℝ), F (y, t)) ∂μh =
        ∫⁻ y in Ioi a, ENNReal.ofReal (Real.exp (-h * (y - a))) ∂μh := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hya : 0 < y - a := sub_pos.mpr hy
      have hind : ∫⁻ t in Ioi (0 : ℝ), F (y, t) =
          ∫⁻ t in Ici (y - a), ENNReal.ofReal (h * Real.exp (-h * t)) := by
        have hset : {t : ℝ | a < y ∧ y ≤ a + t} ∩ Ioi (0 : ℝ) = Ici (y - a) := by
          ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ici]
          constructor
          · rintro ⟨⟨_, hle⟩, _⟩; linarith
          · intro ht; exact ⟨⟨hy, by linarith⟩, by linarith⟩
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
        congr 1; ext t
        by_cases ht : t ∈ Ici (y - a)
        · have ht' : t ∈ {t : ℝ | a < y ∧ y ≤ a + t} ∩ Ioi (0 : ℝ) := hset.symm ▸ ht
          have h1 : a < y ∧ y ≤ a + t := ht'.1
          have h2 : 0 < t := ht'.2
          simp [F, ht, h1.1, h1.2, h2]
        · have ht' : t ∉ {t : ℝ | a < y ∧ y ≤ a + t} ∩ Ioi (0 : ℝ) := by rwa [hset]
          by_cases h0 : 0 < t
          · have hnot : ¬ (a < y ∧ y ≤ a + t) := fun h1 ↦ ht' ⟨h1, h0⟩
            simp [F, ht, h0, hnot]
          · simp [F, ht, h0]
      rw [hind]
      have hint_ici : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t)) (Ici (y - a)) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (integrableOn_exp_mul_Ioi (by linarith : -h < 0) (y - a)).const_mul h
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ici
        (ae_of_all _ fun t ↦ mul_nonneg hh.le (Real.exp_pos _).le),
        integral_mul_exp_neg_Ici hh]
    have hrhs : ∫⁻ t in Ioi (0 : ℝ), (∫⁻ y in Ioi a, F (y, t) ∂μh) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h * Real.exp (-h * t)) * μh (Ioc a (a + t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hind : ∫⁻ y in Ioi a, F (y, t) ∂μh =
          ∫⁻ y in Ioc a (a + t), ENNReal.ofReal (h * Real.exp (-h * t)) ∂μh := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext y
        by_cases hy : y ∈ Ioc a (a + t)
        · simp [F, hy.1, hy.2]
        · by_cases ha : a < y
          · have hnot : ¬ y ≤ a + t := fun hle ↦ hy ⟨ha, hle⟩
            simp [F, ha, hnot]
          · simp [F, hy, ha]
      rw [hind, lintegral_const, Measure.restrict_apply_univ]
    rw [← hlhs, hswap, hrhs]
  have hshift_y : ∫⁻ y in Ioi a, ENNReal.ofReal (Real.exp (-h * y)) ∂μh =
      ENNReal.ofReal (Real.exp (-h * a)) *
        ∫⁻ y in Ioi a, ENNReal.ofReal (Real.exp (-h * (y - a))) ∂μh := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have htotal : μ (Ioi a) =
      ENNReal.ofReal (Real.exp (cgf id μ h - h * a)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h * Real.exp (-h * t)) * μh (Ioc a (a + t)) := by
    rw [hdens, hshift_y, htonelli, ← mul_assoc, ← ENNReal.ofReal_mul hmgf_pos.le,
      ← hexp_cgf, ← Real.exp_add]
    congr 3; ring
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ h * Real.exp (-h * t) * μh.real (Ioc a (a + t))) (Ioi 0) := by
    have hmeas_ioc : Measurable (fun t : ℝ ↦ μh.real (Ioc a (a + t))) := by
      have hcdf : ∀ t : ℝ, μh.real (Ioc a (a + t)) =
          if 0 ≤ t then cdf μh (a + t) - cdf μh a else 0 := fun t ↦ by
        split_ifs with ht
        · have hsub : Ioc a (a + t) = Iic (a + t) \ Iic a := by
            ext x; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; tauto
          rw [hsub, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
            cdf_eq_real, cdf_eq_real]
        · rw [Ioc_eq_empty (by linarith), measureReal_empty]
      simp_rw [hcdf]
      exact Measurable.ite measurableSet_Ici
        (((cdf μh).mono.measurable.comp (measurable_const.add measurable_id)).sub measurable_const)
        measurable_const
    refine ((integrableOn_exp_mul_Ioi (by linarith : -h < 0) 0).const_mul h).mono'
      (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hh.le (Real.exp_pos _).le)
      measureReal_nonneg)]
    have hle1 : μh.real (Ioc a (a + t)) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact mul_le_of_le_one_right (mul_nonneg hh.le (Real.exp_pos _).le) hle1
  have hlin_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h * Real.exp (-h * t)) * μh (Ioc a (a + t)) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), h * Real.exp (-h * t) * μh.real (Ioc a (a + t))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
      (ae_of_all _ fun t ↦ mul_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) measureReal_nonneg)]
    refine lintegral_congr fun t ↦ ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hh.le (Real.exp_pos _).le), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hlin_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at htotal
  rw [Measure.real, htotal, ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    mul_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) measureReal_nonneg)

lemma abs_log_millsRatio_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.log (millsRatio u) - Real.log (millsRatio v)| ≤ 2 * |u - v| / (min u v + 1) := by
  let a := min u v
  let b := max u v
  have ha : 0 ≤ a := le_min hu hv
  have hab : a ≤ b := min_le_max
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ Real.log (millsRatio s))
        ((t * millsRatio t - 1) / millsRatio t) t := fun t _ ↦
    (hasDerivAt_millsRatio t).log (millsRatio_ne_zero t)
  have hbound : ∀ t ∈ Icc a b,
      ‖(t * millsRatio t - 1) / millsRatio t‖ ≤ 2 / (a + 1) := fun t ht ↦ by
    have ht0 : 0 ≤ t := ha.trans ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (millsRatio_pos t),
      abs_of_neg (sub_neg.mpr (mul_millsRatio_lt_one t)), neg_sub]
    have hnum : 1 - t * millsRatio t ≤ 1 / (t ^ 2 + 1) := by
      have h1 := div_add_one_lt_millsRatio t
      have h2 : t ^ 2 / (t ^ 2 + 1) ≤ t * millsRatio t := by
        have := mul_le_mul_of_nonneg_left h1.le ht0
        rwa [mul_div_assoc', ← sq] at this
      have h3 : 1 - t ^ 2 / (t ^ 2 + 1) = 1 / (t ^ 2 + 1) := by
        field_simp [show t ^ 2 + 1 ≠ 0 by positivity]; ring
      linarith
    have hden : 1 / (t + 1) ≤ millsRatio t := inv_add_one_le_millsRatio ht0
    have hstep1 : (1 - t * millsRatio t) / millsRatio t ≤ (1 / (t ^ 2 + 1)) / (1 / (t + 1)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hstep2 : (1 / (t ^ 2 + 1)) / (1 / (t + 1)) ≤ 2 / (t + 1) := by
      rw [div_div_div_eq, one_mul, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (t - 1)]
    have hstep3 : 2 / (t + 1) ≤ 2 / (a + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [ht.1])
    exact hstep1.trans (hstep2.trans hstep3)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ Real.log (millsRatio s)) (f' := fun t ↦ (t * millsRatio t - 1) / millsRatio t)
    (s := Icc a b) (C := 2 / (a + 1))
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound
    (convex_Icc a b) (⟨min_le_right u v, le_max_right u v⟩ : v ∈ Icc a b)
    (⟨min_le_left u v, le_max_left u v⟩ : u ∈ Icc a b)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, div_mul_eq_mul_div] at hmvt
  exact hmvt

/-- Law of the sum of `m` i.i.d. random variables distributed as `ν`. -/
noncomputable def kmtSumLaw (ν : Measure ℝ) (m : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin m ↦ ν).map (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i)

/-- Definitional unfolding of `kmtSumLaw`. -/
lemma kmtSumLaw_def (ν : Measure ℝ) (m : ℕ) :
    kmtSumLaw ν m =
      (Measure.pi fun _ : Fin m ↦ ν).map (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i) := rfl

instance isProbabilityMeasure_kmtSumLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ) :
    IsProbabilityMeasure (kmtSumLaw ν m) := by
  unfold kmtSumLaw
  exact (Measure.isProbabilityMeasure_map_iff (Finset.measurable_sum _ fun i _ ↦
    measurable_pi_apply i).aemeasurable).mpr inferInstance

lemma mem_integrableExpSet_kmtSumLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : ℝ} (hmem : h ∈ integrableExpSet id ν) (m : ℕ) :
    h ∈ integrableExpSet id (kmtSumLaw ν m) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν := hmem
  have hsum_meas : Measurable (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  change Integrable (fun y : ℝ ↦ Real.exp (h * y)) (kmtSumLaw ν m)
  rw [kmtSumLaw, integrable_map_measure (by fun_prop) hsum_meas.aemeasurable]
  set μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  have hind : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) ↦ ENNReal.ofReal (Real.exp (h * x i)))
      μm :=
    (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun _ y ↦ ENNReal.ofReal (Real.exp (h * y))) (fun _ ↦ by fun_prop)
  have hmp (i : Fin m) : MeasurePreserving (fun x : Fin m → ℝ ↦ x i) μm ν :=
    measurePreserving_eval (fun _ : Fin m ↦ ν) i
  have hprod_eq : (fun x : Fin m → ℝ ↦ Real.exp (h * ∑ i : Fin m, x i)) =
      fun x ↦ ∏ i : Fin m, Real.exp (h * x i) := by
    ext x; rw [Finset.mul_sum, Real.exp_sum]
  change Integrable (fun x : Fin m → ℝ ↦ Real.exp (h * ∑ i : Fin m, x i)) μm
  rw [hprod_eq]
  refine ⟨(Finset.measurable_prod _ fun i _ ↦ by fun_prop).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x : Fin m → ℝ ↦ ‖∏ i : Fin m, Real.exp (h * x i)‖ₑ) =
      fun x ↦ ∏ i : Fin m, ENNReal.ofReal (Real.exp (h * x i)) := by
    ext x
    rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  rw [heq, lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind (fun i ↦ by fun_prop)]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  have hcomp := (hmp i).lintegral_comp (by fun_prop : Measurable fun y : ℝ ↦
    ENNReal.ofReal (Real.exp (h * y)))
  have hlt : ∫⁻ y, ENNReal.ofReal (Real.exp (h * y)) ∂ν < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  simpa only [Function.comp_apply] using hcomp.trans_lt hlt

lemma cgf_kmtSumLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : ℝ} (hmem : h ∈ integrableExpSet id ν) (m : ℕ) :
    cgf id (kmtSumLaw ν m) h = (m : ℝ) * cgf id ν h := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν := hmem
  have hmgf_pos : 0 < mgf id ν h := mgf_pos' (IsProbabilityMeasure.ne_zero ν) hint
  have hsum_meas : Measurable (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  set μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  have hind : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) ↦ ENNReal.ofReal (Real.exp (h * x i)))
      μm :=
    (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun _ y ↦ ENNReal.ofReal (Real.exp (h * y))) (fun _ ↦ by fun_prop)
  have hmp (i : Fin m) : MeasurePreserving (fun x : Fin m → ℝ ↦ x i) μm ν :=
    measurePreserving_eval (fun _ : Fin m ↦ ν) i
  have hmgf_eq : mgf id (kmtSumLaw ν m) h = (mgf id ν h) ^ m := by
    rw [mgf, kmtSumLaw, integral_map hsum_meas.aemeasurable (by fun_prop)]
    simp only [id_eq]
    have hprod_eq : (fun x : Fin m → ℝ ↦ Real.exp (h * ∑ i : Fin m, x i)) =
        fun x ↦ ∏ i : Fin m, Real.exp (h * x i) := by
      ext x; rw [Finset.mul_sum, Real.exp_sum]
    rw [hprod_eq]
    have hlint : ∫⁻ x, ENNReal.ofReal (∏ i : Fin m, Real.exp (h * x i)) ∂μm =
        ENNReal.ofReal ((mgf id ν h) ^ m) := by
      simp_rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind (fun i ↦ by fun_prop)]
      have hterm (i : Fin m) : ∫⁻ x, ENNReal.ofReal (Real.exp (h * x i)) ∂μm =
          ENNReal.ofReal (mgf id ν h) := by
        have hcomp := (hmp i).lintegral_comp (by fun_prop : Measurable fun y : ℝ ↦
          ENNReal.ofReal (Real.exp (h * y)))
        simpa only [Function.comp_apply, mgf, id_eq] using
          hcomp.trans (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow hmgf_pos.le]
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.measurable_prod _ fun i _ ↦ by fun_prop).aestronglyMeasurable,
      hlint, ENNReal.toReal_ofReal (pow_nonneg hmgf_pos.le m)]
  rw [cgf, hmgf_eq, Real.log_pow, cgf]

lemma tilted_kmtSumLaw {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : ℝ} (hmem : h ∈ integrableExpSet id ν) (m : ℕ) :
    (kmtSumLaw ν m).tilted (h * ·) = kmtSumLaw (ν.tilted (h * ·)) m := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν := hmem
  have hsum_meas : Measurable (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  set μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  rw [kmtSumLaw, kmtSumLaw, ← tilted_pi_sum (ν := ν) (m := m) (h := h) hint]
  refine Measure.ext fun s hs ↦ ?_
  rw [tilted_apply' _ _ hs, Measure.map_apply hsum_meas hs,
    tilted_apply' _ _ (hsum_meas hs),
    setLIntegral_map hs (by fun_prop) hsum_meas]
  have hZ : ∫ x, Real.exp (h * x) ∂((Measure.pi fun _ : Fin m ↦ ν).map
      fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i) =
      ∫ x, Real.exp (h * ∑ i : Fin m, x i) ∂(Measure.pi fun _ : Fin m ↦ ν) :=
    integral_map hsum_meas.aemeasurable (by fun_prop)
  exact lintegral_congr fun x ↦ by simp only [hZ]

lemma cramer_tail_approx_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (p : KmtTiltParams ν) {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ p.h₁) :
    let μh := deriv (cgf id ν) h
    let vh := iteratedDeriv 2 (cgf id ν) h
    let σ := Real.sqrt ((m : ℝ) * vh)
    let B := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃
    |(kmtSumLaw ν m).real (Ioi ((m : ℝ) * μh)) -
        Real.exp ((m : ℝ) * (cgf id ν h - h * μh)) *
          (Real.exp ((h * σ) ^ 2 / 2) * gaussianQ (h * σ))| ≤
      Real.exp ((m : ℝ) * (cgf id ν h - h * μh)) * (2 * B / Real.sqrt (m : ℝ)) := by
  intro μh vh σ B
  have habs_h : |h| ≤ p.h₁ := by rwa [abs_of_pos hh0]
  have hmem : h ∈ integrableExpSet id ν := interior_subset (p.mem_interior h habs_h)
  have hmem_m : h ∈ integrableExpSet id (kmtSumLaw ν m) := mem_integrableExpSet_kmtSumLaw hmem m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvh_pos : 0 < vh := lt_of_lt_of_le (by norm_num) (p.var_ge_half h habs_h)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hm_pos hvh_pos)
  set a : ℝ := (m : ℝ) * μh
  set μmh : Measure ℝ := (kmtSumLaw ν m).tilted (h * ·)
  have hprob_mh : IsProbabilityMeasure μmh := isProbabilityMeasure_tilted hmem_m
  have htail := measureReal_Ioi_eq_exp_mul_integral_tilted (μ := kmtSumLaw ν m) hh0 hmem_m a
  rw [cgf_kmtSumLaw hmem m] at htail
  have hexp_eq : (m : ℝ) * cgf id ν h - h * a = (m : ℝ) * (cgf id ν h - h * μh) := by
    dsimp only [a]; ring
  rw [hexp_eq] at htail
  rw [htail, ← integral_exp_mul_cdf_gaussianReal_sub_half hh0 hσ_pos, ← mul_sub, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hbe_cdf (t : ℝ) : |cdf μmh (a + t) - cdf (gaussianReal 0 1) (t / σ)| ≤
      B / Real.sqrt (m : ℝ) := by
    have htil := tilted_kmtSumLaw hmem m
    have hcdf_eq : cdf μmh (a + t) = (Measure.pi fun _ : Fin m ↦ ν.tilted (h * ·)).real
        {x : Fin m → ℝ | ∑ i : Fin m, (x i - μh) ≤ (t / σ) * Real.sqrt ((m : ℝ) * vh)} := by
      rw [cdf_eq_real]
      change ((kmtSumLaw ν m).tilted (h * ·)).real (Iic (a + t)) = _
      rw [htil, kmtSumLaw, Measure.real, Measure.real,
        Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
          measurableSet_Iic]
      congr 2; ext x
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_mul_cancel₀ t hσ_pos.ne']
      dsimp only [a]
      exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
    rw [hcdf_eq]
    exact tilted_berry_esseen_le p hm habs_h (t / σ)
  have hbe_ioc (t : ℝ) (ht : 0 < t) :
      |μmh.real (Ioc a (a + t)) - (cdf (gaussianReal 0 1) (t / σ) - 1 / 2)| ≤
        2 * B / Real.sqrt (m : ℝ) := by
    have hioc : μmh.real (Ioc a (a + t)) = cdf μmh (a + t) - cdf μmh a := by
      have hsub : Ioc a (a + t) = Iic (a + t) \ Iic a := by
        ext x; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; tauto
      rw [hsub, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
        cdf_eq_real, cdf_eq_real]
    have h0 := hbe_cdf 0
    rw [add_zero, zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at h0
    have h1 := hbe_cdf t
    rw [hioc]
    have hsplit : (cdf μmh (a + t) - cdf μmh a) - (cdf (gaussianReal 0 1) (t / σ) - 1 / 2) =
        (cdf μmh (a + t) - cdf (gaussianReal 0 1) (t / σ)) - (cdf μmh a - 1 / 2) := by ring
    rw [hsplit]
    calc |(cdf μmh (a + t) - cdf (gaussianReal 0 1) (t / σ)) - (cdf μmh a - 1 / 2)|
        ≤ |cdf μmh (a + t) - cdf (gaussianReal 0 1) (t / σ)| + |cdf μmh a - 1 / 2| :=
          abs_sub _ _
      _ ≤ B / Real.sqrt (m : ℝ) + B / Real.sqrt (m : ℝ) := add_le_add h1 h0
      _ = 2 * B / Real.sqrt (m : ℝ) := by ring
  have hint_exp : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -h < 0) 0).const_mul h
  have hint1 : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t) * μmh.real (Ioc a (a + t)))
      (Ioi 0) := by
    have hmeas_ioc : Measurable (fun t : ℝ ↦ μmh.real (Ioc a (a + t))) := by
      have hcdf : ∀ t : ℝ, μmh.real (Ioc a (a + t)) =
          if 0 ≤ t then cdf μmh (a + t) - cdf μmh a else 0 := fun t ↦ by
        split_ifs with ht
        · have hsub : Ioc a (a + t) = Iic (a + t) \ Iic a := by
            ext x; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; tauto
          rw [hsub, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
            cdf_eq_real, cdf_eq_real]
        · rw [Ioc_eq_empty (by linarith), measureReal_empty]
      simp_rw [hcdf]
      exact Measurable.ite measurableSet_Ici
        (((cdf μmh).mono.measurable.comp (measurable_const.add measurable_id)).sub measurable_const)
        measurable_const
    refine hint_exp.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hh0.le (Real.exp_pos _).le)
      measureReal_nonneg)]
    exact mul_le_of_le_one_right (mul_nonneg hh0.le (Real.exp_pos _).le)
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ h * Real.exp (-h * t) * (cdf (gaussianReal 0 1) (t / σ) - 1 / 2)) (Ioi 0) := by
    have hmeas2 : Measurable (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t / σ) - 1 / 2) :=
      ((cdf (gaussianReal 0 1)).mono.measurable.comp (measurable_id.div_const σ)).sub
        measurable_const
    refine hint_exp.mono'
      ((measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id))).mul hmeas2).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hh0 (Real.exp_pos _))]
    have h0 := cdf_nonneg (gaussianReal 0 1) (t / σ)
    have h1 := cdf_le_one (gaussianReal 0 1) (t / σ)
    have habs : |cdf (gaussianReal 0 1) (t / σ) - 1 / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [mul_pos hh0 (Real.exp_pos (-h * t))]
  rw [← integral_sub hint1 hint2]
  have hnorm_le : ‖∫ t in Ioi (0 : ℝ),
      (h * Real.exp (-h * t) * μmh.real (Ioc a (a + t)) -
        h * Real.exp (-h * t) * (cdf (gaussianReal 0 1) (t / σ) - 1 / 2))‖ ≤
      ∫ t in Ioi (0 : ℝ), (2 * B / Real.sqrt (m : ℝ)) * (h * Real.exp (-h * t)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hint1.sub hint2).norm
      (hint_exp.const_mul (2 * B / Real.sqrt (m : ℝ))) measurableSet_Ioi fun t ht ↦ ?_
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hh0 (Real.exp_pos _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbe_ioc t ht) (mul_pos hh0 (Real.exp_pos _)).le
  rw [Real.norm_eq_abs, integral_const_mul, integral_mul_exp_neg_Ioi hh0, mul_one] at hnorm_le
  exact hnorm_le

end CramerTail

end ProbabilityTheory
