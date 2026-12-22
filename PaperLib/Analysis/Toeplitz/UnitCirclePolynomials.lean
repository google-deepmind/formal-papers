/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Toeplitz.OuterFunction

import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Orthonormal Polynomials on the Unit Circle, Szegő's Kernel Theorem, and Weighted Hardy Spaces

Unit-circle weighted polynomial inner products `PaperLib.Polynomial.unitCircleInner`, orthonormal
and canonical Szegő polynomial sequences `PaperLib.Polynomial.IsUnitCircleOrthonormal` and
`PaperLib.Polynomial.IsCanonicalSzegoOPUC`, degree-`n` Szegő reversed polynomials
`PaperLib.Polynomial.szegoReverse`, Christoffel–Darboux kernel
`PaperLib.Polynomial.szegoChristoffelDarbouxKernel`, Gram–Schmidt construction
`PaperLib.Polynomial.szegoOPUC`, Szegő's reproducing-kernel theorem on the open unit disc, and the
weighted Hardy reproducing-kernel Hilbert space `PaperLib.SzegoToeplitz.WeightedHardySpace`.

## Main definitions

- `PaperLib.Polynomial.unitCircleInner`, `PaperLib.Polynomial.unitCircleNormSq`,
  `PaperLib.Polynomial.unitCircleNorm`, `PaperLib.Polynomial.IsUnitCircleOrthonormal`,
  `PaperLib.Polynomial.IsCanonicalSzegoOPUC`, `PaperLib.Polynomial.szegoReverse`,
  `PaperLib.Polynomial.szegoChristoffelDarbouxKernel`, `PaperLib.Polynomial.monicSzegoOPUC`,
  `PaperLib.Polynomial.szegoOPUC`, `PaperLib.Polynomial.polyHardy`,
  `PaperLib.SzegoToeplitz.WeightedHardySpace`, `PaperLib.SzegoToeplitz.weightedHardyKernel`.

## Main results

- `PaperLib.Polynomial.isCanonicalSzegoOPUC_szegoOPUC`,
  `PaperLib.Polynomial.eq_szegoOPUC_of_isCanonicalSzegoOPUC`,
  `PaperLib.Polynomial.szegoChristoffelDarbouxKernel_eq_szegoOPUC`,
  `PaperLib.Polynomial.hasSum_eval_mul_conj_eval_of_isUnitCircleOrthonormal`,
  `PaperLib.Polynomial.hasSum_coeff_mul_conj_coeff_of_isUnitCircleOrthonormal`,
  `PaperLib.SzegoToeplitz.inner_weightedHardyKernel`,
  `PaperLib.SzegoToeplitz.hasSum_hilbertBasis_eval_mul_conj_eval`.

## References

- Barry Simon, *Orthogonal Polynomials on the Unit Circle*, AMS (2005), DOI `10.1090/coll/054.2`.
- Ulf Grenander and Gábor Szegő, *Toeplitz Forms and Their Applications* (1958),
  DOI `10.1525/9780520355408`.
* Safari, Mukeru, Mmboniseni P, Mulaudzi, *On the inverse problem of fractional Brownian motion
  and the inverse of infinite Toeplitz matrices*, arXiv:2107.03805 (2021) (CC BY 4.0). -/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib
open PaperLib.MeasureTheory

/-! ### Private unit-circle and Hardy-space helpers -/

private abbrev unitCircleExp (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)
private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev toC (s : UnitAddCircle) : ℂ := (AddCircle.toCircle s : ℂ)

private lemma unitCircleExp_eq_ofReal_mul_I (t : ℝ) :
    unitCircleExp t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  change Complex.exp _ = Complex.exp _; congr 1; push_cast; ring
private lemma norm_unitCircleExp (t : ℝ) : ‖unitCircleExp t‖ = 1 := by
  rw [unitCircleExp_eq_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
private lemma continuous_unitCircleExp : Continuous unitCircleExp := by
  unfold unitCircleExp; fun_prop
private lemma toC_coe (t : ℝ) : toC (t : UnitAddCircle) = unitCircleExp t := by
  rw [toC, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]; congr 1; push_cast; ring
private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]
private lemma unitCircleExp_injOn_Ico : Set.InjOn unitCircleExp (Set.Ico (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk_real : t₁ - t₂ = k :=
    Complex.ofReal_injective (by simpa using mul_left_cancel₀ hpi (by linear_combination hk))
  have hk_lt : |(k : ℝ)| < 1 := by
    rw [← hk_real, abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hk0 : k = 0 := by
    by_contra hne; have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  linarith [show (k : ℝ) = 0 by exact_mod_cast hk0]
private lemma intervalIntegrable_unitCircleEval_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) (P Q : Polynomial ℂ) :
    IntervalIntegrable (fun t : ℝ ↦
      starRingEnd ℂ (P.eval (unitCircleExp t)) * Q.eval (unitCircleExp t) * (φ t : ℂ))
      volume 0 1 := by
  have hc : Continuous fun t : ℝ ↦
      starRingEnd ℂ (P.eval (unitCircleExp t)) * Q.eval (unitCircleExp t) :=
    (Complex.continuous_conj.comp (P.continuous.comp continuous_unitCircleExp)).mul
      (Q.continuous.comp continuous_unitCircleExp)
  have hφc : IntervalIntegrable (fun t : ℝ ↦ (φ t : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (Complex.ofRealCLM.integrable_comp
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hφ))
  exact hφc.continuousOn_mul hc.continuousOn

/-! ### Unit-circle inner product, orthonormal polynomials, Szegő reverse, and CD kernel -/

namespace Polynomial
open _root_.Polynomial

/-- The `φ`-weighted unit-circle inner product on `Polynomial ℂ`, conjugate-linear in the first
argument and linear in the second. -/
def unitCircleInner (φ : ℝ → ℝ) (P Q : Polynomial ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    starRingEnd ℂ (P.eval (Complex.exp (2 * Real.pi * Complex.I * t))) *
      Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) * (φ t : ℂ)
theorem unitCircleInner_def (φ : ℝ → ℝ) (P Q : Polynomial ℂ) :
    unitCircleInner φ P Q = ∫ t in (0 : ℝ)..1,
      starRingEnd ℂ (P.eval (Complex.exp (2 * Real.pi * Complex.I * t))) *
        Q.eval (Complex.exp (2 * Real.pi * Complex.I * t)) * (φ t : ℂ) := (rfl)
@[simp] theorem unitCircleInner_zero_left (φ : ℝ → ℝ) (Q : Polynomial ℂ) :
    unitCircleInner φ 0 Q = 0 := by simp [unitCircleInner_def]
@[simp] theorem unitCircleInner_zero_right (φ : ℝ → ℝ) (P : Polynomial ℂ) :
    unitCircleInner φ P 0 = 0 := by simp [unitCircleInner_def]
@[simp] theorem unitCircleInner_smul_left (φ : ℝ → ℝ) (c : ℂ) (P Q : Polynomial ℂ) :
    unitCircleInner φ (c • P) Q = starRingEnd ℂ c * unitCircleInner φ P Q := by
  simp only [unitCircleInner_def, eval_smul, smul_eq_mul, map_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
@[simp] theorem unitCircleInner_smul_right (φ : ℝ → ℝ) (c : ℂ) (P Q : Polynomial ℂ) :
    unitCircleInner φ P (c • Q) = c * unitCircleInner φ P Q := by
  simp only [unitCircleInner_def, eval_smul, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext t; ring
@[simp] theorem unitCircleInner_neg_left (φ : ℝ → ℝ) (P Q : Polynomial ℂ) :
    unitCircleInner φ (-P) Q = -unitCircleInner φ P Q := by
  simpa using unitCircleInner_smul_left φ (-1) P Q
@[simp] theorem unitCircleInner_neg_right (φ : ℝ → ℝ) (P Q : Polynomial ℂ) :
    unitCircleInner φ P (-Q) = -unitCircleInner φ P Q := by
  simpa using unitCircleInner_smul_right φ (-1) P Q

/-- Additivity in the first argument of `Polynomial.unitCircleInner` on `[0, 1]`. -/
theorem unitCircleInner_add_left {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1)
    (P₁ P₂ Q : Polynomial ℂ) :
    unitCircleInner φ (P₁ + P₂) Q = unitCircleInner φ P₁ Q + unitCircleInner φ P₂ Q := by
  simp only [unitCircleInner_def, eval_add, map_add, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_unitCircleEval_mul hφ P₁ Q)
    (intervalIntegrable_unitCircleEval_mul hφ P₂ Q)

/-- Additivity in the second argument of `Polynomial.unitCircleInner` on `[0, 1]`. -/
theorem unitCircleInner_add_right {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1)
    (P Q₁ Q₂ : Polynomial ℂ) :
    unitCircleInner φ P (Q₁ + Q₂) = unitCircleInner φ P Q₁ + unitCircleInner φ P Q₂ := by
  simp only [unitCircleInner_def, eval_add, mul_add, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_unitCircleEval_mul hφ P Q₁)
    (intervalIntegrable_unitCircleEval_mul hφ P Q₂)
theorem unitCircleInner_sub_left {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1)
    (P₁ P₂ Q : Polynomial ℂ) :
    unitCircleInner φ (P₁ - P₂) Q = unitCircleInner φ P₁ Q - unitCircleInner φ P₂ Q := by
  rw [sub_eq_add_neg, unitCircleInner_add_left hφ, unitCircleInner_neg_left, ← sub_eq_add_neg]
theorem unitCircleInner_sub_right {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1)
    (P Q₁ Q₂ : Polynomial ℂ) :
    unitCircleInner φ P (Q₁ - Q₂) = unitCircleInner φ P Q₁ - unitCircleInner φ P Q₂ := by
  rw [sub_eq_add_neg, unitCircleInner_add_right hφ, unitCircleInner_neg_right, ← sub_eq_add_neg]
theorem unitCircleInner_sum_left {ι : Type*} {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1)
    (s : Finset ι) (f : ι → Polynomial ℂ) (Q : Polynomial ℂ) :
    unitCircleInner φ (∑ i ∈ s, f i) Q = ∑ i ∈ s, unitCircleInner φ (f i) Q := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, unitCircleInner_add_left hφ, ih, Finset.sum_insert ha]
theorem unitCircleInner_sum_right {ι : Type*} {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1)
    (P : Polynomial ℂ) (s : Finset ι) (g : ι → Polynomial ℂ) :
    unitCircleInner φ P (∑ i ∈ s, g i) = ∑ i ∈ s, unitCircleInner φ P (g i) := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, unitCircleInner_add_right hφ, ih, Finset.sum_insert ha]
/-- Conjugate symmetry of `Polynomial.unitCircleInner` for real-valued `φ`. -/
theorem unitCircleInner_conj_symm (φ : ℝ → ℝ) (P Q : Polynomial ℂ) :
    starRingEnd ℂ (unitCircleInner φ P Q) = unitCircleInner φ Q P := by
  rw [unitCircleInner_def, unitCircleInner_def, ← intervalIntegral.intervalIntegral_conj]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    simp only [map_mul, starRingEnd_self_apply, Complex.conj_ofReal]; ring
@[simp] theorem unitCircleInner_self_im (φ : ℝ → ℝ) (P : Polynomial ℂ) :
    (unitCircleInner φ P P).im = 0 := by
  have h := congrArg Complex.im (unitCircleInner_conj_symm φ P P)
  simp only [Complex.conj_im] at h; linarith

/-- The `φ`-weighted unit-circle squared seminorm `‖P‖_φ^2 = Re ⟨P, P⟩_φ`. -/
def unitCircleNormSq (φ : ℝ → ℝ) (P : Polynomial ℂ) : ℝ := (unitCircleInner φ P P).re
theorem unitCircleNormSq_def (φ : ℝ → ℝ) (P : Polynomial ℂ) :
    unitCircleNormSq φ P = (unitCircleInner φ P P).re := (rfl)

/-- Real-integral representation of `Polynomial.unitCircleNormSq`. -/
theorem unitCircleNormSq_eq_integral (φ : ℝ → ℝ) (P : Polynomial ℂ) :
    unitCircleNormSq φ P = ∫ t in (0 : ℝ)..1,
      ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 * φ t := by
  rw [unitCircleNormSq_def, unitCircleInner_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have hfun : (fun t : ℝ ↦
      starRingEnd ℂ (P.eval (Complex.exp (2 * Real.pi * Complex.I * t))) *
        P.eval (Complex.exp (2 * Real.pi * Complex.I * t)) * (φ t : ℂ)) =
      fun t : ℝ ↦ ((‖P.eval (unitCircleExp t)‖ ^ 2 * φ t : ℝ) : ℂ) := by
    funext t
    rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hfun, integral_complex_ofReal, Complex.ofReal_re]

theorem ofReal_unitCircleNormSq (φ : ℝ → ℝ) (P : Polynomial ℂ) :
    (unitCircleNormSq φ P : ℂ) = unitCircleInner φ P P := Complex.ext rfl (by simp)
@[simp] theorem unitCircleNormSq_zero (φ : ℝ → ℝ) : unitCircleNormSq φ 0 = 0 := by
  simp [unitCircleNormSq_def]
theorem unitCircleNormSq_nonneg {φ : ℝ → ℝ}
    (hφ : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t) (P : Polynomial ℂ) :
    0 ≤ unitCircleNormSq φ P := by
  rw [unitCircleNormSq_eq_integral]
  exact intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one
    (hφ.mono fun _ ht ↦ mul_nonneg (sq_nonneg _) ht)
theorem unitCircleNormSq_smul (φ : ℝ → ℝ) (c : ℂ) (P : Polynomial ℂ) :
    unitCircleNormSq φ (c • P) = ‖c‖ ^ 2 * unitCircleNormSq φ P := by
  rw [unitCircleNormSq_def, unitCircleInner_smul_left, unitCircleInner_smul_right,
    ← mul_assoc, mul_comm (starRingEnd ℂ c) c, Complex.mul_conj', ← Complex.ofReal_pow,
    ← ofReal_unitCircleNormSq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The `φ`-weighted unit-circle seminorm `‖P‖_φ = √(unitCircleNormSq φ P)`. -/
def unitCircleNorm (φ : ℝ → ℝ) (P : Polynomial ℂ) : ℝ := Real.sqrt (unitCircleNormSq φ P)
theorem unitCircleNorm_def (φ : ℝ → ℝ) (P : Polynomial ℂ) :
    unitCircleNorm φ P = Real.sqrt (unitCircleNormSq φ P) := (rfl)
theorem unitCircleNorm_nonneg (φ : ℝ → ℝ) (P : Polynomial ℂ) : 0 ≤ unitCircleNorm φ P :=
  Real.sqrt_nonneg _
@[simp] theorem unitCircleNorm_zero (φ : ℝ → ℝ) : unitCircleNorm φ 0 = 0 := by
  simp [unitCircleNorm_def]
theorem unitCircleNorm_sq {φ : ℝ → ℝ}
    (hφ : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t) (P : Polynomial ℂ) :
    unitCircleNorm φ P ^ 2 = unitCircleNormSq φ P := Real.sq_sqrt (unitCircleNormSq_nonneg hφ P)
theorem unitCircleNorm_smul (φ : ℝ → ℝ) (c : ℂ) (P : Polynomial ℂ) :
    unitCircleNorm φ (c • P) = ‖c‖ * unitCircleNorm φ P := by
  rw [unitCircleNorm_def, unitCircleNormSq_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), unitCircleNorm_def]

/-- A sequence `Q : ℕ → Polynomial ℂ` is *orthonormal on the unit circle* for `φ` if
`(Q n).degree = n` for all `n` and `unitCircleInner φ (Q m) (Q n) = δ_{m, n}`. -/
def IsUnitCircleOrthonormal (φ : ℝ → ℝ) (Q : ℕ → Polynomial ℂ) : Prop :=
  (∀ n : ℕ, (Q n).degree = (n : WithBot ℕ)) ∧
    ∀ m n : ℕ, unitCircleInner φ (Q m) (Q n) = if m = n then 1 else 0
theorem isUnitCircleOrthonormal_def (φ : ℝ → ℝ) (Q : ℕ → Polynomial ℂ) :
    IsUnitCircleOrthonormal φ Q =
      ((∀ n : ℕ, (Q n).degree = (n : WithBot ℕ)) ∧
        ∀ m n : ℕ, unitCircleInner φ (Q m) (Q n) = if m = n then 1 else 0) := (rfl)
@[grind =] theorem isUnitCircleOrthonormal_iff {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ} :
    IsUnitCircleOrthonormal φ Q ↔
      (∀ n : ℕ, (Q n).degree = (n : WithBot ℕ)) ∧
        ∀ m n : ℕ, unitCircleInner φ (Q m) (Q n) = if m = n then 1 else 0 := Iff.rfl
theorem IsUnitCircleOrthonormal.degree_eq {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (n : ℕ) : (Q n).degree = (n : WithBot ℕ) := hQ.1 n
theorem IsUnitCircleOrthonormal.natDegree_eq {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (n : ℕ) : (Q n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (hQ.1 n)
theorem IsUnitCircleOrthonormal.ne_zero {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (n : ℕ) : Q n ≠ 0 :=
  degree_ne_bot.mp (by rw [hQ.1 n]; exact WithBot.coe_ne_bot)
theorem IsUnitCircleOrthonormal.leadingCoeff_ne_zero {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (n : ℕ) : (Q n).coeff n ≠ 0 := by
  have h := hQ.natDegree_eq n; nth_rw 2 [← h]; rw [coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr (hQ.ne_zero n)
theorem IsUnitCircleOrthonormal.unitCircleInner_eq {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (m n : ℕ) :
    unitCircleInner φ (Q m) (Q n) = if m = n then 1 else 0 := hQ.2 m n
theorem IsUnitCircleOrthonormal.unitCircleNormSq_eq_one {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (n : ℕ) : unitCircleNormSq φ (Q n) = 1 := by
  simp [unitCircleNormSq_def, hQ.2 n n]
theorem IsUnitCircleOrthonormal.unitCircleNorm_eq_one {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (n : ℕ) : unitCircleNorm φ (Q n) = 1 := by
  simp [unitCircleNorm_def, hQ.unitCircleNormSq_eq_one n]

/-- A unit-circle orthonormal polynomial sequence `Q` is *canonical* (positively normalized) if
every leading coefficient `(Q n).coeff n` is real and strictly positive. -/
def IsCanonicalSzegoOPUC (φ : ℝ → ℝ) (Q : ℕ → Polynomial ℂ) : Prop :=
  IsUnitCircleOrthonormal φ Q ∧ ∀ n : ℕ, 0 < ((Q n).coeff n).re ∧ ((Q n).coeff n).im = 0
theorem isCanonicalSzegoOPUC_def (φ : ℝ → ℝ) (Q : ℕ → Polynomial ℂ) :
    IsCanonicalSzegoOPUC φ Q =
      (IsUnitCircleOrthonormal φ Q ∧
        ∀ n : ℕ, 0 < ((Q n).coeff n).re ∧ ((Q n).coeff n).im = 0) := (rfl)
@[grind =] theorem isCanonicalSzegoOPUC_iff {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ} :
    IsCanonicalSzegoOPUC φ Q ↔
      IsUnitCircleOrthonormal φ Q ∧
        ∀ n : ℕ, 0 < ((Q n).coeff n).re ∧ ((Q n).coeff n).im = 0 := Iff.rfl
theorem IsCanonicalSzegoOPUC.isUnitCircleOrthonormal {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsCanonicalSzegoOPUC φ Q) : IsUnitCircleOrthonormal φ Q := hQ.1
theorem IsCanonicalSzegoOPUC.coeff_re_pos {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsCanonicalSzegoOPUC φ Q) (n : ℕ) : 0 < ((Q n).coeff n).re := (hQ.2 n).1
theorem IsCanonicalSzegoOPUC.coeff_im_eq_zero {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsCanonicalSzegoOPUC φ Q) (n : ℕ) : ((Q n).coeff n).im = 0 := (hQ.2 n).2

/-- The degree-`n` Szegő reversed polynomial:
`P^{[n]*}(z) = ∑_{j=0}^n conj (coeff P (n - j)) z^j`. -/
def szegoReverse (n : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (n + 1), C (starRingEnd ℂ (P.coeff (n - j))) * X ^ j
theorem szegoReverse_def (n : ℕ) (P : Polynomial ℂ) :
    szegoReverse n P =
      ∑ j ∈ Finset.range (n + 1), C (starRingEnd ℂ (P.coeff (n - j))) * X ^ j := (rfl)
@[simp, grind =] theorem coeff_szegoReverse (n : ℕ) (P : Polynomial ℂ) (j : ℕ) :
    (szegoReverse n P).coeff j = if j ≤ n then starRingEnd ℂ (P.coeff (n - j)) else 0 := by
  simp [szegoReverse_def]
theorem degree_szegoReverse_le (n : ℕ) (P : Polynomial ℂ) :
    (szegoReverse n P).degree ≤ (n : WithBot ℕ) :=
  (degree_le_iff_coeff_zero _ _).mpr fun _ hm ↦ by
    simp [coeff_szegoReverse, not_le.mpr (Nat.cast_lt.mp hm)]
theorem natDegree_szegoReverse_le (n : ℕ) (P : Polynomial ℂ) : (szegoReverse n P).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_szegoReverse_le n P)
@[simp] theorem eval_szegoReverse_zero (n : ℕ) (P : Polynomial ℂ) :
    (szegoReverse n P).eval 0 = starRingEnd ℂ (P.coeff n) := by
  simp [← coeff_zero_eq_eval_zero]
theorem szegoReverse_szegoReverse {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n) :
    szegoReverse n (szegoReverse n P) = P := by
  ext j; rw [coeff_szegoReverse]; split_ifs with hj
  · rw [coeff_szegoReverse, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le n j) h),
      Nat.sub_sub_self hj, starRingEnd_self_apply]
  · exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (not_le.mp hj))).symm

/-- Unit-circle evaluation of `szegoReverse n P` at any `z` of modulus `1`. -/
theorem eval_szegoReverse_of_norm_eq_one {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (szegoReverse n P).eval z = z ^ n * starRingEnd ℂ (P.eval z) := by
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hconj : starRingEnd ℂ z = z⁻¹ :=
    mul_left_cancel₀ hz_ne (by rw [Complex.mul_conj', hz, mul_inv_cancel₀ hz_ne]; norm_num)
  rw [← coe_evalRingHom z, szegoReverse_def, map_sum]
  simp only [map_mul, coe_evalRingHom, eval_C, eval_pow, eval_X]
  rw [← Finset.sum_range_reflect (fun j ↦ starRingEnd ℂ (P.coeff (n - j)) * z ^ j) (n + 1),
    eval_eq_sum_range' (Nat.lt_succ_iff.mpr hP), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, hconj, inv_pow, show n + 1 - 1 - k = n - k by omega,
    Nat.sub_sub_self hkn]
  rw [← mul_assoc, mul_comm (z ^ n), mul_assoc,
    show z ^ n * (z ^ k)⁻¹ = z ^ (n - k) by
      rw [← zpow_natCast, ← zpow_natCast, ← div_eq_mul_inv, ← zpow_sub₀ hz_ne,
        ← Nat.cast_sub hkn, zpow_natCast]]

/-- Unit-circle parametrization identity for `szegoReverse n P`:
`P^{[n]*}(e^{2πit}) = e^{2πint} * conj (P(e^{2πit}))` when `P.natDegree ≤ n`. -/
theorem eval_szegoReverse_exp {n : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ n) (t : ℝ) :
    (szegoReverse n P).eval (Complex.exp (2 * Real.pi * Complex.I * t)) =
      Complex.exp (2 * Real.pi * Complex.I * n * t) *
        starRingEnd ℂ (P.eval (Complex.exp (2 * Real.pi * Complex.I * t))) := by
  rw [eval_szegoReverse_of_norm_eq_one hP (norm_unitCircleExp t), ← Complex.exp_natCast_mul]
  congr 2; ring

/-- The `n`-th Christoffel–Darboux reproducing kernel for a unit-circle polynomial sequence `Q`:
`K_n(z, w) = ∑_{k=0}^n Q_k(z) * conj (Q_k(w))`. -/
def szegoChristoffelDarbouxKernel (Q : ℕ → Polynomial ℂ) (n : ℕ) (z w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (Q k).eval z * starRingEnd ℂ ((Q k).eval w)
theorem szegoChristoffelDarbouxKernel_def (Q : ℕ → Polynomial ℂ) (n : ℕ) (z w : ℂ) :
    szegoChristoffelDarbouxKernel Q n z w =
      ∑ k ∈ Finset.range (n + 1), (Q k).eval z * starRingEnd ℂ ((Q k).eval w) := (rfl)
@[simp, grind =] theorem szegoChristoffelDarbouxKernel_zero (Q : ℕ → Polynomial ℂ) (z w : ℂ) :
    szegoChristoffelDarbouxKernel Q 0 z w = (Q 0).eval z * starRingEnd ℂ ((Q 0).eval w) := by
  simp [szegoChristoffelDarbouxKernel_def]
@[simp, grind =] theorem szegoChristoffelDarbouxKernel_succ (Q : ℕ → Polynomial ℂ) (n : ℕ)
    (z w : ℂ) :
    szegoChristoffelDarbouxKernel Q (n + 1) z w =
      szegoChristoffelDarbouxKernel Q n z w +
        (Q (n + 1)).eval z * starRingEnd ℂ ((Q (n + 1)).eval w) := by
  simp [szegoChristoffelDarbouxKernel_def, Finset.sum_range_succ]
theorem szegoChristoffelDarbouxKernel_conj_symm (Q : ℕ → Polynomial ℂ) (n : ℕ) (z w : ℂ) :
    starRingEnd ℂ (szegoChristoffelDarbouxKernel Q n z w) =
      szegoChristoffelDarbouxKernel Q n w z := by
  rw [szegoChristoffelDarbouxKernel_def, szegoChristoffelDarbouxKernel_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_mul, starRingEnd_self_apply, mul_comm]

/-- Phase invariance of `Polynomial.szegoChristoffelDarbouxKernel` under unimodular scaling. -/
theorem szegoChristoffelDarbouxKernel_eq_of_circle_smul {Q₁ Q₂ : ℕ → Polynomial ℂ} {n : ℕ}
    (hphase : ∀ k ≤ n, ∃ u : Circle, Q₁ k = (u : ℂ) • Q₂ k) (z w : ℂ) :
    szegoChristoffelDarbouxKernel Q₁ n z w = szegoChristoffelDarbouxKernel Q₂ n z w := by
  rw [szegoChristoffelDarbouxKernel_def, szegoChristoffelDarbouxKernel_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨u, hu⟩ := hphase k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [hu, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul, map_mul]
  have hu1 : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe]; norm_num
  linear_combination ((Q₂ k).eval z * starRingEnd ℂ ((Q₂ k).eval w)) * hu1

end Polynomial

/-! ### Positive definiteness, Gram–Schmidt existence, and unimodular phase classification -/

namespace MeasureTheory

theorem IsSzegoWeight.ae_nonneg {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t := hφ.ae_pos.mono fun _ ht ↦ ht.le

/-- Every Szegő weight is strictly positive on a subset of `[0, 1]` of positive Lebesgue measure. -/
theorem IsSzegoWeight.volume_pos_pos_Icc {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t} := by
  have hnull : volume (Set.Icc (0 : ℝ) 1 \ {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t}) = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_)
      (ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp hφ.ae_pos))
    exact fun himp ↦ ht.2 ⟨ht.1, himp ht.1⟩
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t} ∪
      (Set.Icc (0 : ℝ) 1 \ {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t}) := fun t ht ↦
    (em (0 < φ t)).elim (fun h ↦ Or.inl ⟨ht, h⟩) (fun h ↦ Or.inr ⟨ht, fun ⟨_, hp⟩ ↦ h hp⟩)
  have hmeas := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hnull, add_zero] at hmeas
  exact zero_lt_one.trans_le hmeas

end MeasureTheory

namespace Polynomial
open _root_.Polynomial

/-- **Positive definiteness of `Polynomial.unitCircleInner`.** -/
theorem unitCircleInner_self_re_pos {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t)
    (hφ_pos : 0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t})
    {P : Polynomial ℂ} (hP : P ≠ 0) : 0 < (unitCircleInner φ P P).re := by
  let g : ℝ → ℝ := fun t ↦ ‖P.eval (unitCircleExp t)‖ ^ 2 * φ t
  have hcont : Continuous fun t : ℝ ↦ ‖P.eval (unitCircleExp t)‖ ^ 2 :=
    ((P.continuous.comp continuous_unitCircleExp).norm).pow 2
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine (hφ_int.norm.const_mul M).mono'
      (hcont.aestronglyMeasurable.mul hφ_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_of_nonneg (sq_nonneg _)).symm ▸ hM t ht) (norm_nonneg _)
  rw [← unitCircleNormSq_def, unitCircleNormSq_eq_integral,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_pos_iff_support_of_nonneg_ae (hφ_nn.mono fun _ ht ↦ mul_nonneg (sq_nonneg _) ht)
      hg_int]
  have hZ_Ico_fin : ({t ∈ Set.Ico (0 : ℝ) 1 | P.eval (unitCircleExp t) = 0}).Finite :=
    Set.Finite.of_finite_image (f := unitCircleExp)
      ((P.roots.toFinset.finite_toSet).subset (Set.image_subset_iff.mpr fun t ht ↦ by
        simpa [Multiset.mem_toFinset, mem_roots hP] using ht.2))
      (unitCircleExp_injOn_Ico.mono fun _ h ↦ h.1)
  have hZ_fin : ({t ∈ Set.Icc (0 : ℝ) 1 | P.eval (unitCircleExp t) = 0}).Finite :=
    (hZ_Ico_fin.insert 1).subset fun t ⟨ht_icc, ht0⟩ ↦ by
      rcases eq_or_lt_of_le ht_icc.2 with h1 | hlt
      · rw [h1]; exact Set.mem_insert 1 _
      · exact Set.mem_insert_of_mem 1 ⟨⟨ht_icc.1, hlt⟩, ht0⟩
  have hsub : {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t} ⊆
      (Function.support g ∩ Set.Icc (0 : ℝ) 1) ∪
        {t ∈ Set.Icc (0 : ℝ) 1 | P.eval (unitCircleExp t) = 0} := fun t ⟨ht_icc, ht_pos⟩ ↦
    (em (P.eval (unitCircleExp t) = 0)).elim (fun hp0 ↦ Or.inr ⟨ht_icc, hp0⟩)
      (fun hp0 ↦ Or.inl ⟨mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp0)) ht_pos.ne',
        ht_icc⟩)
  have hmeas := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [hZ_fin.measure_zero, add_zero] at hmeas; exact hφ_pos.trans_le hmeas

theorem unitCircleNormSq_pos_of_ne_zero {φ : ℝ → ℝ} (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t)
    (hφ_pos : 0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t}) {P : Polynomial ℂ} (hP : P ≠ 0) :
    0 < unitCircleNormSq φ P := unitCircleInner_self_re_pos hφ_int hφ_nn hφ_pos hP
theorem unitCircleNorm_pos_of_ne_zero {φ : ℝ → ℝ} (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t)
    (hφ_pos : 0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t}) {P : Polynomial ℂ} (hP : P ≠ 0) :
    0 < unitCircleNorm φ P :=
  Real.sqrt_pos.mpr (unitCircleNormSq_pos_of_ne_zero hφ_int hφ_nn hφ_pos hP)
theorem eq_zero_of_unitCircleNorm_eq_zero {φ : ℝ → ℝ} (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t)
    (hφ_pos : 0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t})
    {P : Polynomial ℂ} (hnorm : unitCircleNorm φ P = 0) : P = 0 := by
  by_contra hP; exact (unitCircleNorm_pos_of_ne_zero hφ_int hφ_nn hφ_pos hP).ne' hnorm
theorem unitCircleInner_self_re_pos_of_isSzegoWeight {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ)
    {P : Polynomial ℂ} (hP : P ≠ 0) : 0 < (unitCircleInner φ P P).re :=
  unitCircleInner_self_re_pos hφ.integrableOn hφ.ae_nonneg hφ.volume_pos_pos_Icc hP

/-- Monic Gram–Schmidt orthogonal polynomials `Φ_n` on the unit circle for `φ`. -/
def monicSzegoOPUC (φ : ℝ → ℝ) (n : ℕ) : Polynomial ℂ :=
  X ^ n - ∑ k : Fin n,
    (unitCircleInner φ (monicSzegoOPUC φ k) (X ^ n) /
      (unitCircleNormSq φ (monicSzegoOPUC φ k) : ℂ)) • monicSzegoOPUC φ k
termination_by n
decreasing_by exact k.isLt

theorem monicSzegoOPUC_def (φ : ℝ → ℝ) (n : ℕ) :
    monicSzegoOPUC φ n = X ^ n - ∑ k ∈ Finset.range n,
      (unitCircleInner φ (monicSzegoOPUC φ k) (X ^ n) /
        (unitCircleNormSq φ (monicSzegoOPUC φ k) : ℂ)) • monicSzegoOPUC φ k := by
  conv_lhs => rw [monicSzegoOPUC]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (unitCircleInner φ (monicSzegoOPUC φ k) (X ^ n) /
      (unitCircleNormSq φ (monicSzegoOPUC φ k) : ℂ)) • monicSzegoOPUC φ k) n]

theorem monicSzegoOPUC_degree_and_monic (φ : ℝ → ℝ) (n : ℕ) :
    (monicSzegoOPUC φ n).degree = (n : WithBot ℕ) ∧ (monicSzegoOPUC φ n).Monic := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let S : Polynomial ℂ := ∑ k ∈ Finset.range n,
      (unitCircleInner φ (monicSzegoOPUC φ k) (X ^ n) /
        (unitCircleNormSq φ (monicSzegoOPUC φ k) : ℂ)) • monicSzegoOPUC φ k
    have hS_deg : S.degree < (n : WithBot ℕ) :=
      (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦
        (degree_smul_le _ _).trans_lt (by
          have hkn : k < n := Finset.mem_range.mp hk
          rw [(ih k hkn).1]; exact WithBot.coe_lt_coe.mpr hkn))
    have hdeg_eq : (monicSzegoOPUC φ n).degree = (n : WithBot ℕ) := by
      rw [monicSzegoOPUC_def]; change (X ^ n - S).degree = (n : WithBot ℕ)
      rw [degree_sub_eq_left_of_degree_lt (by simpa using hS_deg), degree_X_pow]
    have hmonic : (monicSzegoOPUC φ n).Monic := by
      rw [Monic, leadingCoeff, natDegree_eq_of_degree_eq_some hdeg_eq, monicSzegoOPUC_def]
      change (X ^ n - S).coeff n = 1
      rw [coeff_sub, coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        coeff_eq_zero_of_degree_lt hS_deg, sub_zero]
    exact ⟨hdeg_eq, hmonic⟩

theorem degree_monicSzegoOPUC (φ : ℝ → ℝ) (n : ℕ) :
    (monicSzegoOPUC φ n).degree = (n : WithBot ℕ) := (monicSzegoOPUC_degree_and_monic φ n).1
theorem monic_monicSzegoOPUC (φ : ℝ → ℝ) (n : ℕ) :
    (monicSzegoOPUC φ n).Monic := (monicSzegoOPUC_degree_and_monic φ n).2
theorem natDegree_monicSzegoOPUC (φ : ℝ → ℝ) (n : ℕ) : (monicSzegoOPUC φ n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_monicSzegoOPUC φ n)
theorem monicSzegoOPUC_ne_zero (φ : ℝ → ℝ) (n : ℕ) : monicSzegoOPUC φ n ≠ 0 :=
  (monic_monicSzegoOPUC φ n).ne_zero
theorem coeff_monicSzegoOPUC_self (φ : ℝ → ℝ) (n : ℕ) : (monicSzegoOPUC φ n).coeff n = 1 := by
  have h := (monic_monicSzegoOPUC φ n).coeff_natDegree; rwa [natDegree_monicSzegoOPUC] at h

/-- Mutual orthogonality of `Polynomial.monicSzegoOPUC` under `unitCircleInner φ`. -/
theorem unitCircleInner_monicSzegoOPUC_of_ne {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t)
    (hφ_pos : 0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t})
    {m n : ℕ} (hmn : m ≠ n) :
    unitCircleInner φ (monicSzegoOPUC φ m) (monicSzegoOPUC φ n) = 0 := by
  have hint_iv : IntervalIntegrable φ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hφ_int
  suffices hlt : ∀ a b : ℕ, a < b →
      unitCircleInner φ (monicSzegoOPUC φ a) (monicSzegoOPUC φ b) = 0 by
    rcases hmn.lt_or_gt with hab | hba
    · exact hlt m n hab
    · rw [← unitCircleInner_conj_symm φ (monicSzegoOPUC φ n) (monicSzegoOPUC φ m),
        hlt n m hba, map_zero]
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rw [monicSzegoOPUC_def φ b, unitCircleInner_sub_right hint_iv,
      unitCircleInner_sum_right hint_iv]
    have hdiag : (unitCircleNormSq φ (monicSzegoOPUC φ a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (unitCircleNormSq_pos_of_ne_zero hφ_int hφ_nn hφ_pos (monicSzegoOPUC_ne_zero φ a)).ne'
    have hsum_eq : ∑ k ∈ Finset.range b,
        unitCircleInner φ (monicSzegoOPUC φ a)
          ((unitCircleInner φ (monicSzegoOPUC φ k) (X ^ b) /
            (unitCircleNormSq φ (monicSzegoOPUC φ k) : ℂ)) • monicSzegoOPUC φ k) =
        unitCircleInner φ (monicSzegoOPUC φ a) (X ^ b) := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr hab)]
      · rw [unitCircleInner_smul_right, ofReal_unitCircleNormSq,
          div_mul_cancel₀ _ (by rwa [← ofReal_unitCircleNormSq])]
      · intro k hk hka
        rw [unitCircleInner_smul_right]
        rcases hka.lt_or_gt with hka_lt | hak_lt
        · rw [← unitCircleInner_conj_symm φ (monicSzegoOPUC φ k) (monicSzegoOPUC φ a),
            ih a hab k hka_lt, map_zero, mul_zero]
        · rw [ih k (Finset.mem_range.mp hk) a hak_lt, mul_zero]
    rw [hsum_eq, sub_self]

/-- The canonical (positively normalized) Gram–Schmidt orthonormal polynomial sequence
`Q_n = ‖Φ_n‖_φ⁻¹ • Φ_n` on the unit circle for `φ`. -/
def szegoOPUC (φ : ℝ → ℝ) (n : ℕ) : Polynomial ℂ :=
  ((unitCircleNorm φ (monicSzegoOPUC φ n))⁻¹ : ℂ) • monicSzegoOPUC φ n
theorem szegoOPUC_def (φ : ℝ → ℝ) (n : ℕ) :
    szegoOPUC φ n = ((unitCircleNorm φ (monicSzegoOPUC φ n))⁻¹ : ℂ) • monicSzegoOPUC φ n := (rfl)

/-- **Existence of canonical unit-circle orthonormal polynomials.** -/
theorem isCanonicalSzegoOPUC_szegoOPUC {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t)
    (hφ_pos : 0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t}) :
    IsCanonicalSzegoOPUC φ (szegoOPUC φ) := by
  refine ⟨⟨fun n ↦ ?_, fun m n ↦ ?_⟩, fun n ↦ ?_⟩
  · have hnorm_ne : (((unitCircleNorm φ (monicSzegoOPUC φ n))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero
        (unitCircleNorm_pos_of_ne_zero hφ_int hφ_nn hφ_pos (monicSzegoOPUC_ne_zero φ n)).ne')
    rw [szegoOPUC_def, ← Complex.ofReal_inv,
      degree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero hnorm_ne),
      degree_monicSzegoOPUC]
  · rw [szegoOPUC_def, szegoOPUC_def, unitCircleInner_smul_left, unitCircleInner_smul_right,
      ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.conj_ofReal]
    split_ifs with hmn
    · subst hmn
      have hpos := unitCircleNorm_pos_of_ne_zero hφ_int hφ_nn hφ_pos (monicSzegoOPUC_ne_zero φ m)
      rw [← ofReal_unitCircleNormSq, ← unitCircleNorm_sq hφ_nn, Complex.ofReal_pow,
        Complex.ofReal_inv]
      have hne : (unitCircleNorm φ (monicSzegoOPUC φ m) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp [hne]
    · rw [unitCircleInner_monicSzegoOPUC_of_ne hφ_int hφ_nn hφ_pos hmn, mul_zero, mul_zero]
  · rw [szegoOPUC_def, AddMonoidAlgebra.coeff_smul_apply, coeff_monicSzegoOPUC_self, smul_eq_mul,
      mul_one, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨inv_pos.mpr
      (unitCircleNorm_pos_of_ne_zero hφ_int hφ_nn hφ_pos (monicSzegoOPUC_ne_zero φ n)), rfl⟩
theorem isCanonicalSzegoOPUC_szegoOPUC_of_isSzegoWeight {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ) :
    IsCanonicalSzegoOPUC φ (szegoOPUC φ) :=
  isCanonicalSzegoOPUC_szegoOPUC hφ.integrableOn hφ.ae_nonneg hφ.volume_pos_pos_Icc

/-- For ANY unit-circle orthonormal polynomial sequence `Q` and `n : ℕ`, the linear span of
`{Q 0, ..., Q n}` equals `Polynomial.degreeLE ℂ n`. -/
theorem span_eq_degreeLE_of_isUnitCircleOrthonormal {φ : ℝ → ℝ} {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (n : ℕ) :
    Submodule.span ℂ (Finset.image Q (Finset.range (n + 1)) : Set (Polynomial ℂ)) =
      degreeLE ℂ n := by
  let S : Polynomial.Sequence ℂ := ⟨Q, hQ.1⟩
  have himg : (Finset.image Q (Finset.range (n + 1)) : Set (Polynomial ℂ)) = S '' Set.Iic n := by
    ext P; simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Nat.lt_succ_iff, Set.mem_Iic, S]
  rw [himg]; exact S.span_degreeLE fun i _ ↦ Ne.isUnit (leadingCoeff_ne_zero.mpr (hQ.ne_zero i))

private lemma eq_circle_smul_of_isUnitCircleOrthonormal {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    {Q₁ Q₂ : ℕ → Polynomial ℂ} (hQ₁ : IsUnitCircleOrthonormal φ Q₁)
    (hQ₂ : IsUnitCircleOrthonormal φ Q₂) (n : ℕ) :
    ∃! u : Circle, Q₁ n = (u : ℂ) • Q₂ n := by
  have hint_iv : IntervalIntegrable φ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hφ_int
  let c : ℂ := (Q₁ n).coeff n / (Q₂ n).coeff n
  have hc_eq : Q₁ n = c • Q₂ n := by
    cases n with
    | zero =>
      ext k; cases k with
      | zero => simp [c, div_mul_cancel₀ _ (hQ₂.leadingCoeff_ne_zero 0)]
      | succ k =>
        have hlt : (0 : WithBot ℕ) < (k + 1 : ℕ) := WithBot.coe_lt_coe.mpr k.succ_pos
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          coeff_eq_zero_of_degree_lt ((hQ₁.degree_eq 0).symm ▸ hlt),
          coeff_eq_zero_of_degree_lt ((hQ₂.degree_eq 0).symm ▸ hlt), mul_zero]
    | succ k =>
      let R : Polynomial ℂ := Q₁ (k + 1) - c • Q₂ (k + 1)
      have hR_deg : R.degree ≤ (k : WithBot ℕ) := (degree_le_iff_coeff_zero _ _).mpr fun m hm ↦ by
        have hkm : k + 1 ≤ m := by exact_mod_cast WithBot.coe_lt_coe.mp hm
        rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hkm with rfl | hgt
        · simp [c, div_mul_cancel₀ _ (hQ₂.leadingCoeff_ne_zero (k + 1))]
        · have hlt : (k + 1 : WithBot ℕ) < m := by exact_mod_cast hgt
          rw [coeff_eq_zero_of_degree_lt ((hQ₁.degree_eq (k + 1)).symm ▸ hlt),
            coeff_eq_zero_of_degree_lt ((hQ₂.degree_eq (k + 1)).symm ▸ hlt), mul_zero, sub_zero]
      have hR_mem : R ∈ Submodule.span ℂ
          (Finset.image Q₂ (Finset.range (k + 1)) : Set (Polynomial ℂ)) := by
        rw [span_eq_degreeLE_of_isUnitCircleOrthonormal hQ₂ k, mem_degreeLE]; exact hR_deg
      obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hR_mem
      have hQ₂_orth : ∀ j ∈ Finset.range (k + 1), unitCircleInner φ (Q₂ j) (Q₁ (k + 1)) = 0 := by
        intro j hj
        have hj_mem : Q₂ j ∈ Submodule.span ℂ
            (Finset.image Q₁ (Finset.range (k + 1)) : Set (Polynomial ℂ)) := by
          rw [span_eq_degreeLE_of_isUnitCircleOrthonormal hQ₁ k, mem_degreeLE, hQ₂.degree_eq j]
          exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hj_mem
        rw [← hf, Finset.sum_image (fun a _ b _ hab ↦ by
          have := congrArg degree hab; rw [hQ₁.degree_eq a, hQ₁.degree_eq b] at this
          exact Nat.cast_injective (WithBot.coe_injective this)),
          unitCircleInner_sum_left hint_iv]
        exact Finset.sum_eq_zero fun i hi ↦ by
          rw [unitCircleInner_smul_left, hQ₁.unitCircleInner_eq i (k + 1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hi).ne), mul_zero]
      have hg_zero : ∀ p ∈ Finset.image Q₂ (Finset.range (k + 1)), g p = 0 := by
        intro p hp; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
        have hinner_R : unitCircleInner φ (Q₂ j) R = 0 := by
          dsimp [R]
          rw [unitCircleInner_sub_right hint_iv, hQ₂_orth j hj, unitCircleInner_smul_right,
            hQ₂.unitCircleInner_eq j (k + 1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hj).ne), mul_zero, sub_zero]
        rw [← hg, unitCircleInner_sum_right hint_iv, Finset.sum_eq_single_of_mem (Q₂ j) hp]
          at hinner_R
        · simpa [hQ₂.unitCircleInner_eq j j] using hinner_R
        · intro q hq hqp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
          rw [unitCircleInner_smul_right, hQ₂.unitCircleInner_eq j i,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hqp (congrArg Q₂ h.symm))), mul_zero]
      exact sub_eq_zero.mp (show R = 0 by
        rw [← hg]; exact Finset.sum_eq_zero fun p hp ↦ by rw [hg_zero p hp, zero_smul])
  have hnorm_c : ‖c‖ = 1 := by
    have h1 : (1 : ℂ) = (‖c‖ ^ 2 : ℝ) := by
      calc (1 : ℂ) = unitCircleInner φ (Q₁ n) (Q₁ n) := by
            simpa using (hQ₁.unitCircleInner_eq n n).symm
        _ = starRingEnd ℂ c * c * unitCircleInner φ (Q₂ n) (Q₂ n) := by
            rw [hc_eq, unitCircleInner_smul_left, unitCircleInner_smul_right]; ring
        _ = (‖c‖ ^ 2 : ℝ) := by
            rw [hQ₂.unitCircleInner_eq n n, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
              mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    have hsq : ‖c‖ ^ 2 = 1 := Complex.ofReal_injective h1.symm; nlinarith [norm_nonneg c]
  exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hnorm_c⟩, hc_eq, fun u' hu' ↦
    Circle.ext (smul_left_injective ℂ (hQ₂.ne_zero n) (hu'.symm.trans hc_eq))⟩

/-- Uniqueness of canonical positively normalized unit-circle orthonormal polynomials. -/
theorem eq_of_isCanonicalSzegoOPUC {φ : ℝ → ℝ} (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    {Q₁ Q₂ : ℕ → Polynomial ℂ} (hQ₁ : IsCanonicalSzegoOPUC φ Q₁)
    (hQ₂ : IsCanonicalSzegoOPUC φ Q₂) : Q₁ = Q₂ := by
  funext n; obtain ⟨u, hu, _⟩ := eq_circle_smul_of_isUnitCircleOrthonormal hφ_int
    hQ₁.isUnitCircleOrthonormal hQ₂.isUnitCircleOrthonormal n
  have hcoeff := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) hu
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcoeff
  have hu_im : (u : ℂ).im = 0 := by
    have him := congrArg Complex.im hcoeff
    rw [hQ₁.coeff_im_eq_zero n, Complex.mul_im, hQ₂.coeff_im_eq_zero n, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right (hQ₂.coeff_re_pos n).ne'
  have hu_re : 0 < (u : ℂ).re := by
    have hre := congrArg Complex.re hcoeff
    rw [Complex.mul_re, hu_im, hQ₂.coeff_im_eq_zero n, mul_zero, sub_zero] at hre
    nlinarith [hQ₁.coeff_re_pos n, hQ₂.coeff_re_pos n]
  have hnsq : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [hu_im, mul_zero, add_zero] at hnsq
  have hu_re1 : (u : ℂ).re = 1 := by nlinarith
  rw [hu, show (u : ℂ) = 1 from Complex.ext hu_re1 hu_im, one_smul]

/-- Every canonical OPUC sequence for `φ` agrees identically with `Polynomial.szegoOPUC φ`. -/
theorem eq_szegoOPUC_of_isCanonicalSzegoOPUC {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t)
    (hφ_pos : 0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t})
    {Q : ℕ → Polynomial ℂ} (hQ : IsCanonicalSzegoOPUC φ Q) : Q = szegoOPUC φ :=
  eq_of_isCanonicalSzegoOPUC hφ_int hQ (isCanonicalSzegoOPUC_szegoOPUC hφ_int hφ_nn hφ_pos)

/-- **Unimodular phase classification** of unit-circle orthonormal polynomial sequences. -/
theorem existsUnique_circle_smul_szegoOPUC_of_isUnitCircleOrthonormal {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t)
    (hφ_pos : 0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t})
    {Q : ℕ → Polynomial ℂ} (hQ : IsUnitCircleOrthonormal φ Q) (n : ℕ) :
    ∃! u : Circle, Q n = (u : ℂ) • szegoOPUC φ n :=
  eq_circle_smul_of_isUnitCircleOrthonormal hφ_int hQ
    (isCanonicalSzegoOPUC_szegoOPUC hφ_int hφ_nn hφ_pos).isUnitCircleOrthonormal n

/-- Phase invariance of `szegoChristoffelDarbouxKernel` relative to `Polynomial.szegoOPUC φ`. -/
theorem szegoChristoffelDarbouxKernel_eq_szegoOPUC {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Icc (0 : ℝ) 1))
    (hφ_nn : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ φ t)
    (hφ_pos : 0 < volume {t ∈ Set.Icc (0 : ℝ) 1 | 0 < φ t})
    {Q : ℕ → Polynomial ℂ} (hQ : IsUnitCircleOrthonormal φ Q) (n : ℕ) (z w : ℂ) :
    szegoChristoffelDarbouxKernel Q n z w = szegoChristoffelDarbouxKernel (szegoOPUC φ) n z w :=
  szegoChristoffelDarbouxKernel_eq_of_circle_smul (fun k _ ↦ by
    obtain ⟨u, hu, _⟩ :=
      existsUnique_circle_smul_szegoOPUC_of_isUnitCircleOrthonormal hφ_int hφ_nn hφ_pos hQ k
    exact ⟨u, hu⟩) z w

/-- Benchmark check: for `φ ≡ 1`, `szegoOPUC (fun _ ↦ 1) n = X ^ n`. -/
theorem szegoOPUC_one (n : ℕ) : szegoOPUC (fun _ ↦ (1 : ℝ)) n = X ^ n := by
  have hinner_zero : ∀ k m : ℕ, k < m →
      unitCircleInner (fun _ ↦ (1 : ℝ)) (X ^ k) (X ^ m) = 0 := fun k m hkm ↦ by
    rw [unitCircleInner_def]
    have hfun (t : ℝ) :
        starRingEnd ℂ ((X ^ k : Polynomial ℂ).eval (Complex.exp (2 * Real.pi * Complex.I * t))) *
          (X ^ m : Polynomial ℂ).eval (Complex.exp (2 * Real.pi * Complex.I * t)) *
          ((1 : ℝ) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℕ) : ℂ) * t) := by
      change starRingEnd ℂ ((X ^ k : Polynomial ℂ).eval (unitCircleExp t)) *
        (X ^ m : Polynomial ℂ).eval (unitCircleExp t) * ((1 : ℝ) : ℂ) = _
      simp only [eval_pow, eval_X, Complex.ofReal_one, mul_one]
      have hconj : starRingEnd ℂ (unitCircleExp t) =
          Complex.exp (-2 * Real.pi * Complex.I * t) := by
        rw [unitCircleExp_eq_ofReal_mul_I, ← Complex.exp_conj]
        congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [map_pow, hconj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
        Nat.cast_sub hkm.le]
      congr 1; ring
    rw [intervalIntegral.integral_congr fun t _ ↦ hfun t]
    have hc_ne : (2 * Real.pi * Complex.I * ((m - k : ℕ) : ℂ)) ≠ 0 := by
      have hsub : m - k ≠ 0 := by omega
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hsub]
    rw [integral_exp_mul_complex hc_ne, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
      mul_zero, Complex.exp_zero,
      show 2 * (Real.pi : ℂ) * Complex.I * ((m - k : ℕ) : ℂ) =
        (((m - k : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
  have hmonic : ∀ m : ℕ, monicSzegoOPUC (fun _ ↦ (1 : ℝ)) m = X ^ m := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rw [monicSzegoOPUC_def]
      have hzero : ∑ k ∈ Finset.range m,
          (unitCircleInner (fun _ ↦ (1 : ℝ)) (monicSzegoOPUC (fun _ ↦ (1 : ℝ)) k) (X ^ m) /
            (unitCircleNormSq (fun _ ↦ (1 : ℝ))
              (monicSzegoOPUC (fun _ ↦ (1 : ℝ)) k) : ℂ)) •
            monicSzegoOPUC (fun _ ↦ (1 : ℝ)) k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkm : k < m := Finset.mem_range.mp hk
          rw [ih k hkm, hinner_zero k m hkm, zero_div, zero_smul]
      rw [hzero, sub_zero]
  have hnorm : unitCircleNorm (fun _ ↦ (1 : ℝ)) (X ^ n) = 1 := by
    rw [unitCircleNorm_def, unitCircleNormSq_eq_integral,
      intervalIntegral.integral_congr fun _ _ ↦ by
        change ‖(X ^ n : Polynomial ℂ).eval (unitCircleExp _)‖ ^ 2 * 1 = 1
        simp [norm_unitCircleExp],
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, Real.sqrt_one]
  simp [szegoOPUC_def, hmonic n, hnorm]

/-- Negative witness: the identically zero weight admits no unit-circle orthonormal sequence. -/
theorem not_isUnitCircleOrthonormal_zero (Q : ℕ → Polynomial ℂ) :
    ¬ IsUnitCircleOrthonormal (fun _ ↦ (0 : ℝ)) Q := fun hQ ↦ by
  have h0 := hQ.unitCircleInner_eq 0 0
  simp [unitCircleInner_def] at h0

/-! ### Hardy-space polynomial realization, Szegő's kernel theorem, and weighted Hardy RKHS -/

private lemma fourier_natCast_toC (n : ℕ) (s : UnitAddCircle) :
    AddCircle.fourier (T := 1) (n : ℤ) s = toC s ^ n := by
  rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

/-- Embeds `P ∈ ℂ[z]` into `TauCeti.HardySpace` via `P(S) f_φ = ∑_j (P.coeff j) • S^j f_φ`. -/
def polyHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) :
    Polynomial ℂ →ₗ[ℂ] HardySpace where
  toFun P := P.sum fun j c ↦ c • (hardyShift ^ j) (MeasureTheory.szegoHardy φ hφ)
  map_add' P Q := Polynomial.sum_add_index _ _ _ (fun _ ↦ zero_smul ℂ _)
    (fun _ a b ↦ add_smul a b _)
  map_smul' c P := by
    change (c • P).sum (fun j a ↦ a • (hardyShift ^ j) (MeasureTheory.szegoHardy φ hφ)) = _
    rw [Polynomial.sum_smul_index P c
      (fun j a ↦ a • (hardyShift ^ j) (MeasureTheory.szegoHardy φ hφ))
      (fun _ ↦ zero_smul ℂ _), Polynomial.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [RingHom.id_apply, smul_smul]

theorem polyHardy_def (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) (P : Polynomial ℂ) :
    polyHardy φ hφ P =
      P.sum fun j c ↦ c • (hardyShift ^ j) (MeasureTheory.szegoHardy φ hφ) := (rfl)

@[simp] theorem polyHardy_X_pow (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) (n : ℕ) :
    polyHardy φ hφ (Polynomial.X ^ n) = (hardyShift ^ n) (MeasureTheory.szegoHardy φ hφ) := by
  rw [polyHardy_def, Polynomial.X_pow_eq_monomial]
  exact (Polynomial.sum_monomial_index (1 : ℂ)
    (fun j c ↦ c • (hardyShift ^ j) (MeasureTheory.szegoHardy φ hφ)) (zero_smul ℂ _)).trans
    (one_smul _ _)

/-- Holomorphic disc extension of `polyHardy φ hφ P` on `B(0, 1)`. -/
theorem diskFunction_polyHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ)
    (P : Polynomial ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (polyHardy φ hφ P).diskFunction z = P.eval z * Complex.szegoOuter φ z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlin : ∀ (s : Finset ℕ) (g : ℕ → ℂ),
      (∑ j ∈ s, g j • (hardyShift ^ j) (MeasureTheory.szegoHardy φ hφ)).diskFunction z =
        ∑ j ∈ s, g j * z ^ j * Complex.szegoOuter φ z := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hz1, ih,
        HardySpace.diskFunction_smul, diskFunction_hardyShift_pow a _ hz1,
        MeasureTheory.diskFunction_szegoHardy φ hφ hz, Finset.sum_insert ha]; ring
  change
    (∑ j ∈ P.support, P.coeff j • (hardyShift ^ j) (MeasureTheory.szegoHardy φ hφ)).diskFunction
      z = _
  rw [hlin, ← Finset.sum_mul, Polynomial.eval_eq_sum]; rfl

private lemma coe_polyHardy_ae (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ)
    (P : Polynomial ℂ) :
    ((polyHardy φ hφ P : HardySpace) : L2T) =ᵐ[μT] fun s : UnitAddCircle ↦
      P.eval (toC s) * (MeasureTheory.szegoHardy φ hφ : L2T) s := by
  have hpow (j : ℕ) :
      (((hardyShift ^ j) (MeasureTheory.szegoHardy φ hφ) : HardySpace) : L2T) =ᵐ[μT]
      fun s : UnitAddCircle ↦ toC s ^ j * (MeasureTheory.szegoHardy φ hφ : L2T) s := by
    rw [hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply]
    filter_upwards [coeFn_fourierLp_smul (j : ℤ) (MeasureTheory.szegoHardy φ hφ : L2T)] with s hs
    rw [hs, fourier_natCast_toC]
  have hfin : ∀ s : Finset ℕ,
      (((∑ j ∈ s, P.coeff j • (hardyShift ^ j)
          (MeasureTheory.szegoHardy φ hφ) : HardySpace) : L2T)) =ᵐ[μT]
        fun u : UnitAddCircle ↦
          ∑ j ∈ s, P.coeff j * toC u ^ j * (MeasureTheory.szegoHardy φ hφ : L2T) u := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Submodule.coe_zero]; exact Lp.coeFn_zero ℂ 2 μT
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add
          ((P.coeff a • (hardyShift ^ a) (MeasureTheory.szegoHardy φ hφ) : HardySpace) : L2T)
          ((∑ j ∈ s, P.coeff j • (hardyShift ^ j)
            (MeasureTheory.szegoHardy φ hφ) : HardySpace) : L2T),
        Lp.coeFn_smul (P.coeff a)
          (((hardyShift ^ a) (MeasureTheory.szegoHardy φ hφ) : HardySpace) : L2T),
        hpow a, ih] with u hadd hsmul ha_u ih_u
      rw [Submodule.coe_add, hadd, Pi.add_apply, Submodule.coe_smul, hsmul, Pi.smul_apply,
        smul_eq_mul, ha_u, ih_u, Finset.sum_insert ha, mul_assoc]
  filter_upwards [hfin P.support] with u hu
  rw [polyHardy_def, Polynomial.sum, hu, ← Finset.sum_mul, Polynomial.eval_eq_sum]; rfl

/-- `Polynomial.polyHardy φ hφ` preserves `Polynomial.unitCircleInner φ`. -/
theorem inner_polyHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) (P R : Polynomial ℂ) :
    ⟪polyHardy φ hφ P, polyHardy φ hφ R⟫_ℂ = Polynomial.unitCircleInner φ P R := by
  have hL2 : ⟪polyHardy φ hφ P, polyHardy φ hφ R⟫_ℂ =
      ∫ s : UnitAddCircle,
        inner ℂ ((polyHardy φ hφ P : L2T) s) ((polyHardy φ hφ R : L2T) s) ∂μT := by
    rw [← hardySubmodule.subtypeₗᵢ.inner_map_map, L2.inner_def]; rfl
  have hint_eq : ∫ s : UnitAddCircle,
      inner ℂ ((polyHardy φ hφ P : L2T) s) ((polyHardy φ hφ R : L2T) s) ∂μT =
      ∫ s : UnitAddCircle, starRingEnd ℂ (P.eval (toC s)) *
        R.eval (toC s) * (φ (AddCircle.equivIoc 1 0 s) : ℂ) ∂μT := by
    refine integral_congr_ae ?_
    filter_upwards [coe_polyHardy_ae φ hφ P, coe_polyHardy_ae φ hφ R,
      MeasureTheory.ae_norm_szegoHardy_sq hφ] with s hPs hRs hmod
    rw [RCLike.inner_apply, hPs, hRs, map_mul]
    calc (R.eval (toC s) * (MeasureTheory.szegoHardy φ hφ : L2T) s) *
          (starRingEnd ℂ (P.eval (toC s)) *
            starRingEnd ℂ ((MeasureTheory.szegoHardy φ hφ : L2T) s))
        = starRingEnd ℂ (P.eval (toC s)) * R.eval (toC s) *
            ((MeasureTheory.szegoHardy φ hφ : L2T) s *
              starRingEnd ℂ ((MeasureTheory.szegoHardy φ hφ : L2T) s)) := by ring
      _ = _ := by rw [Complex.mul_conj', ← Complex.ofReal_pow, hmod]
  rw [hL2, hint_eq, ← haar_vol]
  have hint1 := (AddCircle.intervalIntegral_preimage 1 0 fun s : UnitAddCircle ↦
    starRingEnd ℂ (P.eval (toC s)) * R.eval (toC s) * (φ (AddCircle.equivIoc 1 0 s) : ℂ)).symm
  rw [hint1, Polynomial.unitCircleInner_def]
  refine (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)).trans
    (by rw [zero_add])
  rw [Set.uIoc_of_le (by linarith)] at ht; rw [AddCircle.equivIoc_coe_eq ht, toC_coe]

theorem norm_polyHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) (P : Polynomial ℂ) :
    ‖polyHardy φ hφ P‖ = Polynomial.unitCircleNorm φ P := by
  rw [Polynomial.unitCircleNorm_def, Polynomial.unitCircleNormSq_def,
    ← inner_polyHardy φ hφ P P, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- Fourier coordinates of `polyHardy φ hφ P` in `TauCeti.hardyBasis`. -/
theorem hardyBasis_repr_polyHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ)
    (P : Polynomial ℂ) (m : ℕ) :
    hardyBasis.repr (polyHardy φ hφ P) m =
      ∑ r ∈ Finset.range (m + 1), P.coeff r * Complex.szegoCoeff φ (m - r) := by
  have hpow (r : ℕ) : hardyBasis.repr ((hardyShift ^ r) (MeasureTheory.szegoHardy φ hφ)) m =
      if r ≤ m then Complex.szegoCoeff φ (m - r) else 0 := by
    rw [hardyBasis_repr, hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply,
      fourierCoeff_fourierLp_smul]
    split_ifs with hrm
    · rw [show ((m : ℤ) - (r : ℤ)) = ((m - r : ℕ) : ℤ) by omega,
        MeasureTheory.fourierCoeff_szegoHardy_nat]
    · exact (MeasureTheory.szegoHardy φ hφ).fourierCoeff_eq_zero (by omega)
  have hP_eq : polyHardy φ hφ P =
      ∑ r ∈ Finset.range (max P.natDegree m + 1),
        P.coeff r • (hardyShift ^ r) (MeasureTheory.szegoHardy φ hφ) := by
    have hsub : P.support ⊆ Finset.range (max P.natDegree m + 1) := fun r hr ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Polynomial.le_natDegree_of_mem_supp _ hr).trans (le_max_left _ _)))
    change ∑ r ∈ P.support, P.coeff r • (hardyShift ^ r) (MeasureTheory.szegoHardy φ hφ) = _
    exact Finset.sum_subset hsub fun r _ hr ↦ by rw [Polynomial.notMem_support_iff.mp hr, zero_smul]
  rw [hP_eq, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hpow]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right P.natDegree m)))]
  · exact Finset.sum_congr rfl fun r hr ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h]
  · intro r _ hr_not
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hr_not,
      mul_zero]

/-- Recovery of `P.coeff j` from `hardyBasis.repr (polyHardy φ hφ P)` via Cauchy convolution. -/
theorem coeff_eq_sum_invSzegoCoeff_mul_hardyBasis_repr (φ : ℝ → ℝ)
    (hφ : MeasureTheory.IsSzegoWeight φ) (P : Polynomial ℂ) (j : ℕ) :
    P.coeff j = ∑ m ∈ Finset.range (j + 1),
      Complex.invSzegoCoeff φ (j - m) * hardyBasis.repr (polyHardy φ hφ P) m := by
  have hrep (m : ℕ) (hm : m ∈ Finset.range (j + 1)) :
      Complex.invSzegoCoeff φ (j - m) * hardyBasis.repr (polyHardy φ hφ P) m =
        ∑ r ∈ Finset.range (j + 1), if r ≤ m then
          Complex.invSzegoCoeff φ (j - m) * (P.coeff r * Complex.szegoCoeff φ (m - r)) else 0 := by
    rw [hardyBasis_repr_polyHardy, Finset.mul_sum, ← Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))]
    · exact Finset.sum_congr rfl fun r hr ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h]
    · intro r _ hr_not
      exact ite_eq_right_iff.mpr fun hle ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hr_not
  rw [Finset.sum_congr rfl hrep, Finset.sum_comm]
  have hinner (r : ℕ) (hr : r ∈ Finset.range (j + 1)) :
      (∑ m ∈ Finset.range (j + 1), if r ≤ m then
          Complex.invSzegoCoeff φ (j - m) * (P.coeff r * Complex.szegoCoeff φ (m - r)) else 0) =
        P.coeff r * (if j - r = 0 then 1 else 0) := by
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Complex.sum_range_szegoCoeff_mul_invSzegoCoeff hφ.integrableOn_log (j - r),
      Finset.mul_sum, ← Finset.sum_filter,
      show (Finset.range (j + 1)).filter (fun m ↦ r ≤ m) = Finset.Ico r (j + 1) by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1; omega) fun l _ ↦ ?_
    rw [show r + l - r = l by omega, show j - (r + l) = j - r - l by omega]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single j]
  · simp
  · intro r hr hrj; rw [ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hr; omega), mul_zero]
  · intro hj_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj_not

/-- Any unit-circle orthonormal polynomial sequence `Q` induces a `HilbertBasis` of `HardySpace`. -/
def hardyBasisOfIsUnitCircleOrthonormal (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ)
    {Q : ℕ → Polynomial ℂ} (hQ : Polynomial.IsUnitCircleOrthonormal φ Q) :
    HilbertBasis ℕ ℂ HardySpace :=
  HilbertBasis.mk (v := fun n ↦ polyHardy φ hφ (Q n))
    (by
      rw [orthonormal_iff_ite]
      exact fun m n ↦ by rw [inner_polyHardy, hQ.unitCircleInner_eq m n])
    (by
      rw [top_le_iff]; refine le_antisymm le_top ?_
      rw [← (isOuterHardy_iff.mp (MeasureTheory.isOuterHardy_szegoHardy hφ)).2]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨k, rfl⟩
      dsimp only; rw [← polyHardy_X_pow φ hφ k]
      have hxk : (Polynomial.X : Polynomial ℂ) ^ k ∈ Polynomial.degreeLE ℂ k := by
        rw [Polynomial.mem_degreeLE, Polynomial.degree_X_pow]
      rw [← Polynomial.span_eq_degreeLE_of_isUnitCircleOrthonormal hQ k,
        Submodule.mem_span_finset] at hxk
      obtain ⟨c, _, hc⟩ := hxk
      rw [← hc, map_sum]
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

@[simp] theorem hardyBasisOfIsUnitCircleOrthonormal_apply (φ : ℝ → ℝ)
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : Polynomial.IsUnitCircleOrthonormal φ Q) (n : ℕ) :
    hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ n = polyHardy φ hφ (Q n) :=
  congrFun (HilbertBasis.coe_mk _ _) n

private lemma summable_norm_inner_mul_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E) (x y : E) :
    Summable fun n : ℕ ↦ ‖⟪x, b n⟫_ℂ * ⟪b n, y⟫_ℂ‖ := by
  have hx : Summable fun n : ℕ ↦ ‖b.repr x n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (b.repr x)).summable (by norm_num)
  have hy : Summable fun n : ℕ ↦ ‖b.repr y n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (b.repr y)).summable (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ((hx.add hy).div_const 2)
  have h1 : ‖⟪x, b n⟫_ℂ‖ = ‖b.repr x n‖ := by
    rw [b.repr_apply_apply, ← inner_conj_symm, Complex.norm_conj]
  have h2 : ‖⟪b n, y⟫_ℂ‖ = ‖b.repr y n‖ := by rw [b.repr_apply_apply]
  rw [norm_mul, h1, h2]; nlinarith [sq_nonneg (‖b.repr x n‖ - ‖b.repr y n‖)]

private lemma invSzegoOuter_mul_hardyKernel_eval {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    (Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w)) *
      (⟪TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩,
          hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ n⟫_ℂ *
        ⟪hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ n,
          TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩⟫_ℂ) =
      (Q n).eval z * starRingEnd ℂ ((Q n).eval w) := by
  have hkz : ⟪TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩,
      hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ n⟫_ℂ =
      (Q n).eval z * Complex.szegoOuter φ z := by
    rw [TauCeti.HardySpace.inner_reproducingKernel,
      hardyBasisOfIsUnitCircleOrthonormal_apply, diskFunction_polyHardy φ hφ _ hz]
  have hkw : ⟪hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ n,
      TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩⟫_ℂ =
      starRingEnd ℂ ((Q n).eval w * Complex.szegoOuter φ w) := by
    rw [← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel,
      hardyBasisOfIsUnitCircleOrthonormal_apply, diskFunction_polyHardy φ hφ _ hw]
  have h2 : starRingEnd ℂ (Complex.szegoOuter φ w) *
      starRingEnd ℂ (Complex.invSzegoOuter φ w) = 1 := by
    rw [← map_mul, Complex.szegoOuter_mul_invSzegoOuter, map_one]
  rw [hkz, hkw, map_mul]
  calc Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w) *
        ((Q n).eval z * Complex.szegoOuter φ z *
          (starRingEnd ℂ ((Q n).eval w) * starRingEnd ℂ (Complex.szegoOuter φ w)))
      = (Q n).eval z * starRingEnd ℂ ((Q n).eval w) *
          (Complex.szegoOuter φ z * Complex.invSzegoOuter φ z) *
          (starRingEnd ℂ (Complex.szegoOuter φ w) *
            starRingEnd ℂ (Complex.invSzegoOuter φ w)) := by ring
    _ = (Q n).eval z * starRingEnd ℂ ((Q n).eval w) := by
        rw [Complex.szegoOuter_mul_invSzegoOuter, h2, mul_one, mul_one]

/-- Absolute convergence in **Szegő's Reproducing-Kernel Theorem** on `B(0, 1) × B(0, 1)`. -/
theorem summable_norm_eval_mul_conj_eval_of_isUnitCircleOrthonormal {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ ‖(Q n).eval z * starRingEnd ℂ ((Q n).eval w)‖ := by
  have hsum := (summable_norm_inner_mul_inner
    (hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ)
    (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩)
    (TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩)).mul_left
    ‖Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w)‖
  exact hsum.congr fun n ↦ by
    rw [← norm_mul, invSzegoOuter_mul_hardyKernel_eval hφ hQ hz hw n]

/-- **Szegő's Reproducing-Kernel Theorem on the Unit Disc.** -/
theorem hasSum_eval_mul_conj_eval_of_isUnitCircleOrthonormal {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (Q n).eval z * starRingEnd ℂ ((Q n).eval w))
      ((Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w)) /
        (1 - z * starRingEnd ℂ w)) := by
  let b := hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ
  have hparseval : HasSum (fun n : ℕ ↦
      ⟪TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩, b n⟫_ℂ *
        ⟪b n, TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩⟫_ℂ) ((1 - z * starRingEnd ℂ w)⁻¹) := by
    have h := b.hasSum_inner_mul_inner (TauCeti.HardySpace.reproducingKernel ⟨z, hz⟩)
      (TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩)
    rwa [TauCeti.HardySpace.inner_reproducingKernel,
      TauCeti.HardySpace.diskFunction_reproducingKernel ⟨w, hw⟩ (mem_ball_zero_iff.mp hz),
      mul_comm (starRingEnd ℂ w) z] at h
  have hmul := hparseval.mul_left
    (Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w))
  rw [← div_eq_mul_inv] at hmul
  exact hmul.congr_fun fun n ↦ by
    dsimp only [b]; exact (invSzegoOuter_mul_hardyKernel_eval hφ hQ hz hw n).symm

/-- Diagonal specialization of Szegő's kernel theorem on `B(0, 1)`. -/
theorem hasSum_norm_eval_sq_of_isUnitCircleOrthonormal {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ‖(Q n).eval z‖ ^ 2)
      (‖Complex.invSzegoOuter φ z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have h := (hasSum_eval_mul_conj_eval_of_isUnitCircleOrthonormal hφ hQ hz hz).mapL Complex.reCLM
  refine h.congr_fun (fun n ↦ by
    rw [Complex.reCLM_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re])
    |>.trans_eq ?_
  rw [Complex.reCLM_apply, Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    Complex.ofReal_re]

/-- Origin specialization of Szegő's kernel theorem: `∑_{n=0}^∞ ‖Q_n(0)‖^2 = ‖ψ_φ(0)‖^2`. -/
theorem hasSum_norm_eval_zero_sq_of_isUnitCircleOrthonormal {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) :
    HasSum (fun n : ℕ ↦ ‖(Q n).eval 0‖ ^ 2) (‖Complex.invSzegoOuter φ 0‖ ^ 2) := by
  simpa using hasSum_norm_eval_sq_of_isUnitCircleOrthonormal hφ hQ (mem_ball_self zero_lt_one)

theorem tsum_norm_eval_zero_sq_of_isUnitCircleOrthonormal {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) :
    ∑' n : ℕ, ‖(Q n).eval 0‖ ^ 2 = Real.exp (-∫ t in (0 : ℝ)..1, Real.log (φ t)) := by
  rw [(hasSum_norm_eval_zero_sq_of_isUnitCircleOrthonormal hφ hQ).tsum_eq,
    Complex.norm_invSzegoOuter_zero_sq]

private lemma coeff_mul_conj_coeff_eq_double_sum {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (j k n : ℕ) :
    (Q n).coeff j * starRingEnd ℂ ((Q n).coeff k) =
      ∑ m ∈ Finset.range (j + 1), ∑ m' ∈ Finset.range (k + 1),
        (Complex.invSzegoCoeff φ (j - m) * starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m'))) *
          (TauCeti.hardyBasis.repr (hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ n) m *
            starRingEnd ℂ (TauCeti.hardyBasis.repr
              (hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ n) m')) := by
  let b := hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ
  have hcj : (Q n).coeff j = ∑ m ∈ Finset.range (j + 1),
      Complex.invSzegoCoeff φ (j - m) * TauCeti.hardyBasis.repr (b n) m := by
    simpa [b] using coeff_eq_sum_invSzegoCoeff_mul_hardyBasis_repr φ hφ (Q n) j
  have hck : starRingEnd ℂ ((Q n).coeff k) = ∑ m' ∈ Finset.range (k + 1),
      starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m')) *
        starRingEnd ℂ (TauCeti.hardyBasis.repr (b n) m') := by
    simpa [b, map_sum, map_mul] using
      congrArg (starRingEnd ℂ) (coeff_eq_sum_invSzegoCoeff_mul_hardyBasis_repr φ hφ (Q n) k)
  rw [hcj, hck, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m' _ ↦ by ring

/-- Absolute summability of `∑_n ‖([z^j] Q_n) conj([z^k] Q_n)‖`. -/
theorem summable_norm_coeff_mul_conj_coeff_of_isUnitCircleOrthonormal {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (j k : ℕ) :
    Summable fun n : ℕ ↦ ‖(Q n).coeff j * starRingEnd ℂ ((Q n).coeff k)‖ := by
  let b := hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ
  have hsum_mm' (m m' : ℕ) : Summable fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr (b n) m *
      starRingEnd ℂ (TauCeti.hardyBasis.repr (b n) m')‖ :=
    (summable_norm_inner_mul_inner b (TauCeti.hardyBasis m)
      (TauCeti.hardyBasis m')).congr fun n ↦ by
        rw [TauCeti.hardyBasis.repr_apply_apply, TauCeti.hardyBasis.repr_apply_apply,
          ← inner_conj_symm (b n)]
  have hsum_bd := summable_sum fun m (_ : m ∈ Finset.range (j + 1)) ↦
    summable_sum fun m' (_ : m' ∈ Finset.range (k + 1)) ↦ (hsum_mm' m m').mul_left
      ‖Complex.invSzegoCoeff φ (j - m) * starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m'))‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_bd
  rw [coeff_mul_conj_coeff_eq_double_sum hφ hQ j k n]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' _ ↦ by rw [norm_mul]))

/-- **Coefficient extraction bridge** for Szegő's kernel theorem. -/
theorem hasSum_coeff_mul_conj_coeff_of_isUnitCircleOrthonormal {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : IsUnitCircleOrthonormal φ Q) (j k : ℕ) :
    HasSum (fun n : ℕ ↦ (Q n).coeff j * starRingEnd ℂ ((Q n).coeff k))
      (∑ m ∈ Finset.range (min j k + 1),
        Complex.invSzegoCoeff φ (j - m) * starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m))) := by
  let b := hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ
  have hparseval (m m' : ℕ) : HasSum (fun n : ℕ ↦ TauCeti.hardyBasis.repr (b n) m *
      starRingEnd ℂ (TauCeti.hardyBasis.repr (b n) m')) (if m = m' then (1 : ℂ) else 0) := by
    have h := b.hasSum_inner_mul_inner (TauCeti.hardyBasis m) (TauCeti.hardyBasis m')
    rw [orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal m m'] at h
    exact h.congr_fun fun n ↦ by
      rw [TauCeti.hardyBasis.repr_apply_apply, TauCeti.hardyBasis.repr_apply_apply,
        ← inner_conj_symm (b n)]
  have hdouble := hasSum_sum fun m (_ : m ∈ Finset.range (j + 1)) ↦
    hasSum_sum fun m' (_ : m' ∈ Finset.range (k + 1)) ↦ (hparseval m m').mul_left
      (Complex.invSzegoCoeff φ (j - m) * starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m')))
  refine hdouble.congr_fun (fun n ↦ by
      dsimp only [b]; exact coeff_mul_conj_coeff_eq_double_sum hφ hQ j k n)
    |>.trans_eq ?_
  have hinner (m : ℕ) :
      (∑ m' ∈ Finset.range (k + 1),
        (Complex.invSzegoCoeff φ (j - m) * starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m'))) *
          (if m = m' then (1 : ℂ) else 0)) =
        if m < k + 1 then Complex.invSzegoCoeff φ (j - m) *
          starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m)) else 0 := by
    split_ifs with hmk
    · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hmk)]
      · simp
      · intro m' _ hm'm; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hm'm), mul_zero]
    · exact Finset.sum_eq_zero fun m' hm' ↦ by
        have hne : m ≠ m' := fun h ↦ hmk (h ▸ Finset.mem_range.mp hm')
        simp [hne]
  simp_rw [hinner]; congr 1; rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega

end Polynomial

/-! ### Weighted Hardy Reproducing-Kernel Hilbert Space `SzegoToeplitz.WeightedHardySpace` -/

namespace SzegoToeplitz

/-- The weighted Hardy reproducing-kernel Hilbert space
`ℋ_φ = {F : B(0, 1) → ℂ | ∃ h ∈ H²(𝕋), ∀ z ∈ B(0, 1), F z = ψ_φ(z) F_h(z)}`. -/
@[expose] def WeightedHardySpace (φ : ℝ → ℝ) : Type :=
  {F : Metric.ball (0 : ℂ) 1 → ℂ //
    ∃ h : HardySpace, ∀ z : Metric.ball (0 : ℂ) 1,
      F z = Complex.invSzegoOuter φ z * h.diskFunction z}

namespace WeightedHardySpace

@[ext] theorem ext {φ : ℝ → ℝ} {F G : WeightedHardySpace φ}
    (h : ∀ z : Metric.ball (0 : ℂ) 1, F.val z = G.val z) : F = G := Subtype.ext (funext h)

/-- Uniqueness of the representing boundary Hardy vector `h ∈ TauCeti.HardySpace`. -/
theorem existsUnique_hardySpace (φ : ℝ → ℝ) (F : WeightedHardySpace φ) :
    ∃! h : HardySpace, ∀ z : Metric.ball (0 : ℂ) 1,
      F.val z = Complex.invSzegoOuter φ z * h.diskFunction z := by
  obtain ⟨h, hh⟩ := F.property
  refine ⟨h, hh, fun h' hh' ↦ ?_⟩
  rw [← sub_eq_zero]
  refine (HardySpace.eqOn_diskFunction_zero_iff (h' - h)).mp fun z hz ↦ ?_
  have hcancel : h'.diskFunction z = h.diskFunction z :=
    mul_left_cancel₀ (Complex.invSzegoOuter_ne_zero φ z) ((hh' ⟨z, hz⟩).symm.trans (hh ⟨z, hz⟩))
  rw [sub_eq_add_neg, ← neg_one_smul ℂ h, HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hz),
    HardySpace.diskFunction_smul, hcancel]; simp

end WeightedHardySpace
/-- The unique boundary Hardy representative `h ∈ HardySpace` for `F : WeightedHardySpace φ`. -/
@[expose] def weightedHardySymmFun (φ : ℝ → ℝ) (F : WeightedHardySpace φ) : HardySpace :=
  Classical.choose (WeightedHardySpace.existsUnique_hardySpace φ F)

theorem weightedHardySymmFun_spec (φ : ℝ → ℝ) (F : WeightedHardySpace φ)
    (z : Metric.ball (0 : ℂ) 1) :
    F.val z = Complex.invSzegoOuter φ z * (weightedHardySymmFun φ F).diskFunction z :=
  (Classical.choose_spec (WeightedHardySpace.existsUnique_hardySpace φ F)).1 z

theorem weightedHardySymmFun_unique {φ : ℝ → ℝ} {F : WeightedHardySpace φ} {h : HardySpace}
    (hh : ∀ z : Metric.ball (0 : ℂ) 1, F.val z = Complex.invSzegoOuter φ z * h.diskFunction z) :
    weightedHardySymmFun φ F = h :=
  ((Classical.choose_spec (WeightedHardySpace.existsUnique_hardySpace φ F)).2 h hh).symm

instance (φ : ℝ → ℝ) : NormedAddCommGroup (WeightedHardySpace φ) :=
  let addGrp : AddCommGroup (WeightedHardySpace φ) :=
    { zero := ⟨0, 0, fun z ↦ by simp⟩
      add := fun F G ↦ ⟨F.val + G.val, let ⟨h₁, hh₁⟩ := F.property; let ⟨h₂, hh₂⟩ := G.property
        ⟨h₁ + h₂, fun z ↦ by
          rw [Pi.add_apply, hh₁ z, hh₂ z,
            HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp z.property), mul_add]⟩⟩
      neg := fun F ↦ ⟨-F.val, let ⟨h, hh⟩ := F.property
        ⟨-h, fun z ↦ by
          rw [Pi.neg_apply, hh z, HardySpace.diskFunction_neg, mul_neg]⟩⟩
      sub := fun F G ↦ ⟨F.val - G.val, let ⟨h₁, hh₁⟩ := F.property; let ⟨h₂, hh₂⟩ := G.property
        ⟨h₁ - h₂, fun z ↦ by
          rw [Pi.sub_apply, hh₁ z, hh₂ z,
            HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp z.property), mul_sub]⟩⟩
      nsmul := fun n F ↦ ⟨n • F.val, let ⟨h, hh⟩ := F.property
        ⟨(n : ℂ) • h, fun z ↦ by
          rw [Pi.smul_apply, nsmul_eq_mul, hh z, HardySpace.diskFunction_smul]; ring⟩⟩
      nsmul_zero := fun F ↦ WeightedHardySpace.ext fun z ↦ zero_nsmul (F.val z)
      nsmul_succ := fun n F ↦ WeightedHardySpace.ext fun z ↦ succ_nsmul (F.val z) n
      zsmul := fun k F ↦ ⟨k • F.val, let ⟨h, hh⟩ := F.property
        ⟨(k : ℂ) • h, fun z ↦ by
          rw [Pi.smul_apply, zsmul_eq_mul, hh z, HardySpace.diskFunction_smul]; ring⟩⟩
      zsmul_zero' := fun F ↦ WeightedHardySpace.ext fun z ↦ zero_zsmul (F.val z)
      zsmul_succ' := fun n F ↦ WeightedHardySpace.ext fun z ↦ by
        change ((n.succ : ℤ) • F.val z) = (n : ℤ) • F.val z + F.val z
        rw [Nat.cast_succ, add_zsmul, one_zsmul]
      zsmul_neg' := fun n F ↦ WeightedHardySpace.ext fun z ↦ by
        change (Int.negSucc n • F.val z) = -((n.succ : ℤ) • F.val z)
        rw [negSucc_zsmul, natCast_zsmul]
      zero_add := fun F ↦ WeightedHardySpace.ext fun z ↦ zero_add (F.val z)
      add_zero := fun F ↦ WeightedHardySpace.ext fun z ↦ add_zero (F.val z)
      add_assoc := fun F G H ↦ WeightedHardySpace.ext fun z ↦ add_assoc _ _ _
      add_comm := fun F G ↦ WeightedHardySpace.ext fun z ↦ add_comm _ _
      neg_add_cancel := fun F ↦ WeightedHardySpace.ext fun z ↦ neg_add_cancel _
      sub_eq_add_neg := fun F G ↦ WeightedHardySpace.ext fun z ↦ sub_eq_add_neg _ _ }
  let ms : MetricSpace (WeightedHardySpace φ) := MetricSpace.induced (weightedHardySymmFun φ)
    (fun F G hFG ↦ WeightedHardySpace.ext fun z ↦ by
      rw [weightedHardySymmFun_spec φ F z, weightedHardySymmFun_spec φ G z, hFG]) inferInstance
  { addGrp, ms with
    norm := fun F ↦ ‖weightedHardySymmFun φ F‖
    dist_eq := fun F G ↦ by
      change dist (weightedHardySymmFun φ F) (weightedHardySymmFun φ G) =
        ‖weightedHardySymmFun φ (-F + G)‖
      have hsymm : weightedHardySymmFun φ (-F + G) =
          -weightedHardySymmFun φ F + weightedHardySymmFun φ G :=
        weightedHardySymmFun_unique fun z ↦ by
          change (-F.val z + G.val z) = _
          rw [weightedHardySymmFun_spec φ F z, weightedHardySymmFun_spec φ G z,
            HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp z.property),
            HardySpace.diskFunction_neg]; ring
      rw [hsymm, dist_eq_norm_neg_add] }

instance (φ : ℝ → ℝ) : Module ℂ (WeightedHardySpace φ) where
  smul c F := ⟨c • F.val, let ⟨h, hh⟩ := F.property
    ⟨c • h, fun z ↦ by rw [Pi.smul_apply, smul_eq_mul, hh z, HardySpace.diskFunction_smul]; ring⟩⟩
  one_smul F := WeightedHardySpace.ext fun z ↦ one_mul (F.val z)
  mul_smul a b F := WeightedHardySpace.ext fun z ↦ mul_assoc a b (F.val z)
  smul_zero c := WeightedHardySpace.ext fun _ ↦ mul_zero c
  smul_add c F G := WeightedHardySpace.ext fun z ↦ mul_add c (F.val z) (G.val z)
  add_smul a b F := WeightedHardySpace.ext fun z ↦ add_mul a b (F.val z)
  zero_smul F := WeightedHardySpace.ext fun z ↦ zero_mul (F.val z)

instance (φ : ℝ → ℝ) : InnerProductSpace ℂ (WeightedHardySpace φ) where
  norm_smul_le c F := by
    change ‖weightedHardySymmFun φ (c • F)‖ ≤ ‖c‖ * ‖weightedHardySymmFun φ F‖
    rw [weightedHardySymmFun_unique (fun z ↦ by
      change c * F.val z = _
      rw [weightedHardySymmFun_spec φ F z, HardySpace.diskFunction_smul]; ring), norm_smul]
  inner F G := ⟪weightedHardySymmFun φ F, weightedHardySymmFun φ G⟫_ℂ
  norm_sq_eq_re_inner F := by
    change ‖weightedHardySymmFun φ F‖ ^ 2 =
      RCLike.re ⟪weightedHardySymmFun φ F, weightedHardySymmFun φ F⟫_ℂ
    exact norm_sq_eq_re_inner (weightedHardySymmFun φ F)
  conj_inner_symm F G := inner_conj_symm _ _
  add_left F₁ F₂ G := by
    rw [weightedHardySymmFun_unique (fun z ↦ by
      change F₁.val z + F₂.val z = _
      rw [weightedHardySymmFun_spec φ F₁ z, weightedHardySymmFun_spec φ F₂ z,
        HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp z.property), mul_add])]
    exact inner_add_left _ _ _
  smul_left F G c := by
    rw [weightedHardySymmFun_unique (fun z ↦ by
      change c * F.val z = _
      rw [weightedHardySymmFun_spec φ F z, HardySpace.diskFunction_smul]; ring)]
    exact inner_smul_left (𝕜 := ℂ) (weightedHardySymmFun φ F) (weightedHardySymmFun φ G) c

@[simp] theorem WeightedHardySpace.zero_val (φ : ℝ → ℝ) (z : Metric.ball (0 : ℂ) 1) :
    (0 : WeightedHardySpace φ).val z = 0 := rfl
@[simp] theorem WeightedHardySpace.add_val (φ : ℝ → ℝ) (F G : WeightedHardySpace φ)
    (z : Metric.ball (0 : ℂ) 1) : (F + G).val z = F.val z + G.val z := rfl
@[simp] theorem WeightedHardySpace.neg_val (φ : ℝ → ℝ) (F : WeightedHardySpace φ)
    (z : Metric.ball (0 : ℂ) 1) : (-F).val z = -F.val z := rfl
@[simp] theorem WeightedHardySpace.sub_val (φ : ℝ → ℝ) (F G : WeightedHardySpace φ)
    (z : Metric.ball (0 : ℂ) 1) : (F - G).val z = F.val z - G.val z := rfl
@[simp] theorem WeightedHardySpace.smul_val (φ : ℝ → ℝ) (c : ℂ) (F : WeightedHardySpace φ)
    (z : Metric.ball (0 : ℂ) 1) : (c • F).val z = c * F.val z := rfl
/-- The canonical unitary linear isometry equivalence from `TauCeti.HardySpace` onto
`SzegoToeplitz.WeightedHardySpace φ`. -/
@[expose] def weightedHardyEquiv (φ : ℝ → ℝ) : HardySpace ≃ₗᵢ[ℂ] WeightedHardySpace φ where
  toFun h := ⟨fun z ↦ Complex.invSzegoOuter φ z * h.diskFunction z, h, fun _ ↦ rfl⟩
  map_add' h₁ h₂ := WeightedHardySpace.ext fun z ↦ by
    dsimp only; rw [HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp z.property), mul_add]; rfl
  map_smul' c h := WeightedHardySpace.ext fun z ↦ by
    dsimp only; rw [HardySpace.diskFunction_smul, RingHom.id_apply]
    change Complex.invSzegoOuter φ ↑z * (c * h.diskFunction ↑z) =
      c * (Complex.invSzegoOuter φ ↑z * h.diskFunction ↑z); ring
  invFun := weightedHardySymmFun φ
  left_inv h := weightedHardySymmFun_unique fun _ ↦ rfl
  right_inv F := WeightedHardySpace.ext fun z ↦ (weightedHardySymmFun_spec φ F z).symm
  norm_map' h := by
    let F : WeightedHardySpace φ :=
      ⟨fun z ↦ Complex.invSzegoOuter φ z * h.diskFunction z, h, fun _ ↦ rfl⟩
    change ‖weightedHardySymmFun φ F‖ = ‖h‖
    rw [weightedHardySymmFun_unique (F := F) fun _ ↦ rfl]
@[simp, grind =] theorem weightedHardyEquiv_apply (φ : ℝ → ℝ) (h : HardySpace)
    (z : Metric.ball (0 : ℂ) 1) :
    (weightedHardyEquiv φ h).val z = Complex.invSzegoOuter φ z * h.diskFunction z := rfl
theorem weightedHardyEquiv_symm_spec (φ : ℝ → ℝ) (F : WeightedHardySpace φ)
    (z : Metric.ball (0 : ℂ) 1) :
    F.val z = Complex.invSzegoOuter φ z * ((weightedHardyEquiv φ).symm F).diskFunction z :=
  weightedHardySymmFun_spec φ F z
instance (φ : ℝ → ℝ) : CompleteSpace (WeightedHardySpace φ) :=
  (weightedHardyEquiv φ).symm.toIsometryEquiv.completeSpace
/-- Canonical isometric embedding of `Polynomial ℂ` into `SzegoToeplitz.WeightedHardySpace φ`. -/
def polyToWeightedHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ) :
    Polynomial ℂ →ₗ[ℂ] WeightedHardySpace φ where
  toFun P := weightedHardyEquiv φ (Polynomial.polyHardy φ hφ P)
  map_add' P Q := by rw [map_add, map_add]
  map_smul' c P := by rw [map_smul, map_smul, RingHom.id_apply]
@[simp, grind =] theorem polyToWeightedHardy_apply (φ : ℝ → ℝ)
    (hφ : MeasureTheory.IsSzegoWeight φ) (P : Polynomial ℂ) (z : Metric.ball (0 : ℂ) 1) :
    (polyToWeightedHardy φ hφ P).val z = P.eval (z : ℂ) := by
  change (weightedHardyEquiv φ (Polynomial.polyHardy φ hφ P)).val z = _
  rw [weightedHardyEquiv_apply, Polynomial.diskFunction_polyHardy φ hφ P z.property,
    mul_comm (P.eval _), ← mul_assoc, mul_comm (Complex.invSzegoOuter _ _),
    Complex.szegoOuter_mul_invSzegoOuter, one_mul]
theorem inner_polyToWeightedHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ)
    (P R : Polynomial ℂ) :
    ⟪polyToWeightedHardy φ hφ P, polyToWeightedHardy φ hφ R⟫_ℂ =
      Polynomial.unitCircleInner φ P R := by
  change ⟪weightedHardyEquiv φ (Polynomial.polyHardy φ hφ P),
    weightedHardyEquiv φ (Polynomial.polyHardy φ hφ R)⟫_ℂ = _
  rw [LinearIsometryEquiv.inner_map_map, Polynomial.inner_polyHardy]
theorem norm_polyToWeightedHardy (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ)
    (P : Polynomial ℂ) : ‖polyToWeightedHardy φ hφ P‖ = Polynomial.unitCircleNorm φ P := by
  change ‖weightedHardyEquiv φ (Polynomial.polyHardy φ hφ P)‖ = _
  rw [LinearIsometryEquiv.norm_map, Polynomial.norm_polyHardy]
/-- Every unit-circle orthonormal polynomial sequence `Q` gives a `HilbertBasis` of
`SzegoToeplitz.WeightedHardySpace φ`. -/
def weightedHardyBasis (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ)
    {Q : ℕ → Polynomial ℂ} (hQ : Polynomial.IsUnitCircleOrthonormal φ Q) :
    HilbertBasis ℕ ℂ (WeightedHardySpace φ) :=
  HilbertBasis.ofRepr
    ((weightedHardyEquiv φ).symm.trans
      (Polynomial.hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ).repr)
@[simp, grind =] theorem weightedHardyBasis_apply (φ : ℝ → ℝ)
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : Polynomial.IsUnitCircleOrthonormal φ Q) (n : ℕ) :
    weightedHardyBasis φ hφ hQ n = polyToWeightedHardy φ hφ (Q n) := by
  refine (weightedHardyBasis φ hφ hQ).repr.injective ?_
  rw [HilbertBasis.repr_self]
  change _ = ((weightedHardyEquiv φ).symm.trans
      (Polynomial.hardyBasisOfIsUnitCircleOrthonormal φ hφ hQ).repr)
      (weightedHardyEquiv φ (Polynomial.polyHardy φ hφ (Q n)))
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    ← Polynomial.hardyBasisOfIsUnitCircleOrthonormal_apply φ hφ hQ n, HilbertBasis.repr_self]
theorem weightedHardyBasis_val (φ : ℝ → ℝ) (hφ : MeasureTheory.IsSzegoWeight φ)
    {Q : ℕ → Polynomial ℂ} (hQ : Polynomial.IsUnitCircleOrthonormal φ Q) (n : ℕ)
    (z : Metric.ball (0 : ℂ) 1) : (weightedHardyBasis φ hφ hQ n).val z = (Q n).eval (z : ℂ) := by
  rw [weightedHardyBasis_apply, polyToWeightedHardy_apply]
/-- The reproducing kernel `K_{φ, w} ∈ SzegoToeplitz.WeightedHardySpace φ` at `w ∈ B(0, 1)`. -/
def weightedHardyKernel (φ : ℝ → ℝ) (w : Metric.ball (0 : ℂ) 1) : WeightedHardySpace φ :=
  weightedHardyEquiv φ
    (starRingEnd ℂ (Complex.invSzegoOuter φ w) • HardySpace.reproducingKernel w)
theorem weightedHardyKernel_def (φ : ℝ → ℝ) (w : Metric.ball (0 : ℂ) 1) :
    weightedHardyKernel φ w = weightedHardyEquiv φ
      (starRingEnd ℂ (Complex.invSzegoOuter φ w) • HardySpace.reproducingKernel w) := (rfl)
/-- Reproducing property: `⟪weightedHardyKernel φ w, F⟫_ℂ = F.1 w`. -/
@[simp, grind =] theorem inner_weightedHardyKernel (φ : ℝ → ℝ) (w : Metric.ball (0 : ℂ) 1)
    (F : WeightedHardySpace φ) : ⟪weightedHardyKernel φ w, F⟫_ℂ = F.val w := by
  let h := (weightedHardyEquiv φ).symm F
  have h1 : ⟪weightedHardyKernel φ w, F⟫_ℂ =
      ⟪starRingEnd ℂ (Complex.invSzegoOuter φ w) • HardySpace.reproducingKernel w, h⟫_ℂ := by
    conv_lhs => rw [← (weightedHardyEquiv φ).apply_symm_apply F, weightedHardyKernel_def]
    exact LinearIsometryEquiv.inner_map_map _ _ _
  have h2 : ⟪starRingEnd ℂ (Complex.invSzegoOuter φ w) • HardySpace.reproducingKernel w, h⟫_ℂ =
      Complex.invSzegoOuter φ w * h.diskFunction w := by
    refine (inner_smul_left (𝕜 := ℂ) (HardySpace.reproducingKernel w) h _).trans ?_
    rw [starRingEnd_self_apply, HardySpace.inner_reproducingKernel]
  exact h1.trans (h2.trans (weightedHardyEquiv_symm_spec φ F w).symm)
theorem eq_weightedHardyKernel_iff (φ : ℝ → ℝ) (w : Metric.ball (0 : ℂ) 1)
    (K : WeightedHardySpace φ) :
    K = weightedHardyKernel φ w ↔ ∀ F : WeightedHardySpace φ, ⟪K, F⟫_ℂ = F.val w :=
  ⟨by rintro rfl F; exact inner_weightedHardyKernel φ w F,
    fun hK ↦ ext_inner_right ℂ fun F ↦ (hK F).trans (inner_weightedHardyKernel φ w F).symm⟩
/-- Explicit outer-function kernel formula:
`K_{φ, w}(z) = ψ_φ(z) conj(ψ_φ(w)) / (1 - z conj(w))`. -/
theorem weightedHardyKernel_val (φ : ℝ → ℝ) (w z : Metric.ball (0 : ℂ) 1) :
    (weightedHardyKernel φ w).val z =
      (Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w)) /
        (1 - (z : ℂ) * starRingEnd ℂ (w : ℂ)) := by
  rw [weightedHardyKernel_def, weightedHardyEquiv_apply, HardySpace.diskFunction_smul,
    HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.mp z.property),
    mul_comm (starRingEnd ℂ (w : ℂ)) (z : ℂ), div_eq_mul_inv, mul_assoc]
/-- Exact norm of the weighted Hardy reproducing kernel: `‖K_{φ, w}‖ = ‖ψ_φ(w)‖ / √(1 - ‖w‖^2)`. -/
theorem norm_weightedHardyKernel (φ : ℝ → ℝ) (w : Metric.ball (0 : ℂ) 1) :
    ‖weightedHardyKernel φ w‖ =
      ‖Complex.invSzegoOuter φ w‖ / Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) := by
  rw [weightedHardyKernel_def, LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_conj,
    HardySpace.norm_reproducingKernel, div_eq_mul_inv]
/-- Absolute summability of `(b n).1 z * conj((b n).1 w)` for every Hilbert basis `b`. -/
theorem summable_norm_hilbertBasis_eval_mul_conj_eval (φ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℂ (WeightedHardySpace φ)) (z w : Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ ‖(b n).val z * starRingEnd ℂ ((b n).val w)‖ :=
  (Polynomial.summable_norm_inner_mul_inner b (weightedHardyKernel φ z)
    (weightedHardyKernel φ w)).congr fun n ↦ by
      rw [inner_weightedHardyKernel, ← inner_conj_symm (b n) (weightedHardyKernel φ w),
        inner_weightedHardyKernel]
/-- **Hilbert-basis invariance of the reproducing kernel.** -/
theorem hasSum_hilbertBasis_eval_mul_conj_eval (φ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℂ (WeightedHardySpace φ)) (z w : Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (b n).val z * starRingEnd ℂ ((b n).val w))
      ((weightedHardyKernel φ w).val z) := by
  have h := b.hasSum_inner_mul_inner (weightedHardyKernel φ z) (weightedHardyKernel φ w)
  rw [inner_weightedHardyKernel] at h
  exact h.congr_fun fun n ↦ by
    rw [inner_weightedHardyKernel, ← inner_conj_symm (b n) (weightedHardyKernel φ w),
      inner_weightedHardyKernel]
/-- Closed form for the Hilbert-basis reproducing kernel expansion on `B(0, 1) × B(0, 1)`. -/
theorem hasSum_hilbertBasis_eval_mul_conj_eval_eq (φ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℂ (WeightedHardySpace φ)) (z w : Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (b n).val z * starRingEnd ℂ ((b n).val w))
      ((Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w)) /
        (1 - (z : ℂ) * starRingEnd ℂ (w : ℂ))) := by
  simpa only [weightedHardyKernel_val] using hasSum_hilbertBasis_eval_mul_conj_eval φ b z w

end SzegoToeplitz

end PaperLib
