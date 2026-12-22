/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Carathéodory Hill Equation, Twisted Eigenpairs, and Hill Discriminant

Foundational Carathéodory theory for the Hill equation $-y'' + q(x) y = \lambda y$ with real
locally integrable potentials $q : \mathbb{R} \to \mathbb{R}$:

1. **Carathéodory solution predicates**: `ODE.IsHillSolOn`, `ODE.IsRealHillSolOn`, endpoint and
   interior differentiation, linear closure, conjugation/real/imaginary projections, AC-to-integral
   equivalence, Wronskian constancy, and Cauchy uniqueness.
2. **Twisted, periodic, and antiperiodic eigenpairs**: `ODE.IsTwistedHillEigenpair`,
   `ODE.IsPeriodicHillEigenpair`, `ODE.IsAntiperiodicHillEigenpair`, unit-circle eigenvalue reality
   (`ODE.IsTwistedHillEigenpair.im_eq_zero`), `ODE.IsPeriodicHillEigenvalue`,
   `ODE.IsAntiperiodicHillEigenvalue`, and $L^2([0, 1])$ orthogonality.
3. **Canonical real fundamental solutions and Hill discriminant**: `ODE.hillTheta`,
   `ODE.hillThetaDeriv`, `ODE.hillPhi`, `ODE.hillPhiDeriv`, `ODE.hillFundMat`,
   `ODE.hillDiscriminant`, unit determinant, basis representation, $\Delta(\lambda) = \pm 2$
   characterizations, normalized eigenpairs, and multiplicity-two monodromy characterizations.
4. **Variation of constants and concrete witnesses**: trigonometric and hyperbolic variation of
   constants and explicit witnesses for $q = 0$ and $q \equiv 1$.

## Main declarations

* `ODE.IsHillSolOn`, `ODE.isHillSolOn_def`, `ODE.isHillSolOn_iff`,
  `ODE.IsRealHillSolOn`, `ODE.isRealHillSolOn_def`, `ODE.isRealHillSolOn_iff`,
  `ODE.isHillSolOn_iff_absolutelyContinuousOnInterval`,
  `ODE.IsHillSolOn.wronskian_eq_const`, `ODE.IsRealHillSolOn.wronskian_eq_const`,
  `ODE.IsHillSolOn.eqOn_zero_of_init_zero`, `ODE.IsRealHillSolOn.eqOn_zero_of_init_zero`.
* `ODE.IsTwistedHillEigenpair`, `ODE.IsPeriodicHillEigenpair`, `ODE.IsAntiperiodicHillEigenpair`,
  `ODE.IsTwistedHillEigenpair.im_eq_zero`, `ODE.IsPeriodicHillEigenvalue`,
  `ODE.IsAntiperiodicHillEigenvalue`, `ODE.IsTwistedHillEigenpair.integral_mul_star_eq_zero`,
  `ODE.IsTwistedHillEigenpair.integral_mul_eq_zero`.
* `ODE.hillTheta`, `ODE.hillThetaDeriv`, `ODE.hillPhi`, `ODE.hillPhiDeriv`,
  `ODE.hillFundMat`, `ODE.hillDiscriminant`, `ODE.det_hillFundMat_eq_one`,
  `ODE.isPeriodicHillEigenvalue_iff_hillDiscriminant_eq_two`,
  `ODE.isAntiperiodicHillEigenvalue_iff_hillDiscriminant_eq_neg_two`,
  `ODE.exists_normalized_periodic_eigenpair`,
  `ODE.exists_two_orthonormal_periodic_eigenpairs_iff`.
* `ODE.IsRealHillSolOn.eq_voc_trig`, `ODE.IsRealHillSolOn.deriv_eq_voc_trig`,
  `ODE.IsRealHillSolOn.eq_voc_hyp`, `ODE.hillDiscriminant_zero_sq`,
  `ODE.isPeriodicHillEigenvalue_zero_two_mul_pi_sq`,
  `ODE.not_isPeriodicHillEigenvalue_zero_pi_sq`, `ODE.hillDiscriminant_const_one_add_sq`.

## References

* Alp Arslan Kıraç, *Some inverse problems associated with Hill operator*, arXiv:1504.06547
  (2015) (source licensed under CC-PDDC).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

section Helpers

private lemma hasDerivWithinAt_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a b r : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hr : r ∈ Icc a b) : HasDerivWithinAt (fun x ↦ ∫ t in a..x, f t) (f r) (Icc a b) r := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hr' : r = a := le_antisymm hr.2 hr.1; subst hr'
    rw [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton, tendsto_pure_left]
    exact fun s hs ↦ by simpa using mem_of_mem_nhds hs
  · have h1 : IntervalIntegrable f volume a r :=
      (hf.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    rcases eq_or_lt_of_le hr.1 with har_eq | har
    · subst har_eq
      have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := nhdsWithin_Ioo_eq_nhdsGT hab_lt
      have hm : StronglyMeasurableAtFilter f (𝓝[>] a) volume := by
        rw [← hnhds]
        exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioo a
      have hc : ContinuousWithinAt f (𝓝[>] a |> fun _ ↦ Ioi a) a := by
        rw [ContinuousWithinAt, ← hnhds]
        exact (hf a hr).mono Ioo_subset_Icc_self
      exact (intervalIntegral.integral_hasDerivWithinAt_right h1 hm hc).mono Icc_subset_Ici_self
    · rcases eq_or_lt_of_le hr.2 with hrb_eq | hrb
      · subst hrb_eq
        have hnhds : 𝓝[Icc a r] r = 𝓝[≤] r := nhdsWithin_Icc_eq_nhdsLE hab_lt
        exact (intervalIntegral.integral_hasDerivWithinAt_right h1
          (by rw [← hnhds]; exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
          (by rw [ContinuousWithinAt, ← hnhds]; exact hf r hr)).mono Icc_subset_Iic_self
      · have hmem : Icc a b ∈ 𝓝 r := Icc_mem_nhds har hrb
        exact (intervalIntegral.integral_hasDerivAt_right h1
          ⟨Icc a b, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
          (hf.continuousAt hmem)).hasDerivWithinAt

private lemma integrableOn_mul_continuousOn_normed {𝕜 : Type*} [NormedField 𝕜] {g y : ℝ → 𝕜}
    {a b : ℝ} (hg : IntegrableOn g (Icc a b)) (hy : ContinuousOn y (Icc a b)) :
    IntegrableOn (fun s ↦ g s * y s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  refine (hg.norm.mul_const (max M 0)).mono'
    (hg.aestronglyMeasurable.mul (hy.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_complex_potential_mul {q : ℝ → ℝ} {y : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntervalIntegrable q volume a b) (lam : ℂ) (hy : ContinuousOn y (Icc a b)) :
    IntegrableOn (fun s ↦ ((q s : ℂ) - lam) * y s) (Icc a b) :=
  integrableOn_mul_continuousOn_normed
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hq).ofReal.sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))) hy

private lemma intervalIntegrable_complex_potential_mul {q : ℝ → ℝ} {y : ℝ → ℂ} {a b t : ℝ}
    (hab : a ≤ b) (hq : IntervalIntegrable q volume a b) (lam : ℂ)
    (hy : ContinuousOn y (Icc a b)) (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ ((q s : ℂ) - lam) * y s) volume a t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((integrableOn_complex_potential_mul hab hq lam hy).mono_set (Icc_subset_Icc_right ht.2))

private lemma integrableOn_real_potential_mul {q y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : IntervalIntegrable q volume a b) (lam : ℝ) (hy : ContinuousOn y (Icc a b)) :
    IntegrableOn (fun s ↦ (q s - lam) * y s) (Icc a b) :=
  integrableOn_mul_continuousOn_normed
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hq).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))) hy

private lemma intervalIntegrable_real_potential_mul {q y : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hq : IntervalIntegrable q volume a b) (lam : ℝ) (hy : ContinuousOn y (Icc a b))
    (ht : t ∈ Icc a b) : IntervalIntegrable (fun s ↦ (q s - lam) * y s) volume a t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((integrableOn_real_potential_mul hab hq lam hy).mono_set (Icc_subset_Icc_right ht.2))

private lemma intervalIntegral_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g₀ g₁ : ℝ → E} {a b : ℝ} (h₀ : IntervalIntegrable g₀ volume a b)
    (h₁ : IntervalIntegrable g₁ volume a b) :
    ∫ s in a..b, (![g₀ s, g₁ s] : Fin 2 → E) = ![∫ s in a..b, g₀ s, ∫ s in a..b, g₁ s] := by
  have hpi : IntervalIntegrable (fun s ↦ (![g₀ s, g₁ s] : Fin 2 → E)) volume a b := by
    refine ⟨integrable_pi_iff.mpr fun i ↦ ?_, integrable_pi_iff.mpr fun i ↦ ?_⟩
    · fin_cases i <;> [exact h₀.1; exact h₁.1]
    · fin_cases i <;> [exact h₀.2; exact h₁.2]
  ext i
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ E) i).intervalIntegral_comp_comm hpi
  fin_cases i <;> simpa using hproj.symm

private lemma isCaratheodoryLipschitzOn_hillVec_complex (q : ℝ → ℝ) (lam : ℂ) {a b : ℝ}
    (hab : a ≤ b) (hq : IntervalIntegrable q volume a b) :
    IsCaratheodoryLipschitzOn (fun t (v : Fin 2 → ℂ) ↦ ![v 1, ((q t : ℂ) - lam) * v 0])
      a b (fun t ↦ 1 + ‖(q t : ℂ) - lam‖) := by
  have hqI : IntegrableOn (fun t ↦ (q t : ℂ) - lam) (Icc a b) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hq).ofReal.sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine ⟨hab, (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hqI.norm,
    Eventually.of_forall fun _ ↦ by positivity, fun v ↦ (integrable_pi_iff.mpr fun i ↦ ?_).1,
    by simp, Eventually.of_forall fun t u v ↦ ?_⟩
  · fin_cases i <;> [exact integrableOn_const (hs := measure_Icc_lt_top.ne);
      exact hqI.mul_const (v 0)]
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · change ‖u 1 - v 1‖ ≤ (1 + ‖(q t : ℂ) - lam‖) * ‖u - v‖
      calc ‖u 1 - v 1‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) 1
        _ ≤ (1 + ‖(q t : ℂ) - lam‖) * ‖u - v‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg ((q t : ℂ) - lam)])
    · change ‖((q t : ℂ) - lam) * u 0 - ((q t : ℂ) - lam) * v 0‖ ≤
          (1 + ‖(q t : ℂ) - lam‖) * ‖u - v‖
      rw [← mul_sub, norm_mul]
      calc ‖(q t : ℂ) - lam‖ * ‖u 0 - v 0‖
        _ ≤ ‖(q t : ℂ) - lam‖ * ‖u - v‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) 0) (norm_nonneg _)
        _ ≤ (1 + ‖(q t : ℂ) - lam‖) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma isCaratheodoryLipschitzOn_hillVec_real (q : ℝ → ℝ) (lam : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hq : IntervalIntegrable q volume a b) :
    IsCaratheodoryLipschitzOn (fun t (v : Fin 2 → ℝ) ↦ ![v 1, (q t - lam) * v 0])
      a b (fun t ↦ 1 + |q t - lam|) := by
  have hqI : IntegrableOn (fun t ↦ q t - lam) (Icc a b) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hq).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine ⟨hab, (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hqI.norm,
    Eventually.of_forall fun _ ↦ by positivity, fun v ↦ (integrable_pi_iff.mpr fun i ↦ ?_).1,
    by simp, Eventually.of_forall fun t u v ↦ ?_⟩
  · fin_cases i <;> [exact integrableOn_const (hs := measure_Icc_lt_top.ne);
      exact hqI.mul_const (v 0)]
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · change ‖u 1 - v 1‖ ≤ (1 + |q t - lam|) * ‖u - v‖
      calc ‖u 1 - v 1‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) 1
        _ ≤ (1 + |q t - lam|) * ‖u - v‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (q t - lam)])
    · change ‖(q t - lam) * u 0 - (q t - lam) * v 0‖ ≤ (1 + |q t - lam|) * ‖u - v‖
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      calc |q t - lam| * |u 0 - v 0|
        _ ≤ |q t - lam| * ‖u - v‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) 0) (abs_nonneg _)
        _ ≤ (1 + |q t - lam|) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end Helpers

/-! ### 1. Carathéodory Hill Solution Predicates -/

section CaratheodoryHill

/-- Carathéodory solution predicate for the complex Hill equation `-y'' + q(x) y = lam * y`
on `[a, b]`. -/
@[expose] def IsHillSolOn (q : ℝ → ℝ) (lam : ℂ) (y y' : ℝ → ℂ) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
    ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, y' s ∧
      y' t = y' a + ∫ s in a..t, ((q s : ℂ) - lam) * y s

/-- Definitional unfolding of `ODE.IsHillSolOn`. -/
theorem isHillSolOn_def (q : ℝ → ℝ) (lam : ℂ) (y y' : ℝ → ℂ) (a b : ℝ) :
    IsHillSolOn q lam y y' a b =
      (a ≤ b ∧ ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
        ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, y' s ∧
          y' t = y' a + ∫ s in a..t, ((q s : ℂ) - lam) * y s) := rfl

/-- Characterization of `ODE.IsHillSolOn`. -/
@[grind =]
theorem isHillSolOn_iff {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} {a b : ℝ} :
    IsHillSolOn q lam y y' a b ↔
      a ≤ b ∧ ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
        ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, y' s ∧
          y' t = y' a + ∫ s in a..t, ((q s : ℂ) - lam) * y s := Iff.rfl

/-- Carathéodory solution predicate for the real Hill equation `-y'' + q(x) y = lam * y`
on `[a, b]`. -/
@[expose] def IsRealHillSolOn (q : ℝ → ℝ) (lam : ℝ) (y y' : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
    ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, y' s ∧
      y' t = y' a + ∫ s in a..t, (q s - lam) * y s

/-- Definitional unfolding of `ODE.IsRealHillSolOn`. -/
theorem isRealHillSolOn_def (q : ℝ → ℝ) (lam : ℝ) (y y' : ℝ → ℝ) (a b : ℝ) :
    IsRealHillSolOn q lam y y' a b =
      (a ≤ b ∧ ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
        ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, y' s ∧
          y' t = y' a + ∫ s in a..t, (q s - lam) * y s) := rfl

/-- Characterization of `ODE.IsRealHillSolOn`. -/
@[grind =]
theorem isRealHillSolOn_iff {q : ℝ → ℝ} {lam : ℝ} {y y' : ℝ → ℝ} {a b : ℝ} :
    IsRealHillSolOn q lam y y' a b ↔
      a ≤ b ∧ ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
        ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, y' s ∧
          y' t = y' a + ∫ s in a..t, (q s - lam) * y s := Iff.rfl

section ComplexAccessors

variable {q : ℝ → ℝ} {lam : ℂ} {y y' y₁ y₁' y₂ y₂' : ℝ → ℂ} {a b : ℝ}

theorem IsHillSolOn.le (h : IsHillSolOn q lam y y' a b) : a ≤ b := h.1

theorem IsHillSolOn.continuousOn (h : IsHillSolOn q lam y y' a b) :
    ContinuousOn y (Icc a b) := h.2.1

theorem IsHillSolOn.continuousOn_deriv (h : IsHillSolOn q lam y y' a b) :
    ContinuousOn y' (Icc a b) := h.2.2.1

theorem IsHillSolOn.eq_add_integral (h : IsHillSolOn q lam y y' a b) {t : ℝ} (ht : t ∈ Icc a b) :
    y t = y a + ∫ s in a..t, y' s := (h.2.2.2 t ht).1

theorem IsHillSolOn.deriv_eq_add_integral (h : IsHillSolOn q lam y y' a b) {t : ℝ}
    (ht : t ∈ Icc a b) : y' t = y' a + ∫ s in a..t, ((q s : ℂ) - lam) * y s := (h.2.2.2 t ht).2

/-- Pointwise derivative within `[a, b]` of `y` at every `t ∈ [a, b]`. -/
theorem IsHillSolOn.hasDerivWithinAt (h : IsHillSolOn q lam y y' a b) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt y (y' t) (Icc a b) t :=
  ((hasDerivWithinAt_primitive_Icc h.le h.continuousOn_deriv ht).const_add (y a)).congr
    (fun _ hs ↦ h.eq_add_integral hs) (h.eq_add_integral ht)

/-- Interior derivative of `y` at every `t ∈ (a, b)`. -/
theorem IsHillSolOn.hasDerivAt_of_mem_Ioo (h : IsHillSolOn q lam y y' a b) {t : ℝ}
    (ht : t ∈ Ioo a b) : HasDerivAt y (y' t) t :=
  (h.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The zero pair `(0, 0)` is a Carathéodory Hill solution on `[a, b]` for `a ≤ b`. -/
theorem isHillSolOn_zero (q : ℝ → ℝ) (lam : ℂ) {a b : ℝ} (hab : a ≤ b) :
    IsHillSolOn q lam (fun _ ↦ 0) (fun _ ↦ 0) a b :=
  ⟨hab, continuousOn_const, continuousOn_const, fun _ _ ↦ by simp⟩

/-- Scalar multiplication of a Carathéodory Hill solution by `c : ℂ`. -/
theorem IsHillSolOn.const_mul (h : IsHillSolOn q lam y y' a b) (c : ℂ) :
    IsHillSolOn q lam (fun t ↦ c * y t) (fun t ↦ c * y' t) a b := by
  refine ⟨h.le, continuousOn_const.mul h.continuousOn, continuousOn_const.mul h.continuousOn_deriv,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · dsimp only; rw [h.eq_add_integral ht, mul_add, intervalIntegral.integral_const_mul]
  · dsimp only; rw [h.deriv_eq_add_integral ht, mul_add, ← intervalIntegral.integral_const_mul]
    congr 2; ext s; ring

/-- Negation of a Carathéodory Hill solution. -/
theorem IsHillSolOn.neg (h : IsHillSolOn q lam y y' a b) :
    IsHillSolOn q lam (fun t ↦ -y t) (fun t ↦ -y' t) a b := by
  simpa only [neg_one_mul] using h.const_mul (-1)

/-- Sum of two Carathéodory Hill solutions when `q` is interval integrable on `[a, b]`. -/
theorem IsHillSolOn.add (h₁ : IsHillSolOn q lam y₁ y₁' a b) (h₂ : IsHillSolOn q lam y₂ y₂' a b)
    (hq : IntervalIntegrable q volume a b) :
    IsHillSolOn q lam (fun t ↦ y₁ t + y₂ t) (fun t ↦ y₁' t + y₂' t) a b := by
  refine ⟨h₁.le, h₁.continuousOn.add h₂.continuousOn,
    h₁.continuousOn_deriv.add h₂.continuousOn_deriv, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hi₁ : IntervalIntegrable y₁' volume a t :=
      (h₁.continuousOn_deriv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hi₂ : IntervalIntegrable y₂' volume a t :=
      (h₂.continuousOn_deriv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    dsimp only
    rw [h₁.eq_add_integral ht, h₂.eq_add_integral ht, intervalIntegral.integral_add hi₁ hi₂]
    abel
  · have hi₁ := intervalIntegrable_complex_potential_mul h₁.le hq lam h₁.continuousOn ht
    have hi₂ := intervalIntegrable_complex_potential_mul h₁.le hq lam h₂.continuousOn ht
    dsimp only; rw [h₁.deriv_eq_add_integral ht, h₂.deriv_eq_add_integral ht]
    simp_rw [mul_add, intervalIntegral.integral_add hi₁ hi₂]; abel

/-- Difference of two Carathéodory Hill solutions when `q` is interval integrable on `[a, b]`. -/
theorem IsHillSolOn.sub (h₁ : IsHillSolOn q lam y₁ y₁' a b) (h₂ : IsHillSolOn q lam y₂ y₂' a b)
    (hq : IntervalIntegrable q volume a b) :
    IsHillSolOn q lam (fun t ↦ y₁ t - y₂ t) (fun t ↦ y₁' t - y₂' t) a b := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg hq

/-- Complex conjugation maps an `IsHillSolOn q lam` solution to `IsHillSolOn q (star lam)`. -/
theorem IsHillSolOn.conj_complex (h : IsHillSolOn q lam y y' a b) :
    IsHillSolOn q (star lam) (fun t ↦ star (y t)) (fun t ↦ star (y' t)) a b := by
  refine ⟨h.le, continuous_star.comp_continuousOn h.continuousOn,
    continuous_star.comp_continuousOn h.continuousOn_deriv, fun t ht ↦ ⟨?_, ?_⟩⟩
  · dsimp only; rw [h.eq_add_integral ht, star_add]
    exact congrArg (star (y a) + ·) (Complex.conjCLE.intervalIntegral_comp_comm y').symm
  · dsimp only; rw [h.deriv_eq_add_integral ht, star_add]
    refine congrArg (star (y' a) + ·) ((Complex.conjCLE.intervalIntegral_comp_comm _).symm.trans
      (intervalIntegral.integral_congr fun s _ ↦ by simp [Complex.conj_ofReal]))

/-- Complex conjugation preserves `IsHillSolOn` for real spectral parameters. -/
theorem IsHillSolOn.conj {lam : ℝ} (h : IsHillSolOn q (lam : ℂ) y y' a b) :
    IsHillSolOn q (lam : ℂ) (fun t ↦ star (y t)) (fun t ↦ star (y' t)) a b := by
  simpa only [Complex.star_def, Complex.conj_ofReal] using h.conj_complex

end ComplexAccessors

section RealAccessors

variable {q : ℝ → ℝ} {lam : ℝ} {y y' y₁ y₁' y₂ y₂' : ℝ → ℝ} {a b : ℝ}

theorem IsRealHillSolOn.le (h : IsRealHillSolOn q lam y y' a b) : a ≤ b := h.1

theorem IsRealHillSolOn.continuousOn (h : IsRealHillSolOn q lam y y' a b) :
    ContinuousOn y (Icc a b) := h.2.1

theorem IsRealHillSolOn.continuousOn_deriv (h : IsRealHillSolOn q lam y y' a b) :
    ContinuousOn y' (Icc a b) := h.2.2.1

theorem IsRealHillSolOn.eq_add_integral (h : IsRealHillSolOn q lam y y' a b) {t : ℝ}
    (ht : t ∈ Icc a b) : y t = y a + ∫ s in a..t, y' s := (h.2.2.2 t ht).1

theorem IsRealHillSolOn.deriv_eq_add_integral (h : IsRealHillSolOn q lam y y' a b) {t : ℝ}
    (ht : t ∈ Icc a b) : y' t = y' a + ∫ s in a..t, (q s - lam) * y s := (h.2.2.2 t ht).2

/-- Pointwise derivative within `[a, b]` of a real Hill solution `y`. -/
theorem IsRealHillSolOn.hasDerivWithinAt (h : IsRealHillSolOn q lam y y' a b) {t : ℝ}
    (ht : t ∈ Icc a b) : HasDerivWithinAt y (y' t) (Icc a b) t :=
  ((hasDerivWithinAt_primitive_Icc h.le h.continuousOn_deriv ht).const_add (y a)).congr
    (fun _ hs ↦ h.eq_add_integral hs) (h.eq_add_integral ht)

/-- Interior derivative of a real Hill solution `y` on `(a, b)`. -/
theorem IsRealHillSolOn.hasDerivAt_of_mem_Ioo (h : IsRealHillSolOn q lam y y' a b) {t : ℝ}
    (ht : t ∈ Ioo a b) : HasDerivAt y (y' t) t :=
  (h.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The zero pair `(0, 0)` is a real Carathéodory Hill solution on `[a, b]` for `a ≤ b`. -/
theorem isRealHillSolOn_zero (q : ℝ → ℝ) (lam : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IsRealHillSolOn q lam (fun _ ↦ 0) (fun _ ↦ 0) a b :=
  ⟨hab, continuousOn_const, continuousOn_const, fun _ _ ↦ by simp⟩

/-- Scalar multiplication of a real Carathéodory Hill solution by `c : ℝ`. -/
theorem IsRealHillSolOn.const_mul (h : IsRealHillSolOn q lam y y' a b) (c : ℝ) :
    IsRealHillSolOn q lam (fun t ↦ c * y t) (fun t ↦ c * y' t) a b := by
  refine ⟨h.le, continuousOn_const.mul h.continuousOn, continuousOn_const.mul h.continuousOn_deriv,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · dsimp only; rw [h.eq_add_integral ht, mul_add, intervalIntegral.integral_const_mul]
  · dsimp only; rw [h.deriv_eq_add_integral ht, mul_add, ← intervalIntegral.integral_const_mul]
    congr 2; ext s; ring

/-- Negation of a real Carathéodory Hill solution. -/
theorem IsRealHillSolOn.neg (h : IsRealHillSolOn q lam y y' a b) :
    IsRealHillSolOn q lam (fun t ↦ -y t) (fun t ↦ -y' t) a b := by
  simpa only [neg_one_mul] using h.const_mul (-1)

/-- Sum of two real Carathéodory Hill solutions when `q` is interval integrable on `[a, b]`. -/
theorem IsRealHillSolOn.add (h₁ : IsRealHillSolOn q lam y₁ y₁' a b)
    (h₂ : IsRealHillSolOn q lam y₂ y₂' a b) (hq : IntervalIntegrable q volume a b) :
    IsRealHillSolOn q lam (fun t ↦ y₁ t + y₂ t) (fun t ↦ y₁' t + y₂' t) a b := by
  refine ⟨h₁.le, h₁.continuousOn.add h₂.continuousOn,
    h₁.continuousOn_deriv.add h₂.continuousOn_deriv, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hi₁ : IntervalIntegrable y₁' volume a t :=
      (h₁.continuousOn_deriv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hi₂ : IntervalIntegrable y₂' volume a t :=
      (h₂.continuousOn_deriv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    dsimp only
    rw [h₁.eq_add_integral ht, h₂.eq_add_integral ht, intervalIntegral.integral_add hi₁ hi₂]
    abel
  · have hi₁ := intervalIntegrable_real_potential_mul h₁.le hq lam h₁.continuousOn ht
    have hi₂ := intervalIntegrable_real_potential_mul h₁.le hq lam h₂.continuousOn ht
    dsimp only; rw [h₁.deriv_eq_add_integral ht, h₂.deriv_eq_add_integral ht]
    simp_rw [mul_add, intervalIntegral.integral_add hi₁ hi₂]; abel

/-- Difference of two real Carathéodory Hill solutions on `[a, b]`. -/
theorem IsRealHillSolOn.sub (h₁ : IsRealHillSolOn q lam y₁ y₁' a b)
    (h₂ : IsRealHillSolOn q lam y₂ y₂' a b) (hq : IntervalIntegrable q volume a b) :
    IsRealHillSolOn q lam (fun t ↦ y₁ t - y₂ t) (fun t ↦ y₁' t - y₂' t) a b := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg hq

/-- Complexification of a real Carathéodory Hill solution. -/
theorem IsRealHillSolOn.complex (h : IsRealHillSolOn q lam y y' a b) :
    IsHillSolOn q (lam : ℂ) (fun t ↦ (y t : ℂ)) (fun t ↦ (y' t : ℂ)) a b := by
  refine ⟨h.le, Complex.continuous_ofReal.comp_continuousOn h.continuousOn,
    Complex.continuous_ofReal.comp_continuousOn h.continuousOn_deriv, fun t ht ↦ ⟨?_, ?_⟩⟩
  · dsimp only; rw [h.eq_add_integral ht, Complex.ofReal_add, intervalIntegral.integral_ofReal]
  · dsimp only; rw [h.deriv_eq_add_integral ht, Complex.ofReal_add]
    congr 1; simpa [Complex.ofReal_sub, Complex.ofReal_mul] using
      (intervalIntegral.integral_ofReal (f := fun s ↦ (q s - lam) * y s) (a := a) (b := t)).symm

/-- Real part of a complex Carathéodory Hill solution with real `lam` and integrable `q`. -/
theorem IsHillSolOn.re {y y' : ℝ → ℂ} (h : IsHillSolOn q (lam : ℂ) y y' a b)
    (hq : IntervalIntegrable q volume a b) :
    IsRealHillSolOn q lam (fun t ↦ (y t).re) (fun t ↦ (y' t).re) a b := by
  refine ⟨h.le, Complex.continuous_re.comp_continuousOn h.continuousOn,
    Complex.continuous_re.comp_continuousOn h.continuousOn_deriv, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hi : IntervalIntegrable y' volume a t :=
      (h.continuousOn_deriv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    dsimp only; rw [h.eq_add_integral ht, Complex.add_re]
    simpa [Complex.reCLM_apply] using
      congrArg ((y a).re + ·) (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  · have hi := intervalIntegrable_complex_potential_mul h.le hq (lam : ℂ) h.continuousOn ht
    dsimp only; rw [h.deriv_eq_add_integral ht, Complex.add_re]
    refine congrArg ((y' a).re + ·) ?_
    simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hi).symm

/-- Imaginary part of a complex Carathéodory Hill solution with real `lam` and integrable `q`. -/
theorem IsHillSolOn.im {y y' : ℝ → ℂ} (h : IsHillSolOn q (lam : ℂ) y y' a b)
    (hq : IntervalIntegrable q volume a b) :
    IsRealHillSolOn q lam (fun t ↦ (y t).im) (fun t ↦ (y' t).im) a b := by
  refine ⟨h.le, Complex.continuous_im.comp_continuousOn h.continuousOn,
    Complex.continuous_im.comp_continuousOn h.continuousOn_deriv, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hi : IntervalIntegrable y' volume a t :=
      (h.continuousOn_deriv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    dsimp only; rw [h.eq_add_integral ht, Complex.add_im]
    simpa [Complex.imCLM_apply] using
      congrArg ((y a).im + ·) (Complex.imCLM.intervalIntegral_comp_comm hi).symm
  · have hi := intervalIntegrable_complex_potential_mul h.le hq (lam : ℂ) h.continuousOn ht
    dsimp only; rw [h.deriv_eq_add_integral ht, Complex.add_im]
    refine congrArg ((y' a).im + ·) ?_
    simpa [Complex.imCLM_apply] using (Complex.imCLM.intervalIntegral_comp_comm hi).symm

end RealAccessors

section ACCharacterization

/-- **Absolutely continuous characterization of `ODE.IsHillSolOn`.** -/
theorem isHillSolOn_iff_absolutelyContinuousOnInterval {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (hq : IntervalIntegrable q volume a b) :
    IsHillSolOn q lam y y' a b ↔
      AbsolutelyContinuousOnInterval y a b ∧
      AbsolutelyContinuousOnInterval y' a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (y' t) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y' (((q t : ℂ) - lam) * y t) t := by
  constructor
  · intro h
    have hy'_int : IntegrableOn y' (Icc a b) :=
      (h.continuousOn_deriv.intervalIntegrable_of_Icc hab).1.congr_set_ae Ioc_ae_eq_Icc.symm
    have h1 := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hy'_int).mpr fun t ht ↦ h.eq_add_integral ht
    have h2 := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (integrableOn_complex_potential_mul hab hq lam h.continuousOn)).mpr
      fun t ht ↦ h.deriv_eq_add_integral ht
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  · rintro ⟨hy_ac, hy'_ac, hy_d, hy'_d⟩
    have hy_c : ContinuousOn y (Icc a b) := uIcc_of_le hab ▸ hy_ac.continuousOn
    have hy'_c : ContinuousOn y' (Icc a b) := uIcc_of_le hab ▸ hy'_ac.continuousOn
    have hy'_int : IntegrableOn y' (Icc a b) :=
      (hy'_c.intervalIntegrable_of_Icc hab).1.congr_set_ae Ioc_ae_eq_Icc.symm
    have h1 := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hy'_int).mp ⟨hy_ac, hy_d⟩
    have h2 := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (integrableOn_complex_potential_mul hab hq lam hy_c)).mp ⟨hy'_ac, hy'_d⟩
    exact ⟨hab, hy_c, hy'_c, fun t ht ↦ ⟨h1 t ht, h2 t ht⟩⟩

/-- **Absolutely continuous characterization of `ODE.IsRealHillSolOn`.** -/
theorem isRealHillSolOn_iff_absolutelyContinuousOnInterval {q : ℝ → ℝ} {lam : ℝ} {y y' : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hq : IntervalIntegrable q volume a b) :
    IsRealHillSolOn q lam y y' a b ↔
      AbsolutelyContinuousOnInterval y a b ∧
      AbsolutelyContinuousOnInterval y' a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (y' t) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y' ((q t - lam) * y t) t := by
  constructor
  · intro h
    have hy'_int : IntegrableOn y' (Icc a b) :=
      (h.continuousOn_deriv.intervalIntegrable_of_Icc hab).1.congr_set_ae Ioc_ae_eq_Icc.symm
    have h1 := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hy'_int).mpr fun t ht ↦ h.eq_add_integral ht
    have h2 := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (integrableOn_real_potential_mul hab hq lam h.continuousOn)).mpr
      fun t ht ↦ h.deriv_eq_add_integral ht
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  · rintro ⟨hy_ac, hy'_ac, hy_d, hy'_d⟩
    have hy_c : ContinuousOn y (Icc a b) := uIcc_of_le hab ▸ hy_ac.continuousOn
    have hy'_c : ContinuousOn y' (Icc a b) := uIcc_of_le hab ▸ hy'_ac.continuousOn
    have hy'_int : IntegrableOn y' (Icc a b) :=
      (hy'_c.intervalIntegrable_of_Icc hab).1.congr_set_ae Ioc_ae_eq_Icc.symm
    have h1 := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hy'_int).mp ⟨hy_ac, hy_d⟩
    have h2 := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (integrableOn_real_potential_mul hab hq lam hy_c)).mp ⟨hy'_ac, hy'_d⟩
    exact ⟨hab, hy_c, hy'_c, fun t ht ↦ ⟨h1 t ht, h2 t ht⟩⟩

theorem IsHillSolOn.absolutelyContinuousOnInterval {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ}
    {a b : ℝ} (h : IsHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b) :
    AbsolutelyContinuousOnInterval y a b :=
  ((isHillSolOn_iff_absolutelyContinuousOnInterval h.le hq).mp h).1

theorem IsHillSolOn.absolutelyContinuousOnInterval_deriv {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ}
    {a b : ℝ} (h : IsHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b) :
    AbsolutelyContinuousOnInterval y' a b :=
  ((isHillSolOn_iff_absolutelyContinuousOnInterval h.le hq).mp h).2.1

theorem IsHillSolOn.ae_hasDerivAt {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} {a b : ℝ}
    (h : IsHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (y' t) t :=
  ((isHillSolOn_iff_absolutelyContinuousOnInterval h.le hq).mp h).2.2.1

theorem IsHillSolOn.ae_hasDerivAt_deriv {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} {a b : ℝ}
    (h : IsHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y' (((q t : ℂ) - lam) * y t) t :=
  ((isHillSolOn_iff_absolutelyContinuousOnInterval h.le hq).mp h).2.2.2

theorem IsRealHillSolOn.absolutelyContinuousOnInterval {q : ℝ → ℝ} {lam : ℝ} {y y' : ℝ → ℝ}
    {a b : ℝ} (h : IsRealHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b) :
    AbsolutelyContinuousOnInterval y a b :=
  ((isRealHillSolOn_iff_absolutelyContinuousOnInterval h.le hq).mp h).1

theorem IsRealHillSolOn.absolutelyContinuousOnInterval_deriv {q : ℝ → ℝ} {lam : ℝ} {y y' : ℝ → ℝ}
    {a b : ℝ} (h : IsRealHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b) :
    AbsolutelyContinuousOnInterval y' a b :=
  ((isRealHillSolOn_iff_absolutelyContinuousOnInterval h.le hq).mp h).2.1

theorem IsRealHillSolOn.ae_hasDerivAt {q : ℝ → ℝ} {lam : ℝ} {y y' : ℝ → ℝ} {a b : ℝ}
    (h : IsRealHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (y' t) t :=
  ((isRealHillSolOn_iff_absolutelyContinuousOnInterval h.le hq).mp h).2.2.1

theorem IsRealHillSolOn.ae_hasDerivAt_deriv {q : ℝ → ℝ} {lam : ℝ} {y y' : ℝ → ℝ} {a b : ℝ}
    (h : IsRealHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y' ((q t - lam) * y t) t :=
  ((isRealHillSolOn_iff_absolutelyContinuousOnInterval h.le hq).mp h).2.2.2

end ACCharacterization

section WronskianAndUniqueness

private lemma green_boundary_eq_on {q : ℝ → ℝ} {lam₁ lam₂ : ℂ} {y₁ y₁' y₂ y₂' : ℝ → ℂ}
    {a b t : ℝ} (h₁ : IsHillSolOn q lam₁ y₁ y₁' a b) (h₂ : IsHillSolOn q lam₂ y₂ y₂' a b)
    (hq : IntervalIntegrable q volume a b) (ht : t ∈ Icc a b) :
    (lam₁ - lam₂) * ∫ s in a..t, y₁ s * y₂ s =
      (y₁ t * y₂' t - y₁' t * y₂ t) - (y₁ a * y₂' a - y₁' a * y₂ a) := by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le h₁.le]; exact Icc_subset_Icc_right ht.2
  have restrict_ae {P : ℝ → Prop} (hp : ∀ᵐ s ∂volume.restrict (Icc a b), P s) :
      ∀ᵐ s, s ∈ uIoc a t → P s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hp] with s hs hst
    exact hs (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hst)))
  have hibp1 :=
    ((h₁.absolutelyContinuousOnInterval hq).mono
      hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((h₂.absolutelyContinuousOnInterval_deriv hq).mono hsub)
      (restrict_ae (h₁.ae_hasDerivAt hq)) (restrict_ae (h₂.ae_hasDerivAt_deriv hq))
  have hibp2 :=
    ((h₁.absolutelyContinuousOnInterval_deriv hq).mono
      hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((h₂.absolutelyContinuousOnInterval hq).mono hsub)
      (restrict_ae (h₁.ae_hasDerivAt_deriv hq)) (restrict_ae (h₂.ae_hasDerivAt hq))
  have hi1 : IntervalIntegrable (fun s ↦ y₁ s * (((q s : ℂ) - lam₂) * y₂ s)) volume a t :=
    (intervalIntegrable_complex_potential_mul h₁.le hq lam₂ h₂.continuousOn ht).continuousOn_mul
      ((h₁.continuousOn.mono (Icc_subset_Icc_right ht.2)).mono (by rw [uIcc_of_le ht.1]))
  have hi2 : IntervalIntegrable (fun s ↦ (((q s : ℂ) - lam₁) * y₁ s) * y₂ s) volume a t :=
    (intervalIntegrable_complex_potential_mul h₁.le hq lam₁ h₁.continuousOn ht).mul_continuousOn
      ((h₂.continuousOn.mono (Icc_subset_Icc_right ht.2)).mono (by rw [uIcc_of_le ht.1]))
  calc (lam₁ - lam₂) * ∫ s in a..t, y₁ s * y₂ s
    _ = ∫ s in a..t, (lam₁ - lam₂) * (y₁ s * y₂ s) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ = ∫ s in a..t, (y₁ s * (((q s : ℂ) - lam₂) * y₂ s) - (((q s : ℂ) - lam₁) * y₁ s) * y₂ s) :=
        intervalIntegral.integral_congr fun s _ ↦ by ring
    _ = (∫ s in a..t, y₁ s * (((q s : ℂ) - lam₂) * y₂ s)) -
          ∫ s in a..t, (((q s : ℂ) - lam₁) * y₁ s) * y₂ s := intervalIntegral.integral_sub hi1 hi2
    _ = (y₁ t * y₂' t - y₁' t * y₂ t) - (y₁ a * y₂' a - y₁' a * y₂ a) := by rw [hibp1, hibp2]; ring

/-- **Wronskian constancy for complex Carathéodory Hill solutions.** -/
theorem IsHillSolOn.wronskian_eq_const {q : ℝ → ℝ} {lam : ℂ} {y₁ y₁' y₂ y₂' : ℝ → ℂ} {a b : ℝ}
    (h₁ : IsHillSolOn q lam y₁ y₁' a b) (h₂ : IsHillSolOn q lam y₂ y₂' a b)
    (hq : IntervalIntegrable q volume a b) {t : ℝ} (ht : t ∈ Icc a b) :
    y₁ t * y₂' t - y₁' t * y₂ t = y₁ a * y₂' a - y₁' a * y₂ a := by
  have h := green_boundary_eq_on h₁ h₂ hq ht
  rw [sub_self, zero_mul] at h
  exact sub_eq_zero.mp h.symm

/-- **Wronskian constancy for real Carathéodory Hill solutions.** -/
theorem IsRealHillSolOn.wronskian_eq_const {q : ℝ → ℝ} {lam : ℝ} {y₁ y₁' y₂ y₂' : ℝ → ℝ} {a b : ℝ}
    (h₁ : IsRealHillSolOn q lam y₁ y₁' a b) (h₂ : IsRealHillSolOn q lam y₂ y₂' a b)
    (hq : IntervalIntegrable q volume a b) {t : ℝ} (ht : t ∈ Icc a b) :
    y₁ t * y₂' t - y₁' t * y₂ t = y₁ a * y₂' a - y₁' a * y₂ a := by
  apply Complex.ofReal_injective; push_cast
  exact h₁.complex.wronskian_eq_const h₂.complex hq ht

/-- **Cauchy uniqueness for complex Carathéodory Hill solutions.** -/
theorem IsHillSolOn.eqOn_zero_of_init_zero {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} {a b : ℝ}
    (h : IsHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b)
    (hy0 : y a = 0) (hy'0 : y' a = 0) : ∀ t ∈ Icc a b, y t = 0 ∧ y' t = 0 := by
  let f : ℝ → (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun t v ↦ ![v 1, ((q t : ℂ) - lam) * v 0]
  have hf := isCaratheodoryLipschitzOn_hillVec_complex q lam h.le hq
  let x₁ : ℝ → Fin 2 → ℂ := fun t ↦ ![y t, y' t]
  have hx₁ : ContinuousOn x₁ (Icc a b) :=
    continuousOn_pi.mpr fun i ↦ by
      fin_cases i <;> [exact h.continuousOn; exact h.continuousOn_deriv]
  have hsol₁ : ∀ t ∈ Icc a b, x₁ t = x₁ a + ∫ s in a..t, f s (x₁ s) := by
    intro t ht
    have hi₀ : IntervalIntegrable y' volume a t :=
      (h.continuousOn_deriv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hi₁ := intervalIntegrable_complex_potential_mul h.le hq lam h.continuousOn ht
    dsimp only [f, x₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [intervalIntegral_fin_two hi₀ hi₁]
    ext i; fin_cases i
    · simpa using h.eq_add_integral ht
    · simpa using h.deriv_eq_add_integral ht
  intro t ht
  have hbound := norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun _ _ ↦ (0 : Fin 2 → ℂ))
    (x₂ := fun _ ↦ (0 : Fin 2 → ℂ)) hf hx₁ continuousOn_const integrableOn_zero hsol₁
    (fun _ _ ↦ by simp) t ht
  have hx₁a : x₁ a = 0 := by ext i; fin_cases i <;> [exact hy0; exact hy'0]
  have hf0 : ∀ s : ℝ, ‖![(0 : ℂ), ((q s : ℂ) - lam) * 0]‖ = 0 := fun s ↦ by
    rw [mul_zero, show (![(0 : ℂ), 0] : Fin 2 → ℂ) = 0 from by ext i; fin_cases i <;> rfl,
      norm_zero]
  simp only [hx₁a, Pi.zero_apply, sub_zero, norm_zero, hf0, intervalIntegral.integral_zero,
    add_zero, zero_mul] at hbound
  have hzero : x₁ t = 0 := norm_le_zero_iff.mp hbound
  exact ⟨congrFun hzero 0, congrFun hzero 1⟩

/-- **Cauchy uniqueness for real Carathéodory Hill solutions.** -/
theorem IsRealHillSolOn.eqOn_zero_of_init_zero {q : ℝ → ℝ} {lam : ℝ} {y y' : ℝ → ℝ} {a b : ℝ}
    (h : IsRealHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b)
    (hy0 : y a = 0) (hy'0 : y' a = 0) : ∀ t ∈ Icc a b, y t = 0 ∧ y' t = 0 := by
  intro t ht
  have hc := h.complex.eqOn_zero_of_init_zero hq (by simp [hy0]) (by simp [hy'0]) t ht
  exact ⟨Complex.ofReal_eq_zero.mp hc.1, Complex.ofReal_eq_zero.mp hc.2⟩

/-- A nontrivial initial condition `(y a ≠ 0 ∨ y' a ≠ 0)` on `a < b` forces `y t ≠ 0` at some
point `t ∈ [a, b]`. -/
theorem IsHillSolOn.exists_ne_zero_of_init_ne_zero {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ}
    {a b : ℝ} (hab : a < b) (h : IsHillSolOn q lam y y' a b) (hinit : y a ≠ 0 ∨ y' a ≠ 0) :
    ∃ t ∈ Icc a b, y t ≠ 0 := by
  by_contra hzero; push Not at hzero
  have hy_a : y a = 0 := hzero a (left_mem_Icc.mpr hab.le)
  have hd0 : HasDerivWithinAt y 0 (Icc a b) a :=
    (hasDerivWithinAt_const a (Icc a b) (0 : ℂ)).congr (fun _ ht ↦ hzero _ ht) hy_a
  have hud := uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le)
  have hy'_a : y' a = 0 :=
    ((h.hasDerivWithinAt (left_mem_Icc.mpr hab.le)).derivWithin hud).symm.trans
      (hd0.derivWithin hud)
  exact hinit.elim (fun h0 ↦ h0 hy_a) (fun h0 ↦ h0 hy'_a)

end WronskianAndUniqueness

end CaratheodoryHill

/-! ### 2. Twisted, Periodic, and Antiperiodic Hill Eigenpairs -/

section TwistedEigenpairs

/-- A twisted Hill eigenpair `(y, y')` on `[0, 1]` with eigenvalue `lam` and multiplier `ε`. -/
@[expose] def IsTwistedHillEigenpair (q : ℝ → ℝ) (lam ε : ℂ) (y y' : ℝ → ℂ) : Prop :=
  (∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) ∧ IsHillSolOn q lam y y' 0 1 ∧
    y 1 = ε * y 0 ∧ y' 1 = ε * y' 0

/-- Definitional unfolding of `ODE.IsTwistedHillEigenpair`. -/
theorem isTwistedHillEigenpair_def (q : ℝ → ℝ) (lam ε : ℂ) (y y' : ℝ → ℂ) :
    IsTwistedHillEigenpair q lam ε y y' =
      ((∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) ∧ IsHillSolOn q lam y y' 0 1 ∧
        y 1 = ε * y 0 ∧ y' 1 = ε * y' 0) := rfl

/-- Characterization of `ODE.IsTwistedHillEigenpair`. -/
@[grind =]
theorem isTwistedHillEigenpair_iff {q : ℝ → ℝ} {lam ε : ℂ} {y y' : ℝ → ℂ} :
    IsTwistedHillEigenpair q lam ε y y' ↔
      (∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) ∧ IsHillSolOn q lam y y' 0 1 ∧
        y 1 = ε * y 0 ∧ y' 1 = ε * y' 0 := Iff.rfl

/-- Periodic Hill eigenpair (`ε = 1`) on `[0, 1]`. -/
abbrev IsPeriodicHillEigenpair (q : ℝ → ℝ) (lam : ℂ) (y y' : ℝ → ℂ) : Prop :=
  IsTwistedHillEigenpair q lam 1 y y'

/-- Antiperiodic Hill eigenpair (`ε = -1`) on `[0, 1]`. -/
abbrev IsAntiperiodicHillEigenpair (q : ℝ → ℝ) (lam : ℂ) (y y' : ℝ → ℂ) : Prop :=
  IsTwistedHillEigenpair q lam (-1) y y'

/-- Characterization of `ODE.IsPeriodicHillEigenpair`. -/
theorem isPeriodicHillEigenpair_iff {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} :
    IsPeriodicHillEigenpair q lam y y' ↔
      (∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) ∧ IsHillSolOn q lam y y' 0 1 ∧
        y 1 = y 0 ∧ y' 1 = y' 0 := by
  simp only [IsPeriodicHillEigenpair, isTwistedHillEigenpair_iff, one_mul]

/-- Characterization of `ODE.IsAntiperiodicHillEigenpair`. -/
theorem isAntiperiodicHillEigenpair_iff {q : ℝ → ℝ} {lam : ℂ} {y y' : ℝ → ℂ} :
    IsAntiperiodicHillEigenpair q lam y y' ↔
      (∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) ∧ IsHillSolOn q lam y y' 0 1 ∧
        y 1 = -y 0 ∧ y' 1 = -y' 0 := by
  simp only [IsAntiperiodicHillEigenpair, isTwistedHillEigenpair_iff, neg_one_mul]

section TwistedAccessors

variable {q : ℝ → ℝ} {lam ε : ℂ} {y y' : ℝ → ℂ}

theorem IsTwistedHillEigenpair.exists_ne_zero (h : IsTwistedHillEigenpair q lam ε y y') :
    ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0 := h.1

theorem IsTwistedHillEigenpair.isHillSolOn (h : IsTwistedHillEigenpair q lam ε y y') :
    IsHillSolOn q lam y y' 0 1 := h.2.1

theorem IsTwistedHillEigenpair.boundary_eq (h : IsTwistedHillEigenpair q lam ε y y') :
    y 1 = ε * y 0 := h.2.2.1

theorem IsTwistedHillEigenpair.deriv_boundary_eq (h : IsTwistedHillEigenpair q lam ε y y') :
    y' 1 = ε * y' 0 := h.2.2.2

/-- Nonzero scalar scaling preserves twisted Hill eigenpairs. -/
theorem IsTwistedHillEigenpair.const_mul (h : IsTwistedHillEigenpair q lam ε y y') {c : ℂ}
    (hc : c ≠ 0) :
    IsTwistedHillEigenpair q lam ε (fun t ↦ c * y t) (fun t ↦ c * y' t) := by
  obtain ⟨t₀, ht₀, hy₀⟩ := h.exists_ne_zero
  refine ⟨⟨t₀, ht₀, mul_ne_zero hc hy₀⟩, h.isHillSolOn.const_mul c, ?_, ?_⟩
  · dsimp only; rw [h.boundary_eq]; ring
  · dsimp only; rw [h.deriv_boundary_eq]; ring

/-- Complex conjugation maps a twisted eigenpair `(lam, ε)` to `(star lam, star ε)`. -/
theorem IsTwistedHillEigenpair.conj_complex (h : IsTwistedHillEigenpair q lam ε y y') :
    IsTwistedHillEigenpair q (star lam) (star ε) (fun t ↦ star (y t)) (fun t ↦ star (y' t)) := by
  obtain ⟨t₀, ht₀, hy₀⟩ := h.exists_ne_zero
  refine ⟨⟨t₀, ht₀, star_ne_zero.mpr hy₀⟩, h.isHillSolOn.conj_complex, ?_, ?_⟩
  · dsimp only; simp [h.boundary_eq]
  · dsimp only; simp [h.deriv_boundary_eq]

/-- Positivity of the $L^2([0, 1])$ norm squared of a twisted Hill eigenfunction. -/
theorem IsTwistedHillEigenpair.integral_norm_sq_pos (h : IsTwistedHillEigenpair q lam ε y y') :
    0 < ∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2 := by
  obtain ⟨t₀, ht₀, hy₀⟩ := h.exists_ne_zero
  exact intervalIntegral.integral_pos zero_lt_one (h.isHillSolOn.continuousOn.norm.pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨t₀, ht₀, sq_pos_of_pos (norm_pos_iff.mpr hy₀)⟩

private lemma twisted_boundary_wronskian_eq {q : ℝ → ℝ} {lam₁ lam₂ ε₁ ε₂ : ℂ}
    {y₁ y₁' y₂ y₂' : ℝ → ℂ} (h₁ : IsTwistedHillEigenpair q lam₁ ε₁ y₁ y₁')
    (h₂ : IsTwistedHillEigenpair q lam₂ ε₂ y₂ y₂') (hq : IntervalIntegrable q volume 0 1)
    (hε : ε₁ * ε₂ = 1) : (lam₁ - lam₂) * ∫ t in (0 : ℝ)..1, y₁ t * y₂ t = 0 := by
  have hgb := green_boundary_eq_on h₁.isHillSolOn h₂.isHillSolOn hq (right_mem_Icc.mpr zero_le_one)
  rw [h₁.boundary_eq, h₁.deriv_boundary_eq, h₂.boundary_eq, h₂.deriv_boundary_eq] at hgb
  have hbd : (ε₁ * y₁ 0) * (ε₂ * y₂' 0) - (ε₁ * y₁' 0) * (ε₂ * y₂ 0) -
      (y₁ 0 * y₂' 0 - y₁' 0 * y₂ 0) = 0 := by
    calc (ε₁ * y₁ 0) * (ε₂ * y₂' 0) - (ε₁ * y₁' 0) * (ε₂ * y₂ 0) - (y₁ 0 * y₂' 0 - y₁' 0 * y₂ 0)
      _ = (ε₁ * ε₂ - 1) * (y₁ 0 * y₂' 0 - y₁' 0 * y₂ 0) := by ring
      _ = 0 := by rw [hε, sub_self, zero_mul]
  rwa [hbd] at hgb

/-- **Reality of twisted Hill eigenvalues on the unit circle (`‖ε‖ = 1`).** -/
theorem IsTwistedHillEigenpair.im_eq_zero (h : IsTwistedHillEigenpair q lam ε y y')
    (hε : ‖ε‖ = 1) (hq : IntervalIntegrable q volume 0 1) : lam.im = 0 := by
  have hmul_star : ε * star ε = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hε, one_pow,
      Complex.ofReal_one]
  have h0 := twisted_boundary_wronskian_eq h h.conj_complex hq hmul_star
  have hnorm_eq : (∫ t in (0 : ℝ)..1, y t * star (y t)) =
      ((∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm_eq] at h0
  rcases mul_eq_zero.mp h0 with hlam | hint
  · have him := congrArg Complex.im hlam
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
      Complex.zero_im] at him
    linarith
  · exact absurd (Complex.ofReal_eq_zero.mp hint) h.integral_norm_sq_pos.ne'

/-- **$L^2([0, 1])$ orthogonality without conjugation** for distinct eigenvalues with
`ε₁ * ε₂ = 1`. -/
theorem IsTwistedHillEigenpair.integral_mul_eq_zero {lam₁ lam₂ : ℂ} {ε₁ ε₂ : ℂ}
    {y₁ y₁' y₂ y₂' : ℝ → ℂ} (h₁ : IsTwistedHillEigenpair q lam₁ ε₁ y₁ y₁')
    (h₂ : IsTwistedHillEigenpair q lam₂ ε₂ y₂ y₂') (hq : IntervalIntegrable q volume 0 1)
    (hne : lam₁ ≠ lam₂) (hε : ε₁ * ε₂ = 1) : ∫ t in (0 : ℝ)..1, y₁ t * y₂ t = 0 :=
  (mul_eq_zero.mp (twisted_boundary_wronskian_eq h₁ h₂ hq hε)).resolve_left (sub_ne_zero.mpr hne)

/-- **$L^2([0, 1])$ orthogonality** for distinct real eigenvalues with `ε₁ * star ε₂ = 1`. -/
theorem IsTwistedHillEigenpair.integral_mul_star_eq_zero {lam₁ lam₂ : ℝ} {ε₁ ε₂ : ℂ}
    {y₁ y₁' y₂ y₂' : ℝ → ℂ} (h₁ : IsTwistedHillEigenpair q (lam₁ : ℂ) ε₁ y₁ y₁')
    (h₂ : IsTwistedHillEigenpair q (lam₂ : ℂ) ε₂ y₂ y₂') (hq : IntervalIntegrable q volume 0 1)
    (hne : lam₁ ≠ lam₂) (hε : ε₁ * star ε₂ = 1) : ∫ t in (0 : ℝ)..1, y₁ t * star (y₂ t) = 0 := by
  have h2c : IsTwistedHillEigenpair q (lam₂ : ℂ) (star ε₂) (fun t ↦ star (y₂ t))
      (fun t ↦ star (y₂' t)) := by
    simpa only [Complex.star_def, Complex.conj_ofReal] using h₂.conj_complex
  exact h₁.integral_mul_eq_zero h2c hq (Complex.ofReal_injective.ne hne) hε

end TwistedAccessors

/-- Existence of a periodic Hill eigenpair at real spectral parameter `lam`. -/
@[expose] def IsPeriodicHillEigenvalue (q : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∃ y y', IsPeriodicHillEigenpair q lam y y'

theorem isPeriodicHillEigenvalue_def (q : ℝ → ℝ) (lam : ℝ) :
    IsPeriodicHillEigenvalue q lam = (∃ y y', IsPeriodicHillEigenpair q lam y y') := rfl

@[grind =]
theorem isPeriodicHillEigenvalue_iff {q : ℝ → ℝ} {lam : ℝ} :
    IsPeriodicHillEigenvalue q lam ↔ ∃ y y', IsPeriodicHillEigenpair q lam y y' := Iff.rfl

/-- Existence of an antiperiodic Hill eigenpair at real spectral parameter `lam`. -/
@[expose] def IsAntiperiodicHillEigenvalue (q : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∃ y y', IsAntiperiodicHillEigenpair q lam y y'

theorem isAntiperiodicHillEigenvalue_def (q : ℝ → ℝ) (lam : ℝ) :
    IsAntiperiodicHillEigenvalue q lam = (∃ y y', IsAntiperiodicHillEigenpair q lam y y') := rfl

@[grind =]
theorem isAntiperiodicHillEigenvalue_iff {q : ℝ → ℝ} {lam : ℝ} :
    IsAntiperiodicHillEigenvalue q lam ↔ ∃ y y', IsAntiperiodicHillEigenpair q lam y y' := Iff.rfl

end TwistedEigenpairs

/-! ### 3. Canonical Real Fundamental Solutions and Hill Discriminant -/

section FundamentalSolutions

private noncomputable def hillFundVec (q : ℝ → ℝ) (lam : ℝ) (v₀ : Fin 2 → ℝ) (x : ℝ) :
    Fin 2 → ℝ := by
  classical
  exact if hq : IntervalIntegrable q volume 0 1 then
    (isCaratheodoryLipschitzOn_hillVec_real q lam zero_le_one hq).forwardSol v₀ x
  else v₀

private lemma isRealHillSolOn_hillFundVec {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam : ℝ) (v₀ : Fin 2 → ℝ) :
    IsRealHillSolOn q lam (fun x ↦ hillFundVec q lam v₀ x 0)
      (fun x ↦ hillFundVec q lam v₀ x 1) 0 1 := by
  let hf := isCaratheodoryLipschitzOn_hillVec_real q lam zero_le_one hq
  have heq : ∀ x, hillFundVec q lam v₀ x = hf.forwardSol v₀ x := fun x ↦ by
    unfold hillFundVec; split_ifs; rfl
  have hcont : ContinuousOn (hillFundVec q lam v₀) (Icc 0 1) :=
    (hf.continuousOn_forwardSol v₀).congr fun x _ ↦ heq x
  have hcoord : ∀ i : Fin 2, ContinuousOn (fun x ↦ hillFundVec q lam v₀ x i) (Icc 0 1) := fun i ↦
    (continuous_apply i).comp_continuousOn hcont
  refine ⟨zero_le_one, hcoord 0, hcoord 1, fun t ht ↦ ?_⟩
  have hfwd := hf.forwardSol_eq_add_intervalIntegral v₀ t ht
  have hi0 : IntervalIntegrable (fun x ↦ hillFundVec q lam v₀ x 1) volume 0 t :=
    ((hcoord 1).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hi1 := intervalIntegrable_real_potential_mul zero_le_one hq lam (hcoord 0) ht
  have hv0 : hillFundVec q lam v₀ 0 = v₀ := by rw [heq, hf.forwardSol_initial v₀]
  have hcongr : (∫ s in (0 : ℝ)..t, ![hf.forwardSol v₀ s 1,
      (q s - lam) * hf.forwardSol v₀ s 0]) =
      ∫ s in (0 : ℝ)..t, ![hillFundVec q lam v₀ s 1,
        (q s - lam) * hillFundVec q lam v₀ s 0] :=
    intervalIntegral.integral_congr fun s _ ↦ by simp [heq]
  have hfwd' : hillFundVec q lam v₀ t =
      hillFundVec q lam v₀ 0 + ![∫ s in (0 : ℝ)..t, hillFundVec q lam v₀ s 1,
        ∫ s in (0 : ℝ)..t, (q s - lam) * hillFundVec q lam v₀ s 0] := by
    rw [← intervalIntegral_fin_two hi0 hi1, ← hcongr, hv0, heq]; exact hfwd
  exact ⟨congrFun hfwd' 0, congrFun hfwd' 1⟩

private lemma hillFundVec_zero (q : ℝ → ℝ) (lam : ℝ) (v₀ : Fin 2 → ℝ) :
    hillFundVec q lam v₀ 0 = v₀ := by
  unfold hillFundVec
  split_ifs with hq
  · exact (isCaratheodoryLipschitzOn_hillVec_real q lam zero_le_one hq).forwardSol_initial v₀
  · rfl

/-- First canonical real fundamental solution `θ(x)` with `θ(0) = 1`, `θ'(0) = 0`. -/
noncomputable def hillTheta (q : ℝ → ℝ) (lam x : ℝ) : ℝ := hillFundVec q lam ![1, 0] x 0

/-- Derivative `θ'(x)` of the first canonical real fundamental solution. -/
noncomputable def hillThetaDeriv (q : ℝ → ℝ) (lam x : ℝ) : ℝ := hillFundVec q lam ![1, 0] x 1

/-- Second canonical real fundamental solution `φ(x)` with `φ(0) = 0`, `φ'(0) = 1`. -/
noncomputable def hillPhi (q : ℝ → ℝ) (lam x : ℝ) : ℝ := hillFundVec q lam ![0, 1] x 0

/-- Derivative `φ'(x)` of the second canonical real fundamental solution. -/
noncomputable def hillPhiDeriv (q : ℝ → ℝ) (lam x : ℝ) : ℝ := hillFundVec q lam ![0, 1] x 1

/-- Fundamental matrix `[[θ, φ], [θ', φ']]` of `-y'' + q(x) y = lam * y` at `x`. -/
@[expose] noncomputable def hillFundMat (q : ℝ → ℝ) (lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then hillTheta q lam x else hillThetaDeriv q lam x)
    else (if i = 0 then hillPhi q lam x else hillPhiDeriv q lam x)

/-- Hill discriminant `Δ(q, lam) = θ(1) + φ'(1) = tr(hillFundMat q lam 1)`. -/
@[expose] noncomputable def hillDiscriminant (q : ℝ → ℝ) (lam : ℝ) : ℝ :=
  hillTheta q lam 1 + hillPhiDeriv q lam 1

/-- Definitional unfolding of `ODE.hillFundMat`. -/
theorem hillFundMat_def (q : ℝ → ℝ) (lam x : ℝ) :
    hillFundMat q lam x = Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then hillTheta q lam x else hillThetaDeriv q lam x)
      else (if i = 0 then hillPhi q lam x else hillPhiDeriv q lam x) := rfl

/-- Definitional unfolding of `ODE.hillDiscriminant`. -/
theorem hillDiscriminant_def (q : ℝ → ℝ) (lam : ℝ) :
    hillDiscriminant q lam = hillTheta q lam 1 + hillPhiDeriv q lam 1 := rfl

@[simp, grind =] theorem hillTheta_zero (q : ℝ → ℝ) (lam : ℝ) : hillTheta q lam 0 = 1 := by
  simp [hillTheta, hillFundVec_zero]

@[simp, grind =] theorem hillThetaDeriv_zero (q : ℝ → ℝ) (lam : ℝ) :
    hillThetaDeriv q lam 0 = 0 := by simp [hillThetaDeriv, hillFundVec_zero]

@[simp, grind =] theorem hillPhi_zero (q : ℝ → ℝ) (lam : ℝ) : hillPhi q lam 0 = 0 := by
  simp [hillPhi, hillFundVec_zero]

@[simp, grind =] theorem hillPhiDeriv_zero (q : ℝ → ℝ) (lam : ℝ) :
    hillPhiDeriv q lam 0 = 1 := by simp [hillPhiDeriv, hillFundVec_zero]

@[simp, grind =] theorem hillFundMat_zero (q : ℝ → ℝ) (lam : ℝ) : hillFundMat q lam 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hillFundMat]

/-- `(hillTheta q lam, hillThetaDeriv q lam)` is a real Hill solution on `[0, 1]`. -/
theorem isRealHillSolOn_hillTheta {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    IsRealHillSolOn q lam (hillTheta q lam) (hillThetaDeriv q lam) 0 1 :=
  isRealHillSolOn_hillFundVec hq lam ![1, 0]

/-- `(hillPhi q lam, hillPhiDeriv q lam)` is a real Hill solution on `[0, 1]`. -/
theorem isRealHillSolOn_hillPhi {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    IsRealHillSolOn q lam (hillPhi q lam) (hillPhiDeriv q lam) 0 1 :=
  isRealHillSolOn_hillFundVec hq lam ![0, 1]

/-- **Unit Wronskian determinant of `ODE.hillFundMat`** on `[0, 1]`. -/
theorem det_hillFundMat_eq_one {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (hillFundMat q lam x).det = 1 := by
  rw [Matrix.det_fin_two]
  dsimp [hillFundMat]
  have hw := (isRealHillSolOn_hillTheta hq lam).wronskian_eq_const
    (isRealHillSolOn_hillPhi hq lam) hq hx
  simp only [hillTheta_zero, hillPhiDeriv_zero, mul_one, hillThetaDeriv_zero, hillPhi_zero,
    mul_zero, sub_zero] at hw
  rw [mul_comm (hillPhi q lam x)]
  exact hw

/-- **Fundamental basis representation for real Hill solutions on `[0, 1]`.** -/
theorem IsRealHillSolOn.eq_linear_comb_hillTheta_hillPhi {q : ℝ → ℝ} {lam : ℝ} {y y' : ℝ → ℝ}
    (h : IsRealHillSolOn q lam y y' 0 1) (hq : IntervalIntegrable q volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    y x = y 0 * hillTheta q lam x + y' 0 * hillPhi q lam x ∧
      y' x = y 0 * hillThetaDeriv q lam x + y' 0 * hillPhiDeriv q lam x := by
  have hcomb := ((isRealHillSolOn_hillTheta hq lam).const_mul (y 0)).add
    ((isRealHillSolOn_hillPhi hq lam).const_mul (y' 0)) hq
  have hz := (h.sub hcomb hq).eqOn_zero_of_init_zero hq (by simp) (by simp) x hx
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

/-- **Fundamental basis representation for complex Hill solutions on `[0, 1]` with real `lam`.** -/
theorem IsHillSolOn.eq_linear_comb_hillTheta_hillPhi {q : ℝ → ℝ} {lam : ℝ} {y y' : ℝ → ℂ}
    (h : IsHillSolOn q (lam : ℂ) y y' 0 1) (hq : IntervalIntegrable q volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    y x = y 0 * (hillTheta q lam x : ℂ) + y' 0 * (hillPhi q lam x : ℂ) ∧
      y' x = y 0 * (hillThetaDeriv q lam x : ℂ) + y' 0 * (hillPhiDeriv q lam x : ℂ) := by
  have hcomb := ((isRealHillSolOn_hillTheta hq lam).complex.const_mul (y 0)).add
    ((isRealHillSolOn_hillPhi hq lam).complex.const_mul (y' 0)) hq
  have hz := (h.sub hcomb hq).eqOn_zero_of_init_zero hq (by simp) (by simp) x hx
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

private lemma exists_real_twisted_vec_of_charpoly_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) (ε : ℝ) (hchar : ε ^ 2 - M.trace * ε + 1 = 0) :
    ∃ c₀ c₁ : ℝ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      M 0 0 * c₀ + M 0 1 * c₁ = ε * c₀ ∧ M 1 0 * c₀ + M 1 1 * c₁ = ε * c₁ := by
  have hsub : (M 0 0 - ε) * (M 1 1 - ε) - M 0 1 * M 1 0 = 0 := by
    rw [Matrix.det_fin_two] at hdet; rw [Matrix.trace_fin_two] at hchar; linarith
  by_cases h0 : M 0 1 ≠ 0 ∨ M 0 0 - ε ≠ 0
  · exact ⟨M 0 1, -(M 0 0 - ε), h0.elim Or.inl (fun h ↦ Or.inr (neg_ne_zero.mpr h)),
      by ring, by linarith⟩
  · push Not at h0
    by_cases h1 : M 1 1 - ε ≠ 0 ∨ M 1 0 ≠ 0
    · refine ⟨M 1 1 - ε, -M 1 0, h1.elim Or.inl (fun h ↦ Or.inr (neg_ne_zero.mpr h)), ?_, by ring⟩
      linear_combination (M 1 1 - ε) * h0.2 - M 1 0 * h0.1
    · push Not at h1
      exact ⟨1, 0, Or.inl one_ne_zero, by linarith, by linarith⟩

private lemma twisted_eigenpair_iff_discriminant {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (lam ε : ℝ) :
    (∃ y y', IsTwistedHillEigenpair q (lam : ℂ) (ε : ℂ) y y') ↔
      ε ^ 2 - hillDiscriminant q lam * ε + 1 = 0 := by
  set M := hillFundMat q lam 1
  have hdet : M.det = 1 := det_hillFundMat_eq_one hq lam (right_mem_Icc.mpr zero_le_one)
  have htr : M.trace = hillDiscriminant q lam := by
    simp [M, hillFundMat, hillDiscriminant, Matrix.trace_fin_two]
  constructor
  · rintro ⟨y, y', hy⟩
    have hrep := hy.isHillSolOn.eq_linear_comb_hillTheta_hillPhi hq (right_mem_Icc.mpr zero_le_one)
    have h01 : y 0 ≠ 0 ∨ y' 0 ≠ 0 := by
      by_contra hz; push Not at hz
      obtain ⟨t, ht, hyt⟩ := hy.exists_ne_zero
      exact hyt (hy.isHillSolOn.eqOn_zero_of_init_zero hq hz.1 hz.2 t ht).1
    have hb1 : ((hillTheta q lam 1 : ℂ) - ε) * y 0 + (hillPhi q lam 1 : ℂ) * y' 0 = 0 := by
      have h := hy.boundary_eq; rw [hrep.1] at h; linear_combination h
    have hb2 : (hillThetaDeriv q lam 1 : ℂ) * y 0 +
        ((hillPhiDeriv q lam 1 : ℂ) - ε) * y' 0 = 0 := by
      have h := hy.deriv_boundary_eq; rw [hrep.2] at h; linear_combination h
    have hdet' : hillTheta q lam 1 * hillPhiDeriv q lam 1 -
        hillPhi q lam 1 * hillThetaDeriv q lam 1 = 1 := by
      simpa [M, Matrix.det_fin_two, hillFundMat] using hdet
    have hdetc' : (hillTheta q lam 1 : ℂ) * (hillPhiDeriv q lam 1 : ℂ) -
        (hillPhi q lam 1 : ℂ) * (hillThetaDeriv q lam 1 : ℂ) = 1 := by exact_mod_cast hdet'
    have hdetc : (((hillTheta q lam 1 : ℂ) - ε) * ((hillPhiDeriv q lam 1 : ℂ) - ε) -
        (hillPhi q lam 1 : ℂ) * (hillThetaDeriv q lam 1 : ℂ)) =
        (((ε ^ 2 - hillDiscriminant q lam * ε + 1 : ℝ) : ℂ)) := by
      rw [hillDiscriminant_def]; push_cast; linear_combination hdetc'
    have hmul0 : ((ε ^ 2 - hillDiscriminant q lam * ε + 1 : ℝ) : ℂ) * y 0 = 0 := by
      rw [← hdetc]
      linear_combination ((hillPhiDeriv q lam 1 : ℂ) - ε) * hb1 - (hillPhi q lam 1 : ℂ) * hb2
    have hmul1 : ((ε ^ 2 - hillDiscriminant q lam * ε + 1 : ℝ) : ℂ) * y' 0 = 0 := by
      rw [← hdetc]
      linear_combination -(hillThetaDeriv q lam 1 : ℂ) * hb1 +
        ((hillTheta q lam 1 : ℂ) - ε) * hb2
    exact h01.elim
      (fun h0 ↦ Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right h0))
      (fun h1 ↦ Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul1).resolve_right h1))
  · intro hchar
    obtain ⟨c₀, c₁, hc, hM0, hM1⟩ :=
      exists_real_twisted_vec_of_charpoly_eq_zero hdet ε (by rwa [htr])
    have hsol := (((isRealHillSolOn_hillTheta hq lam).const_mul c₀).add
      ((isRealHillSolOn_hillPhi hq lam).const_mul c₁) hq).complex
    obtain ⟨t, ht, hyt⟩ := hsol.exists_ne_zero_of_init_ne_zero zero_lt_one (by simpa using hc)
    refine ⟨_, _, ⟨t, ht, hyt⟩, hsol, ?_, ?_⟩
    · simp only [hillTheta_zero, mul_one, hillPhi_zero, mul_zero, add_zero]
      have hM0' : hillTheta q lam 1 * c₀ + hillPhi q lam 1 * c₁ = ε * c₀ := by
        simpa [M, hillFundMat] using hM0
      norm_cast; linarith
    · simp only [hillThetaDeriv_zero, mul_zero, hillPhiDeriv_zero, mul_one, zero_add]
      have hM1' : hillThetaDeriv q lam 1 * c₀ + hillPhiDeriv q lam 1 * c₁ = ε * c₁ := by
        simpa [M, hillFundMat] using hM1
      norm_cast; linarith

/-- **Discriminant characterization of periodic Hill eigenvalues.** -/
theorem isPeriodicHillEigenvalue_iff_hillDiscriminant_eq_two {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    IsPeriodicHillEigenvalue q lam ↔ hillDiscriminant q lam = 2 := by
  have h := twisted_eigenpair_iff_discriminant hq lam 1
  simp only [Complex.ofReal_one] at h; rw [isPeriodicHillEigenvalue_iff, h]
  constructor <;> intro h' <;> linarith

/-- **Discriminant characterization of antiperiodic Hill eigenvalues.** -/
theorem isAntiperiodicHillEigenvalue_iff_hillDiscriminant_eq_neg_two {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    IsAntiperiodicHillEigenvalue q lam ↔ hillDiscriminant q lam = -2 := by
  have h := twisted_eigenpair_iff_discriminant hq lam (-1)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at h; rw [isAntiperiodicHillEigenvalue_iff, h]
  constructor <;> intro h' <;> linarith

private lemma exists_normalized_of_twisted {q : ℝ → ℝ} {lam ε : ℂ} {y₀ y₀' : ℝ → ℂ}
    (h : IsTwistedHillEigenpair q lam ε y₀ y₀') :
    ∃ y y', IsTwistedHillEigenpair q lam ε y y' ∧ ∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2 = 1 := by
  have hpos := h.integral_norm_sq_pos
  set I := ∫ t in (0 : ℝ)..1, ‖y₀ t‖ ^ 2
  set c : ℝ := (Real.sqrt I)⁻¹
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  refine ⟨fun t ↦ (c : ℂ) * y₀ t, fun t ↦ (c : ℂ) * y₀' t, h.const_mul hc_ne, ?_⟩
  simp_rw [fun t ↦ show ‖(c : ℂ) * y₀ t‖ ^ 2 = c ^ 2 * ‖y₀ t‖ ^ 2 by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs],
    intervalIntegral.integral_const_mul]
  change c ^ 2 * I = 1; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Existence of a unit-$L^2$ normalized periodic eigenpair when `hillDiscriminant q lam = 2`. -/
theorem exists_normalized_periodic_eigenpair {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {lam : ℝ} (hΔ : hillDiscriminant q lam = 2) :
    ∃ y y', IsPeriodicHillEigenpair q lam y y' ∧ ∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2 = 1 :=
  exists_normalized_of_twisted
    ((isPeriodicHillEigenvalue_iff_hillDiscriminant_eq_two hq lam).mpr hΔ).choose_spec.choose_spec

/-- Existence of a unit-$L^2$ normalized antiperiodic eigenpair when
`hillDiscriminant q lam = -2`. -/
theorem exists_normalized_antiperiodic_eigenpair {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {lam : ℝ} (hΔ : hillDiscriminant q lam = -2) :
    ∃ y y', IsAntiperiodicHillEigenpair q lam y y' ∧ ∫ t in (0 : ℝ)..1, ‖y t‖ ^ 2 = 1 :=
  exists_normalized_of_twisted
    ((isAntiperiodicHillEigenvalue_iff_hillDiscriminant_eq_neg_two hq
      lam).mpr hΔ).choose_spec.choose_spec

private lemma wronskian_init_ne_zero_of_orthonormal {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {lam ε₁ ε₂ : ℂ} {y₁ y₁' y₂ y₂' : ℝ → ℂ}
    (h₁ : IsTwistedHillEigenpair q lam ε₁ y₁ y₁') (h₂ : IsTwistedHillEigenpair q lam ε₂ y₂ y₂')
    (hn₁ : ∫ t in (0 : ℝ)..1, ‖y₁ t‖ ^ 2 = 1) (horth : ∫ t in (0 : ℝ)..1, y₁ t * star (y₂ t) = 0) :
    y₁ 0 * y₂' 0 - y₁' 0 * y₂ 0 ≠ 0 := by
  intro hd0
  have h01 : y₁ 0 ≠ 0 ∨ y₁' 0 ≠ 0 := by
    by_contra hz; push Not at hz
    obtain ⟨t, ht, hyt⟩ := h₁.exists_ne_zero
    exact hyt (h₁.isHillSolOn.eqOn_zero_of_init_zero hq hz.1 hz.2 t ht).1
  obtain ⟨c, hc0, hc1⟩ : ∃ c : ℂ, y₂ 0 = c * y₁ 0 ∧ y₂' 0 = c * y₁' 0 := by
    by_cases h0 : y₁ 0 = 0
    · have h1 := h01.resolve_left (not_not.mpr h0)
      have hy20 : y₂ 0 = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp (by simpa [h0] using hd0))).resolve_left h1
      exact ⟨y₂' 0 / y₁' 0, by simp [h0, hy20], (div_mul_cancel₀ _ h1).symm⟩
    · refine ⟨y₂ 0 / y₁ 0, (div_mul_cancel₀ _ h0).symm, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination hd0
  have heq_y : ∀ t ∈ Icc (0 : ℝ) 1, y₂ t = c * y₁ t := fun t ht ↦ sub_eq_zero.mp
    ((h₂.isHillSolOn.sub (h₁.isHillSolOn.const_mul c) hq).eqOn_zero_of_init_zero hq
      (sub_eq_zero.mpr hc0) (sub_eq_zero.mpr hc1) t ht).1
  have hnorm_eq : ∫ t in (0 : ℝ)..1, y₁ t * star (y₂ t) =
      star c * ((∫ t in (0 : ℝ)..1, ‖y₁ t‖ ^ 2 : ℝ) : ℂ) := by
    have hcongr : ∫ t in (0 : ℝ)..1, y₁ t * star (y₂ t) =
        ∫ t in (0 : ℝ)..1, star c * ((‖y₁ t‖ ^ 2 : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [heq_y t ht, star_mul, Complex.star_def,
        show y₁ t * ((starRingEnd ℂ) (y₁ t) * (starRingEnd ℂ) c) =
          (starRingEnd ℂ) c * (y₁ t * (starRingEnd ℂ) (y₁ t)) from by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [hnorm_eq, hn₁, Complex.ofReal_one, mul_one] at horth
  obtain ⟨t, ht, hyt⟩ := h₂.exists_ne_zero
  exact hyt (by rw [heq_y t ht, star_eq_zero.mp horth, zero_mul])

private lemma exists_two_orthonormal_twisted_eigenpairs_iff {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam s : ℝ) :
    hillFundMat q lam 1 = s • (1 : Matrix (Fin 2) (Fin 2) ℝ) ↔
      ∃ y₁ y₁' y₂ y₂',
        IsTwistedHillEigenpair q (lam : ℂ) (s : ℂ) y₁ y₁' ∧
        IsTwistedHillEigenpair q (lam : ℂ) (s : ℂ) y₂ y₂' ∧
        (∫ t in (0 : ℝ)..1, ‖y₁ t‖ ^ 2 = 1) ∧
        (∫ t in (0 : ℝ)..1, ‖y₂ t‖ ^ 2 = 1) ∧
        (∫ t in (0 : ℝ)..1, y₁ t * star (y₂ t) = 0) := by
  constructor
  · intro hM
    have hθ1 : hillTheta q lam 1 = s := by
      have := congrFun (congrFun hM 0) 0; simpa [hillFundMat] using this
    have hθ'1 : hillThetaDeriv q lam 1 = 0 := by
      have := congrFun (congrFun hM 1) 0; simpa [hillFundMat] using this
    have hφ1 : hillPhi q lam 1 = 0 := by
      have := congrFun (congrFun hM 0) 1; simpa [hillFundMat] using this
    have hφ'1 : hillPhiDeriv q lam 1 = s := by
      have := congrFun (congrFun hM 1) 1; simpa [hillFundMat] using this
    have hθ_r := isRealHillSolOn_hillTheta hq lam
    have hφ_r := isRealHillSolOn_hillPhi hq lam
    have hθ_pos : 0 < ∫ t in (0 : ℝ)..1, hillTheta q lam t ^ 2 :=
      intervalIntegral.integral_pos zero_lt_one (hθ_r.continuousOn.pow 2)
        (fun _ _ ↦ sq_nonneg _) ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
    set I₁ := ∫ t in (0 : ℝ)..1, hillTheta q lam t ^ 2
    set c₁ := (Real.sqrt I₁)⁻¹
    let u₁ : ℝ → ℝ := fun t ↦ c₁ * hillTheta q lam t
    let u₁' : ℝ → ℝ := fun t ↦ c₁ * hillThetaDeriv q lam t
    have hu₁_r := hθ_r.const_mul c₁
    have hu₁_norm : ∫ t in (0 : ℝ)..1, u₁ t ^ 2 = 1 := by
      simp_rw [u₁, mul_pow, intervalIntegral.integral_const_mul]
      change c₁ ^ 2 * I₁ = 1; rw [inv_pow, Real.sq_sqrt hθ_pos.le, inv_mul_cancel₀ hθ_pos.ne']
    set α : ℝ := ∫ t in (0 : ℝ)..1, hillPhi q lam t * u₁ t
    let w : ℝ → ℝ := fun t ↦ hillPhi q lam t - α * u₁ t
    let w' : ℝ → ℝ := fun t ↦ hillPhiDeriv q lam t - α * u₁' t
    have hw_r := hφ_r.sub (hu₁_r.const_mul α) hq
    have hw'0 : w' 0 ≠ 0 := by dsimp [w', u₁']; simp
    obtain ⟨t₂, ht₂, hwt₂⟩ := hw_r.complex.exists_ne_zero_of_init_ne_zero zero_lt_one
      (Or.inr (Complex.ofReal_ne_zero.mpr hw'0))
    have hw_pos : 0 < ∫ t in (0 : ℝ)..1, w t ^ 2 :=
      intervalIntegral.integral_pos zero_lt_one (hw_r.continuousOn.pow 2)
        (fun _ _ ↦ sq_nonneg _) ⟨t₂, ht₂, sq_pos_iff.mpr (Complex.ofReal_ne_zero.mp hwt₂)⟩
    set I₂ := ∫ t in (0 : ℝ)..1, w t ^ 2
    set c₂ := (Real.sqrt I₂)⁻¹
    let u₂ : ℝ → ℝ := fun t ↦ c₂ * w t
    let u₂' : ℝ → ℝ := fun t ↦ c₂ * w' t
    have hu₂_norm : ∫ t in (0 : ℝ)..1, u₂ t ^ 2 = 1 := by
      simp_rw [u₂, mul_pow, intervalIntegral.integral_const_mul]
      change c₂ ^ 2 * I₂ = 1; rw [inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    have hc₁_ne : c₁ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hθ_pos).ne'
    have hc₂_ne : c₂ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hw_pos).ne'
    have hu₁_eig : IsTwistedHillEigenpair q (lam : ℂ) (s : ℂ)
        (fun t ↦ (u₁ t : ℂ)) (fun t ↦ (u₁' t : ℂ)) :=
      ⟨⟨0, left_mem_Icc.mpr zero_le_one, Complex.ofReal_ne_zero.mpr (by simp [u₁, hc₁_ne])⟩,
        hu₁_r.complex, by simp [u₁, hθ1]; ring, by simp [u₁', hθ'1]⟩
    have hu₂_eig : IsTwistedHillEigenpair q (lam : ℂ) (s : ℂ)
        (fun t ↦ (u₂ t : ℂ)) (fun t ↦ (u₂' t : ℂ)) :=
      ⟨⟨t₂, ht₂, Complex.ofReal_ne_zero.mpr (mul_ne_zero hc₂_ne (Complex.ofReal_ne_zero.mp hwt₂))⟩,
        (hw_r.const_mul c₂).complex,
        by simp [u₂, w, u₁, hφ1, hθ1]; ring, by simp [u₂', w', u₁', hφ'1, hθ'1]; ring⟩
    have horth : ∫ t in (0 : ℝ)..1, (u₁ t : ℂ) * star (u₂ t : ℂ) = 0 := by
      have hiφ : IntervalIntegrable (fun t ↦ u₁ t * hillPhi q lam t) volume 0 1 :=
        (hu₁_r.continuousOn.mul hφ_r.continuousOn).intervalIntegrable_of_Icc zero_le_one
      have hi1 : IntervalIntegrable (fun t ↦ u₁ t * (α * u₁ t)) volume 0 1 :=
        (hu₁_r.continuousOn.mul (continuousOn_const.mul
          hu₁_r.continuousOn)).intervalIntegrable_of_Icc zero_le_one
      have hr_orth : ∫ t in (0 : ℝ)..1, u₁ t * u₂ t = 0 := by
        simp_rw [u₂, w, show ∀ t, u₁ t * (c₂ * (hillPhi q lam t - α * u₁ t)) =
          c₂ * (u₁ t * hillPhi q lam t - u₁ t * (α * u₁ t)) from fun _ ↦ by ring]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hiφ hi1,
          show ∫ t in (0 : ℝ)..1, u₁ t * hillPhi q lam t = α by simp [α, mul_comm],
          show ∫ t in (0 : ℝ)..1, u₁ t * (α * u₁ t) = α by
            have : (fun t ↦ u₁ t * (α * u₁ t)) = fun t ↦ α * u₁ t ^ 2 := by ext t; ring
            rw [this, intervalIntegral.integral_const_mul, hu₁_norm, mul_one],
          sub_self, mul_zero]
      have hcast : (fun t ↦ (u₁ t : ℂ) * star (u₂ t : ℂ)) =
          fun t ↦ ((u₁ t * u₂ t : ℝ) : ℂ) := by ext t; simp [Complex.conj_ofReal]
      rw [hcast, intervalIntegral.integral_ofReal, hr_orth, Complex.ofReal_zero]
    refine ⟨_, _, _, _, hu₁_eig, hu₂_eig, ?_, ?_, horth⟩
    · simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu₁_norm
    · simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu₂_norm
  · rintro ⟨y₁, y₁', y₂, y₂', h₁, h₂, hn₁, -, horth⟩
    have hrep₁ := h₁.isHillSolOn.eq_linear_comb_hillTheta_hillPhi hq (right_mem_Icc.mpr zero_le_one)
    have hrep₂ := h₂.isHillSolOn.eq_linear_comb_hillTheta_hillPhi hq (right_mem_Icc.mpr zero_le_one)
    have hd_ne := wronskian_init_ne_zero_of_orthonormal hq h₁ h₂ hn₁ horth
    let M : Matrix (Fin 2) (Fin 2) ℂ := (hillFundMat q lam 1).map Complex.ofReal
    let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then y₁ 0 else y₁' 0) else (if i = 0 then y₂ 0 else y₂' 0)
    have hVdet : V.det = y₁ 0 * y₂' 0 - y₁' 0 * y₂ 0 := by rw [Matrix.det_fin_two]; simp [V]; ring
    have hMV : M * V = (s : ℂ) • V := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, V, Matrix.mul_apply, Fin.sum_univ_two, hillFundMat]
      · linear_combination h₁.boundary_eq - hrep₁.1
      · linear_combination h₂.boundary_eq - hrep₂.1
      · linear_combination h₁.deriv_boundary_eq - hrep₁.2
      · linear_combination h₂.deriv_boundary_eq - hrep₂.2
    have hMul := congrArg (fun X ↦ X * V.adjugate) hMV
    simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hVdet, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one] at hMul
    ext i j
    have hij := congrFun (congrFun hMul i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    rw [mul_left_comm] at hij
    have hij' := mul_left_cancel₀ hd_ne hij
    simp only [M, Matrix.map_apply, Matrix.one_apply] at hij'
    fin_cases i <;> fin_cases j <;>
      exact Complex.ofReal_injective (by simpa [Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply] using hij')

/-- **Geometric multiplicity two characterization for periodic eigenvalues.** -/
theorem exists_two_orthonormal_periodic_eigenpairs_iff {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    hillFundMat q lam 1 = 1 ↔
      ∃ y₁ y₁' y₂ y₂',
        IsPeriodicHillEigenpair q lam y₁ y₁' ∧
        IsPeriodicHillEigenpair q lam y₂ y₂' ∧
        (∫ t in (0 : ℝ)..1, ‖y₁ t‖ ^ 2 = 1) ∧
        (∫ t in (0 : ℝ)..1, ‖y₂ t‖ ^ 2 = 1) ∧
        (∫ t in (0 : ℝ)..1, y₁ t * star (y₂ t) = 0) := by
  simpa using exists_two_orthonormal_twisted_eigenpairs_iff hq lam 1

/-- **Geometric multiplicity two characterization for antiperiodic eigenvalues.** -/
theorem exists_two_orthonormal_antiperiodic_eigenpairs_iff {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    hillFundMat q lam 1 = -1 ↔
      ∃ y₁ y₁' y₂ y₂',
        IsAntiperiodicHillEigenpair q lam y₁ y₁' ∧
        IsAntiperiodicHillEigenpair q lam y₂ y₂' ∧
        (∫ t in (0 : ℝ)..1, ‖y₁ t‖ ^ 2 = 1) ∧
        (∫ t in (0 : ℝ)..1, ‖y₂ t‖ ^ 2 = 1) ∧
        (∫ t in (0 : ℝ)..1, y₁ t * star (y₂ t) = 0) := by
  simpa [neg_one_smul] using exists_two_orthonormal_twisted_eigenpairs_iff hq lam (-1)

end FundamentalSolutions

/-! ### 4. Variation-of-Constants Formulas and Concrete Witnesses -/

section VariationOfConstants

private lemma voc_general {q y y' f g : ℝ → ℝ} {lam a b t : ℝ}
    (h : IsRealHillSolOn q lam y y' a b) (hq : IntervalIntegrable q volume a b)
    (ht : t ∈ Icc a b) (hf : Continuous f) (hg : Continuous g)
    (hdf : ∀ τ, HasDerivAt f (-g τ) τ) (hdg : ∀ τ, HasDerivAt g (lam * f τ) τ) :
    y' t * f t + y t * g t - (y' a * f a + y a * g a) =
      ∫ τ in a..t, f τ * q τ * y τ := by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le h.le]; exact Icc_subset_Icc_right ht.2
  have hf_ac := hf.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    countable_empty (fun τ _ ↦ hdf τ) (hg.neg.intervalIntegrable a t)
  have hg_ac := hg.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    countable_empty (fun τ _ ↦ hdg τ) ((continuous_const.mul hf).intervalIntegrable a t)
  have hu_ac := (((h.absolutelyContinuousOnInterval_deriv hq).mono hsub).mul hf_ac).add
    (((h.absolutelyContinuousOnInterval hq).mono hsub).mul hg_ac)
  have hu_d : ∀ᵐ τ, τ ∈ uIoc a t →
      HasDerivAt (fun τ ↦ y' τ * f τ + y τ * g τ) (f τ * q τ * y τ) τ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (h.ae_hasDerivAt hq),
      (ae_restrict_iff' measurableSet_Icc).mp (h.ae_hasDerivAt_deriv hq)] with τ hτ hτ' hmem
    have hτb : τ ∈ Icc a b :=
      Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hmem))
    exact (((hτ' hτb).mul (hdf τ)).add ((hτ hτb).mul (hdg τ))).congr_deriv (by ring)
  exact (hu_ac.integral_eq_sub_of_ae_hasDerivAt hu_d).symm

/-- **Trigonometric variation-of-constants formula** for `IsRealHillSolOn q (s ^ 2)` (`s ≠ 0`). -/
theorem IsRealHillSolOn.eq_voc_trig {q y y' : ℝ → ℝ} {a b s : ℝ} (hs : s ≠ 0)
    (h : IsRealHillSolOn q (s ^ 2) y y' a b) (hq : IntervalIntegrable q volume a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    y t = y a * Real.cos (s * (t - a)) + (y' a / s) * Real.sin (s * (t - a)) +
      (∫ τ in a..t, Real.sin (s * (t - τ)) * q τ * y τ) / s := by
  have hl : ∀ τ, HasDerivAt (fun x ↦ s * (t - x)) (-s) τ := fun τ ↦ by
    simpa using ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul s
  have hvoc := voc_general h hq ht (by fun_prop) (by fun_prop)
    (fun τ ↦ (hl τ).sin.congr_deriv (by ring))
    (fun τ ↦ ((hl τ).cos.const_mul s).congr_deriv (by ring))
  simp only [sub_self, mul_zero, Real.sin_zero, mul_one, Real.cos_zero, zero_add] at hvoc
  field_simp [hs]; linarith

/-- **Derivative trigonometric variation-of-constants formula** for `IsRealHillSolOn q (s ^ 2)`. -/
theorem IsRealHillSolOn.deriv_eq_voc_trig {q y y' : ℝ → ℝ} {a b : ℝ} (s : ℝ)
    (h : IsRealHillSolOn q (s ^ 2) y y' a b) (hq : IntervalIntegrable q volume a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    y' t = -s * y a * Real.sin (s * (t - a)) + y' a * Real.cos (s * (t - a)) +
      ∫ τ in a..t, Real.cos (s * (t - τ)) * q τ * y τ := by
  have hl : ∀ τ, HasDerivAt (fun x ↦ s * (t - x)) (-s) τ := fun τ ↦ by
    simpa using ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul s
  have hvoc := voc_general h hq ht (by fun_prop) (by fun_prop)
    (fun τ ↦ (hl τ).cos.congr_deriv (by ring))
    (fun τ ↦ ((hl τ).sin.const_mul (-s)).congr_deriv (by ring))
  simp only [sub_self, mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero] at hvoc
  linarith

/-- **Hyperbolic variation-of-constants formula** for `IsRealHillSolOn q (-s ^ 2)` (`s ≠ 0`). -/
theorem IsRealHillSolOn.eq_voc_hyp {q y y' : ℝ → ℝ} {a b s : ℝ} (hs : s ≠ 0)
    (h : IsRealHillSolOn q (-(s ^ 2)) y y' a b) (hq : IntervalIntegrable q volume a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    y t = y a * Real.cosh (s * (t - a)) + (y' a / s) * Real.sinh (s * (t - a)) +
      (∫ τ in a..t, Real.sinh (s * (t - τ)) * q τ * y τ) / s := by
  have hl : ∀ τ, HasDerivAt (fun x ↦ s * (t - x)) (-s) τ := fun τ ↦ by
    simpa using ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul s
  have hvoc := voc_general h hq ht (by fun_prop) (by fun_prop)
    (fun τ ↦ (hl τ).sinh.congr_deriv (by ring))
    (fun τ ↦ ((hl τ).cosh.const_mul s).congr_deriv (by ring))
  simp only [sub_self, mul_zero, Real.sinh_zero, Real.cosh_zero, mul_one, zero_add] at hvoc
  field_simp [hs]; linarith

/-- **Derivative hyperbolic variation-of-constants formula** for `IsRealHillSolOn q (-s ^ 2)`. -/
theorem IsRealHillSolOn.deriv_eq_voc_hyp {q y y' : ℝ → ℝ} {a b : ℝ} (s : ℝ)
    (h : IsRealHillSolOn q (-(s ^ 2)) y y' a b) (hq : IntervalIntegrable q volume a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    y' t = s * y a * Real.sinh (s * (t - a)) + y' a * Real.cosh (s * (t - a)) +
      ∫ τ in a..t, Real.cosh (s * (t - τ)) * q τ * y τ := by
  have hl : ∀ τ, HasDerivAt (fun x ↦ s * (t - x)) (-s) τ := fun τ ↦ by
    simpa using ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul s
  have hvoc := voc_general h hq ht (by fun_prop) (by fun_prop)
    (fun τ ↦ (hl τ).cosh.congr_deriv (by ring))
    (fun τ ↦ ((hl τ).sinh.const_mul s).congr_deriv (by ring))
  simp only [sub_self, mul_zero, Real.cosh_zero, mul_one, Real.sinh_zero, add_zero] at hvoc
  linarith

end VariationOfConstants

section Witnesses

private lemma hillDiscriminant_const_shift (c lam : ℝ) :
    hillDiscriminant (fun _ ↦ c) (c + lam) = hillDiscriminant 0 lam := by
  have hq0 : IntervalIntegrable (0 : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1)
  have hqc : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 1 := intervalIntegrable_const
  have hθ0 : IsRealHillSolOn (fun _ ↦ c) (c + lam) (hillTheta 0 lam) (hillThetaDeriv 0 lam) 0 1 :=
    ⟨zero_le_one, (isRealHillSolOn_hillTheta hq0 lam).continuousOn,
      (isRealHillSolOn_hillTheta hq0 lam).continuousOn_deriv, fun t ht ↦
      ⟨(isRealHillSolOn_hillTheta hq0 lam).eq_add_integral ht, by
        simpa [sub_add_cancel_left] using
          (isRealHillSolOn_hillTheta hq0 lam).deriv_eq_add_integral ht⟩⟩
  have hφ0 : IsRealHillSolOn (fun _ ↦ c) (c + lam) (hillPhi 0 lam) (hillPhiDeriv 0 lam) 0 1 :=
    ⟨zero_le_one, (isRealHillSolOn_hillPhi hq0 lam).continuousOn,
      (isRealHillSolOn_hillPhi hq0 lam).continuousOn_deriv, fun t ht ↦
      ⟨(isRealHillSolOn_hillPhi hq0 lam).eq_add_integral ht, by
        simpa [sub_add_cancel_left] using
          (isRealHillSolOn_hillPhi hq0 lam).deriv_eq_add_integral ht⟩⟩
  have hθ_eq := ((isRealHillSolOn_hillTheta hqc (c + lam)).sub hθ0 hqc).eqOn_zero_of_init_zero hqc
    (by simp) (by simp) 1 (right_mem_Icc.mpr zero_le_one)
  have hφ_eq := ((isRealHillSolOn_hillPhi hqc (c + lam)).sub hφ0 hqc).eqOn_zero_of_init_zero hqc
    (by simp) (by simp) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [hillDiscriminant_def, sub_eq_zero.mp hθ_eq.1, sub_eq_zero.mp hφ_eq.2]

/-- **Free potential discriminant:** `hillDiscriminant 0 (s ^ 2) = 2 * Real.cos s`. -/
theorem hillDiscriminant_zero_sq (s : ℝ) :
    hillDiscriminant 0 (s ^ 2) = 2 * Real.cos s := by
  have hq0 : IntervalIntegrable (0 : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1)
  by_cases hs : s = 0
  · subst hs; rw [zero_pow two_ne_zero]
    have hθ : IsRealHillSolOn 0 0 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 1 :=
      ⟨zero_le_one, continuousOn_const, continuousOn_const, fun t _ ↦ by simp⟩
    have hφ : IsRealHillSolOn 0 0 (fun x ↦ x) (fun _ ↦ (1 : ℝ)) 0 1 :=
      ⟨zero_le_one, continuousOn_id, continuousOn_const, fun t _ ↦ by simp⟩
    have hθ_eq := ((isRealHillSolOn_hillTheta hq0 0).sub hθ hq0).eqOn_zero_of_init_zero hq0
      (by simp) (by simp) 1 (right_mem_Icc.mpr zero_le_one)
    have hφ_eq := ((isRealHillSolOn_hillPhi hq0 0).sub hφ hq0).eqOn_zero_of_init_zero hq0
      (by simp) (by simp) 1 (right_mem_Icc.mpr zero_le_one)
    rw [hillDiscriminant_def, sub_eq_zero.mp hθ_eq.1, sub_eq_zero.mp hφ_eq.2]; norm_num
  · have hθ := (isRealHillSolOn_hillTheta hq0 (s ^ 2)).eq_voc_trig hs hq0
      (right_mem_Icc.mpr zero_le_one)
    have hφ := (isRealHillSolOn_hillPhi hq0 (s ^ 2)).deriv_eq_voc_trig s hq0
      (right_mem_Icc.mpr zero_le_one)
    simp only [hillTheta_zero, hillThetaDeriv_zero, hillPhi_zero, hillPhiDeriv_zero,
      sub_zero, mul_one, zero_div, zero_mul, Pi.zero_apply, mul_zero,
      intervalIntegral.integral_zero, add_zero, one_mul] at hθ hφ
    rw [hillDiscriminant_def, hθ, hφ]; ring

/-- **Free periodic eigenvalues:** `(2 * k * π)^2` is a periodic Hill eigenvalue for `q = 0`. -/
theorem isPeriodicHillEigenvalue_zero_two_mul_pi_sq (k : ℤ) :
    IsPeriodicHillEigenvalue 0 ((2 * k * Real.pi) ^ 2) := by
  have hq0 : IntervalIntegrable (0 : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1)
  rw [isPeriodicHillEigenvalue_iff_hillDiscriminant_eq_two hq0, hillDiscriminant_zero_sq,
    show (2 * (k : ℝ) * Real.pi) = (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_int_mul_two_pi, mul_one]

/-- **Free non-periodic frequency witness:** `π^2` is not a periodic Hill eigenvalue
for `q = 0`. -/
theorem not_isPeriodicHillEigenvalue_zero_pi_sq :
    ¬ IsPeriodicHillEigenvalue 0 (Real.pi ^ 2) := by
  have hq0 : IntervalIntegrable (0 : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1)
  rw [isPeriodicHillEigenvalue_iff_hillDiscriminant_eq_two hq0, hillDiscriminant_zero_sq,
    Real.cos_pi]
  norm_num

/-- **Constant potential discriminant:**
`hillDiscriminant (fun _ ↦ 1) (1 + s ^ 2) = 2 * Real.cos s`. -/
theorem hillDiscriminant_const_one_add_sq (s : ℝ) :
    hillDiscriminant (fun _ ↦ 1) (1 + s ^ 2) = 2 * Real.cos s := by
  rw [hillDiscriminant_const_shift 1 (s ^ 2), hillDiscriminant_zero_sq]

end Witnesses

end ODE
