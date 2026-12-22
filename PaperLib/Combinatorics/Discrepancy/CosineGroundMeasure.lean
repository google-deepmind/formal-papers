module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Dirichlet Cosine Ground-State Measure and Total-Variation Shift Bound

One-dimensional and tensorized Dirichlet cosine ground-state waves, densities, probability
measures on $[-L, L]^D$, and the $L^2$ Fisher-information total-variation shift inequality.

## Main definitions

* `PaperLib.Discrepancy.cosineGroundWave`, `PaperLib.Discrepancy.cosineGroundWaveDeriv`,
  `PaperLib.Discrepancy.cosineGroundDensity`: 1D cosine ground-state wave, derivative, and density.
* `PaperLib.Discrepancy.cosineCubeWave`, `PaperLib.Discrepancy.cosineCubeDensity`,
  `PaperLib.Discrepancy.cosineCubeMeasure`: product cosine ground-state wave, density, and measure.

## Main results

* `PaperLib.Discrepancy.integral_cosineGroundDensity`,
  `PaperLib.Discrepancy.integral_cosineGroundWave_mul_deriv`,
  `PaperLib.Discrepancy.integral_cosineGroundWaveDeriv_sq`: $L^2$ normalization and gradient
  identities.
* `PaperLib.Discrepancy.integrable_cosineCubeDensity`,
  `PaperLib.Discrepancy.isProbabilityMeasure_cosineCubeMeasure`,
  `PaperLib.Discrepancy.tv_shift_cosineCubeDensity_le`: integrability, product ground-state
  probability measure, and total-variation shift bound.

## References

* Smirnov, G. and Vershynin, R. (2026), *Discrepancy and Fisher information*.
* Gleb Smirnov, Roman Vershynin, *Random sets are close to low-discrepancy sets*,
  arXiv:2607.12263 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace PaperLib.Discrepancy

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

private lemma integrable_of_bounded_on {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} [IsFiniteMeasure (μ.restrict S)] {C : ℝ} {f : α → ℝ} (hm : Measurable f)
    (hs : ∀ᵐ x ∂μ, x ∉ S → f x = 0) (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  IntegrableOn.integrable_of_ae_notMem_eq_zero (Integrable.of_mem_Icc (-C) C (μ := μ.restrict S)
    hm.aemeasurable (Filter.Eventually.of_forall fun x ↦ abs_le.mp (hb x))) hs

section CosineGround1D

/-- The 1D Dirichlet cosine ground-state wave $\psi_L(x)$ on $\mathbb{R}$. -/
@[expose] noncomputable def cosineGroundWave (L x : ℝ) : ℝ :=
  if |x| ≤ L then (1 / Real.sqrt L) * Real.cos (Real.pi * x / (2 * L)) else 0

/-- The interior derivative $\psi_L'(x)$ of `PaperLib.Discrepancy.cosineGroundWave` on
$\mathbb{R}$. -/
@[expose] noncomputable def cosineGroundWaveDeriv (L x : ℝ) : ℝ :=
  if |x| < L then -(Real.pi / (2 * L * Real.sqrt L)) * Real.sin (Real.pi * x / (2 * L)) else 0

/-- The 1D Dirichlet cosine ground-state probability density $(\psi_L(x))^2$. -/
@[expose] noncomputable def cosineGroundDensity (L x : ℝ) : ℝ := (cosineGroundWave L x) ^ 2

/-- Unfolding formula for `PaperLib.Discrepancy.cosineGroundWave`. -/
theorem cosineGroundWave_apply (L x : ℝ) : cosineGroundWave L x =
    if |x| ≤ L then (1 / Real.sqrt L) * Real.cos (Real.pi * x / (2 * L)) else 0 := rfl

/-- Unfolding formula for `PaperLib.Discrepancy.cosineGroundWaveDeriv`. -/
theorem cosineGroundWaveDeriv_apply (L x : ℝ) : cosineGroundWaveDeriv L x =
    if |x| < L then -(Real.pi / (2 * L * Real.sqrt L)) * Real.sin (Real.pi * x / (2 * L))
    else 0 := rfl

/-- `PaperLib.Discrepancy.cosineGroundDensity` is the square of
`PaperLib.Discrepancy.cosineGroundWave`. -/
theorem cosineGroundDensity_eq_sq (L x : ℝ) :
    cosineGroundDensity L x = (cosineGroundWave L x) ^ 2 := rfl

private lemma pi_mul_div_two_mul {L : ℝ} (hL : 0 < L) : Real.pi * L / (2 * L) = Real.pi / 2 :=
  mul_div_mul_right Real.pi 2 hL.ne'

private lemma pi_mul_neg_div_two_mul {L : ℝ} (hL : 0 < L) :
    Real.pi * (-L) / (2 * L) = -(Real.pi / 2) := by rw [mul_neg, neg_div, pi_mul_div_two_mul hL]

private lemma pi_mul_div_eq_two_mul {L : ℝ} (x : ℝ) :
    Real.pi * x / L = 2 * (Real.pi * x / (2 * L)) := by
  rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]

/-- For $L > 0$, `PaperLib.Discrepancy.cosineGroundWave L` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_cosineGroundWave {L : ℝ} (hL : 0 < L) : Continuous (cosineGroundWave L) := by
  rw [show cosineGroundWave L = fun x ↦ (1 / Real.sqrt L) * Real.cos (Real.pi * max (-L)
      (min L x) / (2 * L)) from funext fun x ↦ by
    rw [cosineGroundWave_apply]; split_ifs with h
    · have hx := abs_le.mp h; rw [min_eq_right hx.2, max_eq_right hx.1]
    · rcases lt_abs.mp (lt_of_not_ge h) with hLx | hLx
      · rw [min_eq_left hLx.le, max_eq_right (by linarith), pi_mul_div_two_mul hL,
          Real.cos_pi_div_two, mul_zero]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), pi_mul_neg_div_two_mul hL,
          Real.cos_neg, Real.cos_pi_div_two, mul_zero]]
  exact continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul
    (continuous_const.max (continuous_const.min continuous_id))).div_const (2 * L)))

/-- For $L > 0$, `PaperLib.Discrepancy.cosineGroundDensity L` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_cosineGroundDensity {L : ℝ} (hL : 0 < L) :
    Continuous (cosineGroundDensity L) :=
  ((continuous_cosineGroundWave hL).pow 2).congr fun x ↦ (cosineGroundDensity_eq_sq L x).symm

/-- For $L > 0$, `PaperLib.Discrepancy.cosineGroundWave` is everywhere nonnegative. -/
theorem cosineGroundWave_nonneg {L : ℝ} (hL : 0 < L) (x : ℝ) : 0 ≤ cosineGroundWave L x := by
  rw [cosineGroundWave_apply]; split_ifs with h
  · exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg L)) (Real.cos_nonneg_of_mem_Icc
      ⟨by have hx := (abs_le.mp h).1; rw [le_div_iff₀ (by linarith)]; nlinarith [Real.pi_pos],
       by have hx := (abs_le.mp h).2; rw [div_le_div_iff₀ (by linarith) two_pos]
          nlinarith [Real.pi_pos]⟩)
  · exact le_rfl

/-- `PaperLib.Discrepancy.cosineGroundDensity` is everywhere nonnegative. -/
theorem cosineGroundDensity_nonneg (L x : ℝ) : 0 ≤ cosineGroundDensity L x := sq_nonneg _

/-- For $L > 0$, `PaperLib.Discrepancy.cosineGroundWave L x` is strictly positive iff
$|x| < L$. -/
theorem cosineGroundWave_pos_iff {L : ℝ} (hL : 0 < L) {x : ℝ} :
    0 < cosineGroundWave L x ↔ |x| < L := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · rw [cosineGroundWave_apply] at hpos; split_ifs at hpos with hle
    · rcases hle.eq_or_lt with heq | hlt
      · rcases (abs_eq hL.le).mp heq with rfl | rfl
        · rw [pi_mul_div_two_mul hL, Real.cos_pi_div_two, mul_zero] at hpos; linarith
        · rw [pi_mul_neg_div_two_mul hL, Real.cos_neg, Real.cos_pi_div_two, mul_zero] at hpos
          linarith
      · exact hlt
    · linarith
  · rw [cosineGroundWave_apply, ite_true_eq hlt.le]; exact mul_pos (one_div_pos.mpr
      (Real.sqrt_pos.mpr hL)) (Real.cos_pos_of_mem_Ioo
      ⟨by have hx := (abs_lt.mp hlt).1; rw [lt_div_iff₀ (by linarith)]; nlinarith [Real.pi_pos],
       by have hx := (abs_lt.mp hlt).2; rw [div_lt_div_iff₀ (by linarith) two_pos]
          nlinarith [Real.pi_pos]⟩)

/-- For $L > 0$, `PaperLib.Discrepancy.cosineGroundDensity L x` is strictly positive iff
$|x| < L$. -/
theorem cosineGroundDensity_pos_iff {L : ℝ} (hL : 0 < L) {x : ℝ} :
    0 < cosineGroundDensity L x ↔ |x| < L := by
  rw [cosineGroundDensity_eq_sq, sq_pos_iff]
  exact ⟨fun h ↦ (cosineGroundWave_pos_iff hL).mp (lt_of_le_of_ne (cosineGroundWave_nonneg hL x)
    h.symm), fun h ↦ ((cosineGroundWave_pos_iff hL).mpr h).ne'⟩

private lemma cosineGroundWave_zero_out {L x : ℝ} (hx : x ∉ Icc (-L) L) :
    cosineGroundWave L x = 0 := by
  rw [cosineGroundWave_apply, ite_false_eq fun h ↦ hx (abs_le.mp h)]

private lemma cosineGroundWaveDeriv_zero_out {L x : ℝ} (hx : x ∉ Ioo (-L) L) :
    cosineGroundWaveDeriv L x = 0 := by
  rw [cosineGroundWaveDeriv_apply, ite_false_eq fun h ↦ hx (abs_lt.mp h)]

private lemma cosineGroundWave_neg (L x : ℝ) : cosineGroundWave L (-x) = cosineGroundWave L x := by
  rw [cosineGroundWave_apply, cosineGroundWave_apply, abs_neg, mul_neg, neg_div, Real.cos_neg]

private lemma cosineGroundWaveDeriv_neg (L x : ℝ) : cosineGroundWaveDeriv L (-x) =
    -cosineGroundWaveDeriv L x := by
  rw [cosineGroundWaveDeriv_apply, cosineGroundWaveDeriv_apply, abs_neg, mul_neg, neg_div,
    Real.sin_neg]; split_ifs <;> ring

private lemma abs_cosineGroundWave_le (L x : ℝ) : |cosineGroundWave L x| ≤ 1 / Real.sqrt L := by
  have hnn : 0 ≤ 1 / Real.sqrt L := one_div_nonneg.mpr (Real.sqrt_nonneg L)
  rw [cosineGroundWave_apply]; split_ifs
  · rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
  · rw [abs_zero]; exact hnn

private lemma abs_cosineGroundWaveDeriv_le {L : ℝ} (hL : 0 < L) (x : ℝ) :
    |cosineGroundWaveDeriv L x| ≤ Real.pi / (2 * L * Real.sqrt L) := by
  have hnn : 0 ≤ Real.pi / (2 * L * Real.sqrt L) :=
    div_nonneg Real.pi_pos.le (mul_nonneg (by linarith) (Real.sqrt_nonneg L))
  rw [cosineGroundWaveDeriv_apply]; split_ifs
  · rw [abs_mul, abs_neg, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right hnn (Real.abs_sin_le_one _)
  · rw [abs_zero]; exact hnn

private lemma measurable_cosineGroundWaveDeriv (L : ℝ) : Measurable (cosineGroundWaveDeriv L) :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) (continuous_const.mul
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (2 * L)))).measurable
    measurable_const

/-- Away from $\pm L$, `PaperLib.Discrepancy.cosineGroundWave L` has derivative
`PaperLib.Discrepancy.cosineGroundWaveDeriv L`. -/
theorem hasDerivAt_cosineGroundWave {L x : ℝ} (hL : 0 < L) (hxL : x ≠ L) (hxNL : x ≠ -L) :
    HasDerivAt (cosineGroundWave L) (cosineGroundWaveDeriv L x) x := by
  by_cases hlt : |x| < L
  · have hinner := ((hasDerivAt_id' x).const_mul Real.pi).div_const (2 * L); rw [mul_one] at hinner
    have hcos := (Real.hasDerivAt_cos _ |>.comp x hinner).const_mul (1 / Real.sqrt L)
    dsimp only [Function.comp_def] at hcos
    rw [show (1 / Real.sqrt L) * (-Real.sin (Real.pi * x / (2 * L)) * (Real.pi / (2 * L))) =
        cosineGroundWaveDeriv L x by rw [cosineGroundWaveDeriv_apply, ite_true_eq hlt, neg_mul,
          mul_neg, mul_comm (Real.sin _) (Real.pi / (2 * L)), ← mul_assoc, div_mul_div_comm,
          one_mul, mul_comm (Real.sqrt L) (2 * L), ← neg_mul]] at hcos
    refine hcos.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2] with y hy
    rw [cosineGroundWave_apply, ite_true_eq (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)]
  · have hgt : L < |x| := lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ by
      rcases (abs_eq hL.le).mp heq.symm with rfl | rfl <;> contradiction
    rw [cosineGroundWaveDeriv_apply, ite_false_eq hlt]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
    rw [cosineGroundWave_apply, ite_false_eq (not_le_of_gt hy)]

private lemma integrable_cosineGroundDensity {L : ℝ} (hL : 0 < L) :
    Integrable (cosineGroundDensity L) := integrable_of_bounded_on (S := Icc (-L) L)
  (continuous_cosineGroundDensity hL).measurable (Filter.Eventually.of_forall fun _ hx ↦ by
    rw [cosineGroundDensity_eq_sq, cosineGroundWave_zero_out hx, zero_pow two_ne_zero]) fun x ↦ by
  rw [cosineGroundDensity_eq_sq, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cosineGroundWave_le L x) 2

private lemma integrable_cosineGroundWaveDeriv_sq {L : ℝ} (hL : 0 < L) :
    Integrable (fun x ↦ (cosineGroundWaveDeriv L x) ^ 2) := integrable_of_bounded_on
  (S := Icc (-L) L) ((measurable_cosineGroundWaveDeriv L).pow_const 2) (Filter.Eventually.of_forall
    fun _ hx ↦ by rw [cosineGroundWaveDeriv_zero_out fun h ↦ hx ⟨h.1.le, h.2.le⟩,
      zero_pow two_ne_zero]) fun x ↦ by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cosineGroundWaveDeriv_le hL x) 2

private lemma integrable_cosineGroundWave_mul_deriv {L : ℝ} (hL : 0 < L) :
    Integrable (fun x ↦ cosineGroundWave L x * cosineGroundWaveDeriv L x) :=
  integrable_of_bounded_on (S := Icc (-L) L) ((continuous_cosineGroundWave hL).measurable.mul
      (measurable_cosineGroundWaveDeriv L)) (Filter.Eventually.of_forall fun _ hx ↦ by
      rw [cosineGroundWave_zero_out hx, zero_mul]) fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (abs_cosineGroundWave_le L x) (abs_cosineGroundWaveDeriv_le hL x)
      (abs_nonneg _) (one_div_nonneg.mpr (Real.sqrt_nonneg L))

private lemma integral_linear_cos_pi_div {L : ℝ} (hL : 0 < L) (c s : ℝ) :
    ∫ x in (-L)..L, c / (2 * L) + s * (Real.cos (Real.pi * x / L) / (2 * L)) = c := by
  have hc : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * x / L) / (2 * L)) :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)).div_const (2 * L)
  have hderiv : ∀ x ∈ uIcc (-L) L, HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y / L) /
      (2 * Real.pi)) (Real.cos (Real.pi * x / L) / (2 * L)) x := fun x _ ↦ by
    have harg := ((hasDerivAt_id x).const_mul Real.pi).div_const L; rw [mul_one] at harg
    have hsin := ((Real.hasDerivAt_sin _).comp x harg).div_const (2 * Real.pi)
    rwa [mul_div_assoc', div_div, show L * (2 * Real.pi) = (2 * L) * Real.pi by ring,
      mul_div_mul_right _ _ Real.pi_ne_zero] at hsin
  have hcos : ∫ x in (-L)..L, Real.cos (Real.pi * x / L) / (2 * L) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable (-L) L),
      mul_div_cancel_right₀ _ hL.ne', mul_neg, neg_div, mul_div_cancel_right₀ _ hL.ne',
      Real.sin_neg, Real.sin_pi, neg_zero, zero_div, sub_zero]
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hc.intervalIntegrable (-L)
      L).const_mul s), intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, hcos, mul_zero, add_zero, sub_neg_eq_add, ← two_mul,
    mul_div_cancel₀ c (mul_ne_zero two_ne_zero hL.ne')]

/-- For every $L > 0$, `PaperLib.Discrepancy.cosineGroundDensity L` integrates to $1$ over
$\mathbb{R}$. -/
theorem integral_cosineGroundDensity {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, cosineGroundDensity L x = 1 := by
  have h0 : ∀ x ∉ Ioc (-L) L, cosineGroundDensity L x = 0 := fun x hx ↦ by
    rw [cosineGroundDensity_eq_sq]; by_cases hxL : x = -L
    · subst hxL; rw [cosineGroundWave_apply, ite_true_eq (by rw [abs_neg, abs_of_pos hL]),
        pi_mul_neg_div_two_mul hL, Real.cos_neg, Real.cos_pi_div_two, mul_zero,
        zero_pow two_ne_zero]
    · rw [cosineGroundWave_zero_out fun h ↦ hx ⟨lt_of_le_of_ne h.1 (Ne.symm hxL), h.2⟩,
        zero_pow two_ne_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-L) L) h0,
    ← intervalIntegral.integral_of_le (by linarith)]
  refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans (integral_linear_cos_pi_div hL 1 1)
  rw [uIcc_of_le (by linarith : -L ≤ L)] at hx
  have hcos_sq : (Real.cos (Real.pi * x / (2 * L))) ^ 2 = (1 + Real.cos (Real.pi * x / L)) / 2 :=
    by rw [pi_mul_div_eq_two_mul (L := L), Real.cos_two_mul]; ring
  rw [cosineGroundDensity_eq_sq, cosineGroundWave_apply, ite_true_eq (abs_le.mpr hx), mul_pow,
    div_pow, one_pow, Real.sq_sqrt hL.le, hcos_sq, div_mul_div_comm, one_mul, mul_comm L 2,
    add_div]; simp only [one_mul]

/-- The inner product $\int_{\mathbb{R}} \psi_L(x)\psi_L'(x)\,dx$ vanishes by parity. -/
theorem integral_cosineGroundWave_mul_deriv (L : ℝ) :
    ∫ x : ℝ, cosineGroundWave L x * cosineGroundWaveDeriv L x = 0 := by
  let h : ℝ → ℝ := fun x ↦ cosineGroundWave L x * cosineGroundWaveDeriv L x
  have hsymm : ∫ x : ℝ, h (-x) = ∫ x : ℝ, h x := integral_neg_eq_self h volume
  have hneg : ∫ x : ℝ, h (-x) = -(∫ x : ℝ, h x) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ show h (-x) = -h x by
      dsimp only [h]; rw [cosineGroundWave_neg, cosineGroundWaveDeriv_neg]; ring), integral_neg]
  change ∫ x : ℝ, h x = 0; linarith

/-- For every $L > 0$, $\int_{\mathbb{R}} (\psi_L'(x))^2\,dx = (\pi / (2L))^2$. -/
theorem integral_cosineGroundWaveDeriv_sq {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, (cosineGroundWaveDeriv L x) ^ 2 = (Real.pi / (2 * L)) ^ 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-L) L) fun x hx ↦ by
      rw [cosineGroundWaveDeriv_zero_out fun h ↦ hx ⟨h.1, h.2.le⟩, zero_pow two_ne_zero],
    integral_Ioc_eq_integral_Ioo]
  refine Eq.trans ?_ (integral_linear_cos_pi_div hL ((Real.pi / (2 * L)) ^ 2)
    (-((Real.pi / (2 * L)) ^ 2)))
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hsc : (Real.sin (Real.pi * x / (2 * L))) ^ 2 = (1 - Real.cos (Real.pi * x / L)) / 2 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * x / (2 * L))
    rw [pi_mul_div_eq_two_mul (L := L), Real.cos_two_mul]; linarith
  rw [cosineGroundWaveDeriv_apply, ite_true_eq (abs_lt.mpr hx), neg_mul, neg_sq, mul_pow,
    div_pow, mul_pow, Real.sq_sqrt hL.le, hsc, div_mul_div_comm]
  simp_rw [div_pow]; rw [div_div]; ring

end CosineGround1D

section CosineCubeTV

/-- The tensorized Dirichlet cosine ground-state wave $\Psi_{D,L}(x) = \prod_j \psi_L(x_j)$. -/
@[expose] noncomputable def cosineCubeWave (D : ℕ) (L : ℝ) (x : Fin D → ℝ) : ℝ :=
  ∏ j : Fin D, cosineGroundWave L (x j)

/-- The tensorized Dirichlet cosine ground-state density
$\rho_{D,L}(x) = \prod_j \psi_L(x_j)^2$. -/
@[expose] noncomputable def cosineCubeDensity (D : ℕ) (L : ℝ) (x : Fin D → ℝ) : ℝ :=
  ∏ j : Fin D, cosineGroundDensity L (x j)

/-- The product cosine ground-state probability measure on $\mathrm{Fin}\,D \to \mathbb{R}$. -/
@[expose] noncomputable def cosineCubeMeasure (D : ℕ) (L : ℝ) : Measure (Fin D → ℝ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (cosineCubeDensity D L x))

/-- Unfolding formula for `PaperLib.Discrepancy.cosineCubeWave`. -/
theorem cosineCubeWave_apply (D : ℕ) (L : ℝ) (x : Fin D → ℝ) :
    cosineCubeWave D L x = ∏ j : Fin D, cosineGroundWave L (x j) := rfl

/-- Unfolding formula for `PaperLib.Discrepancy.cosineCubeDensity`. -/
theorem cosineCubeDensity_apply (D : ℕ) (L : ℝ) (x : Fin D → ℝ) :
    cosineCubeDensity D L x = ∏ j : Fin D, cosineGroundDensity L (x j) := rfl

/-- Unfolding formula for `PaperLib.Discrepancy.cosineCubeMeasure`. -/
theorem cosineCubeMeasure_def (D : ℕ) (L : ℝ) : cosineCubeMeasure D L =
    volume.withDensity (fun x ↦ ENNReal.ofReal (cosineCubeDensity D L x)) := rfl

/-- `PaperLib.Discrepancy.cosineCubeDensity` equals the square of
`PaperLib.Discrepancy.cosineCubeWave`. -/
theorem cosineCubeDensity_eq_wave_sq (D : ℕ) (L : ℝ) (x : Fin D → ℝ) :
    cosineCubeDensity D L x = (cosineCubeWave D L x) ^ 2 := by
  rw [cosineCubeDensity_apply, cosineCubeWave_apply, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ cosineGroundDensity_eq_sq L (x j)

/-- `PaperLib.Discrepancy.cosineCubeDensity` is everywhere nonnegative. -/
theorem cosineCubeDensity_nonneg (D : ℕ) (L : ℝ) (x : Fin D → ℝ) : 0 ≤ cosineCubeDensity D L x :=
  Finset.prod_nonneg fun j _ ↦ cosineGroundDensity_nonneg L (x j)

/-- For $L > 0$, `PaperLib.Discrepancy.cosineCubeDensity D L x` is strictly positive iff
$|x_j| < L$ for every coordinate $j$. -/
theorem cosineCubeDensity_pos_iff (D : ℕ) {L : ℝ} (hL : 0 < L) {x : Fin D → ℝ} :
    0 < cosineCubeDensity D L x ↔ ∀ j : Fin D, |x j| < L := by
  refine ⟨fun hpos j ↦ ?_, fun hall ↦ Finset.prod_pos fun j _ ↦
    (cosineGroundDensity_pos_iff hL).mpr (hall j)⟩
  by_contra hj; have hz : cosineCubeDensity D L x = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
    (le_antisymm (not_lt.mp ((cosineGroundDensity_pos_iff hL).not.mpr hj))
      (cosineGroundDensity_nonneg L (x j))); linarith

/-- For $L > 0$, `PaperLib.Discrepancy.cosineCubeWave D L` is continuous. -/
@[fun_prop]
theorem continuous_cosineCubeWave (D : ℕ) {L : ℝ} (hL : 0 < L) : Continuous (cosineCubeWave D L) :=
  continuous_finsetProd Finset.univ fun j _ ↦
    (continuous_cosineGroundWave hL).comp (continuous_apply j)

/-- For $L > 0$, `PaperLib.Discrepancy.cosineCubeDensity D L` is continuous. -/
@[fun_prop]
theorem continuous_cosineCubeDensity (D : ℕ) {L : ℝ} (hL : 0 < L) :
    Continuous (cosineCubeDensity D L) := by
  rw [show cosineCubeDensity D L = fun x ↦ (cosineCubeWave D L x) ^ 2 from
    funext (cosineCubeDensity_eq_wave_sq D L)]; exact (continuous_cosineCubeWave D hL).pow 2

/-- For $L > 0$, `PaperLib.Discrepancy.cosineCubeDensity D L` is integrable on
$\mathrm{Fin}\,D \to \mathbb{R}$. -/
theorem integrable_cosineCubeDensity (D : ℕ) {L : ℝ} (hL : 0 < L) :
    Integrable (cosineCubeDensity D L) :=
  Integrable.fin_nat_prod (fun _ ↦ integrable_cosineGroundDensity hL)

/-- For $L > 0$, `PaperLib.Discrepancy.cosineCubeDensity D L` integrates to $1$ over
$\mathrm{Fin}\,D \to \mathbb{R}$. -/
theorem integral_cosineCubeDensity (D : ℕ) {L : ℝ} (hL : 0 < L) :
    ∫ x : Fin D → ℝ, cosineCubeDensity D L x = 1 := by
  rw [show cosineCubeDensity D L = fun x ↦ ∏ j : Fin D, cosineGroundDensity L (x j) from
      funext (cosineCubeDensity_apply D L), integral_fin_nat_prod_volume_eq_prod]
  exact Finset.prod_eq_one fun j _ ↦ integral_cosineGroundDensity hL

/-- For $L > 0$, `PaperLib.Discrepancy.cosineCubeMeasure D L` is a probability measure. -/
theorem isProbabilityMeasure_cosineCubeMeasure (D : ℕ) {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (cosineCubeMeasure D L) where
  measure_univ := by
    rw [cosineCubeMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_cosineCubeDensity D hL)
        (Filter.Eventually.of_forall (cosineCubeDensity_nonneg D L)),
      integral_cosineCubeDensity D hL, ENNReal.ofReal_one]

private lemma card_filter_Ioo_lt {F : Finset ℝ} {a b c x y : ℝ} {n : ℕ}
    (hc : c ∈ F.filter (· ∈ Ioo a b)) (hcard : (F.filter (· ∈ Ioo a b)).card ≤ n)
    (hsub : Ioo x y ⊆ Ioo a b) (hnot : c ∉ Ioo x y) : (F.filter (· ∈ Ioo x y)).card < n :=
  (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun _ ht ↦
    let h := Finset.mem_filter.mp ht; Finset.mem_filter.mpr ⟨h.1, hsub h.2⟩).mpr
    ⟨c, hc, fun hm ↦ hnot (Finset.mem_filter.mp hm).2⟩)).trans_le hcard

private lemma integral_eq_sub_of_hasDerivAt_off_finset {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (F : Finset ℝ) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, t ∉ F → HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b) : ∫ t in a..b, f' t = f b - f a := by
  suffices ∀ (n : ℕ) (a b : ℝ), a ≤ b → ContinuousOn f (Icc a b) →
      (∀ t ∈ Ioo a b, t ∉ F → HasDerivAt f (f' t) t) → IntervalIntegrable f' volume a b →
      (F.filter (· ∈ Ioo a b)).card ≤ n → ∫ t in a..b, f' t = f b - f a from
    this _ a b hab hcont hderiv hint le_rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro a b hab hcont hderiv hint hcard; by_cases hne : (F.filter (· ∈ Ioo a b)).Nonempty
    · obtain ⟨c, hc⟩ := hne; have hcm := Finset.mem_filter.mp hc
      have h1 := hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hcm.2.1.le hcm.2.2.le))
      have h2 := hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hcm.2.1.le hcm.2.2.le))
      have hs1 := card_filter_Ioo_lt hc hcard (fun _ ht ↦ ⟨ht.1, ht.2.trans hcm.2.2⟩) fun h ↦
        lt_irrefl c h.2
      have hs2 := card_filter_Ioo_lt hc hcard (fun _ ht ↦ ⟨hcm.2.1.trans ht.1, ht.2⟩) fun h ↦
        lt_irrefl c h.1
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih _ hs1 a c hcm.2.1.le
        (hcont.mono (Icc_subset_Icc_right hcm.2.2.le)) (fun t ht ↦ hderiv t ⟨ht.1,
        ht.2.trans hcm.2.2⟩) h1 le_rfl, ih _ hs2 c b hcm.2.2.le (hcont.mono
        (Icc_subset_Icc_left hcm.2.1.le)) (fun t ht ↦ hderiv t ⟨hcm.2.1.trans ht.1, ht.2⟩) h2
        le_rfl]; ring
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
        (fun t ht ↦ hderiv t ht (fun hF ↦ hne hF ht)) hint

private noncomputable def cubeWaveGrad {D : ℕ} (L : ℝ) (v y : Fin D → ℝ) : ℝ :=
  ∑ j : Fin D, v j * (cosineGroundWaveDeriv L (y j) *
    ∏ k ∈ Finset.univ.erase j, cosineGroundWave L (y k))

private noncomputable def shiftBox {D : ℕ} (L : ℝ) (v : Fin D → ℝ) : Set (Fin D → ℝ) :=
  Icc (fun k ↦ -L - |v k|) (fun k ↦ L + |v k|)

private lemma isFiniteMeasure_shiftBox {D : ℕ} (L : ℝ) (v : Fin D → ℝ) :
    IsFiniteMeasure (volume.restrict (shiftBox L v)) :=
  ⟨by rw [Measure.restrict_apply_univ, shiftBox, Real.volume_Icc_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top⟩

private lemma mem_shiftBox_of_abs_sub {D : ℕ} {L t : ℝ} {v x : Fin D → ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hx : ∀ k, |x k - t * v k| ≤ L) : x ∈ shiftBox L v := by
  have htv : ∀ k, |t * v k| ≤ |v k| := fun k ↦ by
    rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_of_le_one_left (abs_nonneg _) ht1
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> have h1 := abs_le.mp (hx k) <;>
    have h2 := abs_le.mp (htv k) <;> linarith

private lemma abs_cosineCubeWave_le {D : ℕ} {L : ℝ} (y : Fin D → ℝ) : |cosineCubeWave D L y| ≤
    (1 / Real.sqrt L) ^ D := by
  rw [cosineCubeWave_apply, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ abs_cosineGroundWave_le L
    _).trans_eq (by rw [Finset.prod_const, Finset.card_fin])

private lemma abs_cubeWaveGrad_le {D : ℕ} {L : ℝ} (hL : 0 < L) (v y : Fin D → ℝ) :
    |cubeWaveGrad L v y| ≤ ∑ j : Fin D, |v j| * ((Real.pi / (2 * L * Real.sqrt L)) *
      (1 / Real.sqrt L) ^ (D - 1)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]; refine mul_le_mul_of_nonneg_left (mul_le_mul (abs_cosineGroundWaveDeriv_le
    hL _) ?_ (abs_nonneg _) (div_nonneg Real.pi_pos.le (mul_nonneg (by linarith)
    (Real.sqrt_nonneg L)))) (abs_nonneg _); rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ abs_cosineGroundWave_le L
    _).trans_eq (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin])

private lemma cosineCubeWave_zero_out {D : ℕ} {L : ℝ} {x : Fin D → ℝ} {k : Fin D}
    (hk : ¬ |x k| ≤ L) : cosineCubeWave D L x = 0 := Finset.prod_eq_zero (Finset.mem_univ k)
  (cosineGroundWave_zero_out fun h ↦ hk (abs_le.mpr (mem_Icc.mp h)))

private lemma intervalIntegrable_01_of_bounded {C : ℝ} {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ t, |f t| ≤ C) : IntervalIntegrable f volume 0 1 := by
  have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]; infer_instance
  exact intervalIntegrable_iff.mpr (Integrable.of_mem_Icc (-C) C hm.aemeasurable
    (Filter.Eventually.of_forall fun t ↦ abs_le.mp (hb t)))

private lemma measurable_cubeWaveGrad_shift {D : ℕ} {L : ℝ} (hL : 0 < L) (v : Fin D → ℝ) :
    Measurable (fun p : (Fin D → ℝ) × ℝ ↦ cubeWaveGrad L v (fun k ↦ p.1 k - (1 - p.2) * v k)) :=
  Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
    (((measurable_cosineGroundWaveDeriv L).comp (((measurable_pi_apply j).comp measurable_fst).sub
      ((measurable_const.sub measurable_snd).mul_const _))).mul (Finset.measurable_prod
      (Finset.univ.erase j) fun k _ ↦ (continuous_cosineGroundWave hL).measurable.comp
      (((measurable_pi_apply k).comp measurable_fst).sub
        ((measurable_const.sub measurable_snd).mul_const _))))

private lemma integrable_cosineCubeWave_comb_sq {D : ℕ} {L : ℝ} (hL : 0 < L) (v : Fin D → ℝ)
    (c₁ c₂ : ℝ) : Integrable (fun x : Fin D → ℝ ↦ (c₁ * cosineCubeWave D L x +
      c₂ * cosineCubeWave D L (x - v)) ^ 2) := by
  have := isFiniteMeasure_shiftBox L v; refine integrable_of_bounded_on (S := shiftBox L v)
    (C := ((|c₁| + |c₂|) * (1 / Real.sqrt L) ^ D) ^ 2) ((((continuous_cosineCubeWave D hL).const_mul
      c₁).add (((continuous_cosineCubeWave D hL).comp (continuous_id.sub
        continuous_const)).const_mul c₂)).pow 2).measurable (Filter.Eventually.of_forall fun x hx ↦
      ?_) fun x ↦ ?_
  · have h0 : cosineCubeWave D L x = 0 ∧ cosineCubeWave D L (x - v) = 0 := by
      by_contra hnot; apply hx; by_cases h1 : ∀ k, |x k| ≤ L
      · exact mem_shiftBox_of_abs_sub le_rfl zero_le_one fun k ↦ by
          rw [zero_mul, sub_zero]; exact h1 k
      · by_cases h2 : ∀ k, |x k - v k| ≤ L
        · exact mem_shiftBox_of_abs_sub zero_le_one le_rfl fun k ↦ by rw [one_mul]; exact h2 k
        · push Not at h1 h2; obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
          exact False.elim (hnot ⟨cosineCubeWave_zero_out (not_le_of_gt hk₁),
            cosineCubeWave_zero_out (not_le_of_gt hk₂)⟩)
    rw [h0.1, h0.2, mul_zero, mul_zero, add_zero, zero_pow two_ne_zero]
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _)
      ((abs_add_le _ _).trans ?_) 2; rw [abs_mul, abs_mul, show (|c₁| + |c₂|) * (1 / Real.sqrt L)
      ^ D = |c₁| * (1 / Real.sqrt L) ^ D + |c₂| * (1 / Real.sqrt L) ^ D by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_cosineCubeWave_le x) (abs_nonneg c₁))
      (mul_le_mul_of_nonneg_left (abs_cosineCubeWave_le (x - v)) (abs_nonneg c₂))

private lemma sq_intervalIntegral_le_integral_sq {g : ℝ → ℝ} (hg1 : IntervalIntegrable g volume 0 1)
    (hg2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume 0 1) :
    (∫ t in (0 : ℝ)..1, g t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
  set c : ℝ := ∫ t in (0 : ℝ)..1, g t with hc
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [show (fun t ↦ (g t - c) ^ 2) = fun t ↦ (g t) ^ 2 - (2 * c) * g t + c ^ 2 from
      funext fun t ↦ by ring, intervalIntegral.integral_add (hg2.sub (hg1.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hg2 (hg1.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, ← hc, intervalIntegral.integral_const,
    smul_eq_mul] at hnn; linarith

private lemma cubeWave_sub_shift_ftc {D : ℕ} {L : ℝ} (hL : 0 < L) (x v : Fin D → ℝ)
    (hint1 : IntervalIntegrable (fun t ↦ cubeWaveGrad L v (fun k ↦ x k - (1 - t) * v k)) volume
      0 1) : ∫ t in (0 : ℝ)..1, cubeWaveGrad L v (fun k ↦ x k - (1 - t) * v k) =
      cosineCubeWave D L x - cosineCubeWave D L (x - v) := by
  let γ : ℝ → Fin D → ℝ := fun t k ↦ x k - (1 - t) * v k
  let F : Finset ℝ := Finset.univ.biUnion fun j : Fin D ↦
    if v j = 0 then ∅ else {1 - (x j - L) / v j, 1 - (x j + L) / v j}
  have hγ_cont : Continuous γ := continuous_pi fun _ ↦
    continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ F →
      HasDerivAt (fun s ↦ cosineCubeWave D L (γ s)) (cubeWaveGrad L v (γ t)) t := fun t _ htF ↦ by
    have hcoord : ∀ j ∈ (Finset.univ : Finset (Fin D)), HasDerivAt (fun s : ℝ ↦
        cosineGroundWave L (γ s j)) (v j * cosineGroundWaveDeriv L (γ t j)) t := fun j _ ↦ by
      by_cases hvj : v j = 0
      · rw [show (fun s : ℝ ↦ cosineGroundWave L (γ s j)) = fun _ ↦ cosineGroundWave L (x j) by
          ext s; simp [γ, hvj], hvj, zero_mul]; exact hasDerivAt_const t _
      · have hnot : t ∉ ({1 - (x j - L) / v j, 1 - (x j + L) / v j} : Finset ℝ) := fun hm ↦
          htF (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by rw [ite_false_eq hvj]; exact hm⟩)
        have hγL : γ t j ≠ L := fun h ↦ hnot (Finset.mem_insert.mpr <| Or.inl <| by
          have heq : 1 - t = (x j - L) / v j := eq_div_of_mul_eq hvj (by dsimp [γ] at h; linarith)
          linarith)
        have hγNL : γ t j ≠ -L := fun h ↦ hnot (Finset.mem_insert.mpr <| Or.inr <|
          Finset.mem_singleton.mpr <| by
          have heq : 1 - t = (x j + L) / v j := eq_div_of_mul_eq hvj (by dsimp [γ] at h; linarith)
          linarith)
        have hγd : HasDerivAt (fun s : ℝ ↦ γ s j) (v j) t := by
          have h1 := (hasDerivAt_const t (x j)).sub (((hasDerivAt_const t (1 : ℝ)).sub
            (hasDerivAt_id t)).mul_const (v j)); rwa [show (0 - (0 - 1) * v j) = v j by ring] at h1
        have hw := (hasDerivAt_cosineGroundWave hL hγL hγNL).scomp t hγd; rwa [smul_eq_mul] at hw
    have hp := (HasDerivAt.fun_finsetProd hcoord).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ cosineCubeWave_apply D L (γ s))
    rwa [show (∑ j : Fin D, (∏ k ∈ Finset.univ.erase j, cosineGroundWave L (γ t k)) •
        (v j * cosineGroundWaveDeriv L (γ t j))) = cubeWaveGrad L v (γ t) from
      Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]; ring] at hp
  have hsub := integral_eq_sub_of_hasDerivAt_off_finset zero_le_one F
    ((continuous_cosineCubeWave D hL).comp hγ_cont).continuousOn hderiv hint1
  dsimp only [Function.comp_def] at hsub
  rwa [show γ 1 = x by ext k; simp [γ], show γ 0 = x - v by ext k; simp [γ]] at hsub

private lemma measurable_cubeWaveGrad_line {D : ℕ} {L : ℝ} (hL : 0 < L) (x v : Fin D → ℝ) :
    Measurable (fun t : ℝ ↦ cubeWaveGrad L v (fun k ↦ x k - (1 - t) * v k)) :=
  Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
    (((measurable_cosineGroundWaveDeriv L).comp (measurable_const.sub
      ((measurable_const.sub measurable_id).mul_const (v j)))).mul (Finset.measurable_prod
      (Finset.univ.erase j) fun k _ ↦ (continuous_cosineGroundWave hL).measurable.comp
      (measurable_const.sub ((measurable_const.sub measurable_id).mul_const (v k)))))

private lemma cubeWave_sub_shift_sq_le {D : ℕ} {L : ℝ} (hL : 0 < L) (x v : Fin D → ℝ) :
    (cosineCubeWave D L x - cosineCubeWave D L (x - v)) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, (cubeWaveGrad L v (fun k ↦ x k - (1 - t) * v k)) ^ 2 := by
  let B : ℝ := ∑ j : Fin D, |v j| * ((Real.pi / (2 * L * Real.sqrt L)) *
    (1 / Real.sqrt L) ^ (D - 1))
  have hmg := measurable_cubeWaveGrad_line hL x v
  have hC : ∀ t, |cubeWaveGrad L v (fun k ↦ x k - (1 - t) * v k)| ≤ B := fun t ↦
    abs_cubeWaveGrad_le hL v _
  have hint1 := intervalIntegrable_01_of_bounded hmg hC
  have hint2 := intervalIntegrable_01_of_bounded (hmg.pow_const 2) fun t ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2
  rw [← cubeWave_sub_shift_ftc hL x v hint1]
  exact sq_intervalIntegral_le_integral_sq hint1 hint2

private lemma integral_cubeWaveGrad_sq_eq {D : ℕ} {L : ℝ} (hL : 0 < L) (v : Fin D → ℝ) (t : ℝ) :
    ∫ x : Fin D → ℝ, (cubeWaveGrad L v (fun k ↦ x k - (1 - t) * v k)) ^ 2 =
      (Real.pi / (2 * L)) ^ 2 * ∑ j : Fin D, (v j) ^ 2 := by
  let w : Fin D → Fin D → ℝ → ℝ := fun j k u ↦
    if k = j then cosineGroundWaveDeriv L u else cosineGroundWave L u
  let h : Fin D → (Fin D → ℝ) → ℝ := fun j x ↦ v j * ∏ k : Fin D, w j k (x k)
  have hhl_int : ∀ j l, Integrable (fun x : Fin D → ℝ ↦ h j x * h l x) := fun j l ↦
    ((Integrable.fin_nat_prod (f := fun k u ↦ w j k u * w l k u) fun k ↦ by
      dsimp only [w]; split_ifs
      · exact (integrable_cosineGroundWaveDeriv_sq hL).congr (Filter.Eventually.of_forall fun _ ↦
          sq _)
      · exact (integrable_cosineGroundWave_mul_deriv hL).congr (Filter.Eventually.of_forall fun _ ↦
          mul_comm _ _)
      · exact integrable_cosineGroundWave_mul_deriv hL
      · exact (integrable_cosineGroundDensity hL).congr (Filter.Eventually.of_forall fun _ ↦ by
          rw [cosineGroundDensity_eq_sq, sq])).const_mul (v j * v l)).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [h]; rw [mul_mul_mul_comm,
        ← Finset.prod_mul_distrib])
  have hhl_val : ∀ j l : Fin D, ∫ x : Fin D → ℝ, h j x * h l x =
      if j = l then (v j) ^ 2 * (Real.pi / (2 * L)) ^ 2 else 0 := fun j l ↦ by
    rw [show (fun x : Fin D → ℝ ↦ h j x * h l x) = fun x ↦ (v j * v l) * ∏ k : Fin D,
        (w j k (x k) * w l k (x k)) from funext fun x ↦ by dsimp only [h]; rw [mul_mul_mul_comm,
        ← Finset.prod_mul_distrib], integral_const_mul, integral_fin_nat_prod_volume_eq_prod
      (fun k u ↦ w j k u * w l k u)]
    by_cases hjl : j = l
    · subst hjl
      have hjj : ∫ u : ℝ, w j j u * w j j u = (Real.pi / (2 * L)) ^ 2 := by
        simp only [w, ite_true, ← sq]; exact integral_cosineGroundWaveDeriv_sq hL
      have hjk : ∀ k ∈ Finset.univ.erase j, ∫ u : ℝ, w j k u * w j k u = 1 := fun k hk ↦ by
        simp only [w, ite_false_eq (Finset.mem_erase.mp hk).1, ← sq, ← cosineGroundDensity_eq_sq]
        exact integral_cosineGroundDensity hL
      rw [ite_true_eq rfl, ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ u, w j k u * w j k u)
        (Finset.mem_univ j), hjj, Finset.prod_eq_one hjk, mul_one]; ring
    · have hzero : ∫ u : ℝ, w j j u * w l j u = 0 := by
        dsimp only [w]; simp only [ite_true, ite_false_eq hjl]
        rw [show (fun u ↦ cosineGroundWaveDeriv L u * cosineGroundWave L u) = fun u ↦
            cosineGroundWave L u * cosineGroundWaveDeriv L u from funext fun _ ↦ mul_comm _ _]
        exact integral_cosineGroundWave_mul_deriv L
      rw [ite_false_eq hjl, Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
  rw [← integral_add_right_eq_self (fun x : Fin D → ℝ ↦ (cubeWaveGrad L v fun k ↦ x k -
      (1 - t) * v k) ^ 2) ((1 - t) • v), show (fun x : Fin D → ℝ ↦ (cubeWaveGrad L v fun k ↦
      (x + (1 - t) • v) k - (1 - t) * v k) ^ 2) = fun x ↦ ∑ j : Fin D, ∑ l : Fin D,
      h j x * h l x from funext fun x ↦ by
      have hpw : ∀ j, ∏ k : Fin D, w j k (x k) = cosineGroundWaveDeriv L (x j) *
          ∏ k ∈ Finset.univ.erase j, cosineGroundWave L (x k) := fun j ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ w j k (x k)) (Finset.mem_univ j)]
        congr 1; · simp [w]
        · exact Finset.prod_congr rfl fun k hk ↦ by simp [w, (Finset.mem_erase.mp hk).1]
      have hx : ∀ k : Fin D, (x + (1 - t) • v) k - (1 - t) * v k = x k := fun k ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_right]
      simp only [cubeWaveGrad, h, hpw, hx, sq]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _,
    integral_finsetSum Finset.univ (fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      hhl_int j l)]
  simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hhl_int _ _, hhl_val, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]; rw [← Finset.sum_mul, mul_comm]

private lemma integral_cubeWave_sub_shift_sq_le (D : ℕ) {L : ℝ} (hL : 0 < L) (v : Fin D → ℝ) :
    ∫ x : Fin D → ℝ, (cosineCubeWave D L x - cosineCubeWave D L (x - v)) ^ 2 ≤
      (Real.pi / (2 * L)) ^ 2 * ∑ j : Fin D, (v j) ^ 2 := by
  let G : (Fin D → ℝ) → ℝ → ℝ := fun x t ↦ (cubeWaveGrad L v (fun k ↦ x k - (1 - t) * v k)) ^ 2
  let M : ℝ := (∑ j : Fin D, |v j| * ((Real.pi / (2 * L * Real.sqrt L)) *
    (1 / Real.sqrt L) ^ (D - 1))) ^ 2
  have hint_prod : Integrable (fun p : (Fin D → ℝ) × ℝ ↦ G p.1 p.2) (volume.prod (volume.restrict
      (Ioc (0 : ℝ) 1))) := by
    let S : Set ((Fin D → ℝ) × ℝ) := shiftBox L v ×ˢ Ioc 0 1
    have : IsFiniteMeasure ((volume.prod (volume.restrict (Ioc (0 : ℝ) 1))).restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod, Measure.restrict_apply
            measurableSet_Ioc, inter_self, shiftBox, Real.volume_Icc_pi, Real.volume_Ioc]
          exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
            ENNReal.ofReal_lt_top⟩
    have hmeas_snd : ∀ᵐ p ∂((volume : Measure (Fin D → ℝ)).prod (volume.restrict (Ioc (0 : ℝ) 1))),
        p.2 ∈ Ioc (0 : ℝ) 1 := by
      rw [ae_iff, show {p : (Fin D → ℝ) × ℝ | p.2 ∉ Ioc (0 : ℝ) 1} = (univ : Set (Fin D → ℝ)) ×ˢ
            (Ioc (0 : ℝ) 1)ᶜ by ext p; simp, Measure.prod_prod, Measure.restrict_apply
        measurableSet_Ioc.compl, compl_inter_self, measure_empty, mul_zero]
    refine integrable_of_bounded_on (S := S) (C := M)
        ((measurable_cubeWaveGrad_shift hL v).pow_const 2) ?_ fun p ↦ ?_
    · filter_upwards [hmeas_snd] with p hp2 hpS
      have hk_ex : ∃ k : Fin D, L < |p.1 k - (1 - p.2) * v k| := by
        by_contra hall; push Not at hall
        exact hpS ⟨mem_shiftBox_of_abs_sub (by linarith [hp2.2]) (by linarith [hp2.1]) hall, hp2⟩
      obtain ⟨k, hk⟩ := hk_ex; dsimp only [G, cubeWaveGrad]; rw [Finset.sum_eq_zero fun j _ ↦ by
        by_cases hkj : k = j
        · subst hkj; rw [cosineGroundWaveDeriv_zero_out fun h ↦ lt_irrefl L
            (hk.trans (abs_lt.mpr h)), zero_mul, mul_zero]
        · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
            (cosineGroundWave_zero_out fun h ↦ lt_irrefl L (hk.trans_le (abs_le.mpr h))),
            mul_zero, mul_zero], zero_pow two_ne_zero]
    · dsimp only [G, M]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀
        (abs_nonneg _) (abs_cubeWaveGrad_le hL v fun k ↦ p.1 k - (1 - p.2) * v k) 2
  calc ∫ x : Fin D → ℝ, (cosineCubeWave D L x - cosineCubeWave D L (x - v)) ^ 2
      ≤ ∫ x : Fin D → ℝ, ∫ t in (0 : ℝ)..1, G x t := integral_mono
        ((integrable_cosineCubeWave_comb_sq hL v 1 (-1)).congr (Filter.Eventually.of_forall fun _ ↦
          by ring)) (by rw [show (fun x : Fin D → ℝ ↦ ∫ t in (0 : ℝ)..1, G x t) = fun x ↦ ∫ t,
            G x t ∂(volume.restrict (Ioc (0 : ℝ) 1)) from funext fun _ ↦
              intervalIntegral.integral_of_le zero_le_one]; exact hint_prod.integral_prod_left)
        fun x ↦ cubeWave_sub_shift_sq_le hL x v
    _ = ∫ t in (0 : ℝ)..1, ∫ x : Fin D → ℝ, G x t :=
        (intervalIntegral_integral_swap (by rw [uIoc_of_le zero_le_one]; exact hint_prod.swap)).symm
    _ = ∫ _t in (0 : ℝ)..1, (Real.pi / (2 * L)) ^ 2 * ∑ j : Fin D, (v j) ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ integral_cubeWaveGrad_sq_eq hL v t
    _ = (Real.pi / (2 * L)) ^ 2 * ∑ j : Fin D, (v j) ^ 2 := by simp

/-- Total-variation shift estimate for the product Dirichlet cosine density. -/
theorem tv_shift_cosineCubeDensity_le (D : ℕ) {L : ℝ} (hL : 0 < L) (v : Fin D → ℝ) :
    (1 / 2 : ℝ) * ∫ x : Fin D → ℝ, |cosineCubeDensity D L x - cosineCubeDensity D L (x - v)| ≤
      (Real.pi / (2 * L)) * Real.sqrt (∑ j : Fin D, (v j) ^ 2) := by
  let N : ℝ := Real.sqrt (∑ j : Fin D, (v j) ^ 2)
  rcases (Real.sqrt_nonneg (∑ j : Fin D, (v j) ^ 2)).eq_or_lt with hN0 | hN_pos
  · have hv0 : v = 0 := funext fun j ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun k _ ↦ sq_nonneg (v k)).mp ((Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)).mp hN0.symm) j (Finset.mem_univ j)); subst hv0; simp
  · let α : ℝ := Real.pi / (2 * L); have hα_pos : 0 < α := div_pos Real.pi_pos (by linarith)
    let c : ℝ := α * N / 2; have hc_pos : 0 < c := by positivity
    let f1 : (Fin D → ℝ) → ℝ := fun x ↦ (cosineCubeWave D L x - cosineCubeWave D L (x - v)) ^ 2
    let f2 : (Fin D → ℝ) → ℝ := fun x ↦ (cosineCubeWave D L x + cosineCubeWave D L (x - v)) ^ 2
    have hf1_int : Integrable f1 := (integrable_cosineCubeWave_comb_sq hL v 1 (-1)).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [f1]; ring)
    have hf2_int : Integrable f2 := (integrable_cosineCubeWave_comb_sq hL v 1 1).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [f2]; ring)
    have hf1_le : ∫ x : Fin D → ℝ, f1 x ≤ (α * N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact integral_cubeWave_sub_shift_sq_le D hL v
    have hf2_le : ∫ x : Fin D → ℝ, f2 x ≤ 4 := by
      have hρ1 := integrable_cosineCubeDensity D hL; have hρ2 := hρ1.comp_sub_right v
      have hsum_int : Integrable (fun x ↦ 2 * cosineCubeDensity D L x +
          2 * cosineCubeDensity D L (x - v)) := (hρ1.const_mul 2).add (hρ2.const_mul 2)
      refine (integral_mono hf2_int hsum_int fun x ↦ ?_).trans_eq ?_
      · dsimp only [f2]; rw [cosineCubeDensity_eq_wave_sq, cosineCubeDensity_eq_wave_sq]
        nlinarith [sq_nonneg (cosineCubeWave D L x - cosineCubeWave D L (x - v))]
      · rw [integral_add (hρ1.const_mul 2) (hρ2.const_mul 2), integral_const_mul,
          integral_const_mul, integral_sub_right_eq_self (cosineCubeDensity D L) v,
          integral_cosineCubeDensity D hL]; norm_num
    have hpt : ∀ u w : ℝ, |u * w| ≤ u ^ 2 / (2 * c) + (c / 2) * w ^ 2 := fun u w ↦ by
      have hnn : 0 ≤ (|u| - c * |w|) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : (|u| - c * |w|) ^ 2 / (2 * c) = u ^ 2 / (2 * c) + (c / 2) * w ^ 2 - |u * w| := by
        rw [sub_sq, sq_abs, mul_pow, sq_abs, abs_mul]; field_simp [(by positivity : 2 * c ≠ 0)]
        ring
      linarith
    have hdiff_int : Integrable (fun x : Fin D → ℝ ↦
        |cosineCubeDensity D L x - cosineCubeDensity D L (x - v)|) :=
      ((integrable_cosineCubeDensity D hL).sub
        ((integrable_cosineCubeDensity D hL).comp_sub_right v)).abs
    have hbound : ∫ x : Fin D → ℝ, |cosineCubeDensity D L x - cosineCubeDensity D L (x - v)| ≤
        (∫ x : Fin D → ℝ, f1 x) / (2 * c) + (c / 2) * ∫ x : Fin D → ℝ, f2 x := by
      have hrhs_int : Integrable (fun x ↦ f1 x / (2 * c) + (c / 2) * f2 x) :=
        (hf1_int.div_const (2 * c)).add (hf2_int.const_mul (c / 2))
      refine (integral_mono hdiff_int hrhs_int fun x ↦ ?_).trans_eq ?_
      · have hdiff_eq : cosineCubeDensity D L x - cosineCubeDensity D L (x - v) = (cosineCubeWave D
            L x - cosineCubeWave D L (x - v)) * (cosineCubeWave D L x + cosineCubeWave D L (x - v))
            := by rw [cosineCubeDensity_eq_wave_sq, cosineCubeDensity_eq_wave_sq]; ring
        rw [hdiff_eq]; exact hpt _ _
      · rw [integral_add (hf1_int.div_const (2 * c)) (hf2_int.const_mul (c / 2)), integral_div,
          integral_const_mul]
    have hfin : (∫ x : Fin D → ℝ, f1 x) / (2 * c) + (c / 2) * ∫ x : Fin D → ℝ, f2 x ≤ 2 * (α * N)
        := by
      have ht1 := div_le_div_of_nonneg_right hf1_le (by linarith : 0 ≤ 2 * c)
      have ht2 := mul_le_mul_of_nonneg_left hf2_le (by linarith : 0 ≤ c / 2)
      have hcalc : (α * N) ^ 2 / (2 * c) + (c / 2) * 4 = 2 * (α * N) := by
        have h2c : 2 * c = α * N := by dsimp only [c]; ring
        rw [h2c, sq, mul_div_cancel_right₀ _ (mul_pos hα_pos hN_pos).ne']; dsimp only [c]; ring
      linarith
    linarith [hbound, hfin]

end CosineCubeTV

example : IsProbabilityMeasure (cosineCubeMeasure 2 (1 : ℝ)) ∧
    (1 / 2 : ℝ) * ∫ x : Fin 2 → ℝ, |cosineCubeDensity 2 1 x - cosineCubeDensity 2 1 (x - 1)| ≤
      (Real.pi / (2 * 1)) * Real.sqrt (∑ j : Fin 2, ((1 : Fin 2 → ℝ) j) ^ 2) :=
  ⟨isProbabilityMeasure_cosineCubeMeasure 2 zero_lt_one,
    tv_shift_cosineCubeDensity_le 2 zero_lt_one 1⟩

end PaperLib.Discrepancy
