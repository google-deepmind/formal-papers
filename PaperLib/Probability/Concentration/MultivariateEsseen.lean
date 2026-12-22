module

public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.Integration

/-!
# Multivariate Esseen Anti-Concentration Inequality on $\mathbb{R}^d$

This module develops the $d$-dimensional product Fejér–sinc smoothing kernel `fejerProdKernel`,
proves the multivariate Esseen small-ball anti-concentration inequality for sums of i.i.d. random
vectors in $\mathbb{R}^d$ not supported on any proper affine hyperplane, and provides concrete
positive and sharpness witnesses under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.fejerProdKernel`: the $d$-dimensional product Fejér–sinc kernel
  `∏ i : Fin d, fejerSincKernel T (x i)`, with nonnegativity, upper bound, continuity,
  integrability, unit total mass, interior cube lower bound (`fejerProdKernel_ge_of_abs_le`), and
  Fourier cosine and complex-exponential integral representations
  (`fejerProdKernel_eq_integral_cos`, `fejerProdKernel_eq_integral_cexp`).
* `ProbabilityTheory.esseen_multivariate_real_smallBall_le`: if `(X n)_{n ≥ 0}` are i.i.d. random
  vectors in `Fin d → ℝ` not supported on any proper affine hyperplane, then for every `r ≥ 0`
  there exists `C > 0` such that
  `P.real {ω | ∀ i, |∑ m ∈ Finset.range n, X m ω i - x i| ≤ r} ≤ C / n ^ (d / 2)` for all `n ≥ 1`
  and `x : Fin d → ℝ`.
* `ProbabilityTheory.esseen_rademacher_one_dim_smallBall_le`,
  `ProbabilityTheory.not_esseen_multivariate_real_of_const`: concrete 1D Rademacher positive
  witness and constant-vector sharpness witness.

## References

* Marcus Michelen, Xuan-Truong Vu, *Almost sure behavior of the zeros of iterated derivatives of
  random polynomials*, arXiv:2307.06788 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multidimensional Product Fejér–Sinc Kernel -/

section FejerProdKernel

/-- The `d`-dimensional product Fejér–sinc kernel `∏ i : Fin d, fejerSincKernel T (x i)` on
`Fin d → ℝ` with bandwidth `T : ℝ`. -/
@[pp_nodot]
noncomputable def fejerProdKernel {d : ℕ} (T : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, fejerSincKernel T (x i)

/-- Unfolding equation for `ProbabilityTheory.fejerProdKernel`. -/
theorem fejerProdKernel_def {d : ℕ} (T : ℝ) (x : Fin d → ℝ) :
    fejerProdKernel T x = ∏ i : Fin d, fejerSincKernel T (x i) :=
  rfl

/-- At the origin `0 : Fin d → ℝ`, `fejerProdKernel T 0 = (T / (2 * Real.pi)) ^ d`. -/
@[simp, grind =]
theorem fejerProdKernel_zero_right {d : ℕ} (T : ℝ) :
    fejerProdKernel T (0 : Fin d → ℝ) = (T / (2 * Real.pi)) ^ d := by
  simp [fejerProdKernel_def, div_pow]

/-- Evenness of `fejerProdKernel T` under negation `x ↦ -x`. -/
@[simp, grind =]
theorem fejerProdKernel_neg_right {d : ℕ} (T : ℝ) (x : Fin d → ℝ) :
    fejerProdKernel T (-x) = fejerProdKernel T x := by
  simp [fejerProdKernel_def]

/-- For `0 ≤ T`, `fejerProdKernel T` is everywhere nonnegative on `Fin d → ℝ`. -/
theorem fejerProdKernel_nonneg {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : Fin d → ℝ) :
    0 ≤ fejerProdKernel T x :=
  Finset.prod_nonneg fun i _ ↦ fejerSincKernel_nonneg hT (x i)

/-- For `0 ≤ T`, `fejerProdKernel T` is bounded above by `(T / (2 * Real.pi)) ^ d`. -/
theorem fejerProdKernel_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : Fin d → ℝ) :
    fejerProdKernel T x ≤ (T / (2 * Real.pi)) ^ d := by
  rw [fejerProdKernel_def]
  calc
    ∏ i : Fin d, fejerSincKernel T (x i) ≤ ∏ _i : Fin d, T / (2 * Real.pi) := by
      gcongr with i _
      · exact fun j _ ↦ fejerSincKernel_nonneg hT (x j)
      · exact fejerSincKernel_le_div_two_pi hT (x i)
    _ = (T / (2 * Real.pi)) ^ d := by simp [div_pow]

/-- `fejerProdKernel T` is continuous on `Fin d → ℝ` for every `T : ℝ`. -/
@[fun_prop]
theorem continuous_fejerProdKernel {d : ℕ} (T : ℝ) : Continuous (fejerProdKernel (d := d) T) := by
  rw [funext (fejerProdKernel_def T)]
  fun_prop

/-- `fejerProdKernel T` is Lebesgue integrable on `Fin d → ℝ` for every `T : ℝ`. -/
theorem integrable_fejerProdKernel {d : ℕ} (T : ℝ) : Integrable (fejerProdKernel (d := d) T) :=
  MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_fejerSincKernel T

/-- For `0 < T`, `fejerProdKernel T` integrates to `1` over `Fin d → ℝ`. -/
theorem integral_fejerProdKernel {d : ℕ} {T : ℝ} (hT : 0 < T) :
    ∫ x : Fin d → ℝ, fejerProdKernel T x = 1 := by
  simp_rw [fejerProdKernel_def]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (fun _ t ↦ fejerSincKernel T t)]
  simp [integral_fejerSincKernel hT]

/-- Quadratic lower bound `1 - cos u ≥ (2 / π²) * u²` for `|u| ≤ π`. -/
private lemma one_sub_cos_ge_of_abs_le_pi {u : ℝ} (hu : |u| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * u ^ 2 ≤ 1 - Real.cos u := by
  have hcos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    conv_lhs => rw [show u = 2 * (u / 2) by ring]
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  have habs_half : |u / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hu two_pos.le
  have hsin : (2 / Real.pi) * |u / 2| ≤ |Real.sin (u / 2)| :=
    Real.mul_abs_le_abs_sin habs_half
  have hsq : ((2 / Real.pi) * |u / 2|) ^ 2 ≤ Real.sin (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2))]
    exact pow_le_pow_left₀ (by positivity) hsin 2
  have hsq_u : 2 * ((2 / Real.pi) * |u / 2|) ^ 2 = (2 / Real.pi ^ 2) * u ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  linarith

/-- Univariate lower bound `fejerSincKernel T u ≥ 2 * T / π³` when `0 < T`, `T * r ≤ 1`,
and `|u| ≤ r`. -/
private lemma fejerSincKernel_ge_of_abs_le {T r u : ℝ} (hT : 0 < T) (hTr : T * r ≤ 1)
    (hu : |u| ≤ r) :
    2 * T / Real.pi ^ 3 ≤ fejerSincKernel T u := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [fejerSincKernel_zero_right]
    have h4 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have hnum : 2 * T * (2 * Real.pi) ≤ T * Real.pi ^ 3 := by
      have : 4 * Real.pi ≤ Real.pi ^ 3 := by nlinarith [Real.pi_pos]
      nlinarith
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hnum
  · have hTu_abs : |T * u| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hT]
      exact (mul_le_mul_of_nonneg_left hu hT.le).trans (hTr.trans (by linarith))
    rw [fejerSincKernel_eq_one_sub_cos_div hT.ne' hu0]
    have hlow := one_sub_cos_ge_of_abs_le_pi hTu_abs
    rw [le_div_iff₀ (by positivity)]
    have hident : 2 * T / Real.pi ^ 3 * (Real.pi * T * u ^ 2) =
        2 / Real.pi ^ 2 * (T * u) ^ 2 := by
      field_simp
    linarith

/-- Uniform lower bound on the `[-r, r]^d` cube: for `0 < T` with `T * r ≤ 1`,
`(2 * T / π³) ^ d ≤ fejerProdKernel T x` whenever `∀ i, |x i| ≤ r`. -/
theorem fejerProdKernel_ge_of_abs_le {d : ℕ} {T r : ℝ} (hT : 0 < T) (hTr : T * r ≤ 1)
    {x : Fin d → ℝ} (hx : ∀ i : Fin d, |x i| ≤ r) :
    (2 * T / Real.pi ^ 3) ^ d ≤ fejerProdKernel T x := by
  rw [fejerProdKernel_def]
  calc
    (2 * T / Real.pi ^ 3) ^ d = ∏ _i : Fin d, (2 * T / Real.pi ^ 3) := by simp [div_pow]
    _ ≤ ∏ i : Fin d, fejerSincKernel T (x i) := by
      gcongr with i _
      exact fejerSincKernel_ge_of_abs_le hT hTr (hx i)

/-- Univariate complex-exponential Fourier representation of `fejerSincKernel T u` for `0 < T`. -/
private lemma fejerSincKernel_eq_setIntegral_cexp_one {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (fejerSincKernel T u : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ t in Set.Icc (-T) T,
        ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦
    ((max (0 : ℝ) (1 - |t| / T) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))
  have hg_cont : Continuous g := by fun_prop
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (-T) 0)
      (hg_cont.intervalIntegrable 0 T)]
  have hneg : (∫ t in (-T)..(0 : ℝ), g t) = ∫ t in (0 : ℝ)..T, g (-t) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := T)).symm
  rw [hneg, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ ↦ g (-t)).intervalIntegrable 0 T)
    (hg_cont.intervalIntegrable 0 T)]
  have hcongr : Set.EqOn (fun t : ℝ ↦ g (-t) + g t)
      (fun t : ℝ ↦ ((2 * ((1 - t / T) * Real.cos (u * t)) : ℝ) : ℂ)) (Set.uIcc 0 T) := by
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    have hmax : max (0 : ℝ) (1 - |t| / T) = 1 - t / T := by
      rw [abs_of_nonneg ht.1, max_eq_right_iff, sub_nonneg, div_le_one hT]
      exact ht.2
    simp only [g, abs_neg, hmax, ← mul_add]
    have hexp : Complex.exp (Complex.I * (((-t) * u : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) =
        2 * Complex.cos ((u * t : ℝ) : ℂ) := by
      rw [Complex.two_cos]
      have e1 : Complex.I * (((-t) * u : ℝ) : ℂ) = -((u * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have e2 : Complex.I * ((t * u : ℝ) : ℂ) = ((u * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [e1, e2, add_comm]
    rw [hexp, ← Complex.ofReal_cos]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos T u]
  have hint_eq : (∫ t : ℝ in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * u)) =
      ∫ x : ℝ in (0 : ℝ)..T, (1 - x / T) * Real.cos (u * x) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm u]
  rw [hint_eq]
  push_cast
  ring

/-- Multidimensional complex-exponential Fourier representation of `fejerProdKernel T x` for
`0 < T`. -/
theorem fejerProdKernel_eq_integral_cexp {d : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin d → ℝ) :
    (fejerProdKernel T x : ℂ) = ((2 * Real.pi)⁻¹ ^ d : ℂ) *
      ∫ t in Set.Icc (fun _ : Fin d ↦ -T) (fun _ ↦ T),
        ((∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ)) := by
  have hbox : Set.Icc (fun _ : Fin d ↦ -T) (fun _ ↦ T) =
      Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-T) T) := by
    ext t
    simp [Pi.le_def]
  have hmeas_box : MeasurableSet (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-T) T)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let f1d : Fin d → ℝ → ℂ := fun i u ↦
    (Set.Icc (-T) T).indicator
      (fun s ↦ ((max (0 : ℝ) (1 - |s| / T) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((s * x i : ℝ) : ℂ))) u
  have hind_prod :
      (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-T) T)).indicator
        (fun t : Fin d → ℝ ↦ ((∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ))) =
      fun t : Fin d → ℝ ↦ ∏ i : Fin d, f1d i (t i) := by
    ext t
    by_cases ht : t ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-T) T)
    · rw [Set.indicator_of_mem ht]
      have hti : ∀ i : Fin d, t i ∈ Set.Icc (-T) T := fun i ↦ ht i (Set.mem_univ i)
      simp only [f1d, Set.indicator_of_mem (hti _)]
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_sum, Finset.mul_sum,
        Complex.exp_sum]
    · rw [Set.indicator_of_notMem ht]
      simp only [Set.mem_univ_pi, not_forall] at ht
      obtain ⟨i₀, hi₀⟩ := ht
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [f1d, hi₀])
  rw [hbox, ← integral_indicator hmeas_box, hind_prod,
    MeasureTheory.integral_fintype_prod_volume_eq_prod f1d]
  have hfactor : ∀ i : Fin d,
      (∫ u : ℝ, f1d i u) = (2 * Real.pi : ℂ) * (fejerSincKernel T (x i) : ℂ) := by
    intro i
    simp only [f1d, integral_indicator measurableSet_Icc]
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (two_ne_zero (α := ℝ)) Real.pi_ne_zero
    rw [fejerSincKernel_eq_setIntegral_cexp_one hT (x i), ← mul_assoc,
      mul_inv_cancel₀ h2pi_ne, one_mul]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, fejerProdKernel_def,
    Complex.ofReal_prod, ← mul_assoc]
  have hinv : ((2 * Real.pi)⁻¹ ^ d : ℂ) * ((2 * Real.pi : ℂ) ^ d) = 1 := by
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    rw [← mul_pow, inv_mul_cancel₀ h2pi, one_pow]
  rw [hinv, one_mul]

/-- Multidimensional cosine Fourier representation of `fejerProdKernel T x` for `0 < T`. -/
theorem fejerProdKernel_eq_integral_cos {d : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin d → ℝ) :
    fejerProdKernel T x = (2 * Real.pi)⁻¹ ^ d *
      ∫ t in Set.Icc (fun _ : Fin d ↦ -T) (fun _ ↦ T),
        (∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T)) * Real.cos (∑ i : Fin d, t i * x i) := by
  have hc := congr_arg Complex.re (fejerProdKernel_eq_integral_cexp hT x)
  rw [Complex.ofReal_re] at hc
  have hreal_pref : ((2 * Real.pi)⁻¹ ^ d : ℂ) = (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) := by
    push_cast; rfl
  have hint : IntegrableOn
      (fun t : Fin d → ℝ ↦ ((∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ)))
      (Set.Icc (fun _ : Fin d ↦ -T) (fun _ ↦ T)) := by
    refine Continuous.integrableOn_Icc ?_
    fun_prop
  rw [hreal_pref, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hint] at hc
  refine hc.trans ?_
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, Complex.re_ofReal_mul]
  congr 1
  rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    mul_comm, Complex.I_mul_re, Complex.sin_ofReal_im, neg_zero, add_zero]

end FejerProdKernel

/-! ### 2. Real Multivariate Esseen Anti-Concentration Inequality -/

section RealMultivariateEsseen

/-- Characteristic function `t ↦ ∫ ω, exp(i ∑ j, t_j X_j(ω)) dP` of a `(Fin d → ℝ)`-valued
random vector. -/
private noncomputable def vecCharFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → (Fin d → ℝ)) (t : Fin d → ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X ω i : ℝ) : ℂ)) ∂P

private lemma norm_vecCharFun_le_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → (Fin d → ℝ)) (t : Fin d → ℝ) :
    ‖vecCharFun P X t‖ ≤ 1 := by
  calc
    ‖vecCharFun P X t‖ ≤
        ∫ ω, ‖Complex.exp (Complex.I * ((∑ i : Fin d, t i * X ω i : ℝ) : ℂ))‖ ∂P :=
      norm_integral_le_integral_norm _
    _ = ∫ _ω : Ω, (1 : ℝ) ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    _ = 1 := by simp

private lemma vecCharFun_sum_range {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → (Fin d → ℝ)}
    (hindep : iIndepFun (fun n (ω : Ω) ↦ (X n ω : Fin d → ℝ)) P)
    (hmeas : ∀ n, Measurable (X n)) (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (n : ℕ) (t : Fin d → ℝ) :
    vecCharFun P (fun ω i ↦ ∑ m ∈ Finset.range n, X m ω i) t = (vecCharFun P (X 0) t) ^ n := by
  let g : (Fin d → ℝ) → ℂ := fun y ↦
    Complex.exp (Complex.I * ((∑ i : Fin d, t i * y i : ℝ) : ℂ))
  have hg_meas : Measurable g := by fun_prop
  have hprod : (fun ω ↦ Complex.exp (Complex.I *
        ((∑ i : Fin d, t i * ∑ m ∈ Finset.range n, X m ω i : ℝ) : ℂ))) =
      fun ω ↦ ∏ m : Fin n, g (X m.val ω) := by
    ext ω
    have hsum : ∑ i : Fin d, t i * ∑ m ∈ Finset.range n, X m ω i =
        ∑ m ∈ Finset.range n, ∑ i : Fin d, t i * X m ω i := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ← Fin.prod_univ_eq_prod_range]
  change ∫ ω, Complex.exp (Complex.I *
      ((∑ i : Fin d, t i * ∑ m ∈ Finset.range n, X m ω i : ℝ) : ℂ)) ∂P = _
  rw [hprod, (hindep.precomp Fin.val_injective).integral_fun_prod_comp
    (fun m ↦ (hmeas m.val).aemeasurable) (fun _ ↦ hg_meas.aestronglyMeasurable)]
  have hid : ∀ m : Fin n, ∫ ω, g (X m.val ω) ∂P = vecCharFun P (X 0) t := fun m ↦
    ((hident m.val).comp hg_meas).integral_eq
  simp_rw [hid, Finset.prod_const, Finset.card_fin]

private lemma integral_fejerProdKernel_sub_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → (Fin d → ℝ)} (hS : Measurable S)
    {T : ℝ} (hT : 0 < T) (x : Fin d → ℝ) :
    ∫ ω, fejerProdKernel T (fun i ↦ S ω i - x i) ∂P = (2 * Real.pi)⁻¹ ^ d *
      (∫ t in Set.Icc (fun _ : Fin d ↦ -T) (fun _ ↦ T),
        ((∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ)) *
          vecCharFun P S t).re := by
  let B := Set.Icc (fun _ : Fin d ↦ -T) (fun _ ↦ T)
  let μB : Measure (Fin d → ℝ) := volume.restrict B
  have hB_fin : IsFiniteMeasure μB := by
    refine ⟨?_⟩
    simp only [μB, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  let F : (Fin d → ℝ) × Ω → ℂ := fun p ↦
    ((∏ i : Fin d, max (0 : ℝ) (1 - |p.1 i| / T) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((∑ i : Fin d, p.1 i * (S p.2 i - x i) : ℝ) : ℂ))
  have hF_meas : Measurable F := by fun_prop
  have hF_bound : ∀ p : (Fin d → ℝ) × Ω, ‖F p‖ ≤ 1 := by
    intro p
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod_le : |∏ i : Fin d, max (0 : ℝ) (1 - |p.1 i| / T)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _)]
      calc
        ∏ i : Fin d, max (0 : ℝ) (1 - |p.1 i| / T) ≤ ∏ _i : Fin d, (1 : ℝ) := by
          gcongr with i _
          exact max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hT.le))
        _ = 1 := by simp
    have hexp_norm :
        ‖Complex.exp (Complex.I * ((∑ i : Fin d, p.1 i * (S p.2 i - x i) : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]
    exact hprod_le
  have hF_int : Integrable F (μB.prod P) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ hF_bound)
  have hswap := MeasureTheory.integral_integral_swap (f := fun t ω ↦ F (t, ω)) hF_int
  have hker : ∀ ω : Ω, fejerProdKernel T (fun i ↦ S ω i - x i) =
      (2 * Real.pi)⁻¹ ^ d * (∫ t in B, F (t, ω)).re := by
    intro ω
    have hc := congr_arg Complex.re (fejerProdKernel_eq_integral_cexp hT (fun i ↦ S ω i - x i))
    rw [Complex.ofReal_re] at hc
    have hreal_pref : ((2 * Real.pi)⁻¹ ^ d : ℂ) = (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal_pref, Complex.re_ofReal_mul] at hc
    exact hc
  simp_rw [hker]
  rw [integral_const_mul]
  congr 1
  have hint_inner : Integrable (fun ω : Ω ↦ ∫ t in B, F (t, ω)) P :=
    hF_int.integral_prod_right
  have hcomm := Complex.reCLM.integral_comp_comm hint_inner
  simp only [Complex.reCLM_apply] at hcomm
  rw [hcomm, ← hswap]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hsplit : (fun ω : Ω ↦ F (t, ω)) = fun ω : Ω ↦
      (((∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((∑ i : Fin d, t i * S ω i : ℝ) : ℂ)) := by
    ext ω
    simp only [F, mul_assoc]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    have hlin : ∑ i : Fin d, t i * (S ω i - x i) =
        (∑ i : Fin d, t i * S ω i) - ∑ i : Fin d, t i * x i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hlin, Complex.ofReal_sub]
    ring
  dsimp only
  rw [hsplit, integral_const_mul]
  rfl

private lemma one_sub_norm_sq_vecCharFun_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → (Fin d → ℝ)} (hX : Measurable X)
    (t : Fin d → ℝ) :
    1 - ‖vecCharFun P X t‖ ^ 2 =
      ∫ q : Ω × Ω, (1 - Real.cos (∑ i : Fin d, t i * (X q.1 i - X q.2 i))) ∂(P.prod P) := by
  let f : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ((∑ i : Fin d, t i * X ω i : ℝ) : ℂ))
  have hf_int : Integrable f P :=
    Integrable.of_bound (by fun_prop : Measurable f).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        dsimp only [f]
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hconj : star (vecCharFun P X t) = ∫ ω, star (f ω) ∂P := integral_conj.symm
  have hprod : vecCharFun P X t * star (vecCharFun P X t) =
      ∫ q : Ω × Ω, f q.1 * star (f q.2) ∂(P.prod P) := by
    rw [hconj]
    exact (integral_prod_mul f (fun ω ↦ star (f ω))).symm
  have hnormSq : (‖vecCharFun P X t‖ ^ 2 : ℂ) =
      (vecCharFun P X t * star (vecCharFun P X t)) := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul']
  have hre : ‖vecCharFun P X t‖ ^ 2 =
      (∫ q : Ω × Ω, f q.1 * star (f q.2) ∂(P.prod P)).re := by
    have := congr_arg Complex.re hnormSq
    rw [← Complex.ofReal_pow, Complex.ofReal_re, hprod] at this
    exact this
  have hpair : (fun q : Ω × Ω ↦ f q.1 * star (f q.2)) = fun q : Ω × Ω ↦
      Complex.exp (Complex.I * ((∑ i : Fin d, t i * (X q.1 i - X q.2 i) : ℝ) : ℂ)) := by
    ext q
    simp only [f, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add]
    congr 1
    have hsub : ∑ i : Fin d, t i * (X q.1 i - X q.2 i) =
        (∑ i : Fin d, t i * X q.1 i) - ∑ i : Fin d, t i * X q.2 i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, Complex.ofReal_sub]
    ring
  have hint_pair : Integrable (fun q : Ω × Ω ↦ f q.1 * star (f q.2)) (P.prod P) := by
    rw [hpair]
    exact Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_pair]
  have h1 : (1 : ℝ) = ∫ _q : Ω × Ω, (1 : ℝ) ∂(P.prod P) := by simp
  conv_lhs =>
    rw [h1]
    rw [← integral_sub (integrable_const (1 : ℝ)) (Complex.reCLM.integrable_comp hint_pair)]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, congr_fun hpair q]
  congr 1
  rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    mul_comm, Complex.I_mul_re, Complex.sin_ofReal_im, neg_zero, add_zero]

/-- Open-cube support set of a measure on `Fin d → ℝ`. -/
private def realBoxSupport {d : ℕ} (μ : Measure (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {y | ∀ ε : ℝ, 0 < ε → 0 < μ.real {z | ∀ i : Fin d, |z i - y i| < ε}}

private lemma measureReal_ne_zero_of_subset_realBoxSupport {d : ℕ}
    {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ] {v : Fin d → ℝ}
    (hv : ∀ y ∈ realBoxSupport μ, ∑ i : Fin d, v i * y i = 0) :
    μ.real {y : Fin d → ℝ | ∑ i : Fin d, v i * y i ≠ 0} = 0 := by
  let Q : Set ((Fin d → ℚ) × ℕ) :=
    {p | μ.real {z : Fin d → ℝ | ∀ i, |z i - (p.1 i : ℝ)| < 1 / ((p.2 : ℝ) + 1)} = 0}
  have hsub : {y : Fin d → ℝ | ∑ i : Fin d, v i * y i ≠ 0} ⊆
      ⋃ p ∈ Q, {z : Fin d → ℝ | ∀ i, |z i - (p.1 i : ℝ)| < 1 / ((p.2 : ℝ) + 1)} := by
    intro y hy
    have hnot : y ∉ realBoxSupport μ := fun hmem ↦ hy (hv y hmem)
    simp only [realBoxSupport, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨ε, hε, hμ0⟩ := hnot
    have hμeq : μ.real {z : Fin d → ℝ | ∀ i, |z i - y i| < ε} = 0 :=
      le_antisymm hμ0 measureReal_nonneg
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have h2δ_lt : 2 * δ < ε := by
      have hk1 : 2 / ε < (k : ℝ) + 1 := lt_trans hk (lt_add_one _)
      have h2lt : 2 < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hk1
      dsimp only [δ]
      rw [mul_one_div, div_lt_iff₀ hk_pos]
      linarith
    have hrat : ∀ i : Fin d, ∃ q : ℚ, |y i - (q : ℝ)| < δ := fun i ↦ exists_rat_near (y i) hδ_pos
    choose q hq using hrat
    have hbox_sub : {z : Fin d → ℝ | ∀ i, |z i - (q i : ℝ)| < δ} ⊆
        {z : Fin d → ℝ | ∀ i, |z i - y i| < ε} := by
      intro z hz i
      have htri : |z i - y i| ≤ |z i - (q i : ℝ)| + |(q i : ℝ) - y i| := by
        simpa [sub_add_sub_cancel] using abs_add_le (z i - (q i : ℝ)) ((q i : ℝ) - y i)
      have hqi : |(q i : ℝ) - y i| < δ := by simpa [abs_sub_comm] using hq i
      linarith [hz i]
    have hpQ : (q, k) ∈ Q := by
      simp only [Q, Set.mem_ofPred_eq]
      exact le_antisymm
        ((measureReal_mono hbox_sub (measure_ne_top μ _)).trans hμeq.le) measureReal_nonneg
    refine Set.mem_biUnion hpQ fun i ↦ ?_
    dsimp only [δ] at hq
    simpa [abs_sub_comm] using hq i
  have hnull : μ.real (⋃ p ∈ Q,
      {z : Fin d → ℝ | ∀ i, |z i - (p.1 i : ℝ)| < 1 / ((p.2 : ℝ) + 1)}) = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top μ _)]
    refine (measure_biUnion_null_iff
      (Set.countable_coe_iff.mpr (Set.to_countable Q))).mpr fun p hp ↦ ?_
    rw [← measureReal_eq_zero_iff (measure_ne_top μ _)]
    exact hp
  exact le_antisymm
    ((measureReal_mono hsub (measure_ne_top μ _)).trans hnull.le) measureReal_nonneg

private lemma span_realBoxSupport_diff_eq_top {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → (Fin d → ℝ)} (hX : Measurable X)
    (hnondeg : ∀ (v : Fin d → ℝ) (c : ℝ), v ≠ 0 → P.real {ω | ∑ i, v i * X ω i = c} < 1) :
    Submodule.span ℝ (realBoxSupport ((P.prod P).map fun q : Ω × Ω ↦ X q.1 - X q.2)) = ⊤ := by
  let Y : Ω × Ω → (Fin d → ℝ) := fun q ↦ X q.1 - X q.2
  have hY : Measurable Y := hX.comp measurable_fst |>.sub (hX.comp measurable_snd)
  let μY : Measure (Fin d → ℝ) := (P.prod P).map Y
  by_contra hne
  have hlt : Submodule.span ℝ (realBoxSupport μY) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨f, hf0, hle_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let v : Fin d → ℝ := fun i ↦ f (Pi.single i 1)
  have hv0 : v ≠ 0 := by
    intro hv
    apply hf0
    refine LinearMap.ext fun y ↦ ?_
    have hy : y = ∑ i : Fin d, y i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [hy, map_sum]
    have hv' : ∀ i, f (Pi.single i 1) = 0 := congr_fun hv
    simp [hv']
  have hv_supp : ∀ y ∈ realBoxSupport μY, ∑ i : Fin d, v i * y i = 0 := by
    intro y hy
    have hfy : f y = 0 := hle_ker (Submodule.subset_span hy)
    have hy_eq : y = ∑ i : Fin d, y i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hy_eq, map_sum] at hfy
    simpa [v, smul_eq_mul, mul_comm] using hfy
  have hμ_null : μY.real {y : Fin d → ℝ | ∑ i : Fin d, v i * y i ≠ 0} = 0 :=
    measureReal_ne_zero_of_subset_realBoxSupport hv_supp
  have hset_meas : MeasurableSet {y : Fin d → ℝ | ∑ i : Fin d, v i * y i ≠ 0} :=
    (isOpen_ne.preimage (by fun_prop : Continuous fun y : Fin d → ℝ ↦ ∑ i, v i * y i)).measurableSet
  have hP2_null : (P.prod P).real {q : Ω × Ω | ∑ i : Fin d, v i * Y q i ≠ 0} = 0 := by
    simp only [measureReal_def, μY] at hμ_null ⊢
    rw [Measure.map_apply hY hset_meas] at hμ_null
    exact hμ_null
  have hP2_zero : (P.prod P) {q : Ω × Ω | ∑ i : Fin d, v i * Y q i ≠ 0} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hP2_null
  have hmeas_q : MeasurableSet {q : Ω × Ω | ∑ i : Fin d, v i * Y q i ≠ 0} := hY hset_meas
  rw [Measure.measure_prod_null hmeas_q] at hP2_zero
  obtain ⟨ω₁, hω₁⟩ := hP2_zero.exists
  let c : ℝ := ∑ i : Fin d, v i * X ω₁ i
  have hcomp_eq : {ω₂ : Ω | ∑ i : Fin d, v i * X ω₂ i = c}ᶜ =
      {ω₂ : Ω | (ω₁, ω₂) ∈ {q : Ω × Ω | ∑ i : Fin d, v i * Y q i ≠ 0}} := by
    ext ω₂
    simp only [mem_compl_iff, Set.mem_ofPred_eq, ne_eq, Y, Pi.sub_apply, c]
    have hdiff : ∑ i : Fin d, v i * (X ω₁ i - X ω₂ i) =
        (∑ i : Fin d, v i * X ω₁ i) - ∑ i : Fin d, v i * X ω₂ i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, sub_eq_zero, eq_comm]
  have hP_compl : P {ω₂ : Ω | ∑ i : Fin d, v i * X ω₂ i = c}ᶜ = 0 := by
    rw [hcomp_eq]; exact hω₁
  have hP_one : P.real {ω₂ : Ω | ∑ i : Fin d, v i * X ω₂ i = c} = 1 := by
    have hmeas_c : MeasurableSet {ω₂ : Ω | ∑ i : Fin d, v i * X ω₂ i = c} :=
      ((isClosed_singleton.preimage
        (by fun_prop : Continuous fun y : Fin d → ℝ ↦ ∑ i, v i * y i)).measurableSet).preimage hX
    have huniv : P {ω₂ : Ω | ∑ i : Fin d, v i * X ω₂ i = c} +
        P {ω₂ : Ω | ∑ i : Fin d, v i * X ω₂ i = c}ᶜ = 1 := by
      rw [measure_add_measure_compl hmeas_c, measure_univ]
    rw [hP_compl, add_zero] at huniv
    simp [measureReal_def, huniv]
  exact (hnondeg v c hv0).ne hP_one

private lemma exists_fin_basis_of_span_eq_top {d : ℕ} {S : Set (Fin d → ℝ)}
    (hspan : Submodule.span ℝ S = ⊤) :
    ∃ w : Fin d → (Fin d → ℝ), LinearIndependent ℝ w ∧ ∀ k : Fin d, w k ∈ S := by
  obtain ⟨b, hbS, hb_span, hb_li⟩ := exists_linearIndependent ℝ S
  have hb_span_top : Submodule.span ℝ b = ⊤ := hb_span.trans hspan
  have hfin : b.Finite := hb_li.finite
  have : Fintype b := hfin.fintype
  have hcard : Fintype.card b = d := by
    have h1 := finrank_span_set_eq_card (R := ℝ) (M := Fin d → ℝ) hb_li
    rw [hb_span_top, finrank_top, Module.finrank_fin_fun, Set.toFinset_card] at h1
    exact h1.symm
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun k ↦ (e k).val, ?_, fun k ↦ hbS (e k).property⟩
  exact hb_li.comp e e.injective

private lemma exists_gram_coercivity {d : ℕ} {w : Fin d → (Fin d → ℝ)}
    (hw : LinearIndependent ℝ w) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : Fin d → ℝ,
      c * ∑ i : Fin d, (t i) ^ 2 ≤ ∑ k : Fin d, (∑ i : Fin d, t i * w k i) ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  have hne : Nonempty (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    refine ⟨WithLp.toLp 2 (Pi.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1), ?_⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Pi.single_apply]
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    ∑ k : Fin d, (∑ i : Fin d, u.ofLp i * w k i) ^ 2
  have hq_cont : Continuous q := by
    dsimp only [q]
    fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hsph_ne hq_cont.continuousOn
  have hq_pos : 0 < q u₀ := by
    have hnonneg : 0 ≤ q u₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnonneg (Ne.symm fun h0 ↦ ?_)
    have hterm : ∀ k : Fin d, ∑ i : Fin d, u₀.ofLp i * w k i = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0
      exact fun k ↦ sq_eq_zero_iff.mp (hall k (Finset.mem_univ k))
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro hzero
      have hn : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
      have : u₀ = 0 := WithLp.ofLp_injective 2 hzero
      simp [this] at hn
    let f : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ∑ i : Fin d, u₀.ofLp i * y i
        map_add' := fun a b ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by
          simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
    have hf_span : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hterm k)
    have hspan_top : Submodule.span ℝ (Set.range w) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hw, Fintype.card_fin, Module.finrank_fin_fun]
    rw [hspan_top] at hf_span
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu₀_ne
    have hpi : f (Pi.single i₀ 1) = 0 := hf_span Submodule.mem_top
    have hpi_eq : f (Pi.single i₀ 1) = u₀.ofLp i₀ := by simp [f, Pi.single_apply]
    exact hi₀ (hpi_eq.symm.trans hpi)
  refine ⟨q u₀, hq_pos, fun t ↦ ?_⟩
  let vt : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 t
  by_cases hvt : vt = 0
  · have ht0 : t = 0 := WithLp.toLp_injective 2 hvt
    simp [ht0]
  · have hn_pos : 0 < ‖vt‖ := norm_pos_iff.mpr hvt
    let u : EuclideanSpace ℝ (Fin d) := (‖vt‖)⁻¹ • vt
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
        inv_mul_cancel₀ hn_pos.ne']
    have hle : q u₀ ≤ q u := hu₀_min hu_mem
    have hnorm_sq : ‖vt‖ ^ 2 = ∑ i : Fin d, (t i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [vt]
    have hqu : q u = (‖vt‖ ^ 2)⁻¹ * ∑ k : Fin d, (∑ i : Fin d, t i * w k i) ^ 2 := by
      have hu_eq : q u = ∑ k : Fin d, (∑ i : Fin d, ‖vt‖⁻¹ * t i * w k i) ^ 2 := by
        simp [q, u, vt, mul_assoc]
      rw [hu_eq]
      have hlin : ∀ k : Fin d, ∑ i : Fin d, ‖vt‖⁻¹ * t i * w k i =
          ‖vt‖⁻¹ * ∑ i : Fin d, t i * w k i := fun k ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hlin, mul_pow, ← Finset.mul_sum]
      rw [inv_pow]
    rw [hqu] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖vt‖)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hn_pos.ne'), one_mul, hnorm_sq,
      mul_comm] at hmul
    exact hmul

private lemma exists_charFun_quadratic_decay {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → (Fin d → ℝ)} (hX : Measurable X)
    (hnondeg : ∀ (v : Fin d → ℝ) (c : ℝ), v ≠ 0 → P.real {ω | ∑ i, v i * X ω i = c} < 1) :
    ∃ (T₀ c₁ : ℝ), 0 < T₀ ∧ 0 < c₁ ∧ ∀ t : Fin d → ℝ, (∀ i : Fin d, |t i| ≤ T₀) →
      c₁ * ∑ i : Fin d, (t i) ^ 2 ≤ 1 - ‖vecCharFun P X t‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun t _ ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_nonneg]
    exact sq_le_one_iff_abs_le_one _ |>.mpr
      (by simpa [abs_of_nonneg (norm_nonneg _)] using norm_vecCharFun_le_one X t)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let Y : Ω × Ω → (Fin d → ℝ) := fun q ↦ X q.1 - X q.2
  have hY : Measurable Y := hX.comp measurable_fst |>.sub (hX.comp measurable_snd)
  let μY : Measure (Fin d → ℝ) := (P.prod P).map Y
  have hspan := span_realBoxSupport_diff_eq_top hX hnondeg
  obtain ⟨w, hw_li, hw_supp⟩ := exists_fin_basis_of_span_eq_top hspan
  obtain ⟨cg, hcg_pos, hcg⟩ := exists_gram_coercivity hw_li
  let M : ℝ := (∑ k : Fin d, ∑ i : Fin d, |w k i|) + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := min (1 / (2 * (d : ℝ) + 1)) (Real.sqrt (cg / (4 * ((d : ℝ) + 1) ^ 2)))
  have hε_pos : 0 < ε := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  let T₀ : ℝ := Real.pi / (2 * (M + 1))
  have hT₀_pos : 0 < T₀ := by positivity
  let B : Fin d → Set (Fin d → ℝ) := fun k ↦ {z | ∀ i : Fin d, |z i - w k i| < ε}
  have hp_pos : ∀ k : Fin d, 0 < μY.real (B k) := fun k ↦ hw_supp k ε hε_pos
  let k₀ : Fin d := ⟨0, hd_pos⟩
  let pmin : ℝ := Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩ (fun k ↦ μY.real (B k))
  have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hp_pos k
  let c₁ : ℝ := (2 / Real.pi ^ 2) * pmin * (cg / 4) / (d : ℝ)
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨T₀, c₁, hT₀_pos, hc₁_pos, fun t ht ↦ ?_⟩
  rw [one_sub_norm_sq_vecCharFun_eq hX t]
  have hpush : ∫ q : Ω × Ω, (1 - Real.cos (∑ i : Fin d, t i * Y q i)) ∂(P.prod P) =
      ∫ y : Fin d → ℝ, (1 - Real.cos (∑ i : Fin d, t i * y i)) ∂μY := by
    rw [integral_map hY.aemeasurable (by fun_prop : Continuous fun y : Fin d → ℝ ↦
      1 - Real.cos (∑ i, t i * y i)).aestronglyMeasurable]
  change c₁ * ∑ i : Fin d, (t i) ^ 2 ≤
    ∫ q : Ω × Ω, (1 - Real.cos (∑ i : Fin d, t i * Y q i)) ∂(P.prod P)
  rw [hpush]
  have hint_all : Integrable (fun y : Fin d → ℝ ↦ 1 - Real.cos (∑ i : Fin d, t i * y i)) μY :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 2
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have hcos := abs_le.mp (Real.abs_cos_le_one (∑ i : Fin d, t i * y i))
        constructor <;> linarith)
  have hk_bound : ∀ k : Fin d,
      (2 / Real.pi ^ 2) * ((1 / 2) * (∑ i : Fin d, t i * w k i) ^ 2 -
        (cg / (4 * ((d : ℝ) + 1))) * ∑ i : Fin d, (t i) ^ 2) * pmin ≤
      ∫ y : Fin d → ℝ, (1 - Real.cos (∑ i : Fin d, t i * y i)) ∂μY := by
    intro k
    have hBk_meas : MeasurableSet (B k) := by
      have : B k = ⋂ i : Fin d, {z : Fin d → ℝ | |z i - w k i| < ε} := by ext z; simp [B]
      rw [this]
      exact MeasurableSet.iInter fun i ↦
        (isOpen_lt (by fun_prop) continuous_const).measurableSet
    have hset_le : ∫ y in B k, (1 - Real.cos (∑ i : Fin d, t i * y i)) ∂μY ≤
        ∫ y : Fin d → ℝ, (1 - Real.cos (∑ i : Fin d, t i * y i)) ∂μY :=
      setIntegral_le_integral hint_all (ae_of_all _ fun y ↦ sub_nonneg.mpr (Real.cos_le_one _))
    let L : ℝ := (2 / Real.pi ^ 2) * ((1 / 2) * (∑ i : Fin d, t i * w k i) ^ 2 -
      (cg / (4 * ((d : ℝ) + 1))) * ∑ i : Fin d, (t i) ^ 2)
    have hpt : ∀ y ∈ B k, L ≤ 1 - Real.cos (∑ i : Fin d, t i * y i) := by
      intro y hy
      have habs_ty : |∑ i : Fin d, t i * y i| ≤ Real.pi := by
        calc
          |∑ i : Fin d, t i * y i| ≤ ∑ i : Fin d, |t i * y i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d, T₀ * (|w k i| + ε) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            have hyi : |y i| ≤ |w k i| + ε := by
              have := abs_sub_abs_le_abs_sub (y i) (w k i)
              linarith [hy i]
            exact mul_le_mul (ht i) hyi (abs_nonneg _) hT₀_pos.le
          _ ≤ T₀ * (M + 1) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            refine mul_le_mul_of_nonneg_left ?_ hT₀_pos.le
            have hwk_le : ∑ i : Fin d, |w k i| ≤ M := by
              have h1 : ∑ i : Fin d, |w k i| ≤ ∑ m : Fin d, ∑ i : Fin d, |w m i| :=
                Finset.single_le_sum (f := fun m : Fin d ↦ ∑ i : Fin d, |w m i|)
                  (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
              linarith
            have hdε : ∑ _i : Fin d, ε ≤ 1 := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              have hε1 : ε ≤ 1 / (2 * (d : ℝ) + 1) := min_le_left _ _
              calc
                (d : ℝ) * ε ≤ (d : ℝ) * (1 / (2 * (d : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg d)
                _ ≤ 1 := by
                  rw [mul_one_div, div_le_one (by positivity)]
                  linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
            linarith
          _ = Real.pi / 2 := by
            dsimp only [T₀]
            field_simp
          _ ≤ Real.pi := by linarith [Real.pi_pos]
      have hcos_ge := one_sub_cos_ge_of_abs_le_pi habs_ty
      have hdecomp : ∑ i : Fin d, t i * y i =
          (∑ i : Fin d, t i * w k i) + ∑ i : Fin d, t i * (y i - w k i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsq_split : (1 / 2) * (∑ i : Fin d, t i * w k i) ^ 2 -
          (∑ i : Fin d, t i * (y i - w k i)) ^ 2 ≤ (∑ i : Fin d, t i * y i) ^ 2 := by
        rw [hdecomp]
        nlinarith [sq_nonneg ((∑ i : Fin d, t i * w k i) + 2 * ∑ i : Fin d, t i * (y i - w k i))]
      have hcs : (∑ i : Fin d, t i * (y i - w k i)) ^ 2 ≤
          (cg / (4 * ((d : ℝ) + 1))) * ∑ i : Fin d, (t i) ^ 2 := by
        calc
          (∑ i : Fin d, t i * (y i - w k i)) ^ 2 ≤
              (∑ i : Fin d, (t i) ^ 2) * ∑ i : Fin d, (y i - w k i) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t (fun i ↦ y i - w k i)
          _ ≤ (∑ i : Fin d, (t i) ^ 2) * ((d : ℝ) * ε ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            calc
              ∑ i : Fin d, (y i - w k i) ^ 2 ≤ ∑ _i : Fin d, ε ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [← sq_abs]
                exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hε_pos]; exact (hy i).le)
              _ = (d : ℝ) * ε ^ 2 := by simp
          _ ≤ (cg / (4 * ((d : ℝ) + 1))) * ∑ i : Fin d, (t i) ^ 2 := by
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            have hε2 : ε ≤ Real.sqrt (cg / (4 * ((d : ℝ) + 1) ^ 2)) := min_le_right _ _
            have hε2_sq : ε ^ 2 ≤ cg / (4 * ((d : ℝ) + 1) ^ 2) := by
              calc
                ε ^ 2 ≤ (Real.sqrt (cg / (4 * ((d : ℝ) + 1) ^ 2))) ^ 2 :=
                  sq_le_sq.mpr
                    (by rw [abs_of_pos hε_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hε2)
                _ = cg / (4 * ((d : ℝ) + 1) ^ 2) := Real.sq_sqrt (by positivity)
            calc
              (d : ℝ) * ε ^ 2 ≤ ((d : ℝ) + 1) * (cg / (4 * ((d : ℝ) + 1) ^ 2)) :=
                mul_le_mul (by linarith) hε2_sq (sq_nonneg ε) (by positivity)
              _ = cg / (4 * ((d : ℝ) + 1)) := by field_simp
      have : L ≤ (2 / Real.pi ^ 2) * (∑ i : Fin d, t i * y i) ^ 2 := by
        dsimp only [L]
        nlinarith [div_nonneg zero_le_two (sq_nonneg Real.pi)]
      exact this.trans hcos_ge
    have hconst_int : L * μY.real (B k) ≤
        ∫ y in B k, (1 - Real.cos (∑ i : Fin d, t i * y i)) ∂μY := by
      have h1 : ∫ _y in B k, L ∂μY = L * μY.real (B k) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← h1]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μY (B k)))
        hint_all.integrableOn hBk_meas hpt
    have hpmin_le : pmin ≤ μY.real (B k) := Finset.inf'_le _ (Finset.mem_univ k)
    rcases le_or_gt 0 L with hL0 | hL0
    · exact ((mul_le_mul_of_nonneg_left hpmin_le hL0).trans hconst_int).trans hset_le
    · have hnonneg_int : 0 ≤ ∫ y in B k, (1 - Real.cos (∑ i : Fin d, t i * y i)) ∂μY :=
        setIntegral_nonneg hBk_meas fun y _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
      have hLp_nonpos : L * pmin ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL0.le hpmin_pos.le
      exact (hLp_nonpos.trans hnonneg_int).trans hset_le
  have hsum_k := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) ↦ hk_bound k)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_k
  have hsum_expand : ∑ k : Fin d,
      (2 / Real.pi ^ 2) * ((1 / 2) * (∑ i : Fin d, t i * w k i) ^ 2 -
        (cg / (4 * ((d : ℝ) + 1))) * ∑ i : Fin d, (t i) ^ 2) * pmin =
      (2 / Real.pi ^ 2) * pmin * ((1 / 2) * (∑ k : Fin d, (∑ i : Fin d, t i * w k i) ^ 2) -
        (d : ℝ) * (cg / (4 * ((d : ℝ) + 1))) * ∑ i : Fin d, (t i) ^ 2) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_expand] at hsum_k
  have hd_le : (d : ℝ) * (cg / (4 * ((d : ℝ) + 1))) ≤ cg / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
  have hlow_sum : (2 / Real.pi ^ 2) * pmin * ((cg / 4) * ∑ i : Fin d, (t i) ^ 2) ≤
      (d : ℝ) * ∫ y : Fin d → ℝ, (1 - Real.cos (∑ i : Fin d, t i * y i)) ∂μY := by
    have h1 : (cg / 4) * ∑ i : Fin d, (t i) ^ 2 ≤
        (1 / 2) * (∑ k : Fin d, (∑ i : Fin d, t i * w k i) ^ 2) -
          (d : ℝ) * (cg / (4 * ((d : ℝ) + 1))) * ∑ i : Fin d, (t i) ^ 2 := by
      have hsum_t_nonneg : 0 ≤ ∑ i : Fin d, (t i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [hcg t]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hsum_k
  have hd_cast_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hc1_eq : c₁ * ∑ i : Fin d, (t i) ^ 2 =
      ((2 / Real.pi ^ 2) * pmin * ((cg / 4) * ∑ i : Fin d, (t i) ^ 2)) / (d : ℝ) := by
    dsimp only [c₁]; ring
  rw [hc1_eq, div_le_iff₀ hd_cast_pos, mul_comm _ (d : ℝ)]
  exact hlow_sum

private lemma integral_Icc_exp_neg_mul_sq_le {T a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Icc (-T) T, Real.exp (-a * u ^ 2) ≤ Real.sqrt (Real.pi / a) := by
  rw [← integral_gaussian a]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq ha)
    (ae_of_all _ fun u ↦ (Real.exp_pos _).le)

/-- **Multivariate Esseen anti-concentration inequality on $\mathbb{R}^d$**: if `(X n)_{n ≥ 0}` are
i.i.d. random vectors in `Fin d → ℝ` not supported on any proper affine hyperplane, then for every
`r ≥ 0` there exists `C > 0` such that for all `n ≥ 1` and all `x : Fin d → ℝ`,
`P.real {ω | ∀ i, |∑ m ∈ Finset.range n, X m ω i - x i| ≤ r} ≤ C / n ^ (d / 2)`. -/
theorem esseen_multivariate_real_smallBall_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → (Fin d → ℝ)}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hnondeg : ∀ (v : Fin d → ℝ) (c : ℝ), v ≠ 0 → P.real {ω | ∑ i, v i * X 0 ω i = c} < 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : Fin d → ℝ,
      P.real {ω | ∀ i : Fin d, |∑ m ∈ Finset.range n, X m ω i - x i| ≤ r} ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨T₀, c₁, hT₀_pos, hc₁_pos, hdecay⟩ := exists_charFun_quadratic_decay (hmeas 0) hnondeg
  let T : ℝ := min T₀ (r + 1)⁻¹
  have hT_pos : 0 < T := lt_min hT₀_pos (by positivity)
  have hTr : T * r ≤ 1 := by
    calc
      T * r ≤ (r + 1)⁻¹ * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr
      _ ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one (by linarith)]
        linarith
  let c₀ : ℝ := (2 * T / Real.pi ^ 3) ^ d
  have hc₀_pos : 0 < c₀ := by positivity
  let C : ℝ := c₀⁻¹ * (2 * Real.pi)⁻¹ ^ d * (Real.sqrt (Real.pi / (c₁ / 2))) ^ d
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn x ↦ ?_⟩
  let S : Ω → (Fin d → ℝ) := fun ω i ↦ ∑ m ∈ Finset.range n, X m ω i
  have hS_meas : Measurable S := measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum _ fun m _ ↦ (hmeas m).eval
  let E : Set Ω := {ω | ∀ i : Fin d, |S ω i - x i| ≤ r}
  have hE_meas : MeasurableSet E := by
    have : E = ⋂ i : Fin d, {ω | |S ω i - x i| ≤ r} := by ext ω; simp [E]
    rw [this]
    exact MeasurableSet.iInter fun i ↦
      ((isClosed_le (by fun_prop : Continuous fun y : Fin d → ℝ ↦ |y i - x i|)
        continuous_const).measurableSet).preimage hS_meas
  have hker_int : Integrable (fun ω ↦ fejerProdKernel T (fun i ↦ S ω i - x i)) P :=
    Integrable.of_bound
      ((continuous_fejerProdKernel T).measurable.comp
        (hS_meas.sub measurable_const)).aestronglyMeasurable
      ((T / (2 * Real.pi)) ^ d)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (fejerProdKernel_nonneg hT_pos.le _)]
        exact fejerProdKernel_le hT_pos.le _)
  have hmarkov : c₀ * P.real E ≤ ∫ ω, fejerProdKernel T (fun i ↦ S ω i - x i) ∂P := by
    have h1 : ∫ _ω in E, c₀ ∂P = c₀ * P.real E := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    refine (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P E))
      hker_int.integrableOn hE_meas fun ω hω ↦
        fejerProdKernel_ge_of_abs_le hT_pos hTr hω).trans ?_
    exact setIntegral_le_integral hker_int (ae_of_all _ fun ω ↦ fejerProdKernel_nonneg hT_pos.le _)
  rw [integral_fejerProdKernel_sub_eq hS_meas hT_pos x] at hmarkov
  let B := Set.Icc (fun _ : Fin d ↦ -T) (fun _ ↦ T)
  have hB_fin : IsFiniteMeasure (volume.restrict B) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top
  have hbox_eq : B = Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-T) T) := by
    ext t; simp [B, Pi.le_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_B : IntegrableOn (fun t : Fin d → ℝ ↦
      ((∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ)) *
        vecCharFun P S t) B := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun t ↦ ?_)
    · have hmeas_S : Measurable (vecCharFun P S) := by
        unfold vecCharFun
        exact (Measurable.stronglyMeasurable (by fun_prop)).integral_prod_left.measurable
      exact ((by fun_prop : Measurable fun t : Fin d → ℝ ↦
        ((∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ))).mul
        hmeas_S).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hprod_le : |∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T)| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _)]
        calc
          ∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) ≤ ∏ _i : Fin d, (1 : ℝ) := by
            gcongr with i _
            exact max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hT_pos.le))
          _ = 1 := by simp
      have hexp_norm :
          ‖Complex.exp (-Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ) =
            ((-(∑ i : Fin d, t i * x i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp_norm, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) hprod_le).trans (norm_vecCharFun_le_one S t)
  have hint_gauss : IntegrableOn (fun t : Fin d → ℝ ↦
      Real.exp (-((c₁ / 2) * (n : ℝ)) * ∑ i : Fin d, (t i) ^ 2)) B :=
    (by fun_prop : Continuous _).integrableOn_Icc
  have hre_le : (∫ t in B,
      ((∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ)) *
        vecCharFun P S t).re ≤
      ∫ t in B, Real.exp (-((c₁ / 2) * (n : ℝ)) * ∑ i : Fin d, (t i) ^ 2) := by
    refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    refine setIntegral_mono_on hint_B.norm hint_gauss measurableSet_Icc fun t ht ↦ ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod_le : |∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _)]
      calc
        ∏ i : Fin d, max (0 : ℝ) (1 - |t i| / T) ≤ ∏ _i : Fin d, (1 : ℝ) := by
          gcongr with i _
          exact max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hT_pos.le))
        _ = 1 := by simp
    have hexp_norm :
        ‖Complex.exp (-Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ) =
          ((-(∑ i : Fin d, t i * x i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one, vecCharFun_sum_range hindep hmeas hident n t, norm_pow]
    have ht_T₀ : ∀ i : Fin d, |t i| ≤ T₀ := fun i ↦
      (abs_le.mpr ⟨ht.1 i, ht.2 i⟩).trans (min_le_left _ _)
    have hdec := hdecay t ht_T₀
    have hnorm_sq_le : ‖vecCharFun P (X 0) t‖ ^ 2 ≤
        Real.exp (-c₁ * ∑ i : Fin d, (t i) ^ 2) := by
      have h1 : ‖vecCharFun P (X 0) t‖ ^ 2 ≤ 1 - c₁ * ∑ i : Fin d, (t i) ^ 2 := by linarith
      have h2 : 1 - c₁ * ∑ i : Fin d, (t i) ^ 2 ≤ Real.exp (-c₁ * ∑ i : Fin d, (t i) ^ 2) := by
        linarith [Real.add_one_le_exp (-c₁ * ∑ i : Fin d, (t i) ^ 2)]
      exact h1.trans h2
    have hpow_le : ‖vecCharFun P (X 0) t‖ ^ n ≤
        Real.exp (-((c₁ / 2) * (n : ℝ)) * ∑ i : Fin d, (t i) ^ 2) := by
      have hnonneg : 0 ≤ ‖vecCharFun P (X 0) t‖ := norm_nonneg _
      have hsq : (‖vecCharFun P (X 0) t‖ ^ n) ^ 2 ≤
          (Real.exp (-((c₁ / 2) * (n : ℝ)) * ∑ i : Fin d, (t i) ^ 2)) ^ 2 := by
        calc
          (‖vecCharFun P (X 0) t‖ ^ n) ^ 2 = (‖vecCharFun P (X 0) t‖ ^ 2) ^ n := by ring
          _ ≤ (Real.exp (-c₁ * ∑ i : Fin d, (t i) ^ 2)) ^ n :=
            pow_le_pow_left₀ (sq_nonneg _) hnorm_sq_le n
          _ = Real.exp ((n : ℝ) * (-c₁ * ∑ i : Fin d, (t i) ^ 2)) := by
            rw [← exp_natCast_mul]
          _ = Real.exp (2 * (-((c₁ / 2) * (n : ℝ)) * ∑ i : Fin d, (t i) ^ 2)) := by
            congr 1; ring
          _ = (Real.exp (-((c₁ / 2) * (n : ℝ)) * ∑ i : Fin d, (t i) ^ 2)) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith [pow_nonneg hnonneg n,
        Real.exp_pos (-((c₁ / 2) * (n : ℝ)) * ∑ i : Fin d, (t i) ^ 2)]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) n) hprod_le).trans hpow_le
  have hgauss_prod : ∫ t in B, Real.exp (-((c₁ / 2) * (n : ℝ)) * ∑ i : Fin d, (t i) ^ 2) ≤
      (Real.sqrt (Real.pi / (c₁ / 2))) ^ d / (n : ℝ) ^ ((d : ℝ) / 2) := by
    let a : ℝ := (c₁ / 2) * (n : ℝ)
    have ha : 0 < a := by positivity
    let f1d : Fin d → ℝ → ℝ := fun _ u ↦
      (Set.Icc (-T) T).indicator (fun s ↦ Real.exp (-a * s ^ 2)) u
    have hmeas_box : MeasurableSet (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-T) T)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hind : (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-T) T)).indicator
        (fun t : Fin d → ℝ ↦ Real.exp (-a * ∑ i : Fin d, (t i) ^ 2)) =
        fun t : Fin d → ℝ ↦ ∏ i : Fin d, f1d i (t i) := by
      ext t
      by_cases ht : t ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-T) T)
      · rw [Set.indicator_of_mem ht]
        have hti : ∀ i : Fin d, t i ∈ Set.Icc (-T) T := fun i ↦ ht i (Set.mem_univ i)
        simp only [f1d, Set.indicator_of_mem (hti _)]
        rw [← Real.exp_sum, Finset.mul_sum]
      · rw [Set.indicator_of_notMem ht]
        simp only [Set.mem_univ_pi, not_forall] at ht
        obtain ⟨i₀, hi₀⟩ := ht
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [f1d, hi₀])
    rw [hbox_eq, ← integral_indicator hmeas_box, hind,
      MeasureTheory.integral_fintype_prod_volume_eq_prod f1d]
    have hfac : ∀ i : Fin d, ∫ u : ℝ, f1d i u ≤ Real.sqrt (Real.pi / a) := fun i ↦ by
      simp only [f1d, integral_indicator measurableSet_Icc]
      exact integral_Icc_exp_neg_mul_sq_le ha
    calc
      ∏ i : Fin d, ∫ u : ℝ, f1d i u ≤ ∏ _i : Fin d, Real.sqrt (Real.pi / a) := by
        gcongr with i _
        · intro j _
          simp only [f1d, integral_indicator measurableSet_Icc]
          exact setIntegral_nonneg measurableSet_Icc fun u _ ↦ (Real.exp_pos _).le
        · exact hfac i
      _ = (Real.sqrt (Real.pi / a)) ^ d := by simp
      _ = (Real.sqrt (Real.pi / (c₁ / 2))) ^ d / (n : ℝ) ^ ((d : ℝ) / 2) := by
        have hsqrt : Real.sqrt (Real.pi / a) =
            Real.sqrt (Real.pi / (c₁ / 2)) / Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_div (by positivity)]
          congr 1
          dsimp only [a]
          field_simp
        rw [hsqrt, div_pow]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1
        ring
  have hfinal :=
    hmarkov.trans (mul_le_mul_of_nonneg_left (hre_le.trans hgauss_prod) (by positivity))
  have hsolve : P.real E ≤
      c₀⁻¹ * ((2 * Real.pi)⁻¹ ^ d * ((Real.sqrt (Real.pi / (c₁ / 2))) ^ d /
        (n : ℝ) ^ ((d : ℝ) / 2))) :=
    (le_inv_mul_iff₀ hc₀_pos).mpr hfinal
  refine hsolve.trans_eq ?_
  dsimp only [C]
  ring

end RealMultivariateEsseen

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive 1D Rademacher witness: any i.i.d. sequence of symmetric `±1`-valued random variables on
`(Ω, P)` satisfies the non-degeneracy hypothesis and hence the `O(n^{-1/2})` small-ball bound. -/
theorem esseen_rademacher_one_dim_smallBall_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → (Fin 1 → ℝ)}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hplus : P.real {ω | X 0 ω 0 = 1} = 1 / 2)
    (hminus : P.real {ω | X 0 ω 0 = -1} = 1 / 2)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : Fin 1 → ℝ,
      P.real {ω | ∀ i : Fin 1, |∑ m ∈ Finset.range n, X m ω i - x i| ≤ r} ≤
        C / (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have hmain := esseen_multivariate_real_smallBall_le hmeas hindep hident (fun v c hv0 ↦ ?_) hr
  · simpa only [Nat.cast_one] using hmain
  have hv_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (by ext i; fin_cases i; exact h0)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  by_cases hc : v 0 * 1 = c
  · have hdisj : Disjoint {ω | v 0 * X 0 ω 0 = c} {ω | X 0 ω 0 = -1} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      rw [h2] at h1
      apply hv_ne
      linarith
    have hm2 : MeasurableSet {ω | X 0 ω 0 = -1} :=
      (isClosed_singleton.measurableSet).preimage ((hmeas 0).eval)
    have hunion : P.real ({ω | v 0 * X 0 ω 0 = c} ∪ {ω | X 0 ω 0 = -1}) ≤ 1 :=
      measureReal_le_one
    rw [measureReal_union hdisj hm2 (measure_ne_top P _) (measure_ne_top P _), hminus] at hunion
    linarith
  · have hdisj : Disjoint {ω | v 0 * X 0 ω 0 = c} {ω | X 0 ω 0 = 1} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      rw [h2] at h1
      exact hc h1
    have hm2 : MeasurableSet {ω | X 0 ω 0 = 1} :=
      (isClosed_singleton.measurableSet).preimage ((hmeas 0).eval)
    have hunion : P.real ({ω | v 0 * X 0 ω 0 = c} ∪ {ω | X 0 ω 0 = 1}) ≤ 1 :=
      measureReal_le_one
    rw [measureReal_union hdisj hm2 (measure_ne_top P _) (measure_ne_top P _), hplus] at hunion
    linarith

/-- Necessity of affine-hyperplane non-degeneracy: if `X m ω = c` constantly (`d = 1`), the
`O(n^{-1/2})` small-ball bound fails for every `C > 0` at `r = 0`. -/
theorem not_esseen_multivariate_real_of_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : Fin 1 → ℝ) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : Fin 1 → ℝ,
      P.real {_ω | ∀ i : Fin 1, |∑ _m ∈ Finset.range n, c i - x i| ≤ 0} ≤
        C / (n : ℝ) ^ ((1 : ℝ) / 2)) := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (C ^ 2)
  have hn1 : 1 ≤ n := by
    by_contra! hn0
    interval_cases n
    simp only [Nat.cast_zero] at hn_gt
    nlinarith [sq_nonneg C]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  specialize hbound n hn1 (fun i ↦ (n : ℝ) * c i)
  have huniv :
      {_ω : Ω | ∀ i : Fin 1, |∑ _m ∈ Finset.range n, c i - (n : ℝ) * c i| ≤ 0} = Set.univ := by
    ext _ω
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [huniv, probReal_univ] at hbound
  have hsqrt_eq : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow _).symm
  rw [hsqrt_eq, one_le_div (Real.sqrt_pos.mpr hn_pos)] at hbound
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ C ^ 2 := by
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  rw [Real.sq_sqrt hn_pos.le] at hsq
  linarith

end Witnesses

end ProbabilityTheory
