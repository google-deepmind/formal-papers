module

public import PaperLib.Analysis.BoundedVariation.LambdaVariation.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Multidimensional Dirichlet Kernel Folding and Half-Period Pairing Bounds

This module provides reusable analytic infrastructure for multidimensional trigonometric Fourier
partial sums on $T^d = [0, 2\pi]^d$ under standard Lean axioms:

* The 1D Dirichlet kernel $D_N(t) = \frac{1}{2} + \sum_{n=1}^N \cos(n t)$, its trigonometric
  closed form, symmetry $D_N(2\pi - u) = D_N(u)$, exact integrals on $[0, 2\pi]$ and $[0, \pi]$,
  and product integral on $[0, \pi]^d$.
* The reciprocal sine denominator $w(t) = (2\sin(t/2))^{-1}$, half-period grid points
  $t_{N,k} = \frac{k\pi}{N + 1/2}$, and 1D $L^1$ bounds for initial and tail blocks of $D_N$.
* Multidimensional torus folding (`integral_torusCube_eq_sum_orthants`) rewriting an integral
  over $T^d = [0, 2\pi]^d$ into the sum of $2^d$ orthant integrals over $[0, \pi]^d$.
* The discrete product rule for mixed differences (`mixedDiff_mul_prod`) and the multidimensional
  simultaneous half-period pairing bound (`abs_integral_box_paired_le`) controlled by shifted
  harmonic variation.
-/

public section
noncomputable section

namespace MultipleFourier

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation
open scoped ENNReal

/-! ## Part 1: Dirichlet Kernel, Orthant Shifts, and Product Integrals -/

/-- The 1D Dirichlet kernel $D_N(t) := \frac{1}{2} + \sum_{n=1}^N \cos(n t)$. -/
def dirichletKernel (N : ℕ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) + ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * t)

theorem dirichletKernel_def (N : ℕ) (t : ℝ) :
    dirichletKernel N t = (1 / 2 : ℝ) + ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * t) := by rfl

private theorem dirichletKernel_mul_two_sin (N : ℕ) (t : ℝ) :
    dirichletKernel N t * (2 * Real.sin (t / 2)) = Real.sin (((N : ℝ) + 1 / 2) * t) := by
  induction N with
  | zero => simp [dirichletKernel]; ring_nf
  | succ N ih =>
    rw [dirichletKernel_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      ← add_assoc, ← dirichletKernel_def, add_mul, ih]
    have h₁ : ((N : ℝ) + 1 / 2) * t = ((N : ℝ) + 1) * t - t / 2 := by ring
    have h₂ : (((N + 1 : ℕ) : ℝ) + 1 / 2) * t = ((N : ℝ) + 1) * t + t / 2 := by push_cast; ring
    have h₃ : ((N + 1 : ℕ) : ℝ) * t = ((N : ℝ) + 1) * t := by push_cast; ring
    rw [h₁, h₂, h₃, Real.sin_sub, Real.sin_add]; ring

/-- Closed-form trigonometric identity for the Dirichlet kernel:
$D_N(t) = \frac{\sin((N + 1/2) t)}{2 \sin(t / 2)}$ whenever $\sin(t / 2) \ne 0$. -/
theorem dirichletKernel_eq_sin_div (N : ℕ) {t : ℝ} (ht : Real.sin (t / 2) ≠ 0) :
    dirichletKernel N t = Real.sin (((N : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero ht)]; exact dirichletKernel_mul_two_sin N t

theorem continuous_dirichletKernel (N : ℕ) : Continuous (dirichletKernel N) := by
  unfold dirichletKernel; fun_prop

theorem abs_dirichletKernel_le (N : ℕ) (t : ℝ) : |dirichletKernel N t| ≤ (N : ℝ) + 1 := by
  rw [dirichletKernel_def]
  refine (abs_add_le _ _).trans ?_
  have hsum : |∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * t)| ≤ (N : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun n _ ↦ Real.abs_cos_le_one _).trans (by simp)
  linarith [show |(1 / 2 : ℝ)| ≤ 1 by norm_num]

/-- Reflection symmetry of the Dirichlet kernel about $\pi$: $D_N(2\pi - u) = D_N(u)$. -/
theorem dirichletKernel_two_pi_sub (N : ℕ) (u : ℝ) :
    dirichletKernel N (2 * Real.pi - u) = dirichletKernel N u := by
  rw [dirichletKernel_def, dirichletKernel_def]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (2 * Real.pi - u) = -((n : ℝ) * u) + (n : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_neg]

private theorem intervalIntegral_cos_mul_nat {n : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (hb : Real.sin ((n : ℝ) * b) = 0) : ∫ t in (0 : ℝ)..b, Real.cos ((n : ℝ) * t) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * x)) x :=
    fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      simpa [mul_div_cancel_right₀ _ hn'] using h1.sin.div_const (n : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [hb]

private theorem intervalIntegral_dirichletKernel {b : ℝ} (N : ℕ)
    (hb : ∀ n : ℕ, 1 ≤ n → Real.sin ((n : ℝ) * b) = 0) :
    ∫ t in (0 : ℝ)..b, dirichletKernel N t = b / 2 := by
  induction N with
  | zero =>
    rw [show (fun t : ℝ ↦ dirichletKernel 0 t) = fun _ ↦ (1 / 2 : ℝ) by
      ext t; simp [dirichletKernel], intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  | succ N ih =>
    have hstep : (fun t : ℝ ↦ dirichletKernel (N + 1) t) =
        fun t ↦ dirichletKernel N t + Real.cos (((N + 1 : ℕ) : ℝ) * t) := by
      ext t; simp only [dirichletKernel_def]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), add_assoc]
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (((N + 1 : ℕ) : ℝ) * t)) volume 0 b :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 b
    rw [hstep, intervalIntegral.integral_add ((continuous_dirichletKernel N).intervalIntegrable 0 b)
      hi2, ih, intervalIntegral_cos_mul_nat (by omega) (hb (N + 1) (by omega)), add_zero]

/-- Exact integral of the Dirichlet kernel on $[0, 2\pi]$. -/
theorem integral_dirichletKernel_Icc (N : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), dirichletKernel N t = Real.pi := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral_dirichletKernel N fun n _ ↦ by
      rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]]
  ring

/-- Exact integral of the Dirichlet kernel on $[0, \pi]$. -/
theorem integral_dirichletKernel_Icc_zero_pi (N : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) Real.pi, dirichletKernel N t = Real.pi / 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact intervalIntegral_dirichletKernel N fun n _ ↦ Real.sin_nat_mul_pi n

/-- The signed orthant shift $(x^1 \pm t^1, \ldots, x^d \pm t^d)$ determined by a sign vector
$\varepsilon : \mathrm{Fin}\, d \to \mathrm{Bool}$. -/
def orthantShift {d : ℕ} (x t : Fin d → ℝ) (ε : Fin d → Bool) : Fin d → ℝ :=
  fun s ↦ if ε s then x s + t s else x s - t s

@[simp] theorem orthantShift_apply {d : ℕ} (x t : Fin d → ℝ) (ε : Fin d → Bool) (s : Fin d) :
    orthantShift x t ε s = if ε s then x s + t s else x s - t s := by rfl

/-- The half-period cube $[0, \pi]^d \subseteq \mathbb{R}^d$. -/
def piCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) Real.pi)

theorem piCube_def (d : ℕ) :
    piCube d = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) Real.pi) := by rfl

@[simp] theorem mem_piCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ piCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ Real.pi := by
  simp only [piCube, Set.mem_univ_pi, Set.mem_Icc]

private theorem restrict_univ_pi_eq_measure_pi {ι : Type*} [Fintype ι] (I : ι → Set ℝ) :
    (volume : Measure (ι → ℝ)).restrict (Set.univ.pi I) =
      Measure.pi (fun s : ι ↦ (volume : Measure ℝ).restrict (I s)) := by
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs),
    show Set.univ.pi s ∩ Set.univ.pi I = Set.univ.pi (fun i ↦ s i ∩ I i) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_univ_pi, forall_and]]
  change (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)) (Set.univ.pi fun i ↦ s i ∩ I i) =
    ∏ i : ι, ((volume : Measure ℝ).restrict (I i)) (s i)
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hs i)).symm

/-- Exact product integral of multidimensional Dirichlet kernels on $[0, \pi]^d$. -/
theorem setIntegral_piCube_prod_dirichletKernel {d : ℕ} (N : Fin d → ℕ) :
    ∫ t in piCube d, (∏ s : Fin d, dirichletKernel (N s) (t s)) = (Real.pi / 2) ^ d := by
  rw [piCube_def, restrict_univ_pi_eq_measure_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (fun s u ↦ dirichletKernel (N s) u)]
  simp [integral_dirichletKernel_Icc_zero_pi, div_pow]

/-! ## Part 2: Dirichlet Denominator, Grid Points, and 1D $L^1$ Bounds -/

/-- The reciprocal Dirichlet denominator $w(t) := (2 \sin(t / 2))^{-1}$. -/
def dirichletDenomInv (t : ℝ) : ℝ := (2 * Real.sin (t / 2))⁻¹

theorem dirichletDenomInv_def (t : ℝ) : dirichletDenomInv t = (2 * Real.sin (t / 2))⁻¹ := by rfl

theorem dirichletDenomInv_pos {t : ℝ} (h0 : 0 < t) (hpi : t ≤ Real.pi) :
    0 < dirichletDenomInv t := by
  rw [dirichletDenomInv_def]
  have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t / 2) (by linarith [Real.pi_pos])
  positivity

theorem dirichletDenomInv_anti {s t : ℝ} (h0 : 0 < s) (hst : s ≤ t) (hpi : t ≤ Real.pi) :
    dirichletDenomInv t ≤ dirichletDenomInv s := by
  rw [dirichletDenomInv_def, dirichletDenomInv_def]
  have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < s / 2) (by linarith [Real.pi_pos])
  have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith : t / 2 ≤ Real.pi / 2) (by linarith : s / 2 ≤ t / 2)
  exact inv_anti₀ (by positivity) (by linarith)

theorem dirichletDenomInv_le_three_div {t : ℝ} (h0 : 0 < t) (hpi : t ≤ Real.pi) :
    dirichletDenomInv t ≤ 3 / t := by
  rw [dirichletDenomInv_def]
  have hsin := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ t / 2) (by linarith : t / 2 ≤ Real.pi / 2)
  have h2sin : t / 3 ≤ 2 * Real.sin (t / 2) := by
    have hge1 : 1 ≤ 6 / Real.pi := (one_le_div Real.pi_pos).mpr (by linarith [Real.pi_le_four])
    have h1 : t / Real.pi ≤ Real.sin (t / 2) := by
      linarith [show (2 / Real.pi) * (t / 2) = t / Real.pi by ring]
    have h2 : t / 3 ≤ 2 * (t / Real.pi) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3), show 2 * (t / Real.pi) * 3 = t * (6 / Real.pi)
        by ring]; nlinarith
    linarith
  exact (inv_anti₀ (by positivity) h2sin).trans_eq (inv_div _ _)

/-- Half-period grid point $t_{N, k} := \frac{k \pi}{N + 1/2}$. -/
def gridPt (N k : ℕ) : ℝ := (k : ℝ) * (Real.pi / ((N : ℝ) + 1 / 2))

theorem gridPt_def (N k : ℕ) : gridPt N k = (k : ℝ) * (Real.pi / ((N : ℝ) + 1 / 2)) := by rfl

@[simp] theorem gridPt_zero (N : ℕ) : gridPt N 0 = 0 := by simp [gridPt]

theorem gridPt_succ (N k : ℕ) :
    gridPt N (k + 1) = gridPt N k + Real.pi / ((N : ℝ) + 1 / 2) := by
  rw [gridPt_def, gridPt_def]; push_cast; ring

theorem gridPt_mono (N : ℕ) {j k : ℕ} (h : j ≤ k) : gridPt N j ≤ gridPt N k := by
  rw [gridPt_def, gridPt_def]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem gridPt_lt_pi {N k : ℕ} (hk : k ≤ N) : gridPt N k < Real.pi := by
  rw [gridPt_def]; have hden : 0 < (N : ℝ) + 1 / 2 := by positivity
  have hk' : (k : ℝ) < (N : ℝ) + 1 / 2 := by linarith [show (k : ℝ) ≤ N from Nat.cast_le.mpr hk]
  exact (mul_lt_mul_of_pos_right hk' (div_pos Real.pi_pos hden)).trans_eq
    (mul_div_cancel₀ Real.pi hden.ne')

theorem gridPt_le_pi {N k : ℕ} (hk : k ≤ N) : gridPt N k ≤ Real.pi := (gridPt_lt_pi hk).le

/-- Initial-block $L^1$ bound for the Dirichlet kernel on $[0, t_{N, 2J+1}]$. -/
theorem integral_abs_dirichletKernel_initial_le (N J : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) (gridPt N (2 * J + 1)), |dirichletKernel N t| ≤
      2 * Real.pi * ((2 * J + 1 : ℕ) : ℝ) := by
  have hb0 : 0 ≤ gridPt N (2 * J + 1) := by rw [gridPt_def]; positivity
  calc ∫ t in Set.Icc (0 : ℝ) (gridPt N (2 * J + 1)), |dirichletKernel N t|
      ≤ ∫ _t in Set.Icc (0 : ℝ) (gridPt N (2 * J + 1)), ((N : ℝ) + 1) :=
        MeasureTheory.setIntegral_mono_on
          (continuous_abs.comp (continuous_dirichletKernel N)).continuousOn.integrableOn_Icc
          continuousOn_const.integrableOn_Icc measurableSet_Icc fun t _ ↦ abs_dirichletKernel_le N t
    _ = gridPt N (2 * J + 1) * ((N : ℝ) + 1) := by
        rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hb0), sub_zero, smul_eq_mul]
    _ ≤ 2 * Real.pi * ((2 * J + 1 : ℕ) : ℝ) := by
        rw [gridPt_def]; have hden : 0 < (N : ℝ) + 1 / 2 := by positivity
        have hratio : ((N : ℝ) + 1) / ((N : ℝ) + 1 / 2) ≤ 2 := by rw [div_le_iff₀ hden]; linarith
        rw [show ((2 * J + 1 : ℕ) : ℝ) * (Real.pi / ((N : ℝ) + 1 / 2)) * ((N : ℝ) + 1) =
          (Real.pi * ((2 * J + 1 : ℕ) : ℝ)) * (((N : ℝ) + 1) / ((N : ℝ) + 1 / 2)) by ring]
        nlinarith [show 0 ≤ Real.pi * ((2 * J + 1 : ℕ) : ℝ) by positivity]

/-- Tail-block $L^1$ bound for the Dirichlet kernel near $\pi$. -/
theorem integral_abs_dirichletKernel_tail_le (N : ℕ) (hN : 4 ≤ N) :
    ∫ t in Set.Icc (gridPt N (2 * ((N - 1) / 2) + 1)) Real.pi, |dirichletKernel N t| ≤
      2 * Real.pi / ((N : ℝ) + 1 / 2) := by
  set k : ℕ := 2 * ((N - 1) / 2) + 1
  have hNk : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ k + 1)
  have hden : 0 < (N : ℝ) + 1 / 2 := by positivity
  have ha_ge_half : Real.pi / 2 ≤ gridPt N k := by
    rw [gridPt_def, show (k : ℝ) * (Real.pi / ((N : ℝ) + 1 / 2)) =
      Real.pi * ((k : ℝ) / ((N : ℝ) + 1 / 2)) by ring]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have h1 : (1 / 2 : ℝ) ≤ (k : ℝ) / ((N : ℝ) + 1 / 2) := by rw [le_div_iff₀ hden]; linarith
    nlinarith [Real.pi_pos]
  have hbd : ∀ t ∈ Set.Icc (gridPt N k) Real.pi, |dirichletKernel N t| ≤ 1 := fun t ⟨ht1, ht2⟩ ↦ by
    have hsin_ge := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith : t / 2 ≤ Real.pi / 2) (by linarith : Real.pi / 4 ≤ t / 2)
    rw [Real.sin_pi_div_four] at hsin_ge
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [dirichletKernel_eq_sin_div N (by linarith), abs_div,
      abs_of_pos (by linarith : 0 < 2 * Real.sin (t / 2)), div_le_one (by linarith)]
    exact (Real.abs_sin_le_one _).trans (by linarith)
  calc ∫ t in Set.Icc (gridPt N k) Real.pi, |dirichletKernel N t|
      ≤ ∫ _t in Set.Icc (gridPt N k) Real.pi, (1 : ℝ) :=
        MeasureTheory.setIntegral_mono_on
          (continuous_abs.comp (continuous_dirichletKernel N)).continuousOn.integrableOn_Icc
          continuousOn_const.integrableOn_Icc measurableSet_Icc hbd
    _ = Real.pi - gridPt N k := by
        rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (gridPt_le_pi (by omega))), smul_eq_mul, mul_one]
    _ ≤ 2 * Real.pi / ((N : ℝ) + 1 / 2) := by
        rw [gridPt_def, show Real.pi - (k : ℝ) * (Real.pi / ((N : ℝ) + 1 / 2)) =
            ((N : ℝ) + 1 / 2 - (k : ℝ)) * (Real.pi / ((N : ℝ) + 1 / 2)) by field_simp [hden.ne'],
          show 2 * Real.pi / ((N : ℝ) + 1 / 2) = 2 * (Real.pi / ((N : ℝ) + 1 / 2)) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ## Part 3: Measure-Theoretic Helpers and Multidimensional Torus Folding -/

private theorem sum_powerset_insert {α : Type*} [DecidableEq α] {k : α} {S : Finset α}
    (hk : k ∉ S) (F : Finset α → ℝ) :
    ∑ β ∈ (insert k S).powerset, F β =
      (∑ β ∈ S.powerset, F β) + ∑ β ∈ S.powerset, F (insert k β) := by
  have hdisj : Disjoint S.powerset (S.powerset.image (insert k)) := by
    rw [Finset.disjoint_left]; intro β hβ1 hβ2
    rcases Finset.mem_image.mp hβ2 with ⟨γ, _, rfl⟩
    exact hk (Finset.mem_powerset.mp hβ1 (Finset.mem_insert_self k γ))
  have hinj : Set.InjOn (insert k) (S.powerset : Set (Finset α)) := by
    intro β₁ hβ₁ β₂ hβ₂ heq
    simpa [Finset.erase_insert (fun h ↦ hk (Finset.mem_powerset.mp hβ₁ h)),
      Finset.erase_insert (fun h ↦ hk (Finset.mem_powerset.mp hβ₂ h))] using
      congrArg (Finset.erase · k) heq
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]

private theorem integrableOn_set_of_bounded {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_fin : volume S < ⊤) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x ∈ S, |φ x| ≤ C) : IntegrableOn φ S := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin⟩
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hS_meas] with x hx; simpa [Real.norm_eq_abs] using hC x hx

private theorem integrableOn_pi_of_bounded {d : ℕ} {I : Fin d → Set ℝ}
    (hI_meas : ∀ s, MeasurableSet (I s)) (hI_fin : ∀ s, volume (I s) < ⊤)
    {φ : (Fin d → ℝ) → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x ∈ Set.univ.pi I, |φ x| ≤ C) : IntegrableOn φ (Set.univ.pi I) := by
  have hfin : volume (Set.univ.pi I) < ⊤ := by
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) (Set.univ.pi I) < ⊤
    rw [Measure.pi_pi]; exact ENNReal.prod_lt_top fun s _ ↦ hI_fin s
  have : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi I)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hI_meas)] with x hx
  simpa [Real.norm_eq_abs] using hC x hx

private theorem integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x by
      ext x; exact Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x by
      ext x; exact Finset.sum_insert ha, Finset.sum_insert ha, MeasureTheory.integral_add
      (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_univ_pi_split {d : ℕ} (i₀ : Fin d) (I : Fin d → Set ℝ)
    (hI_fin : ∀ s, volume (I s) < ⊤) {F : (Fin d → ℝ) → ℝ}
    (hF_int : IntegrableOn F (Set.univ.pi I)) :
    ∫ t in Set.univ.pi I, F t =
      ∫ y, (∫ u in I i₀, F ((MeasurableEquiv.piSplitAt i₀ (fun _ : Fin d ↦ ℝ)).symm (u, y)))
        ∂(Measure.pi fun j : {s // s ≠ i₀} ↦ (volume : Measure ℝ).restrict (I j.val)) := by
  let μ : Fin d → Measure ℝ := fun s ↦ (volume : Measure ℝ).restrict (I s)
  have : ∀ s, IsFiniteMeasure (μ s) := fun s ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact hI_fin s⟩
  let e := MeasurableEquiv.piSplitAt i₀ (fun _ : Fin d ↦ ℝ)
  have he : MeasurableEmbedding e := e.measurableEmbedding
  have hmp := TauCeti.measurePreserving_piSplitAt μ i₀
  have hrest := restrict_univ_pi_eq_measure_pi I
  have hprod : Integrable (fun p ↦ F (e.symm p))
      ((μ i₀).prod (Measure.pi fun j : {s // s ≠ i₀} ↦ μ j.val)) :=
    (hmp.integrable_comp_emb he (g := fun p ↦ F (e.symm p))).mp <| by
      convert (hrest ▸ hF_int : Integrable F (Measure.pi μ)) using 1
      ext t; exact congrArg F (e.symm_apply_apply t)
  rw [hrest, ← MeasureTheory.integral_prod_symm _ hprod]
  have hcomp := hmp.integral_comp he (fun p ↦ F (e.symm p))
  rwa [show (fun x ↦ F (e.symm (e x))) =
    F by ext t; exact congrArg F (e.symm_apply_apply t)] at hcomp

private theorem integral_univ_pi_replace_coord {d : ℕ} (i₀ : Fin d)
    (I : Fin d → Set ℝ) (K : Set ℝ)
    (hI_meas : ∀ s, MeasurableSet (I s)) (hI_fin : ∀ s, volume (I s) < ⊤) (hK_fin : volume K < ⊤)
    {F G : (Fin d → ℝ) → ℝ} (hF_int : IntegrableOn F (Set.univ.pi I))
    (hG_int : IntegrableOn G (Set.univ.pi (Function.update I i₀ K)))
    (h1d : ∀ t : Fin d → ℝ, (∀ s, s ≠ i₀ → t s ∈ I s) →
      ∫ u in I i₀, F (Function.update t i₀ u) = ∫ u in K, G (Function.update t i₀ u)) :
    ∫ t in Set.univ.pi I, F t = ∫ t in Set.univ.pi (Function.update I i₀ K), G t := by
  have hJ_fin : ∀ s, volume (Function.update I i₀ K s) < ⊤ := fun s ↦ by
    by_cases hs : s = i₀ <;> simp [hs, hK_fin, hI_fin]
  rw [integral_univ_pi_split i₀ I hI_fin hF_int,
    integral_univ_pi_split i₀ (Function.update I i₀ K) hJ_fin hG_int,
    show (fun j : {s // s ≠ i₀} ↦
          (volume : Measure ℝ).restrict (Function.update I i₀ K j.val)) =
      fun j : {s // s ≠ i₀} ↦ (volume : Measure ℝ).restrict (I j.val) by
      funext j; simp [j.property],
    ← restrict_univ_pi_eq_measure_pi (fun j : {s // s ≠ i₀} ↦ I j.val)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun j : {s // s ≠ i₀} ↦ hI_meas j.val)]
    with y hy
  let e := MeasurableEquiv.piSplitAt i₀ (fun _ : Fin d ↦ ℝ)
  let t : Fin d → ℝ := e.symm (0, y)
  have ht_mem : ∀ s, s ≠ i₀ → t s ∈ I s := fun s hs ↦ by
    have hts : t s = y ⟨s, hs⟩ := by
      dsimp only [t, e]
      exact MeasurableEquiv.piSplitAt_symm_apply_ne (α := fun _ : Fin d ↦ ℝ) i₀ (0, y) s hs
    rw [hts]
    exact hy ⟨s, hs⟩ trivial
  have hupd : ∀ u : ℝ, Function.update t i₀ u = e.symm (u, y) := fun u ↦ by
    dsimp only [t, e]
    exact MeasurableEquiv.update_piSplitAt_symm (α := fun _ : Fin d ↦ ℝ) i₀ (0, y) u
  simpa only [Function.update_self, hupd] using h1d t ht_mem

private theorem integral_Icc_two_pi_fold {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_per : ∀ u, ψ (u + 2 * Real.pi) = ψ u) {M : ℝ} (hM : ∀ u, |ψ u| ≤ M) (N : ℕ) (x₀ : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), ψ (x₀ + t) * dirichletKernel N t =
      ∫ t in Set.Icc (0 : ℝ) Real.pi, (ψ (x₀ + t) + ψ (x₀ - t)) * dirichletKernel N t := by
  have hM0 : 0 ≤ M := (abs_nonneg (ψ 0)).trans (hM 0)
  have hint : ∀ (a b : ℝ) (s : ℝ → ℝ), Measurable s →
      IntegrableOn (fun t ↦ ψ (s t) * dirichletKernel N t) (Set.Icc a b) := fun a b s hs ↦
    integrableOn_set_of_bounded (S := Set.Icc a b) measurableSet_Icc
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      ((hψ_meas.comp hs).mul (continuous_dirichletKernel N).measurable) (C := M * ((N : ℝ) + 1))
      fun t _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hM _) (abs_dirichletKernel_le N t) (abs_nonneg _) hM0
  have hsplit :
      ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), ψ (x₀ + t) * dirichletKernel N t =
        (∫ t in Set.Icc (0 : ℝ) Real.pi, ψ (x₀ + t) * dirichletKernel N t) +
          ∫ t in Set.Icc Real.pi (2 * Real.pi), ψ (x₀ + t) * dirichletKernel N t := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr
        (hint 0 Real.pi (fun t ↦ x₀ + t) (measurable_const.add measurable_id)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
        (hint Real.pi (2 * Real.pi) (fun t ↦ x₀ + t) (measurable_const.add measurable_id)))).symm
  have hsecond :
      ∫ t in Set.Icc Real.pi (2 * Real.pi), ψ (x₀ + t) * dirichletKernel N t =
        ∫ u in Set.Icc (0 : ℝ) Real.pi, ψ (x₀ - u) * dirichletKernel N u := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ ψ (x₀ + t) * dirichletKernel N t) (2 * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show x₀ + (2 * Real.pi - u) = (x₀ - u) + 2 * Real.pi by ring, hψ_per,
        dirichletKernel_two_pi_sub]
  rw [hsplit, hsecond, ← MeasureTheory.integral_add
    (hint 0 Real.pi (fun t ↦ x₀ + t) (measurable_const.add measurable_id))
    (hint 0 Real.pi (fun t ↦ x₀ - t) (measurable_const.sub measurable_id))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring

private def signShift {d : ℕ} (α : Finset (Fin d)) (x t : Fin d → ℝ) : Fin d → ℝ :=
  fun s ↦ if s ∈ α then x s - t s else x s + t s

/-- Multidimensional torus folding: expresses the integral of $f(x + t) \prod_s D_{N_s}(t_s)$
over $T^d = [0, 2\pi]^d$ as the sum of $2^d$ orthant integrals over $[0, \pi]^d$. -/
theorem integral_torusCube_eq_sum_orthants {d : ℕ} (N : Fin d → ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hf_per : IsCoordPeriodic f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : Fin d → ℝ) :
    ∫ t in torusCube d, f (x + t) * ∏ s : Fin d, dirichletKernel (N s) (t s) =
      ∑ ε : Fin d → Bool,
        ∫ t in piCube d, f (orthantShift x t ε) * ∏ s : Fin d, dirichletKernel (N s) (t s) := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hDbd : ∀ t : Fin d → ℝ, |∏ s : Fin d, dirichletKernel (N s) (t s)| ≤
      ∏ s : Fin d, ((N s : ℝ) + 1) := fun t ↦ by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ abs_dirichletKernel_le (N s) (t s)
  have hDmeas : Measurable (fun t : Fin d → ℝ ↦ ∏ s : Fin d, dirichletKernel (N s) (t s)) :=
    Finset.measurable_prod _ fun s _ ↦
      (continuous_dirichletKernel (N s)).measurable.comp (measurable_pi_apply s)
  have hshift_meas : ∀ α : Finset (Fin d), Measurable (fun t : Fin d → ℝ ↦ signShift α x t) :=
    fun α ↦ measurable_pi_iff.mpr fun s ↦ by
      by_cases hs : s ∈ α
      · simp only [signShift, hs, ↓reduceIte]
        exact (measurable_const.sub (measurable_pi_apply s) :
          Measurable fun t : Fin d → ℝ ↦ x s - t s)
      · simp only [signShift, hs, ↓reduceIte]
        exact (measurable_const.add (measurable_pi_apply s) :
          Measurable fun t : Fin d → ℝ ↦ x s + t s)
  let I_fold : Finset (Fin d) → Fin d → Set ℝ := fun S s ↦
    if s ∈ S then Set.Icc (0 : ℝ) Real.pi else Set.Icc (0 : ℝ) (2 * Real.pi)
  have hIfold_meas : ∀ S s, MeasurableSet (I_fold S s) := fun S s ↦ by
    dsimp only [I_fold]; split_ifs <;> exact measurableSet_Icc
  have hIfold_fin : ∀ S s, volume (I_fold S s) < ⊤ := fun S s ↦ by
    dsimp only [I_fold]; split_ifs <;> rw [Real.volume_Icc] <;> exact ENNReal.ofReal_lt_top
  have hfold_int : ∀ S : Finset (Fin d), IntegrableOn (fun t : Fin d → ℝ ↦
      (∑ α ∈ S.powerset, f (signShift α x t)) * ∏ s : Fin d, dirichletKernel (N s) (t s))
      (Set.univ.pi (I_fold S)) := fun S ↦
    integrableOn_pi_of_bounded (hIfold_meas S) (hIfold_fin S)
      ((Finset.measurable_sum _ fun α _ ↦ hf_meas.comp (hshift_meas α)).mul hDmeas)
      (C := (S.powerset.card : ℝ) * M * ∏ s : Fin d, ((N s : ℝ) + 1)) fun t _ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun _ _ ↦ hM _).trans (by simp)) (hDbd t) (abs_nonneg _)
            (by positivity)
  have hfold_step : ∀ S : Finset (Fin d),
      ∫ t in torusCube d, f (x + t) * ∏ s : Fin d, dirichletKernel (N s) (t s) =
        ∫ t in Set.univ.pi (I_fold S),
          (∑ α ∈ S.powerset, f (signShift α x t)) * ∏ s : Fin d, dirichletKernel (N s) (t s) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      rw [show Set.univ.pi (I_fold ∅) = torusCube d by
        rw [torusCube_def]; congr 1; ext s; simp [I_fold, torusInterval_def], torusCube_def]
      refine MeasureTheory.setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ by rw [torusInterval_def]; exact measurableSet_Icc)
        fun t _ ↦ by simp [show signShift (∅ : Finset (Fin d)) x t =
          x + t by ext s; simp [signShift]]
    | @insert i₀ S hi₀ ih =>
      rw [ih]
      have hI_upd : I_fold (insert i₀ S) =
          Function.update (I_fold S) i₀ (Set.Icc (0 : ℝ) Real.pi) := by
        ext s; by_cases hs : s = i₀ <;> simp [I_fold, hs]
      rw [hI_upd]
      refine integral_univ_pi_replace_coord i₀ (I_fold S) (Set.Icc (0 : ℝ) Real.pi)
        (hIfold_meas S) (hIfold_fin S) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        (hfold_int S) (by rw [← hI_upd]; exact hfold_int (insert i₀ S)) fun t _ ↦ ?_
      rw [show I_fold S i₀ = Set.Icc (0 : ℝ) (2 * Real.pi) by simp [I_fold, hi₀]]
      let C_D : ℝ := ∏ s ∈ Finset.univ.erase i₀, dirichletKernel (N s) (t s)
      have hD_upd : ∀ u : ℝ, ∏ s : Fin d, dirichletKernel (N s) (Function.update t i₀ u s) =
          C_D * dirichletKernel (N i₀) u := fun u ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self,
          mul_comm]
        congr 1; exact Finset.prod_congr rfl fun s hs ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
      let ψ : ℝ → ℝ := fun z ↦ ∑ α ∈ S.powerset, f (Function.update (signShift α x t) i₀ z)
      have hψ_meas : Measurable ψ :=
        Finset.measurable_sum _ fun α _ ↦ hf_meas.comp <| measurable_pi_iff.mpr fun s ↦ by
          by_cases hs : s = i₀
          · subst hs; simp only [Function.update_self]; exact measurable_id
          · simp only [Function.update_of_ne hs]; exact measurable_const
      have hψ_per : ∀ u, ψ (u + 2 * Real.pi) = ψ u := fun u ↦ Finset.sum_congr rfl fun α _ ↦ by
        simpa [Function.update_idem] using
          (isCoordPeriodic_def f).mp hf_per i₀ (Function.update (signShift α x t) i₀ u)
      have hψ_bd : ∀ u, |ψ u| ≤ (S.powerset.card : ℝ) * M := fun u ↦
        (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ hM _).trans (by simp)
      have hsum_pos : ∀ u : ℝ,
          ∑ α ∈ S.powerset, f (signShift α x (Function.update t i₀ u)) = ψ (x i₀ + u) := fun u ↦
        Finset.sum_congr rfl fun α hα ↦ by
          have hi0α : i₀ ∉ α := fun h ↦ hi₀ (Finset.mem_powerset.mp hα h)
          congr 1; ext s; by_cases hs : s = i₀
          · subst hs; simp [signShift, hi0α]
          · simp [signShift, Function.update_of_ne hs]
      have hsum_neg : ∀ u : ℝ,
          ∑ α ∈ S.powerset, f (signShift (insert i₀ α) x (Function.update t i₀ u)) =
            ψ (x i₀ - u) := fun u ↦ Finset.sum_congr rfl fun α _ ↦ by
        congr 1; ext s; by_cases hs : s = i₀
        · subst hs; simp [signShift]
        · simp [signShift, hs]
      have hL : ∀ u, (∑ α ∈ S.powerset, f (signShift α x (Function.update t i₀ u))) *
          (∏ s : Fin d, dirichletKernel (N s) (Function.update t i₀ u s)) =
          C_D * (ψ (x i₀ + u) * dirichletKernel (N i₀) u) := fun u ↦ by
        rw [hD_upd u, hsum_pos u]; ring
      have hR : ∀ u, (∑ α ∈ (insert i₀ S).powerset, f (signShift α x (Function.update t i₀ u))) *
          (∏ s : Fin d, dirichletKernel (N s) (Function.update t i₀ u s)) =
          C_D * ((ψ (x i₀ + u) + ψ (x i₀ - u)) * dirichletKernel (N i₀) u) := fun u ↦ by
        rw [hD_upd u, sum_powerset_insert hi₀, hsum_pos u, hsum_neg u]; ring
      simp_rw [hL, hR, MeasureTheory.integral_const_mul]
      rw [integral_Icc_two_pi_fold hψ_meas hψ_per hψ_bd (N i₀) (x i₀)]
  rw [hfold_step Finset.univ, show Set.univ.pi (I_fold Finset.univ) = piCube d by
    rw [piCube_def]; congr 1; ext s; simp [I_fold]]
  simp_rw [Finset.sum_mul]; rw [integral_finset_sum_aux]
  · refine Finset.sum_equiv
      { toFun := fun α s ↦ !decide (s ∈ α)
        invFun := fun ε ↦ Finset.univ.filter fun s ↦ ε s = false
        left_inv := fun α ↦ by ext s; simp
        right_inv := fun ε ↦ by ext s; cases h : ε s <;> simp [h] }
      (fun _ ↦ by simp) fun α _ ↦ ?_
    refine MeasureTheory.setIntegral_congr_fun
      (by rw [piCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ ?_
    congr 2; ext s; by_cases hs : s ∈ α <;> simp [signShift, orthantShift, hs]
  · intro α _; rw [piCube_def]
    exact integrableOn_pi_of_bounded (fun _ ↦ measurableSet_Icc)
      (fun _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      ((hf_meas.comp (hshift_meas α)).mul hDmeas)
      (C := M * ∏ s : Fin d, ((N s : ℝ) + 1)) fun t _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hM _) (hDbd t) (abs_nonneg _) hM0

/-! ## Part 4: Discrete Product Rule and Multi-D Half-Period Pairing Bound -/

/-- Discrete product rule for multidimensional mixed differences of $g(t) \prod_{s \in S} w_s(t_s)$.
-/
theorem mixedDiff_mul_prod {d : ℕ} (g : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ → ℝ)
    (S : Finset (Fin d)) (a b x : Fin d → ℝ) :
    mixedDiff (fun t ↦ g t * ∏ s ∈ S, w s (t s)) S a b x =
      ∑ α ∈ S.powerset,
        mixedDiff g α a b (cornerPoint (S \ α) ∅ a b x) *
          (∏ s ∈ α, w s (b s)) * (∏ s ∈ S \ α, (w s (b s) - w s (a s))) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [mixedDiff_empty, cornerPoint_empty]
  | @insert k S hk ih =>
    have hfun : (fun t ↦ g t * ∏ s ∈ insert k S, w s (t s)) =
        fun t ↦ w k (t k) * (g t * ∏ s ∈ S, w s (t s)) := by
      ext t; rw [Finset.prod_insert hk]; ring
    have hconst_mul : ∀ c : ℝ,
        mixedDiff (fun t ↦ w k (t k) * (g t * ∏ s ∈ S, w s (t s))) S a b
            (Function.update x k c) =
          w k c * mixedDiff (fun t ↦ g t * ∏ s ∈ S, w s (t s)) S a b
            (Function.update x k c) := fun c ↦ by
      rw [mixedDiff_def, mixedDiff_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [cornerPoint_apply_of_notMem hk, Function.update_self]; ring
    rw [hfun, mixedDiff_insert _ hk a b x, hconst_mul (b k), hconst_mul (a k),
      show ∀ u v : ℝ, w k (b k) * u - w k (a k) * v =
        (w k (b k) - w k (a k)) * v + w k (b k) * (u - v) from fun _ _ ↦ by ring,
      ih (Function.update x k (a k)), ih (Function.update x k (b k)),
      sum_powerset_insert hk, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hkα : k ∉ α := fun h ↦ hk (Finset.mem_powerset.mp hα h)
      have hsdiff : insert k S \ α = insert k (S \ α) := by
        ext i; by_cases hik : i = k <;> simp [hik, hkα]
      have hcp : cornerPoint (S \ α) ∅ a b (Function.update x k (a k)) =
          cornerPoint (insert k S \ α) ∅ a b x := by
        rw [hsdiff]; ext i; by_cases hik : i = k
        · rw [hik]; simp [hk]
        · by_cases hi : i ∈ S \ α <;> simp [hik, hi]
      rw [hcp, hsdiff, Finset.prod_insert (by simp [hk])]; ring
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hkα : k ∉ α := fun h ↦ hk (Finset.mem_powerset.mp hα h)
      have hsdiff : insert k S \ insert k α = S \ α := by
        ext i; by_cases hik : i = k <;> simp [hik, hk]
      have hcp_upd : ∀ c : ℝ, cornerPoint (S \ α) ∅ a b (Function.update x k c) =
          Function.update (cornerPoint (S \ α) ∅ a b x) k c := fun c ↦ by
        ext i; by_cases hik : i = k
        · rw [hik]; simp [hk]
        · by_cases hi : i ∈ S \ α <;> simp [hik, hi]
      rw [hcp_upd (b k), hcp_upd (a k), hsdiff, Finset.prod_insert hkα,
        mixedDiff_insert g hkα a b (cornerPoint (S \ α) ∅ a b x)]; ring

private theorem measurable_dirichletDenomInv : Measurable dirichletDenomInv :=
  ((Real.continuous_sin.measurable.comp (measurable_id.div_const 2)).const_mul 2).inv

private theorem integral_dirichletKernel_paired_oneD {N lo hi : ℕ} (hN : 1 ≤ N)
    (hlo_hi : lo ≤ hi) (hhi : 2 * hi + 1 ≤ N)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {B : ℝ}
    (hψ_bd : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, |ψ t| ≤ B) :
    ∫ t in Set.Icc (gridPt N (2 * lo + 1)) (gridPt N (2 * hi + 1)),
        ψ t * dirichletKernel N t =
      ∫ u in Set.Ioo (0 : ℝ) (Real.pi / ((N : ℝ) + 1 / 2)),
        Real.sin (((N : ℝ) + 1 / 2) * u) *
          ∑ r ∈ Finset.range (hi - lo),
            (ψ (gridPt N (2 * (lo + r) + 2) + u) *
                dirichletDenomInv (gridPt N (2 * (lo + r) + 2) + u) -
              ψ (gridPt N (2 * (lo + r) + 1) + u) *
                dirichletDenomInv (gridPt N (2 * (lo + r) + 1) + u)) := by
  set h : ℝ := Real.pi / ((N : ℝ) + 1 / 2)
  have hh_pos : 0 < h := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg (ψ 0)).trans (hψ_bd 0 ⟨le_rfl, Real.pi_pos.le⟩)
  let q : ℕ → ℝ → ℝ := fun k u ↦ ψ (gridPt N k + u) * dirichletDenomInv (gridPt N k + u)
  change _ = ∫ u in Set.Ioo (0 : ℝ) h, Real.sin (((N : ℝ) + 1 / 2) * u) *
    ∑ r ∈ Finset.range (hi - lo), (q (2 * (lo + r) + 2) u - q (2 * (lo + r) + 1) u)
  have hint_blk : ∀ a b : ℕ, a ≤ b → b ≤ N →
      IntervalIntegrable (fun t ↦ ψ t * dirichletKernel N t) volume (gridPt N a) (gridPt N b) :=
    fun a b hab hbN ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_mono N hab)).mpr <|
      integrableOn_set_of_bounded measurableSet_Icc
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        (hψ_meas.mul (continuous_dirichletKernel N).measurable) (C := B * ((N : ℝ) + 1))
        fun t ⟨ht1, ht2⟩ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hψ_bd t ⟨(by rw [gridPt_def]; positivity : (0 : ℝ) ≤ gridPt N a).trans
            ht1, ht2.trans (gridPt_le_pi hbN)⟩) (abs_dirichletKernel_le N t) (abs_nonneg _) hB0
  have hcell_int : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N →
      IntegrableOn (fun u ↦ Real.sin (((N : ℝ) + 1 / 2) * u) * q j u) (Set.Ioo (0 : ℝ) h) :=
    fun j hj1 hjN ↦ integrableOn_set_of_bounded measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)).mul
        ((hψ_meas.comp (measurable_const.add measurable_id)).mul
          (measurable_dirichletDenomInv.comp (measurable_const.add measurable_id))))
      (C := B * dirichletDenomInv (gridPt N 1)) fun u ⟨hu0, huh⟩ ↦ by
        have h1_pos : 0 < gridPt N 1 := by rw [gridPt_def]; positivity
        have ht_lt : gridPt N j + u < Real.pi :=
          (by linarith [gridPt_succ N j] : gridPt N j + u < gridPt N (j + 1)).trans_le
            (gridPt_le_pi hjN)
        have hw_pos := dirichletDenomInv_pos (by linarith [gridPt_mono N hj1]) ht_lt.le
        dsimp only [q]; rw [abs_mul, abs_mul, abs_of_pos hw_pos]
        simpa [one_mul] using mul_le_mul (Real.abs_sin_le_one _)
          (mul_le_mul (hψ_bd _ ⟨by linarith [gridPt_mono N hj1], ht_lt.le⟩)
            (dirichletDenomInv_anti h1_pos ((gridPt_mono N hj1).trans (by linarith)) ht_lt.le)
            hw_pos.le hB0) (by positivity) zero_le_one
  have hcell : ∀ k : ℕ, k + 1 ≤ N → 1 ≤ k →
      ∫ t in Set.Icc (gridPt N k) (gridPt N (k + 1)), ψ t * dirichletKernel N t =
        (-1 : ℝ) ^ k * ∫ u in Set.Ioo (0 : ℝ) h, Real.sin (((N : ℝ) + 1 / 2) * u) * q k u := by
    intro k hkN hk1
    have hshift : ∫ t in Set.Ioc (gridPt N k) (gridPt N (k + 1)), ψ t * dirichletKernel N t =
        ∫ u in Set.Ioc (0 : ℝ) h, ψ (gridPt N k + u) * dirichletKernel N (gridPt N k + u) := by
      have := intervalIntegral.integral_comp_add_left
        (fun t ↦ ψ t * dirichletKernel N t) (gridPt N k) (a := (0 : ℝ)) (b := h)
      rw [add_zero, ← gridPt_succ] at this
      rw [← intervalIntegral.integral_of_le (gridPt_mono N (Nat.le_succ k)),
        ← intervalIntegral.integral_of_le hh_pos.le]; exact this.symm
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, hshift,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, huh⟩ ↦ ?_
    have hpos_t : 0 < gridPt N k + u :=
      add_pos (by rw [gridPt_def]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hh_pos) hu0
    have hlt_pi : gridPt N k + u < Real.pi :=
      (by linarith [gridPt_succ N k] : gridPt N k + u < gridPt N (k +
        1)).trans_le (gridPt_le_pi hkN)
    dsimp only [q]
    rw [dirichletKernel_eq_sin_div N
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne',
      div_eq_mul_inv, ← dirichletDenomInv_def,
      show ((N : ℝ) + 1 / 2) * (gridPt N k + u) = ((N : ℝ) + 1 / 2) * u + (k : ℝ) * Real.pi by
        rw [gridPt_def]; have hden : (N : ℝ) + 1 / 2 ≠ 0 := by positivity
        field_simp [hden]; ring, Real.sin_add_nat_mul_pi]; ring
  have hsplit_Icc : ∀ a b c : ℕ, a ≤ b → b ≤ c → c ≤ N →
      ∫ t in Set.Icc (gridPt N a) (gridPt N c), ψ t * dirichletKernel N t =
        (∫ t in Set.Icc (gridPt N a) (gridPt N b), ψ t * dirichletKernel N t) +
          ∫ t in Set.Icc (gridPt N b) (gridPt N c), ψ t * dirichletKernel N t :=
    fun a b c hab hbc hcN ↦ by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (gridPt_mono N (hab.trans hbc)),
        ← intervalIntegral.integral_of_le (gridPt_mono N hab),
        ← intervalIntegral.integral_of_le (gridPt_mono N hbc)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_blk a b hab (hbc.trans hcN)) (hint_blk b c hbc hcN)).symm
  have hblock : ∀ k : ℕ, 2 * k + 3 ≤ N →
      ∫ t in Set.Icc (gridPt N (2 * k + 1)) (gridPt N (2 * k + 3)), ψ t * dirichletKernel N t =
        ∫ u in Set.Ioo (0 : ℝ) h,
          Real.sin (((N : ℝ) + 1 / 2) * u) * (q (2 * k + 2) u - q (2 * k + 1) u) := fun k hkN ↦ by
    rw [hsplit_Icc (2 * k + 1) (2 * k + 2) (2 * k + 3) (by omega) (by omega) hkN,
      hcell (2 * k + 1) (by omega) (by omega), hcell (2 * k + 2) (by omega) (by omega),
      show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
      show (-1 : ℝ) ^ (2 * k + 2) = 1 by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num,
      neg_one_mul, one_mul, neg_add_eq_sub,
      ← MeasureTheory.integral_sub (hcell_int (2 * k + 2) (by omega) (by omega))
        (hcell_int (2 * k + 1) (by omega) (by omega))]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, hi = lo + m := ⟨hi - lo, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    have hterm : ∀ r : ℕ, 2 * (lo + r) + 3 ≤ N →
        IntegrableOn (fun u ↦ Real.sin (((N : ℝ) + 1 / 2) * u) *
          (q (2 * (lo + r) + 2) u - q (2 * (lo + r) + 1) u)) (Set.Ioo (0 : ℝ) h) := fun r hrN ↦ by
      convert (hcell_int (2 * (lo + r) + 2) (by omega) (by omega)).sub
        (hcell_int (2 * (lo + r) + 1) (by omega) (by omega)) using 1
      ext u; dsimp only [Pi.sub_apply]; ring
    have hsum : IntegrableOn (fun u ↦ Real.sin (((N : ℝ) + 1 / 2) * u) *
        ∑ r ∈ Finset.range m, (q (2 * (lo + r) + 2) u - q (2 * (lo + r) + 1) u))
        (Set.Ioo (0 : ℝ) h) := by
      simp_rw [Finset.mul_sum]
      exact integrable_finset_sum_aux (Finset.range m) fun r hr ↦
        hterm r (by have := Finset.mem_range.mp hr; omega)
    rw [show 2 * (lo + (m + 1)) + 1 = 2 * (lo + m) + 3 by omega,
      hsplit_Icc (2 * lo + 1) (2 * (lo + m) + 1) (2 * (lo + m) + 3) (by omega) (by omega)
        (by omega), ih (by omega) (by omega), hblock (lo + m) (by omega),
      ← MeasureTheory.integral_add hsum (hterm m (by omega))]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      rw [Finset.sum_range_succ]; ring

private theorem sum_abs_dirichletDenomInv_sub_le {N lo hi : ℕ} (hlo_hi : lo ≤ hi)
    (hhi : 2 * hi + 1 ≤ N) {u : ℝ} (hu0 : 0 < u) (huh : u < Real.pi / ((N : ℝ) + 1 / 2)) :
    ∑ r ∈ Finset.range (hi - lo),
        |dirichletDenomInv (gridPt N (2 * (lo + r) + 2) + u) -
          dirichletDenomInv (gridPt N (2 * (lo + r) + 1) + u)| ≤
      (3 / (Real.pi / ((N : ℝ) + 1 / 2))) * (1 / ((2 * lo + 1 : ℕ) : ℝ)) := by
  have hh_pos : 0 < Real.pi / ((N : ℝ) + 1 / 2) := by positivity
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, hi = lo + m := ⟨hi - lo, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have htele : ∀ n : ℕ, 2 * (lo + n) + 1 ≤ N →
      ∑ r ∈ Finset.range n,
          |dirichletDenomInv (gridPt N (2 * (lo + r) + 2) + u) -
            dirichletDenomInv (gridPt N (2 * (lo + r) + 1) + u)| ≤
        dirichletDenomInv (gridPt N (2 * lo + 1)) -
          dirichletDenomInv (gridPt N (2 * (lo + n) + 1)) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hnN; rw [Finset.sum_range_succ]
      have ha_pos : 0 < gridPt N (2 * (lo + n) + 1) := by
        rw [gridPt_def]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hh_pos
      have hb_lt : gridPt N (2 * (lo + n) + 2) + u < gridPt N (2 * (lo + (n + 1)) + 1) := by
        rw [show 2 * (lo + (n + 1)) + 1 = (2 * (lo + n) + 2) + 1 by omega,
          gridPt_succ N (2 * (lo + n) + 2)]
        linarith
      have hc_le : gridPt N (2 * (lo + (n + 1)) + 1) ≤ Real.pi := gridPt_le_pi hnN
      have hab : gridPt N (2 * (lo + n) + 1) + u ≤ gridPt N (2 * (lo + n) + 2) + u := by
        linarith [gridPt_mono N (by omega : 2 * (lo + n) + 1 ≤ 2 * (lo + n) + 2)]
      have hw1 := dirichletDenomInv_anti (by linarith) hab (hb_lt.le.trans hc_le)
      have hw2 := dirichletDenomInv_anti ha_pos (by linarith) (hab.trans (hb_lt.le.trans hc_le))
      have hw3 := dirichletDenomInv_anti (by linarith) hb_lt.le hc_le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hw1)]; linarith [ih (by omega)]
  have h1 := htele m hhi
  have hpos_end := dirichletDenomInv_pos
    (by rw [gridPt_def]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hh_pos) (gridPt_le_pi hhi)
  have hle_start := dirichletDenomInv_le_three_div
    (by rw [gridPt_def]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hh_pos)
    (gridPt_le_pi (k := 2 * lo + 1) (by omega))
  have hrew : 3 / gridPt N (2 * lo + 1) =
      (3 / (Real.pi / ((N : ℝ) + 1 / 2))) * (1 / ((2 * lo + 1 : ℕ) : ℝ)) := by
    rw [gridPt_def]; have h2lo : ((2 * lo + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hh_pos.ne', h2lo]
  linarith

private theorem sum_boxIndexFinset_prod {d : ℕ} (β : Finset (Fin d)) (m : Fin d → ℕ)
    (F : Fin d → ℕ → ℝ) :
    ∑ k ∈ boxIndexFinset β m, ∏ s ∈ β, F s (k s) = ∏ s ∈ β, ∑ r ∈ Finset.range (m s), F s r := by
  let R : Fin d → Finset ℕ := fun s ↦ if s ∈ β then Finset.range (m s) else {0}
  let G : Fin d → ℕ → ℝ := fun s r ↦ if s ∈ β then F s r else 1
  have hpi : Fintype.piFinset R = boxIndexFinset β m := by
    ext k; simp only [Fintype.mem_piFinset, mem_boxIndexFinset_iff, R]
    exact ⟨fun h ↦ ⟨fun j hj ↦ by simpa [hj] using h j, fun j hj ↦ by simpa [hj] using h j⟩,
      fun ⟨h1, h2⟩ j ↦ by by_cases hj : j ∈ β <;> simp [hj, h1, h2]⟩
  have hL : ∏ s : Fin d, ∑ r ∈ R s, G s r = ∏ s ∈ β, ∑ r ∈ Finset.range (m s), F s r := by
    rw [← Finset.prod_subset (Finset.subset_univ β)]
    · exact Finset.prod_congr rfl fun s hs ↦ by simp [R, G, hs]
    · intro s _ hs; simp [R, G, hs]
  have hR : ∑ k ∈ Fintype.piFinset R, ∏ s : Fin d, G s (k s) =
      ∑ k ∈ boxIndexFinset β m, ∏ s ∈ β, F s (k s) := by
    rw [hpi]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.prod_subset (Finset.subset_univ β)]
    · exact Finset.prod_congr rfl fun s hs ↦ by simp [G, hs]
    · intro s _ hs; simp [G, hs]
  rw [← hR, ← hL, Finset.prod_univ_sum]

private theorem sum_boxIndexFinset_split {d : ℕ} {S α : Finset (Fin d)} (hα : α ⊆ S)
    (m : Fin d → ℕ) (Φ : (Fin d → ℕ) → ℝ) :
    ∑ k ∈ boxIndexFinset S m, Φ k =
      ∑ kβ ∈ boxIndexFinset (S \ α) m, ∑ kα ∈ boxIndexFinset α m, Φ (kα + kβ) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun k _ ↦ (fun s ↦ if s ∈ S \ α then k s else 0,
      fun s ↦ if s ∈ α then k s else 0)) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_product, mem_boxIndexFinset_iff, mem_boxIndexFinset_iff]
    rw [mem_boxIndexFinset_iff] at hk
    exact ⟨⟨fun j hj ↦ by simp [hj, hk.1 j (Finset.sdiff_subset hj)], fun j hj ↦ by simp [hj]⟩,
      ⟨fun j hj ↦ by simp [hj, hk.1 j (hα hj)], fun j hj ↦ by simp [hj]⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_boxIndexFinset_iff] at hk₁ hk₂; ext s
    by_cases hsS : s ∈ S
    · by_cases hsα : s ∈ α
      · simpa [hsα] using congrFun (congrArg Prod.snd heq) s
      · simpa [Finset.mem_sdiff.mpr ⟨hsS, hsα⟩] using congrFun (congrArg Prod.fst heq) s
    · rw [hk₁.2 s hsS, hk₂.2 s hsS]
  · intro p hp; rw [Finset.mem_product, mem_boxIndexFinset_iff, mem_boxIndexFinset_iff] at hp
    refine ⟨p.2 + p.1, ?_, ?_⟩
    · rw [mem_boxIndexFinset_iff]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ by
        simp [Pi.add_apply, hp.1.2 j (fun h ↦ hj (Finset.sdiff_subset h)),
          hp.2.2 j (fun h ↦ hj (hα h))]⟩
      by_cases hjα : j ∈ α
      · simp [Pi.add_apply, hp.1.2 j (by simp [hjα]), hp.2.1 j hjα]
      · simp [Pi.add_apply, hp.2.2 j hjα, hp.1.1 j (Finset.mem_sdiff.mpr ⟨hj, hjα⟩)]
    · ext s
      · by_cases hsβ : s ∈ S \ α
        · simp [hsβ, hp.2.2 s (Finset.mem_sdiff.mp hsβ).2]
        · simp [hsβ, hp.1.2 s hsβ]
      · by_cases hsα : s ∈ α
        · simp [hsα, hp.1.2 s (by simp [hsα])]
        · simp [hsα, hp.2.2 s hsα]
  · intro k hk; rw [mem_boxIndexFinset_iff] at hk; congr 1; ext s
    by_cases hsS : s ∈ S
    · by_cases hsα : s ∈ α <;> simp [Pi.add_apply, hsα, hsS]
    · simp [Pi.add_apply, show s ∉ α from fun h ↦ hsS (hα h), hsS, hk.2 s hsS]

private theorem sum_boxIndexFinset_insert {d : ℕ} {i₀ : Fin d} {T : Finset (Fin d)} (hi₀ : i₀ ∉ T)
    (m : Fin d → ℕ) (Φ : (Fin d → ℕ) → ℝ) :
    ∑ k' ∈ boxIndexFinset (insert i₀ T) m, Φ k' =
      ∑ r ∈ Finset.range (m i₀), ∑ k ∈ boxIndexFinset T m, Φ (Function.update k i₀ r) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun k' _ ↦ (k' i₀, Function.update k' i₀ 0)) ?_ ?_ ?_ ?_
  · intro k' hk'; rw [Finset.mem_product, Finset.mem_range, mem_boxIndexFinset_iff]
    rw [mem_boxIndexFinset_iff] at hk'; dsimp only
    refine ⟨hk'.1 i₀ (Finset.mem_insert_self i₀ T), fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [Function.update_of_ne (show j ≠ i₀ from fun e ↦ hi₀ (e ▸ hj))]
      exact hk'.1 j (Finset.mem_insert_of_mem hj)
    · by_cases hji : j = i₀
      · rw [hji, Function.update_self]
      · rw [Function.update_of_ne hji]; exact hk'.2 j (by simp [hji, hj])
  · intro k₁ _ k₂ _ heq; ext s; by_cases hs : s = i₀
    · rw [hs]; exact congrArg Prod.fst heq
    · simpa [Function.update_of_ne hs] using congrFun (congrArg Prod.snd heq) s
  · rintro ⟨r, k⟩ hp; rw [Finset.mem_product, Finset.mem_range, mem_boxIndexFinset_iff] at hp
    dsimp only at hp; refine ⟨Function.update k i₀ r, ?_, ?_⟩
    · rw [mem_boxIndexFinset_iff]; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjT
        · simpa using hp.1
        · rw [Function.update_of_ne (show j ≠ i₀ from fun e ↦ hi₀ (e ▸ hjT))]; exact hp.2.1 j hjT
      · rw [Function.update_of_ne (show j ≠ i₀ from fun e ↦ hj (e ▸ Finset.mem_insert_self i₀ T))]
        exact hp.2.2 j (fun h ↦ hj (Finset.mem_insert_of_mem h))
    · exact Prod.ext (by simp) (by ext s; by_cases hs : s = i₀ <;> simp [hs, hp.2.2 i₀ hi₀])
  · intro k' _; congr 1; ext s; by_cases hs : s = i₀ <;> simp [hs]

private theorem mixedDiff_congr_ab {d : ℕ} (f : (Fin d → ℝ) → ℝ) {T : Finset (Fin d)}
    {a₁ b₁ a₂ b₂ y : Fin d → ℝ} (ha : ∀ s ∈ T, a₁ s = a₂ s) (hb : ∀ s ∈ T, b₁ s = b₂ s) :
    mixedDiff f T a₁ b₁ y = mixedDiff f T a₂ b₂ y := by
  rw [mixedDiff_def, mixedDiff_def]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hcp : cornerPoint T β a₁ b₁ y = cornerPoint T β a₂ b₂ y := by
    ext s; by_cases hsT : s ∈ T
    · by_cases hsβ : s ∈ β <;> simp [hsT, hsβ, ha, hb]
    · simp [hsT]
  rw [hcp]

private def pairedAPt {d : ℕ} (N lo : Fin d → ℕ) (k : Fin d → ℕ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun s ↦ gridPt (N s) (2 * (lo s + k s) + 1) + u s

private def pairedBPt {d : ℕ} (N lo : Fin d → ℕ) (k : Fin d → ℕ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun s ↦ gridPt (N s) (2 * (lo s + k s) + 2) + u s

private def pairedIntegrand {d : ℕ} (N lo hi : Fin d → ℕ) (g : (Fin d → ℝ) → ℝ)
    (T : Finset (Fin d)) (u : Fin d → ℝ) : ℝ :=
  (∏ s ∈ Tᶜ, dirichletKernel (N s) (u s)) * (∏ s ∈ T, Real.sin (((N s : ℝ) + 1 / 2) * u s)) *
    ∑ k ∈ boxIndexFinset T (fun s ↦ hi s - lo s),
      mixedDiff (fun z ↦ g z * ∏ s ∈ T, dirichletDenomInv (z s)) T
        (pairedAPt N lo k u) (pairedBPt N lo k u) u

private theorem measurable_pairedIntegrand {d : ℕ} (N lo hi : Fin d → ℕ) {g : (Fin d → ℝ) → ℝ}
    (hg : Measurable g) (T : Finset (Fin d)) : Measurable (pairedIntegrand N lo hi g T) := by
  unfold pairedIntegrand
  have hm1 : Measurable (fun u : Fin d → ℝ ↦ ∏ s ∈ Tᶜ, dirichletKernel (N s) (u s)) :=
    Finset.measurable_prod _ fun s _ ↦
      (continuous_dirichletKernel (N s)).measurable.comp (measurable_pi_apply s)
  have hm2 : Measurable (fun u : Fin d → ℝ ↦ ∏ s ∈ T, Real.sin (((N s : ℝ) + 1 / 2) * u s)) :=
    Finset.measurable_prod _ fun s _ ↦
      Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_pi_apply s))
  have hm3 : Measurable (fun u : Fin d → ℝ ↦ ∑ k ∈ boxIndexFinset T (fun s ↦ hi s - lo s),
      mixedDiff (fun z ↦ g z * ∏ s ∈ T, dirichletDenomInv (z s)) T
        (pairedAPt N lo k u) (pairedBPt N lo k u) u) :=
    Finset.measurable_sum _ fun k _ ↦ by
      simp_rw [mixedDiff_def]
      refine Finset.measurable_sum _ fun β _ ↦ measurable_const.mul <|
        (hg.mul (Finset.measurable_prod _ fun s _ ↦
          measurable_dirichletDenomInv.comp (measurable_pi_apply s))).comp <|
        measurable_pi_iff.mpr fun s ↦ by
          by_cases hsT : s ∈ T
          · by_cases hsβ : s ∈ β
            · simp only [cornerPoint_apply_of_mem_of_mem hsT hsβ, pairedBPt]
              exact measurable_const.add (measurable_pi_apply s)
            · simp only [cornerPoint_apply_of_mem_of_notMem hsT hsβ, pairedAPt]
              exact measurable_const.add (measurable_pi_apply s)
          · simp only [cornerPoint_apply_of_notMem hsT]; exact measurable_pi_apply s
  exact (hm1.mul hm2).mul hm3

private theorem pairedAPt_bPt_bounds {d : ℕ} {N lo hi : Fin d → ℕ} {s : Fin d}
    (hhi : 2 * hi s + 1 ≤ N s) {k : Fin d → ℕ} (hk : k s < hi s - lo s)
    {u : Fin d → ℝ} (hu0 : 0 < u s) (huh : u s < Real.pi / ((N s : ℝ) + 1 / 2)) :
    gridPt (N s) 1 ≤ pairedAPt N lo k u s ∧ pairedAPt N lo k u s < pairedBPt N lo k u s ∧
      pairedBPt N lo k u s < Real.pi := by
  have hh_pos : 0 < Real.pi / ((N s : ℝ) + 1 / 2) := by positivity
  refine ⟨by dsimp only [pairedAPt]; linarith [gridPt_mono (N s) (by omega :
      1 ≤ 2 * (lo s + k s) + 1)],
    by dsimp only [pairedAPt, pairedBPt]; linarith [gridPt_succ (N s) (2 * (lo s + k s) + 1)], ?_⟩
  dsimp only [pairedBPt]
  exact (by linarith [gridPt_succ (N s) (2 * (lo s + k s) + 2)] :
    gridPt (N s) (2 * (lo s + k s) + 2) + u s < gridPt (N s) (2 * (lo s + k s) + 3)).trans_le
    (gridPt_le_pi (by omega))

private theorem sum_paired_mixedDiff_abs_le {d : ℕ} (N lo hi : Fin d → ℕ)
    (T : Finset (Fin d)) (hhi : ∀ s ∈ T, 2 * hi s + 1 ≤ N s)
    {g : (Fin d → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ t ∈ piCube d, |g t| ≤ M)
    {u y : Fin d → ℝ}
    (hu : ∀ s ∈ T, 0 < u s ∧ u s < Real.pi / ((N s : ℝ) + 1 / 2))
    (hy : ∀ s ∉ T, 0 ≤ y s ∧ y s ≤ Real.pi) :
    |∑ k ∈ boxIndexFinset T (fun s ↦ hi s - lo s),
        mixedDiff (fun z ↦ g z * ∏ s ∈ T, dirichletDenomInv (z s)) T
          (pairedAPt N lo k u) (pairedBPt N lo k u) y| ≤
      ((boxIndexFinset T (fun s ↦ hi s - lo s)).card : ℝ) * (T.powerset.card : ℝ) * M *
        ∏ s ∈ T, dirichletDenomInv (gridPt (N s) 1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ boxIndexFinset T (fun s ↦ hi s - lo s),
      |mixedDiff (fun z ↦ g z * ∏ s ∈ T, dirichletDenomInv (z s)) T
          (pairedAPt N lo k u) (pairedBPt N lo k u) y| ≤
        (T.powerset.card : ℝ) * (M * ∏ s ∈ T, dirichletDenomInv (gridPt (N s) 1)) := by
    intro k hk; rw [mixedDiff_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ β ∈ T.powerset, _
        ≤ ∑ _β ∈ T.powerset, (M * ∏ s ∈ T, dirichletDenomInv (gridPt (N s) 1)) := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, Finset.abs_prod]
          have hcp_pi : cornerPoint T β (pairedAPt N lo k u) (pairedBPt N lo k u) y ∈ piCube d := by
            rw [mem_piCube_iff]; intro s; by_cases hsT : s ∈ T
            · have hb := pairedAPt_bPt_bounds (hhi s hsT)
                ((mem_boxIndexFinset_iff.mp hk).1 s hsT) (hu s hsT).1 (hu s hsT).2
              have hg1 : 0 ≤ gridPt (N s) 1 := by rw [gridPt_def]; positivity
              by_cases hsβ : s ∈ β
              · rw [cornerPoint_apply_of_mem_of_mem hsT hsβ]; exact ⟨by linarith, hb.2.2.le⟩
              · rw [cornerPoint_apply_of_mem_of_notMem hsT hsβ]; exact ⟨by linarith, by linarith⟩
            · rw [cornerPoint_apply_of_notMem hsT]; exact hy s hsT
          refine mul_le_mul (hg_bd _ hcp_pi) ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hM
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s hsT ↦ ?_
          have hb := pairedAPt_bPt_bounds (hhi s hsT)
            ((mem_boxIndexFinset_iff.mp hk).1 s hsT) (hu s hsT).1 (hu s hsT).2
          have hg1_pos : 0 < gridPt (N s) 1 := by rw [gridPt_def]; positivity
          by_cases hsβ : s ∈ β
          · rw [cornerPoint_apply_of_mem_of_mem hsT hsβ,
              abs_of_pos (dirichletDenomInv_pos (by linarith) hb.2.2.le)]
            exact dirichletDenomInv_anti hg1_pos (by linarith) hb.2.2.le
          · rw [cornerPoint_apply_of_mem_of_notMem hsT hsβ,
              abs_of_pos (dirichletDenomInv_pos (by linarith) (by linarith))]
            exact dirichletDenomInv_anti hg1_pos hb.1 (by linarith)
      _ = (T.powerset.card : ℝ) * (M * ∏ s ∈ T, dirichletDenomInv (gridPt (N s) 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ k ∈ boxIndexFinset T (fun s ↦ hi s - lo s), _
      ≤ ∑ _k ∈ boxIndexFinset T (fun s ↦ hi s - lo s),
          ((T.powerset.card : ℝ) * (M * ∏ s ∈ T, dirichletDenomInv (gridPt (N s) 1))) :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private theorem pairedIntegrand_eq_box_integral {d : ℕ}
    (N : Fin d → ℕ) (hN : ∀ s : Fin d, 1 ≤ N s)
    (S : Finset (Fin d)) (lo hi : Fin d → ℕ)
    (hlo_hi : ∀ s ∈ S, lo s ≤ hi s ∧ 2 * hi s + 1 ≤ N s)
    (a_box b_box : Fin d → ℝ)
    (hbox : ∀ s ∉ S, 0 ≤ a_box s ∧ a_box s ≤ b_box s ∧ b_box s ≤ Real.pi)
    {g : (Fin d → ℝ) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ t ∈ piCube d, |g t| ≤ M)
    (T : Finset (Fin d)) (hTS : T ⊆ S) :
    ∫ t in Set.univ.pi (fun s : Fin d ↦
        if s ∈ S then Set.Icc (gridPt (N s) (2 * lo s + 1)) (gridPt (N s) (2 * hi s + 1))
        else Set.Icc (a_box s) (b_box s)),
      g t * ∏ s : Fin d, dirichletKernel (N s) (t s) =
      ∫ u in Set.univ.pi (fun s : Fin d ↦
          if s ∈ T then Set.Ioo (0 : ℝ) (Real.pi / ((N s : ℝ) + 1 / 2))
          else if s ∈ S then Set.Icc (gridPt (N s) (2 * lo s + 1)) (gridPt (N s) (2 * hi s + 1))
          else Set.Icc (a_box s) (b_box s)),
        pairedIntegrand N lo hi g T u := by
  let h : Fin d → ℝ := fun s ↦ Real.pi / ((N s : ℝ) + 1 / 2)
  let m : Fin d → ℕ := fun s ↦ hi s - lo s
  let I_box : Fin d → Set ℝ := fun s ↦
    if s ∈ S then Set.Icc (gridPt (N s) (2 * lo s + 1)) (gridPt (N s) (2 * hi s + 1))
    else Set.Icc (a_box s) (b_box s)
  let I_pair : Finset (Fin d) → Fin d → Set ℝ := fun T s ↦
    if s ∈ T then Set.Ioo (0 : ℝ) (h s) else I_box s
  have hIpair_meas : ∀ T s, MeasurableSet (I_pair T s) := fun T s ↦ by
    dsimp only [I_pair, I_box]
    split_ifs <;> first | exact measurableSet_Ioo | exact measurableSet_Icc
  have hIpair_fin : ∀ T s, volume (I_pair T s) < ⊤ := fun T s ↦ by
    dsimp only [I_pair, I_box]
    split_ifs <;> simp only [Real.volume_Ioo, Real.volume_Icc, ENNReal.ofReal_lt_top]
  have hIbox_sub : ∀ s (t : ℝ), t ∈ I_box s → 0 ≤ t ∧ t ≤ Real.pi := fun s t ht ↦ by
    by_cases hsS : s ∈ S
    · have ht' : t ∈ Set.Icc (gridPt (N s) (2 * lo s + 1)) (gridPt (N s) (2 * hi s + 1)) := by
        simpa only [I_box, hsS, ↓reduceIte] using ht
      exact ⟨(by rw [gridPt_def]; positivity : (0 : ℝ) ≤ gridPt (N s) _).trans ht'.1,
        ht'.2.trans (gridPt_le_pi (hlo_hi s hsS).2)⟩
    · have ht' : t ∈ Set.Icc (a_box s) (b_box s) := by simpa only [I_box, hsS, ↓reduceIte] using ht
      exact ⟨(hbox s hsS).1.trans ht'.1, ht'.2.trans (hbox s hsS).2.2⟩
  have hΦ_int : ∀ T : Finset (Fin d), T ⊆ S →
      IntegrableOn (pairedIntegrand N lo hi g T) (Set.univ.pi (I_pair T)) := fun T hT ↦
    integrableOn_pi_of_bounded (hIpair_meas T) (hIpair_fin T)
      (measurable_pairedIntegrand N lo hi hg_meas T)
      (C := (∏ s ∈ Tᶜ, ((N s : ℝ) + 1)) * (((boxIndexFinset T m).card : ℝ) *
        (T.powerset.card : ℝ) * M * ∏ s ∈ T, dirichletDenomInv (gridPt (N s) 1))) fun u hu ↦ by
      dsimp only [pairedIntegrand]; rw [abs_mul, abs_mul]
      have hD_le : |∏ s ∈ Tᶜ, dirichletKernel (N s) (u s)| ≤ ∏ s ∈ Tᶜ, ((N s : ℝ) + 1) := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ abs_dirichletKernel_le (N s) _
      have hS_le : |∏ s ∈ T, Real.sin (((N s : ℝ) + 1 / 2) * u s)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ Real.abs_sin_le_one _
      have hD_nn : 0 ≤ ∏ s ∈ Tᶜ, ((N s : ℝ) + 1) := Finset.prod_nonneg fun s _ ↦ by positivity
      have hu_in : ∀ s ∈ T, 0 < u s ∧ u s < Real.pi / ((N s : ℝ) + 1 / 2) := fun s hs ↦ by
        simpa only [I_pair, h, hs, ↓reduceIte, Set.mem_Ioo] using hu s trivial
      have hu_out : ∀ s ∉ T, 0 ≤ u s ∧ u s ≤ Real.pi := fun s hs ↦
        hIbox_sub s (u s) (by simpa only [I_pair, hs, ↓reduceIte] using hu s trivial)
      have hK_le := sum_paired_mixedDiff_abs_le N lo hi T
        (fun s hs ↦ (hlo_hi s (hT hs)).2) hM hg_bd hu_in hu_out
      have h1 : |∏ s ∈ Tᶜ, dirichletKernel (N s) (u s)| *
          |∏ s ∈ T, Real.sin (((N s : ℝ) + 1 / 2) * u s)| ≤ ∏ s ∈ Tᶜ, ((N s : ℝ) + 1) := by
        simpa [mul_one] using mul_le_mul hD_le hS_le (abs_nonneg _) hD_nn
      exact mul_le_mul h1 hK_le (abs_nonneg _) hD_nn
  change ∫ t in Set.univ.pi I_box, _ = ∫ u in Set.univ.pi (I_pair T), _
  induction T using Finset.induction_on with
  | empty =>
    rw [show I_pair ∅ = I_box by ext s; simp [I_pair]]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun s ↦ by dsimp only [I_box]; split_ifs <;> exact measurableSet_Icc)
      fun u _ ↦ ?_
    have hbox0 : boxIndexFinset (∅ : Finset (Fin d)) (fun s ↦ hi s - lo s) = {fun _ ↦ 0} := by
      ext k; simp [mem_boxIndexFinset_iff, funext_iff]
    simp [pairedIntegrand, hbox0, mixedDiff_empty, mul_comm]
  | @insert i₀ T hi₀ ih =>
    have hi₀S : i₀ ∈ S := hTS (Finset.mem_insert_self i₀ T)
    have hT' : T ⊆ S := (Finset.subset_insert i₀ T).trans hTS
    rw [ih hT']
    have hI_upd : I_pair (insert i₀ T) =
        Function.update (I_pair T) i₀ (Set.Ioo (0 : ℝ) (h i₀)) := by
      ext s; by_cases hs : s = i₀ <;> simp [I_pair, hs]
    rw [hI_upd]
    refine integral_univ_pi_replace_coord i₀ (I_pair T) (Set.Ioo (0 : ℝ) (h i₀))
      (hIpair_meas T) (hIpair_fin T) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (hΦ_int T hT') (by rw [← hI_upd]; exact hΦ_int (insert i₀ T) hTS) fun u hu_ne ↦ ?_
    rw [show I_pair T i₀ =
      Set.Icc (gridPt (N i₀) (2 * lo i₀ + 1)) (gridPt (N i₀) (2 * hi i₀ + 1)) by
      simp [I_pair, I_box, hi₀, hi₀S]]
    let C_D : ℝ := (∏ s ∈ (insert i₀ T)ᶜ, dirichletKernel (N s) (u s)) *
      (∏ s ∈ T, Real.sin (((N s : ℝ) + 1 / 2) * u s))
    let ψ : ℝ → ℝ := fun v ↦ ∑ k ∈ boxIndexFinset T m,
      mixedDiff (fun z ↦ g z * ∏ s ∈ T, dirichletDenomInv (z s)) T
        (pairedAPt N lo k u) (pairedBPt N lo k u) (Function.update u i₀ v)
    have hψ_meas : Measurable ψ := Finset.measurable_sum _ fun k _ ↦ by
      simp_rw [mixedDiff_def]
      refine Finset.measurable_sum _ fun β _ ↦ measurable_const.mul <|
        (hg_meas.mul (Finset.measurable_prod _ fun s _ ↦
          measurable_dirichletDenomInv.comp (measurable_pi_apply s))).comp <|
        measurable_pi_iff.mpr fun s ↦ by
          by_cases hsT : s ∈ T
          · by_cases hsβ : s ∈ β
            · simp only [cornerPoint_apply_of_mem_of_mem hsT hsβ]; exact measurable_const
            · simp only [cornerPoint_apply_of_mem_of_notMem hsT hsβ]; exact measurable_const
          · simp only [cornerPoint_apply_of_notMem hsT]
            by_cases hsi : s = i₀
            · subst hsi; simp only [Function.update_self]; exact measurable_id
            · simp only [Function.update_of_ne hsi]; exact measurable_const
    have hψ_bd : ∀ v ∈ Set.Icc (0 : ℝ) Real.pi,
        |ψ v| ≤ ((boxIndexFinset T m).card : ℝ) * (T.powerset.card : ℝ) * M *
          ∏ s ∈ T, dirichletDenomInv (gridPt (N s) 1) := fun v hv ↦
      sum_paired_mixedDiff_abs_le N lo hi T (fun s hs ↦ (hlo_hi s (hT' hs)).2) hM hg_bd
        (u := u) (y := Function.update u i₀ v)
        (fun s hs ↦ by
          have hne : s ≠ i₀ := fun e ↦ hi₀ (e ▸ hs)
          simpa only [I_pair, h, hs, ↓reduceIte, Set.mem_Ioo] using hu_ne s hne)
        (fun s hs ↦ by
          by_cases hsi : s = i₀
          · subst hsi; simpa using hv
          · rw [Function.update_of_ne hsi]
            exact hIbox_sub s (u s) (by simpa only [I_pair, hs, ↓reduceIte] using hu_ne s hsi))
    have hDc : ∀ v : ℝ, ∏ s ∈ (insert i₀ T)ᶜ, dirichletKernel (N s) (Function.update u i₀ v s) =
        ∏ s ∈ (insert i₀ T)ᶜ, dirichletKernel (N s) (u s) := fun v ↦
      Finset.prod_congr rfl fun s hs ↦ by
        have hne : s ≠ i₀ := fun e ↦ by simp [e] at hs
        rw [Function.update_of_ne hne]
    have hSc : ∀ v : ℝ, ∏ s ∈ T, Real.sin (((N s : ℝ) + 1 / 2) * Function.update u i₀ v s) =
        ∏ s ∈ T, Real.sin (((N s : ℝ) + 1 / 2) * u s) := fun v ↦
      Finset.prod_congr rfl fun s hs ↦ by
        have hne : s ≠ i₀ := fun e ↦ hi₀ (e ▸ hs)
        rw [Function.update_of_ne hne]
    have hL_eq : ∀ v : ℝ, pairedIntegrand N lo hi g T (Function.update u i₀ v) =
        C_D * (ψ v * dirichletKernel (N i₀) v) := fun v ↦ by
      dsimp only [pairedIntegrand, C_D, ψ]
      rw [show Tᶜ = insert i₀ (insert i₀ T)ᶜ by ext s; by_cases hs : s = i₀ <;> simp [hs, hi₀],
        Finset.prod_insert (by simp), Function.update_self, hDc v, hSc v]
      have hmd : ∀ k, mixedDiff (fun z ↦ g z * ∏ s ∈ T, dirichletDenomInv (z s)) T
          (pairedAPt N lo k (Function.update u i₀ v)) (pairedBPt N lo k (Function.update u i₀ v))
          (Function.update u i₀ v) =
          mixedDiff (fun z ↦ g z * ∏ s ∈ T, dirichletDenomInv (z s)) T
            (pairedAPt N lo k u) (pairedBPt N lo k u) (Function.update u i₀ v) := fun k ↦
        mixedDiff_congr_ab _
          (fun s hs ↦ by have hne : s ≠ i₀ := fun e ↦ hi₀ (e ▸ hs); simp [pairedAPt, hne])
          (fun s hs ↦ by have hne : s ≠ i₀ := fun e ↦ hi₀ (e ▸ hs); simp [pairedBPt, hne])
      simp_rw [hmd]; ring
    have hR_eq : ∀ w : ℝ, pairedIntegrand N lo hi g (insert i₀ T) (Function.update u i₀ w) =
        C_D * (Real.sin (((N i₀ : ℝ) + 1 / 2) * w) * ∑ r ∈ Finset.range (hi i₀ - lo i₀),
          (ψ (gridPt (N i₀) (2 * (lo i₀ + r) + 2) + w) *
              dirichletDenomInv (gridPt (N i₀) (2 * (lo i₀ + r) + 2) + w) -
            ψ (gridPt (N i₀) (2 * (lo i₀ + r) + 1) + w) *
              dirichletDenomInv (gridPt (N i₀) (2 * (lo i₀ + r) + 1) + w))) := fun w ↦ by
      dsimp only [pairedIntegrand, C_D]
      rw [hDc w, Finset.prod_insert hi₀, Function.update_self, hSc w]
      have hsum_eq :
          ∑ k' ∈ boxIndexFinset (insert i₀ T) m,
            mixedDiff (fun z ↦ g z * ∏ s ∈ insert i₀ T, dirichletDenomInv (z s)) (insert i₀ T)
              (pairedAPt N lo k' (Function.update u i₀ w))
              (pairedBPt N lo k' (Function.update u i₀ w)) (Function.update u i₀ w) =
          ∑ r ∈ Finset.range (hi i₀ - lo i₀),
            (ψ (gridPt (N i₀) (2 * (lo i₀ + r) + 2) + w) *
                dirichletDenomInv (gridPt (N i₀) (2 * (lo i₀ + r) + 2) + w) -
              ψ (gridPt (N i₀) (2 * (lo i₀ + r) + 1) + w) *
                dirichletDenomInv (gridPt (N i₀) (2 * (lo i₀ + r) + 1) + w)) := by
        rw [sum_boxIndexFinset_insert hi₀ m]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [ψ]; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mixedDiff_insert _ hi₀]
        have hpull : ∀ v : ℝ,
            mixedDiff (fun z ↦ g z * ∏ s ∈ insert i₀ T, dirichletDenomInv (z s)) T
              (pairedAPt N lo (Function.update k i₀ r) (Function.update u i₀ w))
              (pairedBPt N lo (Function.update k i₀ r) (Function.update u i₀ w))
              (Function.update (Function.update u i₀ w) i₀ v) =
            mixedDiff (fun z ↦ g z * ∏ s ∈ T, dirichletDenomInv (z s)) T
              (pairedAPt N lo k u) (pairedBPt N lo k u) (Function.update u i₀ v) *
                dirichletDenomInv v := fun v ↦ by
          rw [Function.update_idem, mixedDiff_congr_ab _
            (a₂ := pairedAPt N lo k u) (b₂ := pairedBPt N lo k u)
            (fun s hs ↦ by have hne : s ≠ i₀ := fun e ↦ hi₀ (e ▸ hs); simp [pairedAPt, hne])
            (fun s hs ↦ by have hne : s ≠ i₀ := fun e ↦ hi₀ (e ▸ hs); simp [pairedBPt, hne]),
            mixedDiff_def, mixedDiff_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.prod_insert hi₀, cornerPoint_apply_of_notMem hi₀, Function.update_self]; ring
        rw [hpull, hpull]; simp [pairedAPt, pairedBPt]
      rw [hsum_eq]; ring
    simp_rw [hL_eq, hR_eq, MeasureTheory.integral_const_mul]
    rw [integral_dirichletKernel_paired_oneD (hN i₀) (hlo_hi i₀ hi₀S).1 (hlo_hi i₀ hi₀S).2
      hψ_meas hψ_bd]

private theorem pairedIntegrand_pointwise_bound {d : ℕ}
    (N : Fin d → ℕ) (S : Finset (Fin d)) (lo hi : Fin d → ℕ)
    (hlo_hi : ∀ s ∈ S, lo s ≤ hi s ∧ 2 * hi s + 1 ≤ N s)
    (a_box b_box : Fin d → ℝ)
    (hbox : ∀ s ∉ S, 0 ≤ a_box s ∧ a_box s ≤ b_box s ∧ b_box s ≤ Real.pi)
    {g : (Fin d → ℝ) → ℝ} {M : ℝ} (hg_bd : ∀ t ∈ piCube d, |g t| ≤ M)
    (W : Finset (Fin d) → ℝ) (hW_nn : ∀ α ∈ S.powerset, 0 ≤ W α) (hW_empty : M ≤ W ∅)
    (hvar : ∀ α ∈ S.powerset, α.Nonempty →
      ∀ (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ),
        (∀ j ∈ α, (∀ k : Fin (m j), 0 < a j k ∧ a j k < b j k ∧ b j k < Real.pi) ∧
          Pairwise (fun i k ↦ Disjoint (Set.Ioo (a j i) (b j i)) (Set.Ioo (a j k) (b j k)))) →
        ∀ y : Fin d → ℝ,
          variationFiniteSum (fun s ↦ shiftSeq harmonicSeq (lo s + 1)) α g m a b y ≤
            ENNReal.ofReal (W α))
    {u : Fin d → ℝ}
    (hu_in : ∀ s ∈ S, 0 < u s ∧ u s < Real.pi / ((N s : ℝ) + 1 / 2))
    (hu_out : ∀ s ∉ S, u s ∈ Set.Icc (a_box s) (b_box s)) :
    |pairedIntegrand N lo hi g S u| ≤
      (∏ s ∈ Sᶜ, |dirichletKernel (N s) (u s)|) *
        ((∏ s ∈ S, (1 / (Real.pi / ((N s : ℝ) + 1 / 2)))) *
          ∑ α ∈ S.powerset, (3 : ℝ) ^ S.card * W α *
            ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ))) := by
  let h : Fin d → ℝ := fun s ↦ Real.pi / ((N s : ℝ) + 1 / 2)
  have hh_pos : ∀ s, 0 < h s := fun s ↦ by dsimp only [h]; positivity
  let m : Fin d → ℕ := fun s ↦ hi s - lo s
  dsimp only [pairedIntegrand]; rw [abs_mul, abs_mul, Finset.abs_prod]
  have hS_le : |∏ s ∈ S, Real.sin (((N s : ℝ) + 1 / 2) * u s)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ Real.abs_sin_le_one _
  have hsum_bd : |∑ k ∈ boxIndexFinset S m,
      mixedDiff (fun z ↦ g z * ∏ s ∈ S, dirichletDenomInv (z s)) S
        (pairedAPt N lo k u) (pairedBPt N lo k u) u| ≤
      (∏ s ∈ S, (1 / h s)) * ∑ α ∈ S.powerset, (3 : ℝ) ^ S.card * W α *
        ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ mixedDiff_mul_prod g (fun _ ↦ dirichletDenomInv) S
      (pairedAPt N lo k u) (pairedBPt N lo k u) u, Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hαS : α ⊆ S := Finset.mem_powerset.mp hα
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_boxIndexFinset_split hαS m]
    have hinner : ∀ kβ ∈ boxIndexFinset (S \ α) m,
        ∑ kα ∈ boxIndexFinset α m,
          |mixedDiff g α (pairedAPt N lo (kα + kβ) u) (pairedBPt N lo (kα + kβ) u)
              (cornerPoint (S \ α) ∅ (pairedAPt N lo (kα + kβ) u)
                (pairedBPt N lo (kα + kβ) u) u) *
            (∏ s ∈ α, dirichletDenomInv (pairedBPt N lo (kα + kβ) u s)) *
            (∏ s ∈ S \ α, (dirichletDenomInv (pairedBPt N lo (kα + kβ) u s) -
              dirichletDenomInv (pairedAPt N lo (kα + kβ) u s)))| ≤
          ((∏ s ∈ α, (3 / h s)) * W α) *
            ∏ s ∈ S \ α, |dirichletDenomInv (pairedBPt N lo kβ u s) -
              dirichletDenomInv (pairedAPt N lo kβ u s)| := by
      intro kβ hkβ
      have hkβ0 : ∀ s ∈ α, kβ s = 0 := fun s hs ↦ (mem_boxIndexFinset_iff.mp hkβ).2 s (by simp [hs])
      let yβ : Fin d → ℝ := cornerPoint (S \ α) ∅ (pairedAPt N lo kβ u) (pairedBPt N lo kβ u) u
      have hfact : ∀ kα ∈ boxIndexFinset α m,
          |mixedDiff g α (pairedAPt N lo (kα + kβ) u) (pairedBPt N lo (kα + kβ) u)
              (cornerPoint (S \ α) ∅ (pairedAPt N lo (kα + kβ) u)
                (pairedBPt N lo (kα + kβ) u) u) *
            (∏ s ∈ α, dirichletDenomInv (pairedBPt N lo (kα + kβ) u s)) *
            (∏ s ∈ S \ α, (dirichletDenomInv (pairedBPt N lo (kα + kβ) u s) -
              dirichletDenomInv (pairedAPt N lo (kα + kβ) u s)))| =
          (|mixedDiff g α (pairedAPt N lo kα u) (pairedBPt N lo kα u) yβ| *
            ∏ s ∈ α, |dirichletDenomInv (pairedBPt N lo kα u s)|) *
            ∏ s ∈ S \ α, |dirichletDenomInv (pairedBPt N lo kβ u s) -
              dirichletDenomInv (pairedAPt N lo kβ u s)| := by
        intro kα hkα
        have hkα0 : ∀ s ∈ S \ α, kα s = 0 := fun s hs ↦
          (mem_boxIndexFinset_iff.mp hkα).2 s (Finset.mem_sdiff.mp hs).2
        have hy_eq : cornerPoint (S \ α) ∅ (pairedAPt N lo (kα + kβ) u)
            (pairedBPt N lo (kα + kβ) u) u = yβ := by
          ext s; dsimp only [yβ]; by_cases hs : s ∈ S \ α
          · rw [cornerPoint_apply_of_mem_of_notMem hs (Finset.notMem_empty s),
              cornerPoint_apply_of_mem_of_notMem hs (Finset.notMem_empty s)]
            simp [pairedAPt, hkα0 s hs]
          · simp [cornerPoint_apply_of_notMem hs]
        have hmd_eq := mixedDiff_congr_ab g (T := α)
          (a₁ := pairedAPt N lo (kα + kβ) u) (b₁ := pairedBPt N lo (kα + kβ) u)
          (a₂ := pairedAPt N lo kα u) (b₂ := pairedBPt N lo kα u) (y := yβ)
          (fun s hs ↦ by simp [pairedAPt, hkβ0 s hs]) (fun s hs ↦ by simp [pairedBPt, hkβ0 s hs])
        have hp1 : ∏ s ∈ α, dirichletDenomInv (pairedBPt N lo (kα + kβ) u s) =
            ∏ s ∈ α, dirichletDenomInv (pairedBPt N lo kα u s) :=
          Finset.prod_congr rfl fun s hs ↦ by simp [pairedBPt, hkβ0 s hs]
        have hp2 : ∏ s ∈ S \ α, (dirichletDenomInv (pairedBPt N lo (kα + kβ) u s) -
            dirichletDenomInv (pairedAPt N lo (kα + kβ) u s)) =
            ∏ s ∈ S \ α, (dirichletDenomInv (pairedBPt N lo kβ u s) -
              dirichletDenomInv (pairedAPt N lo kβ u s)) :=
          Finset.prod_congr rfl fun s hs ↦ by simp [pairedAPt, pairedBPt, hkα0 s hs]
        rw [hy_eq, hmd_eq, hp1, hp2, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      rw [Finset.sum_congr rfl hfact, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      by_cases hα_emp : α = ∅
      · subst hα_emp
        have hbox0 : boxIndexFinset (∅ : Finset (Fin d)) m = {fun _ ↦ 0} := by
          ext k; simp [mem_boxIndexFinset_iff, funext_iff]
        rw [hbox0, Finset.sum_singleton, Finset.prod_empty, Finset.prod_empty, mul_one, one_mul,
          mixedDiff_empty]
        refine (hg_bd yβ ?_).trans hW_empty
        rw [mem_piCube_iff]; intro s; dsimp only [yβ]; by_cases hsS : s ∈ S
        · have hs' : s ∈ S \ ∅ := by simpa using hsS
          rw [cornerPoint_apply_of_mem_of_notMem hs' (Finset.notMem_empty s)]
          have hb := pairedAPt_bPt_bounds (hlo_hi s hsS).2
            ((mem_boxIndexFinset_iff.mp hkβ).1 s hs') (hu_in s hsS).1 (hu_in s hsS).2
          have hg1 : 0 ≤ gridPt (N s) 1 := by rw [gridPt_def]; positivity
          exact ⟨by linarith, by linarith⟩
        · rw [cornerPoint_apply_of_notMem (by simp [hsS])]
          exact ⟨(hbox s hsS).1.trans (hu_out s hsS).1, (hu_out s hsS).2.trans (hbox s hsS).2.2⟩
      · let a_u : ∀ j : Fin d, Fin (m j) → ℝ :=
          fun j r ↦ gridPt (N j) (2 * (lo j + r.val) + 1) + u j
        let b_u : ∀ j : Fin d, Fin (m j) → ℝ :=
          fun j r ↦ gridPt (N j) (2 * (lo j + r.val) + 2) + u j
        have hab_fam : ∀ j ∈ α,
            (∀ r : Fin (m j), 0 < a_u j r ∧ a_u j r < b_u j r ∧ b_u j r < Real.pi) ∧
              Pairwise (fun i r ↦ Disjoint (Set.Ioo (a_u j i) (b_u j i))
                (Set.Ioo (a_u j r) (b_u j r))) := fun j hjα ↦ by
          have hjS : j ∈ S := hαS hjα
          refine ⟨fun r ↦ ?_, fun i r hir ↦ ?_⟩
          · have hb := pairedAPt_bPt_bounds (hlo_hi j hjS).2
              (k := fun _ ↦ r.val) r.isLt (hu_in j hjS).1 (hu_in j hjS).2
            have hg1 : 0 < gridPt (N j) 1 := by rw [gridPt_def]; positivity
            dsimp only [a_u, b_u, pairedAPt, pairedBPt] at hb ⊢
            exact ⟨by linarith [hb.1], hb.2.1, hb.2.2⟩
          · dsimp only; rw [Set.disjoint_left]; intro z hz1 hz2
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hir) with hlt | hgt
            · have := gridPt_mono (N j)
                (by omega : 2 * (lo j + i.val) + 2 ≤ 2 * (lo j + r.val) + 1)
              dsimp only [a_u, b_u] at hz1 hz2; linarith [hz1.2, hz2.1]
            · have := gridPt_mono (N j)
                (by omega : 2 * (lo j + r.val) + 2 ≤ 2 * (lo j + i.val) + 1)
              dsimp only [a_u, b_u] at hz1 hz2; linarith [hz1.1, hz2.2]
        have hvar_bd := hvar α hα (Finset.ne_empty_iff_nonempty.mp hα_emp) m a_u b_u hab_fam yβ
        rw [variationFiniteSum_def, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
          div_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)] at hvar_bd
        have hreal_sum := (ENNReal.ofReal_le_ofReal_iff (hW_nn α hα)).mp hvar_bd
        have h3_nn : 0 ≤ ∏ s ∈ α, (3 / h s) := Finset.prod_nonneg fun s _ ↦ by positivity
        refine (Finset.sum_le_sum fun kα hkα ↦ ?_).trans
          (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hreal_sum h3_nn)
        rw [mixedDiff_congr_ab g (a₂ := selectEndpoint a_u kα) (b₂ := selectEndpoint b_u kα)
          (y := yβ)
          (fun s hs ↦ by
            simp [selectEndpoint_apply_of_lt _ _ ((mem_boxIndexFinset_iff.mp hkα).1 s hs),
              pairedAPt, a_u])
          (fun s hs ↦ by
            simp [selectEndpoint_apply_of_lt _ _ ((mem_boxIndexFinset_iff.mp hkα).1 s hs),
              pairedBPt, b_u])]
        have hw_prod : ∏ s ∈ α, |dirichletDenomInv (pairedBPt N lo kα u s)| ≤
            (∏ s ∈ α, (3 / h s)) / ∏ s ∈ α, |shiftSeq harmonicSeq (lo s + 1) (kα s + 1)| := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s hs ↦ ?_
          have hsS : s ∈ S := hαS hs
          have hb := pairedAPt_bPt_bounds (hlo_hi s hsS).2
            ((mem_boxIndexFinset_iff.mp hkα).1 s hs) (hu_in s hsS).1 (hu_in s hsS).2
          have hden_pos : 0 < ((lo s + kα s + 1 : ℕ) : ℝ) * h s :=
            mul_pos (Nat.cast_pos.mpr (by omega)) (hh_pos s)
          have hb_ge : ((lo s + kα s + 1 : ℕ) : ℝ) * h s < pairedBPt N lo kα u s := by
            dsimp only [pairedBPt]; rw [gridPt_def]
            have : ((lo s + kα s + 1 : ℕ) : ℝ) ≤ ((2 * (lo s + kα s) + 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : lo s + kα s + 1 ≤ 2 * (lo s + kα s) + 2)
            nlinarith [hh_pos s, (hu_in s hsS).1]
          have hb_pos : 0 < pairedBPt N lo kα u s := hden_pos.trans hb_ge
          rw [abs_of_pos (dirichletDenomInv_pos hb_pos hb.2.2.le), shiftSeq_apply,
            harmonicSeq_apply, show (lo s + 1) + (kα s + 1) - 1 = lo s + kα s + 1 by omega,
            abs_of_nonneg (Nat.cast_nonneg _)]
          calc dirichletDenomInv (pairedBPt N lo kα u s) ≤ 3 / pairedBPt N lo kα u s :=
                dirichletDenomInv_le_three_div hb_pos hb.2.2.le
            _ ≤ 3 / (((lo s + kα s + 1 : ℕ) : ℝ) * h s) :=
                div_le_div_of_nonneg_left (by norm_num) hden_pos hb_ge.le
            _ = (3 / h s) / ((lo s + kα s + 1 : ℕ) : ℝ) := by rw [div_div, mul_comm]
        calc |mixedDiff g α (selectEndpoint a_u kα) (selectEndpoint b_u kα) yβ| *
              ∏ s ∈ α, |dirichletDenomInv (pairedBPt N lo kα u s)|
            ≤ |mixedDiff g α (selectEndpoint a_u kα) (selectEndpoint b_u kα) yβ| *
              ((∏ s ∈ α, (3 / h s)) / ∏ s ∈ α, |shiftSeq harmonicSeq (lo s + 1) (kα s + 1)|) :=
              mul_le_mul_of_nonneg_left hw_prod (abs_nonneg _)
          _ = (∏ s ∈ α, (3 / h s)) *
              (|mixedDiff g α (selectEndpoint a_u kα) (selectEndpoint b_u kα) yβ| /
                ∏ s ∈ α, |shiftSeq harmonicSeq (lo s + 1) (kα s + 1)|) := by ring
    calc ∑ kβ ∈ boxIndexFinset (S \ α) m, ∑ kα ∈ boxIndexFinset α m, _
        ≤ ((∏ s ∈ α, (3 / h s)) * W α) * ∑ kβ ∈ boxIndexFinset (S \ α) m,
            ∏ s ∈ S \ α, |dirichletDenomInv (pairedBPt N lo kβ u s) -
              dirichletDenomInv (pairedAPt N lo kβ u s)| := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hinner
      _ = ((∏ s ∈ α, (3 / h s)) * W α) * ∏ s ∈ S \ α, ∑ r ∈ Finset.range (hi s - lo s),
            |dirichletDenomInv (gridPt (N s) (2 * (lo s + r) + 2) + u s) -
              dirichletDenomInv (gridPt (N s) (2 * (lo s + r) + 1) + u s)| := by
          dsimp only [pairedAPt, pairedBPt]
          rw [sum_boxIndexFinset_prod (S \ α) m
            (fun s r ↦ |dirichletDenomInv (gridPt (N s) (2 * (lo s + r) + 2) + u s) -
              dirichletDenomInv (gridPt (N s) (2 * (lo s + r) + 1) + u s)|)]
      _ ≤ ((∏ s ∈ α, (3 / h s)) * W α) *
            ∏ s ∈ S \ α, ((3 / h s) * (1 / ((2 * lo s + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun s hs ↦
              sum_abs_dirichletDenomInv_sub_le (hlo_hi s (Finset.sdiff_subset hs)).1
                (hlo_hi s (Finset.sdiff_subset hs)).2 (hu_in s (Finset.sdiff_subset hs)).1
                (hu_in s (Finset.sdiff_subset hs)).2)
            (mul_nonneg (Finset.prod_nonneg fun s _ ↦ by positivity) (hW_nn α hα))
      _ = (∏ s ∈ S, (1 / h s)) *
            ((3 : ℝ) ^ S.card * W α * ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ))) := by
          have hps : (∏ s ∈ α, (3 / h s)) * (∏ s ∈ S \ α, (3 / h s)) =
              (3 : ℝ) ^ S.card * ∏ s ∈ S, (1 / h s) := by
            rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hαS]
            simp_rw [show ∀ s, (3 : ℝ) / h s = 3 * (1 / h s) from fun _ ↦ by ring,
              Finset.prod_mul_distrib, Finset.prod_const]
          rw [Finset.prod_mul_distrib]
          calc _ = ((∏ s ∈ α, (3 / h s)) * (∏ s ∈ S \ α, (3 / h s))) * W α *
                ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) := by ring
            _ = _ := by rw [hps]; ring
  have hD_nn : 0 ≤ ∏ s ∈ Sᶜ, |dirichletKernel (N s) (u s)| :=
    Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hS_le hD_nn)
    hsum_bd (abs_nonneg _) hD_nn

/-- Multidimensional simultaneous half-period pairing bound for rectangular Dirichlet integrals,
controlled by shifted harmonic variation along the paired coordinate subset $S$. -/
theorem abs_integral_box_paired_le {d : ℕ}
    (N : Fin d → ℕ) (hN : ∀ s : Fin d, 1 ≤ N s)
    (S : Finset (Fin d)) (lo hi : Fin d → ℕ)
    (hlo_hi : ∀ s ∈ S, lo s ≤ hi s ∧ 2 * hi s + 1 ≤ N s)
    (a_box b_box : Fin d → ℝ)
    (hbox : ∀ s ∉ S, 0 ≤ a_box s ∧ a_box s ≤ b_box s ∧ b_box s ≤ Real.pi)
    {g : (Fin d → ℝ) → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ t ∈ piCube d, |g t| ≤ M)
    (W : Finset (Fin d) → ℝ) (hW_nn : ∀ α ∈ S.powerset, 0 ≤ W α) (hW_empty : M ≤ W ∅)
    (hvar : ∀ α ∈ S.powerset, α.Nonempty →
      ∀ (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ),
        (∀ j ∈ α, (∀ k : Fin (m j), 0 < a j k ∧ a j k < b j k ∧ b j k < Real.pi) ∧
          Pairwise (fun i k ↦ Disjoint (Set.Ioo (a j i) (b j i)) (Set.Ioo (a j k) (b j k)))) →
        ∀ y : Fin d → ℝ,
          variationFiniteSum (fun s ↦ shiftSeq harmonicSeq (lo s + 1)) α g m a b y ≤
            ENNReal.ofReal (W α)) :
    |∫ t in Set.univ.pi (fun s : Fin d ↦
        if s ∈ S then Set.Icc (gridPt (N s) (2 * lo s + 1)) (gridPt (N s) (2 * hi s + 1))
        else Set.Icc (a_box s) (b_box s)),
      g t * ∏ s : Fin d, dirichletKernel (N s) (t s)| ≤
      (∏ s ∈ Sᶜ, ∫ t in Set.Icc (a_box s) (b_box s), |dirichletKernel (N s) t|) *
        ∑ α ∈ S.powerset,
          (3 : ℝ) ^ S.card * W α *
            ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ)) := by
  let h : Fin d → ℝ := fun s ↦ Real.pi / ((N s : ℝ) + 1 / 2)
  have hh_pos : ∀ s, 0 < h s := fun s ↦ by dsimp only [h]; positivity
  let I_S : Fin d → Set ℝ := fun s ↦
    if s ∈ S then Set.Ioo (0 : ℝ) (h s) else Set.Icc (a_box s) (b_box s)
  have hIS_meas : ∀ s, MeasurableSet (I_S s) := fun s ↦ by
    dsimp only [I_S]; split_ifs <;> first | exact measurableSet_Ioo | exact measurableSet_Icc
  have hIS_fin : ∀ s, volume (I_S s) < ⊤ := fun s ↦ by
    dsimp only [I_S]
    split_ifs <;> simp only [Real.volume_Ioo, Real.volume_Icc, ENNReal.ofReal_lt_top]
  let C_S : ℝ := ∑ α ∈ S.powerset, (3 : ℝ) ^ S.card * W α *
    ∏ s ∈ S \ α, (1 / ((2 * lo s + 1 : ℕ) : ℝ))
  have hconst_nn : 0 ≤ (∏ s ∈ S, (1 / h s)) * C_S :=
    mul_nonneg (Finset.prod_nonneg fun s _ ↦ by positivity) <| Finset.sum_nonneg fun α hα ↦
      mul_nonneg (mul_nonneg (by positivity) (hW_nn α hα))
        (Finset.prod_nonneg fun _ _ ↦ by positivity)
  rw [pairedIntegrand_eq_box_integral N hN S lo hi hlo_hi a_box b_box hbox hg_meas hM hg_bd S
    (Finset.Subset.refl S), show (fun s : Fin d ↦
      if s ∈ S then Set.Ioo (0 : ℝ) (Real.pi / ((N s : ℝ) + 1 / 2))
      else if s ∈ S then Set.Icc (gridPt (N s) (2 * lo s + 1)) (gridPt (N s) (2 * hi s + 1))
      else Set.Icc (a_box s) (b_box s)) = I_S by ext s; by_cases hs : s ∈ S <;> simp [I_S, h, hs]]
  have hpt_bd : ∀ u ∈ Set.univ.pi I_S, |pairedIntegrand N lo hi g S u| ≤
      (∏ s ∈ Sᶜ, |dirichletKernel (N s) (u s)|) * ((∏ s ∈ S, (1 / h s)) * C_S) := fun u hu ↦
    pairedIntegrand_pointwise_bound N S lo hi hlo_hi a_box b_box hbox hg_bd W hW_nn hW_empty hvar
      (fun s hs ↦ by simpa only [I_S, h, hs, ↓reduceIte, Set.mem_Ioo] using hu s trivial)
      (fun s hs ↦ by simpa only [I_S, hs, ↓reduceIte] using hu s trivial)
  have hD_bd : ∀ u : Fin d → ℝ,
      (∏ s ∈ Sᶜ, |dirichletKernel (N s) (u s)|) * ((∏ s ∈ S, (1 / h s)) * C_S) ≤
        (∏ s ∈ Sᶜ, ((N s : ℝ) + 1)) * ((∏ s ∈ S, (1 / h s)) * C_S) := fun u ↦
    mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ abs_dirichletKernel_le (N s) _)
      hconst_nn
  have hRHS_int : IntegrableOn (fun u : Fin d → ℝ ↦
      (∏ s ∈ Sᶜ, |dirichletKernel (N s) (u s)|) * ((∏ s ∈ S, (1 / h s)) * C_S))
      (Set.univ.pi I_S) := integrableOn_pi_of_bounded hIS_meas hIS_fin
    ((Finset.measurable_prod _ fun s _ ↦ (continuous_abs.comp
      (continuous_dirichletKernel (N s))).measurable.comp (measurable_pi_apply s)).mul
      measurable_const) fun u _ ↦ by
        rw [abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hconst_nn)]
        exact hD_bd u
  have hΦ_abs_int : IntegrableOn (fun u ↦ |pairedIntegrand N lo hi g S u|) (Set.univ.pi I_S) :=
    integrableOn_pi_of_bounded hIS_meas hIS_fin
      (continuous_abs.measurable.comp (measurable_pairedIntegrand N lo hi hg_meas S))
      fun u hu ↦ by rw [abs_abs]; exact (hpt_bd u hu).trans (hD_bd u)
  calc |∫ u in Set.univ.pi I_S, pairedIntegrand N lo hi g S u|
      ≤ ∫ u in Set.univ.pi I_S, |pairedIntegrand N lo hi g S u| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ u in Set.univ.pi I_S,
          (∏ s ∈ Sᶜ, |dirichletKernel (N s) (u s)|) * ((∏ s ∈ S, (1 / h s)) * C_S) :=
        MeasureTheory.setIntegral_mono_on hΦ_abs_int hRHS_int
          (MeasurableSet.univ_pi hIS_meas) hpt_bd
    _ = ((∏ s ∈ S, (1 / h s)) * C_S) * ∫ u in Set.univ.pi I_S,
          ∏ s : Fin d, (if s ∈ S then (1 : ℝ) else |dirichletKernel (N s) (u s)|) := by
        rw [MeasureTheory.integral_mul_const, mul_comm]; congr 1
        refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi hIS_meas) fun u _ ↦ ?_
        rw [← Finset.prod_subset (Finset.subset_univ Sᶜ)]
        · exact Finset.prod_congr rfl fun s hs ↦ by simp [Finset.mem_compl.mp hs]
        · intro s _ hs; simp [Finset.mem_compl.not.mp hs]
    _ = ((∏ s ∈ S, (1 / h s)) * C_S) *
          ∏ s : Fin d, ∫ t in I_S s, (if s ∈ S then (1 : ℝ) else |dirichletKernel (N s) t|) := by
        rw [restrict_univ_pi_eq_measure_pi I_S, MeasureTheory.integral_fintype_prod_eq_prod
          (fun s t ↦ if s ∈ S then (1 : ℝ) else |dirichletKernel (N s) t|)]
    _ = (∏ s ∈ Sᶜ, ∫ t in Set.Icc (a_box s) (b_box s), |dirichletKernel (N s) t|) * C_S := by
        have hsplit : ∏ s : Fin d, ∫ t in I_S s,
            (if s ∈ S then (1 : ℝ) else |dirichletKernel (N s) t|) = (∏ s ∈ S, h s) *
              ∏ s ∈ Sᶜ, ∫ t in Set.Icc (a_box s) (b_box s), |dirichletKernel (N s) t| := by
          rw [← Finset.prod_mul_prod_compl S]; congr 1
          · exact Finset.prod_congr rfl fun s hs ↦ by
              simp only [I_S, hs, ↓reduceIte, MeasureTheory.setIntegral_const, Measure.real_def,
                Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hh_pos s).le, smul_eq_mul,
                mul_one]
          · exact Finset.prod_congr rfl fun s hs ↦ by
              simp only [I_S, Finset.mem_compl.mp hs, ↓reduceIte]
        have hcancel : (∏ s ∈ S, (1 / h s)) * (∏ s ∈ S, h s) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun s _ ↦ one_div_mul_cancel (hh_pos s).ne'
        rw [hsplit]
        calc _ = ((∏ s ∈ S, (1 / h s)) * (∏ s ∈ S, h s)) * ((∏ s ∈ Sᶜ, ∫ t in Set.Icc (a_box s)
              (b_box s), |dirichletKernel (N s) t|) * C_S) := by ring
          _ = _ := by rw [hcancel, one_mul]

end MultipleFourier
