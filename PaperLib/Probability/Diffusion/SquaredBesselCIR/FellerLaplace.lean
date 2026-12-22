module

public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.SkorokhodSpace.Cylindrical
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Feller Branching Laplace Exponent, Backward Kolmogorov PDE, and Path-Law Uniqueness

This module develops the analytic Laplace-transform machinery for the zero-linear-drift Feller
branching diffusion with immigration
$\mathrm{d}X_t = c\,\mathrm{d}t + \sqrt{2 a X_t}\,\mathrm{d}W_t$ ($a \ge 0$, $c \ge 0$)
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.fellerLaplacePsi`, `ProbabilityTheory.fellerLaplaceFactor`,
  `ProbabilityTheory.fellerLaplaceSpaceTime`: the Laplace exponent $\psi_a(h, \lambda)$,
  immigration prefactor $\Phi_{a,c}(h, \lambda)$, and space-time exponential martingale
  test function $F(r, x) = \Phi_{a,c}(t - r, \lambda)\,e^{-\psi_a(t - r, \lambda) x}$.
* `ProbabilityTheory.hasDerivAt_fellerLaplaceSpaceTime_time`,
  `ProbabilityTheory.hasDerivAt_fellerLaplaceSpaceTime_space`,
  `ProbabilityTheory.hasDerivAt_deriv_fellerLaplaceSpaceTime_space`,
  `ProbabilityTheory.hasDerivAt_deriv_deriv_fellerLaplaceSpaceTime_space`,
  `ProbabilityTheory.fellerLaplaceSpaceTime_pde`: exact time and spatial derivatives and
  the backward Kolmogorov equation $\partial_r F + c\,\partial_x F + a x\,\partial_{xx} F = 0$.
* `ProbabilityTheory.abs_fellerLaplaceSpaceTime_le`,
  `ProbabilityTheory.abs_deriv_fellerLaplaceSpaceTime_time_le`,
  `ProbabilityTheory.abs_deriv_fellerLaplaceSpaceTime_space_le`,
  `ProbabilityTheory.abs_deriv_deriv_fellerLaplaceSpaceTime_space_le`,
  `ProbabilityTheory.abs_deriv_third_fellerLaplaceSpaceTime_space_le`,
  `ProbabilityTheory.abs_fellerLaplaceSpaceTime_time_taylor_le`,
  `ProbabilityTheory.abs_fellerLaplaceSpaceTime_space_taylor_le`: uniform derivative bounds and
  second/third-order Taylor remainder bounds on $r \le t$, $x \ge 0$.
* `ProbabilityTheory.measure_eq_of_integral_exp_neg_sum_eq`,
  `ProbabilityTheory.measure_eq_of_feller_exp_martingale`: multivariate half-space Laplace
  transform uniqueness and Skorokhod path-law uniqueness from the Feller exponential transition
  identity.
* `ProbabilityTheory.dirac_zero_feller_exp_identity`,
  `ProbabilityTheory.not_dirac_zero_feller_exp_identity_of_pos_drift`: positive and negative
  Dirac-path witnesses.

## References

* Miguel González, Pedro Martín-Chávez, Inés del Puerto, *Diffusion approximation of controlled
  branching processes using limit theorems for random step processes*, arXiv:2112.09887 (2021)
  (source licensed under CC BY 4.0).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

public section

noncomputable section

namespace ProbabilityTheory

/-! ### Private elementary exponential and Taylor remainder helpers -/

private lemma mul_exp_neg_le_one (z : ℝ) : z * Real.exp (-z) ≤ 1 := by
  have h1 : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  simpa [← Real.exp_add] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-z)).le

private lemma sq_mul_exp_neg_le_two {z : ℝ} (hz : 0 ≤ z) : z ^ 2 * Real.exp (-z) ≤ 2 := by
  have h0 := Real.sum_le_exp_of_nonneg hz 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at h0
  have h1 : z ^ 2 * Real.exp (-z) ≤ 2 * Real.exp z * Real.exp (-z) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h2 : 2 * Real.exp z * Real.exp (-z) = 2 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

private lemma abs_taylor_order2_of_lt {f f' f'' : ℝ → ℝ} {x y M : ℝ} (hxy : x < y)
    (hf : ∀ s ∈ Icc x y, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ Icc x y, HasDerivAt f' (f'' s) s)
    (hM : ∀ s ∈ Icc x y, |f'' s| ≤ M) :
    |f y - f x - f' x * (y - x)| ≤ M / 2 * (y - x) ^ 2 := by
  let h : ℝ → ℝ := fun s ↦ f y - f s - f' s * (y - s)
  let g : ℝ → ℝ := fun s ↦ (y - s) ^ 2
  have hh : ∀ s ∈ Icc x y, HasDerivAt h (-f'' s * (y - s)) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun u ↦ y - u) (-1) s := (hasDerivAt_id s).const_sub y
    exact (((hf s hs).const_sub (f y)).sub ((hf' s hs).fun_mul hsub)).congr_deriv (by ring)
  have hg : ∀ s : ℝ, HasDerivAt g (-2 * (y - s)) s := fun s ↦
    (((hasDerivAt_id s).const_sub y).pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]; ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g (fun s ↦ -2 * (y - s)) hxy
    (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s) h
    (fun s ↦ -f'' s * (y - s)) (fun s hs ↦ (hh s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hh s (Ioo_subset_Icc_self hs))
  have hval : f y - f x - f' x * (y - x) = f'' c / 2 * (y - x) ^ 2 := by
    have h0 : (0 - (y - x) ^ 2) * (-f'' c * (y - c)) =
        (0 - (f y - f x - f' x * (y - x))) * (-2 * (y - c)) := by simpa [h, g] using hratio.symm
    have h1 : (y - c) * (2 * (f y - f x - f' x * (y - x)) - f'' c * (y - x) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hcy | h2
    · exact absurd hcy (sub_ne_zero.mpr (ne_of_gt hc.2))
    · linarith
  rw [hval, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (sq_nonneg (y - x))]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hM c (Ioo_subset_Icc_self hc)) (by norm_num)) (sq_nonneg _)

private lemma abs_taylor_order2_le {f f' f'' : ℝ → ℝ} {x y M : ℝ}
    (hf : ∀ s ∈ uIcc x y, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ uIcc x y, HasDerivAt f' (f'' s) s)
    (hM : ∀ s ∈ uIcc x y, |f'' s| ≤ M) :
    |f y - f x - f' x * (y - x)| ≤ M / 2 * (y - x) ^ 2 := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [uIcc_of_le hxy.le] at hf hf' hM
    exact abs_taylor_order2_of_lt hxy hf hf' hM
  · simp
  · rw [uIcc_comm, uIcc_of_le hyx.le] at hf hf' hM
    have hneg := abs_taylor_order2_of_lt (f := fun s ↦ f (-s)) (f' := fun s ↦ -f' (-s))
      (f'' := fun s ↦ f'' (-s)) (neg_lt_neg hyx)
      (fun s hs ↦ by
        have h1 : HasDerivAt (fun u ↦ f (-u)) (f' (-s) * (-1)) s :=
          (hf (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
        exact h1.congr_deriv (by ring))
      (fun s hs ↦ by
        have h1 : HasDerivAt (fun u ↦ -f' (-u)) (-(f'' (-s) * (-1))) s :=
          ((hf' (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)).neg
        exact h1.congr_deriv (by ring))
      (fun s hs ↦ hM (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have hlhs : f (- -y) - f (- -x) - -f' (- -x) * (-y - -x) = f y - f x - f' x * (y - x) := by
      simp only [neg_neg]; ring
    have hrhs : M / 2 * (-y - -x) ^ 2 = M / 2 * (y - x) ^ 2 := by ring
    rwa [hlhs, hrhs] at hneg

private lemma abs_taylor_order3_of_lt {f f' f'' f''' : ℝ → ℝ} {x y M : ℝ} (hxy : x < y)
    (hf : ∀ s ∈ Icc x y, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ Icc x y, HasDerivAt f' (f'' s) s)
    (hf'' : ∀ s ∈ Icc x y, HasDerivAt f'' (f''' s) s) (hM : ∀ s ∈ Icc x y, |f''' s| ≤ M) :
    |f y - f x - f' x * (y - x) - (1 / 2) * f'' x * (y - x) ^ 2| ≤ M / 6 * |y - x| ^ 3 := by
  let h : ℝ → ℝ := fun s ↦ f y - f s - f' s * (y - s) - (1 / 2) * f'' s * (y - s) ^ 2
  let g : ℝ → ℝ := fun s ↦ (y - s) ^ 3
  have hh : ∀ s ∈ Icc x y, HasDerivAt h (-(1 / 2) * f''' s * (y - s) ^ 2) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun u ↦ y - u) (-1) s := (hasDerivAt_id s).const_sub y
    have h3 := ((hf'' s hs).const_mul (1 / 2)).fun_mul (hsub.pow 2)
    exact ((((hf s hs).const_sub (f y)).sub ((hf' s hs).fun_mul hsub)).sub h3).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]; ring)
  have hg : ∀ s : ℝ, HasDerivAt g (-3 * (y - s) ^ 2) s := fun s ↦
    (((hasDerivAt_id s).const_sub y).pow 3).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, id_eq]; ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g (fun s ↦ -3 * (y - s) ^ 2)
    hxy (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s) h
    (fun s ↦ -(1 / 2) * f''' s * (y - s) ^ 2) (fun s hs ↦ (hh s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hh s (Ioo_subset_Icc_self hs))
  have hval : h x = f''' c / 6 * (y - x) ^ 3 := by
    have h0 : (0 - (y - x) ^ 3) * (-(1 / 2) * f''' c * (y - c) ^ 2) =
        (0 - h x) * (-3 * (y - c) ^ 2) := by
      have hhy : h y = 0 := by simp [h]
      have hgy : g y = 0 := by simp [g]
      simpa [hhy, hgy, g] using hratio.symm
    have h1 : (y - c) ^ 2 * (6 * h x - f''' c * (y - x) ^ 3) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hcy | h2
    · exact absurd hcy (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hc.2)))
    · linarith
  change |h x| ≤ M / 6 * |y - x| ^ 3
  rw [hval, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hM c (Ioo_subset_Icc_self hc)) (by norm_num))
    (pow_nonneg (abs_nonneg _) 3)

private lemma abs_taylor_order3_le {f f' f'' f''' : ℝ → ℝ} {x y M : ℝ}
    (hf : ∀ s ∈ uIcc x y, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ uIcc x y, HasDerivAt f' (f'' s) s)
    (hf'' : ∀ s ∈ uIcc x y, HasDerivAt f'' (f''' s) s) (hM : ∀ s ∈ uIcc x y, |f''' s| ≤ M) :
    |f y - f x - f' x * (y - x) - (1 / 2) * f'' x * (y - x) ^ 2| ≤ M / 6 * |y - x| ^ 3 := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [uIcc_of_le hxy.le] at hf hf' hf'' hM
    exact abs_taylor_order3_of_lt hxy hf hf' hf'' hM
  · simp
  · rw [uIcc_comm, uIcc_of_le hyx.le] at hf hf' hf'' hM
    have hneg := abs_taylor_order3_of_lt (f := fun s ↦ f (-s)) (f' := fun s ↦ -f' (-s))
      (f'' := fun s ↦ f'' (-s)) (f''' := fun s ↦ -f''' (-s)) (neg_lt_neg hyx)
      (fun s hs ↦ by
        have h1 : HasDerivAt (fun u ↦ f (-u)) (f' (-s) * (-1)) s :=
          (hf (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
        exact h1.congr_deriv (by ring))
      (fun s hs ↦ by
        have h1 : HasDerivAt (fun u ↦ -f' (-u)) (-(f'' (-s) * (-1))) s :=
          ((hf' (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)).neg
        exact h1.congr_deriv (by ring))
      (fun s hs ↦ by
        have h1 : HasDerivAt (fun u ↦ f'' (-u)) (f''' (-s) * (-1)) s :=
          (hf'' (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
        exact h1.congr_deriv (by ring))
      (fun s hs ↦ by rw [abs_neg]; exact hM (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have hlhs : f (- -y) - f (- -x) - -f' (- -x) * (-y - -x) -
        (1 / 2) * f'' (- -x) * (-y - -x) ^ 2 =
        f y - f x - f' x * (y - x) - (1 / 2) * f'' x * (y - x) ^ 2 := by
      simp only [neg_neg]; ring
    have hrhs : M / 6 * |-y - -x| ^ 3 = M / 6 * |y - x| ^ 3 := by
      rw [show -y - -x = -(y - x) by ring, abs_neg]
    rwa [hlhs, hrhs] at hneg

/-! ### Laplace exponent `fellerLaplacePsi` -/

/-- Laplace exponent map $\psi_a(h, \lambda) = \frac{\lambda}{1 + a \lambda h}$ for the
zero-linear-drift Feller branching diffusion
$\mathrm{d}X_t = c\,\mathrm{d}t + \sqrt{2a X_t}\,\mathrm{d}W_t$. -/
def fellerLaplacePsi (a h lam : ℝ) : ℝ := lam / (1 + a * lam * h)

/-- Function-level unfolding lemma for `ProbabilityTheory.fellerLaplacePsi`. -/
theorem fellerLaplacePsi_def (a h : ℝ) :
    fellerLaplacePsi a h = fun lam ↦ lam / (1 + a * lam * h) := by rfl

/-- Pointwise evaluation lemma for `ProbabilityTheory.fellerLaplacePsi`. -/
@[simp, grind =]
theorem fellerLaplacePsi_apply (a h lam : ℝ) :
    fellerLaplacePsi a h lam = lam / (1 + a * lam * h) := by rfl

/-- At lag $h = 0$, the Feller Laplace exponent reduces to $\psi_a(0, \lambda) = \lambda$. -/
theorem fellerLaplacePsi_zero_h (a lam : ℝ) : fellerLaplacePsi a 0 lam = lam := by simp

/-- Nonnegativity of $\psi_a(h, \lambda)$ for $a, h, \lambda \ge 0$. -/
theorem fellerLaplacePsi_nonneg {a h lam : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hlam : 0 ≤ lam) :
    0 ≤ fellerLaplacePsi a h lam := by rw [fellerLaplacePsi_apply]; positivity

/-- Strict positivity of $\psi_a(h, \lambda)$ for $a, h \ge 0$ and $\lambda > 0$. -/
theorem fellerLaplacePsi_pos {a h lam : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hlam : 0 < lam) :
    0 < fellerLaplacePsi a h lam := by rw [fellerLaplacePsi_apply]; positivity

/-- Upper bound $\psi_a(h, \lambda) \le \lambda$ for $a, h, \lambda \ge 0$. -/
theorem fellerLaplacePsi_le {a h lam : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hlam : 0 ≤ lam) :
    fellerLaplacePsi a h lam ≤ lam := by
  rw [fellerLaplacePsi_apply]
  exact div_le_self hlam (by linarith [mul_nonneg (mul_nonneg ha hlam) hh])

/-- Time-lag derivative $\partial_h \psi_a(h, \lambda) = -a \psi_a(h, \lambda)^2$ whenever
$1 + a \lambda h \neq 0$. -/
theorem hasDerivAt_fellerLaplacePsi {a h lam : ℝ} (hd : 1 + a * lam * h ≠ 0) :
    HasDerivAt (fun u ↦ fellerLaplacePsi a u lam) (-a * fellerLaplacePsi a h lam ^ 2) h := by
  have hden : HasDerivAt (fun u ↦ 1 + a * lam * u) (a * lam) h := by
    simpa using ((hasDerivAt_id h).const_mul (a * lam)).const_add 1
  have hq : HasDerivAt (fun u ↦ lam / (1 + a * lam * u))
      ((0 * (1 + a * lam * h) - lam * (a * lam)) / (1 + a * lam * h) ^ 2) h :=
    (hasDerivAt_const h lam).div hden hd
  simpa only [fellerLaplacePsi_apply] using hq.congr_deriv (by field_simp; ring)

/-! ### Laplace immigration prefactor `fellerLaplaceFactor` -/

/-- Laplace immigration prefactor
$\Phi_{a,c}(h, \lambda) = e^{-c \lambda h}$ if $a = 0$ and
$(1 + a \lambda h)^{-c/a}$ if $a \neq 0$. -/
def fellerLaplaceFactor (a c h lam : ℝ) : ℝ :=
  if a = 0 then Real.exp (-c * lam * h) else (1 + a * lam * h) ^ (-(c / a))

/-- Function-level unfolding lemma for `ProbabilityTheory.fellerLaplaceFactor`. -/
theorem fellerLaplaceFactor_def (a c h : ℝ) :
    fellerLaplaceFactor a c h =
      fun lam ↦ if a = 0 then Real.exp (-c * lam * h) else (1 + a * lam * h) ^ (-(c / a)) := by rfl

/-- Pointwise evaluation lemma for `ProbabilityTheory.fellerLaplaceFactor`. -/
@[simp, grind =]
theorem fellerLaplaceFactor_apply (a c h lam : ℝ) :
    fellerLaplaceFactor a c h lam =
      if a = 0 then Real.exp (-c * lam * h) else (1 + a * lam * h) ^ (-(c / a)) := by rfl

/-- At lag $h = 0$, the immigration prefactor satisfies $\Phi_{a,c}(0, \lambda) = 1$. -/
theorem fellerLaplaceFactor_zero_h (a c lam : ℝ) : fellerLaplaceFactor a c 0 lam = 1 := by
  rw [fellerLaplaceFactor_apply]; split_ifs <;> simp

/-- Strict positivity of $\Phi_{a,c}(h, \lambda)$ for $a, h, \lambda \ge 0$. -/
theorem fellerLaplaceFactor_pos {a c h lam : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hlam : 0 ≤ lam) :
    0 < fellerLaplaceFactor a c h lam := by
  rw [fellerLaplaceFactor_apply]
  split_ifs
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos (by positivity) _

/-- Upper bound $\Phi_{a,c}(h, \lambda) \le 1$ for $a, c, h, \lambda \ge 0$. -/
theorem fellerLaplaceFactor_le_one {a c h lam : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (hlam : 0 ≤ lam) :
    fellerLaplaceFactor a c h lam ≤ 1 := by
  rw [fellerLaplaceFactor_apply]
  split_ifs with ha0
  · exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc hlam])
  · exact Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [mul_nonneg (mul_nonneg ha hlam) hh])
      (neg_nonpos.mpr (div_nonneg hc ha))

/-- Time-lag derivative $\partial_h \Phi_{a,c}(h, \lambda) = -c \psi_a(h, \lambda)
\Phi_{a,c}(h, \lambda)$ for all $a \in \mathbb{R}$ (both $a = 0$ and $a \neq 0$) whenever
$1 + a \lambda h > 0$. -/
theorem hasDerivAt_fellerLaplaceFactor {a c h lam : ℝ} (hd : 0 < 1 + a * lam * h) :
    HasDerivAt (fun u ↦ fellerLaplaceFactor a c u lam)
      (-c * fellerLaplacePsi a h lam * fellerLaplaceFactor a c h lam) h := by
  by_cases ha0 : a = 0
  · subst ha0
    have hfn : (fun u ↦ fellerLaplaceFactor 0 c u lam) = fun u ↦ Real.exp (-c * lam * u) := by
      ext u; simp
    rw [hfn]
    have h1 : HasDerivAt (fun u ↦ -c * lam * u) (-c * lam) h := by
      simpa using (hasDerivAt_id h).const_mul (-c * lam)
    convert h1.exp using 1
    simp [fellerLaplacePsi_apply, fellerLaplaceFactor_apply]; ring
  · have hfn : (fun u ↦ fellerLaplaceFactor a c u lam) =
        fun u ↦ (1 + a * lam * u) ^ (-(c / a)) := by
      ext u; simp [ha0]
    rw [hfn]
    have hden : HasDerivAt (fun u ↦ 1 + a * lam * u) (a * lam) h := by
      simpa using ((hasDerivAt_id h).const_mul (a * lam)).const_add 1
    refine (hden.rpow_const (p := -(c / a)) (Or.inl hd.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hd.ne', fellerLaplacePsi_apply, fellerLaplaceFactor_apply,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 ha0)]
    have hd' : 1 + a * lam * h ≠ 0 := hd.ne'
    field_simp

/-! ### Space-time Laplace test function and backward Kolmogorov PDE -/

/-- Space-time Laplace martingale test function
$F(r, x) = \Phi_{a,c}(t - r, \lambda)\,e^{-\psi_a(t - r, \lambda) x}$. -/
def fellerLaplaceSpaceTime (a c t lam r x : ℝ) : ℝ :=
  fellerLaplaceFactor a c (t - r) lam * Real.exp (-fellerLaplacePsi a (t - r) lam * x)

/-- Function-level unfolding lemma for `ProbabilityTheory.fellerLaplaceSpaceTime`. -/
theorem fellerLaplaceSpaceTime_def (a c t lam r : ℝ) :
    fellerLaplaceSpaceTime a c t lam r =
      fun x ↦ fellerLaplaceFactor a c (t - r) lam *
        Real.exp (-fellerLaplacePsi a (t - r) lam * x) := by rfl

/-- Pointwise evaluation lemma for `ProbabilityTheory.fellerLaplaceSpaceTime`. -/
@[simp, grind =]
theorem fellerLaplaceSpaceTime_apply (a c t lam r x : ℝ) :
    fellerLaplaceSpaceTime a c t lam r x =
      fellerLaplaceFactor a c (t - r) lam * Real.exp (-fellerLaplacePsi a (t - r) lam * x) := by rfl

/-- Terminal value $F(t, x) = e^{-\lambda x}$. -/
theorem fellerLaplaceSpaceTime_self (a c t lam x : ℝ) :
    fellerLaplaceSpaceTime a c t lam t x = Real.exp (-lam * x) := by
  rw [fellerLaplaceSpaceTime_apply, sub_self, fellerLaplaceFactor_zero_h,
    fellerLaplacePsi_zero_h, one_mul]

/-- Nonnegativity of $F(r, x)$ for $a, \lambda \ge 0$ and $r \le t$. -/
theorem fellerLaplaceSpaceTime_nonneg {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hrt : r ≤ t) :
    0 ≤ fellerLaplaceSpaceTime a c t lam r x := by
  rw [fellerLaplaceSpaceTime_apply]
  exact mul_nonneg (fellerLaplaceFactor_pos ha (sub_nonneg.mpr hrt) hlam).le (Real.exp_pos _).le

/-- Upper bound $F(r, x) \le 1$ for $a, c, \lambda \ge 0$, $r \le t$, and $x \ge 0$. -/
theorem fellerLaplaceSpaceTime_le_one {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hx : 0 ≤ x) :
    fellerLaplaceSpaceTime a c t lam r x ≤ 1 := by
  rw [fellerLaplaceSpaceTime_apply]
  have h1 := fellerLaplaceFactor_le_one ha hc (sub_nonneg.mpr hrt) hlam
  have h2 : Real.exp (-fellerLaplacePsi a (t - r) lam * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [fellerLaplacePsi_nonneg ha (sub_nonneg.mpr hrt) hlam])
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one _)

private lemma hasDerivAt_fellerLaplaceSpaceTime_time_of_pos {a c t lam r x : ℝ}
    (hd : 0 < 1 + a * lam * (t - r)) :
    HasDerivAt (fun u ↦ fellerLaplaceSpaceTime a c t lam u x)
      ((c * fellerLaplacePsi a (t - r) lam - a * x * fellerLaplacePsi a (t - r) lam ^ 2) *
        fellerLaplaceSpaceTime a c t lam r x) r := by
  have hsub : HasDerivAt (fun u ↦ t - u) (-1) r := (hasDerivAt_id r).const_sub t
  have hΦ : HasDerivAt (fun u ↦ fellerLaplaceFactor a c (t - u) lam)
      (-c * fellerLaplacePsi a (t - r) lam * fellerLaplaceFactor a c (t - r) lam * (-1)) r :=
    (hasDerivAt_fellerLaplaceFactor (c := c) hd).comp r hsub
  have hψ : HasDerivAt (fun u ↦ fellerLaplacePsi a (t - u) lam)
      (-a * fellerLaplacePsi a (t - r) lam ^ 2 * (-1)) r :=
    (hasDerivAt_fellerLaplacePsi hd.ne').comp r hsub
  have hexp : HasDerivAt (fun u ↦ Real.exp (-fellerLaplacePsi a (t - u) lam * x))
      (Real.exp (-fellerLaplacePsi a (t - r) lam * x) *
        (-(-a * fellerLaplacePsi a (t - r) lam ^ 2 * (-1)) * x)) r :=
    (hψ.neg.mul_const x).exp
  simpa only [fellerLaplaceSpaceTime_apply] using (hΦ.fun_mul hexp).congr_deriv (by ring)

/-- Exact time derivative of $F(r, x) = \Phi_{a,c}(t - r, \lambda)\,e^{-\psi_a(t - r, \lambda) x}$
for $a \ge 0$, $\lambda \ge 0$, and $r \le t$. -/
theorem hasDerivAt_fellerLaplaceSpaceTime_time {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hrt : r ≤ t) :
    HasDerivAt (fun u ↦ fellerLaplaceSpaceTime a c t lam u x)
      ((c * fellerLaplacePsi a (t - r) lam - a * x * fellerLaplacePsi a (t - r) lam ^ 2) *
        fellerLaplaceSpaceTime a c t lam r x) r := by
  have htr : 0 ≤ t - r := sub_nonneg.mpr hrt
  exact hasDerivAt_fellerLaplaceSpaceTime_time_of_pos (by positivity)

/-- Exact first spatial derivative of $F(r, x)$. -/
theorem hasDerivAt_fellerLaplaceSpaceTime_space (a c t lam r x : ℝ) :
    HasDerivAt (fun y ↦ fellerLaplaceSpaceTime a c t lam r y)
      (-fellerLaplacePsi a (t - r) lam * fellerLaplaceSpaceTime a c t lam r x) x := by
  have h1 : HasDerivAt (fun y ↦ -fellerLaplacePsi a (t - r) lam * y)
      (-fellerLaplacePsi a (t - r) lam) x := by
    simpa using (hasDerivAt_id x).const_mul (-fellerLaplacePsi a (t - r) lam)
  simpa only [fellerLaplaceSpaceTime_apply] using
    (h1.exp.const_mul (fellerLaplaceFactor a c (t - r) lam)).congr_deriv (by ring)

/-- Exact second spatial derivative of $F(r, x)$. -/
theorem hasDerivAt_deriv_fellerLaplaceSpaceTime_space (a c t lam r x : ℝ) :
    HasDerivAt (deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r y))
      (fellerLaplacePsi a (t - r) lam ^ 2 * fellerLaplaceSpaceTime a c t lam r x) x := by
  have hfn : deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r y) =
      fun y ↦ -fellerLaplacePsi a (t - r) lam * fellerLaplaceSpaceTime a c t lam r y :=
    funext fun y ↦ (hasDerivAt_fellerLaplaceSpaceTime_space a c t lam r y).deriv
  rw [hfn]
  exact ((hasDerivAt_fellerLaplaceSpaceTime_space a c t lam r x).const_mul
    (-fellerLaplacePsi a (t - r) lam)).congr_deriv (by ring)

/-- Exact third spatial derivative of $F(r, x)$. -/
theorem hasDerivAt_deriv_deriv_fellerLaplaceSpaceTime_space (a c t lam r x : ℝ) :
    HasDerivAt (deriv (deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r y)))
      (-fellerLaplacePsi a (t - r) lam ^ 3 * fellerLaplaceSpaceTime a c t lam r x) x := by
  have hfn : deriv (deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r y)) =
      fun y ↦ fellerLaplacePsi a (t - r) lam ^ 2 * fellerLaplaceSpaceTime a c t lam r y :=
    funext fun y ↦ (hasDerivAt_deriv_fellerLaplaceSpaceTime_space a c t lam r y).deriv
  rw [hfn]
  exact ((hasDerivAt_fellerLaplaceSpaceTime_space a c t lam r x).const_mul
    (fellerLaplacePsi a (t - r) lam ^ 2)).congr_deriv (by ring)

/-- **Backward Kolmogorov PDE** for the Feller space-time Laplace test function:
$\partial_r F(r, x) + c\,\partial_x F(r, x) + a x\,\partial_{xx} F(r, x) = 0$. -/
theorem fellerLaplaceSpaceTime_pde {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hrt : r ≤ t) :
    deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u x) r +
      c * deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r y) x +
      a * x * deriv (deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r y)) x = 0 := by
  rw [(hasDerivAt_fellerLaplaceSpaceTime_time ha hlam hrt).deriv,
    (hasDerivAt_fellerLaplaceSpaceTime_space a c t lam r x).deriv,
    (hasDerivAt_deriv_fellerLaplaceSpaceTime_space a c t lam r x).deriv]
  ring

private lemma hasDerivAt_deriv_fellerLaplaceSpaceTime_time {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hrt : r ≤ t) :
    HasDerivAt (deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u x))
      ((c * (a + c) * fellerLaplacePsi a (t - r) lam ^ 2 -
        2 * a * (a + c) * x * fellerLaplacePsi a (t - r) lam ^ 3 +
        a ^ 2 * x ^ 2 * fellerLaplacePsi a (t - r) lam ^ 4) *
        fellerLaplaceSpaceTime a c t lam r x) r := by
  have htr : 0 ≤ t - r := sub_nonneg.mpr hrt
  have hd : 0 < 1 + a * lam * (t - r) := by positivity
  have hev : ∀ᶠ u in 𝓝 r, 0 < 1 + a * lam * (t - u) :=
    (by fun_prop : ContinuousAt (fun u ↦ 1 + a * lam * (t - u)) r).eventually (lt_mem_nhds hd)
  have heq : deriv (fun w ↦ fellerLaplaceSpaceTime a c t lam w x) =ᶠ[𝓝 r]
      fun u ↦ (c * fellerLaplacePsi a (t - u) lam - a * x * fellerLaplacePsi a (t - u) lam ^ 2) *
        fellerLaplaceSpaceTime a c t lam u x :=
    hev.mono fun u hu ↦ (hasDerivAt_fellerLaplaceSpaceTime_time_of_pos hu).deriv
  have hsub : HasDerivAt (fun u ↦ t - u) (-1) r := (hasDerivAt_id r).const_sub t
  have hψ : HasDerivAt (fun u ↦ fellerLaplacePsi a (t - u) lam)
      (a * fellerLaplacePsi a (t - r) lam ^ 2) r :=
    (show HasDerivAt (fun u ↦ fellerLaplacePsi a (t - u) lam) _ r from
      (hasDerivAt_fellerLaplacePsi hd.ne').comp r hsub).congr_deriv (by ring)
  have hcoeff := (hψ.const_mul c).sub ((hψ.pow 2).const_mul (a * x))
  have hF := hasDerivAt_fellerLaplaceSpaceTime_time (c := c) (x := x) ha hlam hrt
  exact ((hcoeff.fun_mul hF).congr_of_eventuallyEq heq).congr_deriv
    (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, Pi.pow_apply]; ring)

/-! ### Uniform derivative bounds and Taylor remainder bounds -/

/-- Uniform bound $|F(r, x)| \le 1$ on $r \le t$, $x \ge 0$. -/
theorem abs_fellerLaplaceSpaceTime_le {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hx : 0 ≤ x) :
    |fellerLaplaceSpaceTime a c t lam r x| ≤ 1 := by
  rw [abs_of_nonneg (fellerLaplaceSpaceTime_nonneg ha hlam hrt)]
  exact fellerLaplaceSpaceTime_le_one ha hc hlam hrt hx

/-- Uniform bound $|\partial_r F(r, x)| \le (a + c)\lambda$ on $r \le t$, $x \ge 0$. -/
theorem abs_deriv_fellerLaplaceSpaceTime_time_le {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hx : 0 ≤ x) :
    |deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u x) r| ≤ (a + c) * lam := by
  rw [(hasDerivAt_fellerLaplaceSpaceTime_time ha hlam hrt).deriv]
  set ψ := fellerLaplacePsi a (t - r) lam
  set Φ := fellerLaplaceFactor a c (t - r) lam
  have htr : 0 ≤ t - r := sub_nonneg.mpr hrt
  have hψ_nn : 0 ≤ ψ := fellerLaplacePsi_nonneg ha htr hlam
  have hψ_le : ψ ≤ lam := fellerLaplacePsi_le ha htr hlam
  have hΦ_nn : 0 ≤ Φ := (fellerLaplaceFactor_pos ha htr hlam).le
  have hΦ_le : Φ ≤ 1 := fellerLaplaceFactor_le_one ha hc htr hlam
  have hF_nn : 0 ≤ fellerLaplaceSpaceTime a c t lam r x :=
    fellerLaplaceSpaceTime_nonneg ha hlam hrt
  have hF_le : fellerLaplaceSpaceTime a c t lam r x ≤ 1 :=
    fellerLaplaceSpaceTime_le_one ha hc hlam hrt hx
  have h1 : |c * ψ * fellerLaplaceSpaceTime a c t lam r x| ≤ c * lam := by
    rw [abs_of_nonneg (by positivity)]
    exact (by gcongr : c * ψ * fellerLaplaceSpaceTime a c t lam r x ≤ c * lam * 1).trans_eq
      (mul_one _)
  have h2 : |a * x * ψ ^ 2 * fellerLaplaceSpaceTime a c t lam r x| ≤ a * lam := by
    have hrew : a * x * ψ ^ 2 * fellerLaplaceSpaceTime a c t lam r x =
        a * ψ * Φ * ((ψ * x) * Real.exp (-(ψ * x))) := by
      rw [fellerLaplaceSpaceTime_apply]
      change a * x * ψ ^ 2 * (Φ * Real.exp (-ψ * x)) = _; ring
    rw [hrew, abs_of_nonneg (by positivity)]
    have hze := mul_exp_neg_le_one (ψ * x)
    exact (by gcongr : a * ψ * Φ * ((ψ * x) * Real.exp (-(ψ * x))) ≤ a * lam * 1 * 1).trans_eq
      (by ring)
  rw [show (c * ψ - a * x * ψ ^ 2) * fellerLaplaceSpaceTime a c t lam r x =
    c * ψ * fellerLaplaceSpaceTime a c t lam r x -
      a * x * ψ ^ 2 * fellerLaplaceSpaceTime a c t lam r x by ring]
  linarith [abs_sub (c * ψ * fellerLaplaceSpaceTime a c t lam r x)
    (a * x * ψ ^ 2 * fellerLaplaceSpaceTime a c t lam r x)]

private lemma abs_fellerLaplacePsi_pow_mul_spaceTime_le {a c t lam r x : ℝ} (n : ℕ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hx : 0 ≤ x) :
    |fellerLaplacePsi a (t - r) lam ^ n * fellerLaplaceSpaceTime a c t lam r x| ≤ lam ^ n := by
  have hψ_nn := fellerLaplacePsi_nonneg ha (sub_nonneg.mpr hrt) hlam
  have hψ_le := fellerLaplacePsi_le ha (sub_nonneg.mpr hrt) hlam
  have hF_nn : 0 ≤ fellerLaplaceSpaceTime a c t lam r x :=
    fellerLaplaceSpaceTime_nonneg ha hlam hrt
  have hF_le := fellerLaplaceSpaceTime_le_one ha hc hlam hrt hx
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hψ_nn n) hF_nn)]
  exact (by gcongr : fellerLaplacePsi a (t - r) lam ^ n * fellerLaplaceSpaceTime a c t lam r x ≤
    lam ^ n * 1).trans_eq (mul_one _)

/-- Uniform bound $|\partial_x F(r, x)| \le \lambda$ on $r \le t$, $x \ge 0$. -/
theorem abs_deriv_fellerLaplaceSpaceTime_space_le {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hx : 0 ≤ x) :
    |deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r y) x| ≤ lam := by
  rw [(hasDerivAt_fellerLaplaceSpaceTime_space a c t lam r x).deriv, neg_mul, abs_neg]
  simpa only [pow_one] using abs_fellerLaplacePsi_pow_mul_spaceTime_le 1 ha hc hlam hrt hx

/-- Uniform bound $|\partial_{xx} F(r, x)| \le \lambda^2$ on $r \le t$, $x \ge 0$. -/
theorem abs_deriv_deriv_fellerLaplaceSpaceTime_space_le {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hx : 0 ≤ x) :
    |deriv (deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r y)) x| ≤ lam ^ 2 := by
  rw [(hasDerivAt_deriv_fellerLaplaceSpaceTime_space a c t lam r x).deriv]
  exact abs_fellerLaplacePsi_pow_mul_spaceTime_le 2 ha hc hlam hrt hx

/-- Uniform bound $|\partial_{xxx} F(r, x)| \le \lambda^3$ on $r \le t$, $x \ge 0$. -/
theorem abs_deriv_third_fellerLaplaceSpaceTime_space_le {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hx : 0 ≤ x) :
    |deriv (deriv (deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r y))) x| ≤ lam ^ 3 := by
  rw [(hasDerivAt_deriv_deriv_fellerLaplaceSpaceTime_space a c t lam r x).deriv, neg_mul, abs_neg]
  exact abs_fellerLaplacePsi_pow_mul_spaceTime_le 3 ha hc hlam hrt hx

private lemma abs_second_time_deriv_le {a c t lam r x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hx : 0 ≤ x) :
    |(c * (a + c) * fellerLaplacePsi a (t - r) lam ^ 2 -
        2 * a * (a + c) * x * fellerLaplacePsi a (t - r) lam ^ 3 +
        a ^ 2 * x ^ 2 * fellerLaplacePsi a (t - r) lam ^ 4) *
        fellerLaplaceSpaceTime a c t lam r x| ≤ 4 * (a + c) ^ 2 * lam ^ 2 := by
  set ψ := fellerLaplacePsi a (t - r) lam
  set Φ := fellerLaplaceFactor a c (t - r) lam
  have htr : 0 ≤ t - r := sub_nonneg.mpr hrt
  have hψ_nn : 0 ≤ ψ := fellerLaplacePsi_nonneg ha htr hlam
  have hψ_le : ψ ≤ lam := fellerLaplacePsi_le ha htr hlam
  have hΦ_nn : 0 ≤ Φ := (fellerLaplaceFactor_pos ha htr hlam).le
  have hΦ_le : Φ ≤ 1 := fellerLaplaceFactor_le_one ha hc htr hlam
  have hF_nn : 0 ≤ fellerLaplaceSpaceTime a c t lam r x :=
    fellerLaplaceSpaceTime_nonneg ha hlam hrt
  have hF_le := fellerLaplaceSpaceTime_le_one ha hc hlam hrt hx
  have h1 : |c * (a + c) * ψ ^ 2 * fellerLaplaceSpaceTime a c t lam r x| ≤
      c * (a + c) * lam ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact (by gcongr : c * (a + c) * ψ ^ 2 * fellerLaplaceSpaceTime a c t lam r x ≤
      c * (a + c) * lam ^ 2 * 1).trans_eq (mul_one _)
  have h2 : |2 * a * (a + c) * x * ψ ^ 3 * fellerLaplaceSpaceTime a c t lam r x| ≤
      2 * a * (a + c) * lam ^ 2 := by
    have hrew : 2 * a * (a + c) * x * ψ ^ 3 * fellerLaplaceSpaceTime a c t lam r x =
        2 * a * (a + c) * ψ ^ 2 * Φ * ((ψ * x) * Real.exp (-(ψ * x))) := by
      rw [fellerLaplaceSpaceTime_apply]
      change 2 * a * (a + c) * x * ψ ^ 3 * (Φ * Real.exp (-ψ * x)) = _; ring
    rw [hrew, abs_of_nonneg (by positivity)]
    have hze := mul_exp_neg_le_one (ψ * x)
    exact (by gcongr : 2 * a * (a + c) * ψ ^ 2 * Φ * ((ψ * x) * Real.exp (-(ψ * x))) ≤
      2 * a * (a + c) * lam ^ 2 * 1 * 1).trans_eq (by ring)
  have h3 : |a ^ 2 * x ^ 2 * ψ ^ 4 * fellerLaplaceSpaceTime a c t lam r x| ≤
      2 * a ^ 2 * lam ^ 2 := by
    have hrew : a ^ 2 * x ^ 2 * ψ ^ 4 * fellerLaplaceSpaceTime a c t lam r x =
        a ^ 2 * ψ ^ 2 * Φ * ((ψ * x) ^ 2 * Real.exp (-(ψ * x))) := by
      rw [fellerLaplaceSpaceTime_apply]
      change a ^ 2 * x ^ 2 * ψ ^ 4 * (Φ * Real.exp (-ψ * x)) = _; ring
    rw [hrew, abs_of_nonneg (by positivity)]
    have hz2e := sq_mul_exp_neg_le_two (mul_nonneg hψ_nn hx)
    exact (by gcongr : a ^ 2 * ψ ^ 2 * Φ * ((ψ * x) ^ 2 * Real.exp (-(ψ * x))) ≤
      a ^ 2 * lam ^ 2 * 1 * 2).trans_eq (by ring)
  rw [show (c * (a + c) * ψ ^ 2 - 2 * a * (a + c) * x * ψ ^ 3 + a ^ 2 * x ^ 2 * ψ ^ 4) *
      fellerLaplaceSpaceTime a c t lam r x =
      (c * (a + c) * ψ ^ 2 * fellerLaplaceSpaceTime a c t lam r x -
        2 * a * (a + c) * x * ψ ^ 3 * fellerLaplaceSpaceTime a c t lam r x) +
      a ^ 2 * x ^ 2 * ψ ^ 4 * fellerLaplaceSpaceTime a c t lam r x by ring]
  have htri1 := abs_add_le
    (c * (a + c) * ψ ^ 2 * fellerLaplaceSpaceTime a c t lam r x -
      2 * a * (a + c) * x * ψ ^ 3 * fellerLaplaceSpaceTime a c t lam r x)
    (a ^ 2 * x ^ 2 * ψ ^ 4 * fellerLaplaceSpaceTime a c t lam r x)
  have htri2 := abs_sub
    (c * (a + c) * ψ ^ 2 * fellerLaplaceSpaceTime a c t lam r x)
    (2 * a * (a + c) * x * ψ ^ 3 * fellerLaplaceSpaceTime a c t lam r x)
  have hcoeff : c * (a + c) + 2 * a * (a + c) + 2 * a ^ 2 ≤ 4 * (a + c) ^ 2 := by
    nlinarith [mul_nonneg ha hc, sq_nonneg c]
  nlinarith [sq_nonneg lam]

/-- Uniform second-order Taylor remainder bound in time for $F(r, x)$ on $r_1 \le r_2 \le t$,
$x \ge 0$:
$|F(r_2, x) - F(r_1, x) - \partial_r F(r_1, x)(r_2 - r_1)|
\le 2(a + c)^2 \lambda^2 (r_2 - r_1)^2$. -/
theorem abs_fellerLaplaceSpaceTime_time_taylor_le {a c t lam r₁ r₂ x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hr : r₁ ≤ r₂) (hr₂t : r₂ ≤ t) (hx : 0 ≤ x) :
    |fellerLaplaceSpaceTime a c t lam r₂ x - fellerLaplaceSpaceTime a c t lam r₁ x -
        deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u x) r₁ * (r₂ - r₁)| ≤
      2 * (a + c) ^ 2 * lam ^ 2 * (r₂ - r₁) ^ 2 := by
  have hbd := abs_taylor_order2_le
    (f := fun u ↦ fellerLaplaceSpaceTime a c t lam u x)
    (f' := deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u x))
    (f'' := fun u ↦ (c * (a + c) * fellerLaplacePsi a (t - u) lam ^ 2 -
      2 * a * (a + c) * x * fellerLaplacePsi a (t - u) lam ^ 3 +
      a ^ 2 * x ^ 2 * fellerLaplacePsi a (t - u) lam ^ 4) *
      fellerLaplaceSpaceTime a c t lam u x)
    (x := r₁) (y := r₂) (M := 4 * (a + c) ^ 2 * lam ^ 2)
    (fun s hs ↦ by
      rw [uIcc_of_le hr] at hs
      have h := hasDerivAt_fellerLaplaceSpaceTime_time (c := c) (x := x) ha hlam (hs.2.trans hr₂t)
      rw [h.deriv]; exact h)
    (fun s hs ↦ by
      rw [uIcc_of_le hr] at hs
      exact hasDerivAt_deriv_fellerLaplaceSpaceTime_time ha hlam (hs.2.trans hr₂t))
    (fun s hs ↦ by
      rw [uIcc_of_le hr] at hs
      exact abs_second_time_deriv_le ha hc hlam (hs.2.trans hr₂t) hx)
  linarith

/-- Uniform second/third-order spatial Taylor remainder bound for $F(r, x)$ on $r \le t$,
$x, y \ge 0$:
$|F(r, y) - F(r, x) - \partial_x F(r, x)(y - x) - \tfrac{1}{2} \partial_{xx} F(r, x)(y - x)^2|
\le \min\bigl(\lambda^2 (y - x)^2, \tfrac{\lambda^3}{6} |y - x|^3\bigr)$. -/
theorem abs_fellerLaplaceSpaceTime_space_taylor_le {a c t lam r x y : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hrt : r ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |fellerLaplaceSpaceTime a c t lam r y - fellerLaplaceSpaceTime a c t lam r x -
        deriv (fun z ↦ fellerLaplaceSpaceTime a c t lam r z) x * (y - x) -
        (1 / 2) * deriv (deriv (fun z ↦ fellerLaplaceSpaceTime a c t lam r z)) x * (y - x) ^ 2| ≤
      min (lam ^ 2 * (y - x) ^ 2) (lam ^ 3 / 6 * |y - x| ^ 3) := by
  have hs_nn : ∀ s ∈ uIcc x y, 0 ≤ s := fun s hs ↦ (le_min hx hy).trans hs.1
  have hd1 : ∀ s ∈ uIcc x y, HasDerivAt (fun z ↦ fellerLaplaceSpaceTime a c t lam r z)
      (deriv (fun z ↦ fellerLaplaceSpaceTime a c t lam r z) s) s := fun s _ ↦ by
    have h := hasDerivAt_fellerLaplaceSpaceTime_space a c t lam r s; rw [h.deriv]; exact h
  have hd2 : ∀ s ∈ uIcc x y, HasDerivAt (deriv (fun z ↦ fellerLaplaceSpaceTime a c t lam r z))
      (deriv (deriv (fun z ↦ fellerLaplaceSpaceTime a c t lam r z)) s) s := fun s _ ↦ by
    have h := hasDerivAt_deriv_fellerLaplaceSpaceTime_space a c t lam r s; rw [h.deriv]; exact h
  refine le_min ?_ ?_
  · have h2 := abs_taylor_order2_le hd1 hd2 fun s hs ↦
      abs_deriv_deriv_fellerLaplaceSpaceTime_space_le ha hc hlam hrt (hs_nn s hs)
    have hterm : |(1 / 2) * deriv (deriv (fun z ↦ fellerLaplaceSpaceTime a c t lam r z)) x *
        (y - x) ^ 2| ≤ lam ^ 2 / 2 * (y - x) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg (y - x))]
      nlinarith [abs_deriv_deriv_fellerLaplaceSpaceTime_space_le ha hc hlam hrt hx,
        sq_nonneg (y - x)]
    linarith [abs_sub
      (fellerLaplaceSpaceTime a c t lam r y - fellerLaplaceSpaceTime a c t lam r x -
        deriv (fun z ↦ fellerLaplaceSpaceTime a c t lam r z) x * (y - x))
      ((1 / 2) * deriv (deriv (fun z ↦ fellerLaplaceSpaceTime a c t lam r z)) x * (y - x) ^ 2)]
  · exact abs_taylor_order3_le hd1 hd2
      (fun s _ ↦ by
        have h := hasDerivAt_deriv_deriv_fellerLaplaceSpaceTime_space a c t lam r s
        rw [h.deriv]; exact h)
      (fun s hs ↦ abs_deriv_third_fellerLaplaceSpaceTime_space_le ha hc hlam hrt (hs_nn s hs))

/-! ### Multivariate Laplace uniqueness and Skorokhod path-law uniqueness -/

/-- **Multivariate Laplace transform uniqueness on $[0, \infty)^r$**: two probability measures on
$\mathbb{R}^r$ supported almost surely on $[0, \infty)^r$ whose Laplace transforms agree for all
nonnegative frequency vectors $\lambda \in [0, \infty)^r$ are equal. -/
theorem measure_eq_of_integral_exp_neg_sum_eq {r : ℕ} {μ ν : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ∀ i : Fin r, 0 ≤ x i) (hν : ∀ᵐ x ∂ν, ∀ i : Fin r, 0 ≤ x i)
    (heq : ∀ lam : Fin r → ℝ, (∀ i, 0 ≤ lam i) →
      ∫ x, Real.exp (- ∑ i, lam i * x i) ∂μ = ∫ x, Real.exp (- ∑ i, lam i * x i) ∂ν) :
    μ = ν := by
  let φ : (Fin r → ℝ) → (Fin r → ℝ) := fun x i ↦ Real.exp (- x i)
  let ψ : (Fin r → ℝ) → (Fin r → ℝ) := fun y i ↦ - Real.log (y i)
  have hφ : Measurable φ := by fun_prop
  have hψ : Measurable ψ := by fun_prop
  have hψφ : ψ ∘ φ = id := by ext x i; simp [φ, ψ]
  let K : Set (Fin r → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hmap_supp : ∀ {ρ : Measure (Fin r → ℝ)}, (∀ᵐ x ∂ρ, ∀ i, 0 ≤ x i) → (ρ.map φ) Kᶜ = 0 :=
    fun hρ ↦ by
      rw [Measure.map_apply hφ hK_meas.compl]
      exact ae_iff.mp (hρ.mono fun x hx ↦ by
        simp only [K, Set.mem_univ_pi, Set.mem_Icc]
        exact fun i ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx i))⟩)
  have : IsFiniteMeasure (μ.map φ) := Measure.isFiniteMeasure_map μ φ
  have : IsFiniteMeasure (ν.map φ) := Measure.isFiniteMeasure_map ν φ
  have hmap_eq : μ.map φ = ν.map φ := by
    refine TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hK (hmap_supp hμ)
      (hmap_supp hν) fun n ↦ ?_
    have hcont : Continuous fun y : Fin r → ℝ ↦ ∏ i, y i ^ n i := by fun_prop
    rw [integral_map hφ.aemeasurable hcont.aestronglyMeasurable,
      integral_map hφ.aemeasurable hcont.aestronglyMeasurable]
    have hprod_eq : ∀ x : Fin r → ℝ,
        ∏ i, φ x i ^ n i = Real.exp (- ∑ i, (n i : ℝ) * x i) := fun x ↦ by
      simp_rw [φ, ← Real.exp_natCast_mul, ← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hprod_eq]
    exact heq (fun i ↦ (n i : ℝ)) (fun i ↦ Nat.cast_nonneg _)
  calc μ = μ.map id := Measure.map_id.symm
    _ = (μ.map φ).map ψ := by rw [Measure.map_map hψ hφ, hψφ]
    _ = (ν.map φ).map ψ := by rw [hmap_eq]
    _ = ν.map id := by rw [Measure.map_map hψ hφ, hψφ]
    _ = ν := Measure.map_id

/-- **Feller exponential martingale law uniqueness on `SkorokhodSpace ℝ`**: two probability
measures on `SkorokhodSpace ℝ` starting at $0$ a.s., supported on nonnegative paths, and
satisfying the Feller exponential transition identity for all finite past grids and $\lambda > 0$
are equal. -/
theorem measure_eq_of_feller_exp_martingale {a c : ℝ} (ha : 0 ≤ a)
    {μ ν : Measure (SkorokhodSpace ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : ∀ᵐ x ∂μ, x 0 = 0) (hν0 : ∀ᵐ x ∂ν, x 0 = 0)
    (hμ_nn : ∀ᵐ x ∂μ, ∀ t : ℝ≥0, 0 ≤ x t) (hν_nn : ∀ᵐ x ∂ν, ∀ t : ℝ≥0, 0 ≤ x t)
    (hμ_id : ∀ (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (lam : ℝ) (m : Fin r → ℝ),
      s ≤ u → 0 < lam → (∀ i, t i ≤ s) → (∀ i, 0 ≤ m i) →
      ∫ x, Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-lam * x u) ∂μ =
        fellerLaplaceFactor a c ((u : ℝ) - s) lam *
          ∫ x, Real.exp (- ∑ i, m i * x (t i)) *
            Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) lam * x s) ∂μ)
    (hν_id : ∀ (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (lam : ℝ) (m : Fin r → ℝ),
      s ≤ u → 0 < lam → (∀ i, t i ≤ s) → (∀ i, 0 ≤ m i) →
      ∫ x, Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-lam * x u) ∂ν =
        fellerLaplaceFactor a c ((u : ℝ) - s) lam *
          ∫ x, Real.exp (- ∑ i, m i * x (t i)) *
            Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) lam * x s) ∂ν) :
    μ = ν := by
  have hmono_eq : ∀ (r : ℕ) (t : Fin r → ℝ≥0), Monotone t →
      ∀ (lam : Fin r → ℝ), (∀ i, 0 ≤ lam i) →
        ∫ x, Real.exp (- ∑ i, lam i * x (t i)) ∂μ =
          ∫ x, Real.exp (- ∑ i, lam i * x (t i)) ∂ν := by
    intro r
    induction r with
    | zero => intro t _ lam _; simp
    | succ r ih =>
      intro t ht lam hlam
      let t' : Fin r → ℝ≥0 := t ∘ Fin.castSucc
      let lam' : Fin r → ℝ := lam ∘ Fin.castSucc
      let u : ℝ≥0 := t (Fin.last r)
      let θ : ℝ := lam (Fin.last r)
      have hsplit : ∀ x : SkorokhodSpace ℝ,
          Real.exp (- ∑ i, lam i * x (t i)) =
            Real.exp (- ∑ i, lam' i * x (t' i)) * Real.exp (-θ * x u) := fun x ↦ by
        rw [Fin.sum_univ_castSucc, neg_add, Real.exp_add]; simp [t', lam', u, θ]
      simp_rw [hsplit]
      rcases eq_or_lt_of_le (hlam (Fin.last r)) with hθ0 | hθ_pos
      · have hθ0' : θ = 0 := hθ0.symm
        simp only [hθ0', neg_zero, zero_mul, Real.exp_zero, mul_one]
        exact ih t' (fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij))
          lam' (fun i ↦ hlam i.castSucc)
      · cases r with
        | zero =>
          rw [hμ_id 0 t' 0 u θ lam' bot_le hθ_pos (fun i ↦ i.elim0) (fun i ↦ i.elim0),
            hν_id 0 t' 0 u θ lam' bot_le hθ_pos (fun i ↦ i.elim0) (fun i ↦ i.elim0)]
          congr 1
          have hone : ∀ {ρ : Measure (SkorokhodSpace ℝ)} [IsProbabilityMeasure ρ],
              (∀ᵐ x ∂ρ, x 0 = 0) →
              ∫ x, Real.exp (- ∑ i : Fin 0, lam' i * x (t' i)) *
                Real.exp (-fellerLaplacePsi a ((u : ℝ) - (0 : ℝ≥0)) θ * x 0) ∂ρ = 1 :=
            fun {ρ} _ hρ0 ↦ by
              have hcongr : (fun x : SkorokhodSpace ℝ ↦
                  Real.exp (- ∑ i : Fin 0, lam' i * x (t' i)) *
                    Real.exp (-fellerLaplacePsi a ((u : ℝ) - (0 : ℝ≥0)) θ * x 0)) =ᵐ[ρ]
                  fun _ ↦ 1 := hρ0.mono fun x hx ↦ by simp [hx]
              rw [integral_congr_ae hcongr]; simp
          rw [hone hμ0, hone hν0]
        | succ k =>
          let s : ℝ≥0 := t' (Fin.last k)
          have hsu : s ≤ u := ht (Fin.le_last _)
          have hti : ∀ i : Fin (k + 1), t' i ≤ s := fun i ↦
            ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
          rw [hμ_id (k + 1) t' s u θ lam' hsu hθ_pos hti (fun i ↦ hlam i.castSucc),
            hν_id (k + 1) t' s u θ lam' hsu hθ_pos hti (fun i ↦ hlam i.castSucc)]
          congr 1
          let ψv : ℝ := fellerLaplacePsi a ((u : ℝ) - s) θ
          have hψ_nn : 0 ≤ ψv :=
            fellerLaplacePsi_nonneg ha (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu)) hθ_pos.le
          let lam'' : Fin (k + 1) → ℝ := fun i ↦
            if i = Fin.last k then lam' i + ψv else lam' i
          have hlam'' : ∀ i, 0 ≤ lam'' i := fun i ↦ by
            dsimp only [lam'']; split_ifs
            · exact add_nonneg (hlam i.castSucc) hψ_nn
            · exact hlam i.castSucc
          have hcomb : ∀ x : SkorokhodSpace ℝ,
              Real.exp (- ∑ i, lam' i * x (t' i)) *
                  Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) θ * x s) =
                Real.exp (- ∑ i, lam'' i * x (t' i)) := fun x ↦ by
            rw [← Real.exp_add]; congr 1
            have hsum_eq : ∑ i : Fin (k + 1), lam'' i * x (t' i) =
                (∑ i : Fin (k + 1), lam' i * x (t' i)) + ψv * x s := by
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              have hcast : ∑ i : Fin k, lam'' i.castSucc * x (t' i.castSucc) =
                  ∑ i : Fin k, lam' i.castSucc * x (t' i.castSucc) :=
                Finset.sum_congr rfl fun i _ ↦ by simp [lam'', Fin.castSucc_ne_last]
              rw [hcast]
              have hlast : lam'' (Fin.last k) = lam' (Fin.last k) + ψv := by
                dsimp only [lam'']; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
              rw [hlast]; dsimp only [s]; ring
            dsimp only [ψv] at hsum_eq; linarith
          simp_rw [hcomb]
          exact ih t' (fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)) lam'' hlam''
  refine SkorokhodSpace.measure_eq_of_map_eval fun r t ↦ ?_
  let eval : SkorokhodSpace ℝ → (Fin r → ℝ) := fun x i ↦ x (t i)
  have heval : Measurable eval := Measurable.of_eval fun i ↦ SkorokhodSpace.measurable_eval (t i)
  have : IsProbabilityMeasure (μ.map eval) :=
    (Measure.isProbabilityMeasure_map_iff heval.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map eval) :=
    (Measure.isProbabilityMeasure_map_iff heval.aemeasurable).mpr inferInstance
  have hS : MeasurableSet {y : Fin r → ℝ | ∀ i : Fin r, 0 ≤ y i} := by
    rw [show {y : Fin r → ℝ | ∀ i : Fin r, 0 ≤ y i} =
      ⋂ i : Fin r, {y : Fin r → ℝ | (0 : ℝ) ≤ y i} by ext y; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  refine measure_eq_of_integral_exp_neg_sum_eq
    ((ae_map_iff heval.aemeasurable hS).mpr (hμ_nn.mono fun x hx i ↦ hx (t i)))
    ((ae_map_iff heval.aemeasurable hS).mpr (hν_nn.mono fun x hx i ↦ hx (t i)))
    fun lam hlam ↦ ?_
  have hcont : Continuous (fun y : Fin r → ℝ ↦ Real.exp (- ∑ i, lam i * y i)) := by fun_prop
  rw [integral_map heval.aemeasurable hcont.aestronglyMeasurable,
    integral_map heval.aemeasurable hcont.aestronglyMeasurable]
  let σ := Tuple.sort t
  have hsum_perm : ∀ x : SkorokhodSpace ℝ,
      ∑ i, lam i * x (t i) = ∑ j, lam (σ j) * x (t (σ j)) := fun x ↦
    (Equiv.sum_comp σ fun i ↦ lam i * x (t i)).symm
  simp_rw [eval, hsum_perm]
  exact hmono_eq r (t ∘ σ) (Tuple.monotone_sort t) (lam ∘ σ) fun j ↦ hlam (σ j)

/-! ### Base and sharpness witnesses -/

private lemma stronglyMeasurable_exp_past_mul {r : ℕ} (t : Fin r → ℝ≥0) (m : Fin r → ℝ)
    (v : ℝ≥0) (θ : ℝ) :
    StronglyMeasurable (fun x : SkorokhodSpace ℝ ↦
      Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-θ * x v)) :=
  ((Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
    (SkorokhodSpace.measurable_eval (t i)).const_mul (m i)).neg).mul
    (Real.continuous_exp.measurable.comp
      ((SkorokhodSpace.measurable_eval v).const_mul (-θ)))).stronglyMeasurable

/-- Base witness: the Dirac measure on the identically zero path in `SkorokhodSpace ℝ` satisfies
the Feller exponential transition identity with zero diffusion ($a = 0$) and zero drift
($c = 0$). -/
theorem dirac_zero_feller_exp_identity (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (lam : ℝ)
    (m : Fin r → ℝ) :
    ∫ x, Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-lam * x u)
        ∂(Measure.dirac (0 : SkorokhodSpace ℝ)) =
      fellerLaplaceFactor 0 0 ((u : ℝ) - s) lam *
        ∫ x, Real.exp (- ∑ i, m i * x (t i)) *
          Real.exp (-fellerLaplacePsi 0 ((u : ℝ) - s) lam * x s)
          ∂(Measure.dirac (0 : SkorokhodSpace ℝ)) := by
  rw [integral_dirac' _ _ (stronglyMeasurable_exp_past_mul t m u lam),
    integral_dirac' _ _ (stronglyMeasurable_exp_past_mul t m s (fellerLaplacePsi 0 ((u : ℝ) -
      s) lam))]
  simp

/-- Sharpness witness: the Dirac measure on the identically zero path in `SkorokhodSpace ℝ` does
not satisfy the Feller exponential transition identity for $a = 0$ and strictly positive drift
$c = 1$. -/
theorem not_dirac_zero_feller_exp_identity_of_pos_drift :
    ¬ (∀ (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (lam : ℝ) (m : Fin r → ℝ),
      s ≤ u → 0 < lam → (∀ i, t i ≤ s) → (∀ i, 0 ≤ m i) →
      ∫ x, Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-lam * x u)
          ∂(Measure.dirac (0 : SkorokhodSpace ℝ)) =
        fellerLaplaceFactor 0 1 ((u : ℝ) - s) lam *
          ∫ x, Real.exp (- ∑ i, m i * x (t i)) *
            Real.exp (-fellerLaplacePsi 0 ((u : ℝ) - s) lam * x s)
            ∂(Measure.dirac (0 : SkorokhodSpace ℝ))) := by
  intro h
  have h1 := h 0 Fin.elim0 0 1 1 Fin.elim0 zero_le_one zero_lt_one
    (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  rw [integral_dirac' _ _ (stronglyMeasurable_exp_past_mul Fin.elim0 Fin.elim0 1 1),
    integral_dirac' _ _
      (stronglyMeasurable_exp_past_mul Fin.elim0 Fin.elim0 0
        (fellerLaplacePsi 0 ((1 : ℝ≥0) - (0 : ℝ≥0)) 1))] at h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Real.exp_zero,
    SkorokhodSpace.zero_apply, mul_zero, mul_one, fellerLaplaceFactor_apply, ↓reduceIte,
    NNReal.coe_one, NNReal.coe_zero, sub_zero] at h1
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end ProbabilityTheory

end

end
