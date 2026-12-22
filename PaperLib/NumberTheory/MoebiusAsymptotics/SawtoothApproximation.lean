module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.MoebiusAsymptotics.SiegelWalfisz
import PaperLib.NumberTheory.MoebiusAsymptotics.UniformExpSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Fourier Approximation of $\widetilde{B}_1$ and Davenport's Dyadic Block Bound

This module develops truncated Fourier approximations to the first periodic Bernoulli function
$\widetilde{B}_1$ and proves Davenport's (1937) uniform dyadic block estimate for the Möbius
sawtooth series:

1. **Truncated Fourier approximations to $\widetilde{B}_1$**: defines the odd $1$-periodic
   trigonometric polynomial `Real.sawtoothFourierPartial` and establishes both the Fejér–Dirichlet
   decay estimate $\lvert \widetilde{B}_1(t) - S_M(t) \rvert \le (2\,M\,\lVert t \rVert)^{-1}$ for
   $0 < \lVert t \rVert$ and the uniform Gibbs bound
   $\lvert \widetilde{B}_1(t) - S_M(t) \rvert \le 2$.
2. **Davenport's dyadic block estimate**: proves
   `Real.exists_abs_sum_Ioc_moebius_div_periodicBernoulli_le`, bounding dyadic blocks
   $\sum_{M < k \le N} (\mu(k)/k)\,\widetilde{B}_1(k\theta)$ by $O((\log K)^{-2})$ uniformly in
   $\theta \in \mathbb{R}$, treating minor arcs via Fourier smoothing, pigeonhole counting of small
   fractional parts, and `CircleMethod.exists_norm_moebiusExpSum_poly_bound`, and major arcs via
   piecewise affine Abel summation against `ArithmeticFunction.exists_moebius_ap_poly_bound`.

## Main declarations

- `Real.sawtoothFourierPartial`, `Real.sawtoothFourierPartial_def`,
  `Real.sawtoothFourierPartial_zero`, `Real.sawtoothFourierPartial_neg`,
  `Real.sawtoothFourierPartial_add_intCast`, `Real.sawtoothFourierPartial_add_one`,
  `Real.sawtoothFourierPartial_periodic`, `Real.continuous_sawtoothFourierPartial`:
  Fourier partial sums of $\widetilde{B}_1$ and basic properties.
- `Real.abs_periodicBernoulli_one_sub_sawtoothFourierPartial_le_inv`,
  `Real.abs_periodicBernoulli_one_sub_sawtoothFourierPartial_le`:
  distance-dependent and uniform approximation estimates for $\widetilde{B}_1$.
- `Real.exists_abs_sum_Ioc_moebius_div_periodicBernoulli_le`: Davenport's uniform dyadic
  block estimate.

## Source correspondence

- Davenport (1937), *On some infinite series involving arithmetical functions (II)*,
  Quart. J. Math. Oxford Ser. 8, 313–320.

## References

* Joel L. Schiff, *The Arithmetic Fourier Transform*, arXiv:2012.06963 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction.Moebius

private lemma abel_sum_Ioc {R : Type*} [CommRing R] (a w : ℕ → R) {M N : ℕ} (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, a n * w n =
      (∑ n ∈ Finset.Icc 1 N, a n) * w N - (∑ n ∈ Finset.Icc 1 M, a n) * w M +
        ∑ n ∈ Finset.Ico M N, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Ioc_succ_top hMN, ih, Finset.sum_Ico_succ_top hMN,
      Finset.sum_Icc_succ_top (Nat.succ_pos N)]
    ring

private lemma eventually_log_rpow_le_rpow {p c : ℝ} (hc : 0 < c) :
    ∀ᶠ X in Filter.atTop, (Real.log X) ^ p ≤ X ^ c := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop p hc).bound zero_lt_one,
    Filter.eventually_gt_atTop (1 : ℝ)] with X hX hX1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul] at hX
  exact hX

private lemma rat_isCoprime_num_den (r : ℚ) : IsCoprime r.num (r.den : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)

private lemma abs_moebius_real_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private lemma inv_sub_succ_inv_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ :=
  sub_nonneg.mpr (inv_anti₀ (by exact_mod_cast hn) (by push_cast; linarith))

/-! ### Section 1: Fourier Partial Sums of the First Periodic Bernoulli Function -/

namespace Real

/-- The $M$-th Fourier partial sum of the first periodic Bernoulli function $\widetilde{B}_1$:
$S_M(t) = -\frac{1}{\pi} \sum_{m=1}^{M} \frac{\sin(2\pi m t)}{m}$. -/
@[expose] noncomputable def sawtoothFourierPartial (M : ℕ) (t : ℝ) : ℝ :=
  -(Real.pi)⁻¹ * ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * t) / (m : ℝ)

/-- Definitional unfolding of `Real.sawtoothFourierPartial`. -/
theorem sawtoothFourierPartial_def (M : ℕ) (t : ℝ) :
    sawtoothFourierPartial M t =
      -(Real.pi)⁻¹ * ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * t) / (m : ℝ) :=
  rfl

/-- Evaluation of `Real.sawtoothFourierPartial` at $t = 0$. -/
@[simp]
theorem sawtoothFourierPartial_zero (M : ℕ) : sawtoothFourierPartial M 0 = 0 := by
  simp [sawtoothFourierPartial_def]

/-- Oddness of `Real.sawtoothFourierPartial`: $S_M(-t) = -S_M(t)$. -/
@[simp]
theorem sawtoothFourierPartial_neg (M : ℕ) (t : ℝ) :
    sawtoothFourierPartial M (-t) = -sawtoothFourierPartial M t := by
  simp [sawtoothFourierPartial_def, mul_neg, Real.sin_neg, neg_div, Finset.sum_neg_distrib]

/-- Integer-shift invariance of `Real.sawtoothFourierPartial`. -/
@[simp]
theorem sawtoothFourierPartial_add_intCast (M : ℕ) (t : ℝ) (z : ℤ) :
    sawtoothFourierPartial M (t + (z : ℝ)) = sawtoothFourierPartial M t := by
  simp only [sawtoothFourierPartial_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsin : Real.sin (2 * Real.pi * (m : ℝ) * (t + (z : ℝ))) =
      Real.sin (2 * Real.pi * (m : ℝ) * t) := by
    rw [mul_add, show 2 * Real.pi * (m : ℝ) * (z : ℝ) = ((m : ℤ) * z : ℤ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.sin_add_int_mul_two_pi _ _
  rw [hsin]

/-- Unit periodicity of `Real.sawtoothFourierPartial`: $S_M(t + 1) = S_M(t)$. -/
@[simp]
theorem sawtoothFourierPartial_add_one (M : ℕ) (t : ℝ) :
    sawtoothFourierPartial M (t + 1) = sawtoothFourierPartial M t := by
  simpa using sawtoothFourierPartial_add_intCast M t 1

/-- The $M$-th sawtooth Fourier partial sum is $1$-periodic on $\mathbb{R}$. -/
theorem sawtoothFourierPartial_periodic (M : ℕ) :
    Function.Periodic (sawtoothFourierPartial M) 1 :=
  sawtoothFourierPartial_add_one M

/-- Continuity of `Real.sawtoothFourierPartial M` on $\mathbb{R}$. -/
theorem continuous_sawtoothFourierPartial (M : ℕ) :
    Continuous (sawtoothFourierPartial M) := by
  rw [funext (sawtoothFourierPartial_def M)]
  fun_prop

private lemma abs_periodicBernoulli_one_le_half (t : ℝ) :
    |Real.periodicBernoulli 1 t| ≤ 1 / 2 := by
  rw [Real.periodicBernoulli_one]
  split_ifs
  · norm_num
  · exact abs_le.mpr ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩

private lemma hasDerivAt_sawtoothFourierPartial (M : ℕ) (t : ℝ) :
    HasDerivAt (sawtoothFourierPartial M)
      (-2 * ∑ m ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (m : ℝ) * t)) t := by
  have hsum : HasDerivAt
      (fun u ↦ ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * u) / (m : ℝ))
      (∑ m ∈ Finset.Icc 1 M, 2 * Real.pi * Real.cos (2 * Real.pi * (m : ℝ) * t)) t := by
    refine HasDerivAt.fun_sum fun m hm ↦ ?_
    have hm0 : (m : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; positivity
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * Real.pi * (m : ℝ) * u))
        (Real.cos (2 * Real.pi * (m : ℝ) * t) * (2 * Real.pi * (m : ℝ))) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * (m : ℝ) * u) (2 * Real.pi * (m : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (m : ℝ))
      exact (Real.hasDerivAt_sin _).comp t hlin
    refine (hsin.div_const (m : ℝ)).congr_deriv ?_
    field_simp
  convert hsum.const_mul (-(Real.pi)⁻¹) using 1
  · ext y; rw [sawtoothFourierPartial_def]
  · rw [← Finset.mul_sum]; field_simp
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by congr 1; ring

private lemma dirichlet_kernel_sin_mul (M : ℕ) (x : ℝ) :
    Real.sin (Real.pi * x) *
        (1 + 2 * ∑ m ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (m : ℝ) * x)) =
      Real.sin ((2 * (M : ℝ) + 1) * Real.pi * x) := by
  have hterm : ∀ m : ℕ, 2 * Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * (m : ℝ) * x) =
      Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x) -
        Real.sin ((2 * (m : ℝ) - 1) * Real.pi * x) := fun m ↦ by
    have h1 : Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x) =
        Real.sin (2 * (m : ℝ) * Real.pi * x) * Real.cos (Real.pi * x) +
          Real.cos (2 * (m : ℝ) * Real.pi * x) * Real.sin (Real.pi * x) := by
      rw [show (2 * (m : ℝ) + 1) * Real.pi * x = 2 * (m : ℝ) * Real.pi * x + Real.pi * x by ring,
        Real.sin_add]
    have h2 : Real.sin ((2 * (m : ℝ) - 1) * Real.pi * x) =
        Real.sin (2 * (m : ℝ) * Real.pi * x) * Real.cos (Real.pi * x) -
          Real.cos (2 * (m : ℝ) * Real.pi * x) * Real.sin (Real.pi * x) := by
      rw [show (2 * (m : ℝ) - 1) * Real.pi * x = 2 * (m : ℝ) * Real.pi * x - Real.pi * x by ring,
        Real.sin_sub]
    have hcos : Real.cos (2 * Real.pi * (m : ℝ) * x) = Real.cos (2 * (m : ℝ) * Real.pi * x) := by
      ring_nf
    rw [hcos]; linarith
  have htelesc : ∑ m ∈ Finset.Icc 1 M,
      (Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x) - Real.sin ((2 * (m : ℝ) - 1) * Real.pi * x)) =
      Real.sin ((2 * (M : ℝ) + 1) * Real.pi * x) - Real.sin (Real.pi * x) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), ih]; push_cast
      have : (2 * ((M : ℝ) + 1) - 1) * Real.pi * x = (2 * (M : ℝ) + 1) * Real.pi * x := by ring
      rw [this]; ring
  calc Real.sin (Real.pi * x) *
          (1 + 2 * ∑ m ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (m : ℝ) * x))
      = Real.sin (Real.pi * x) + ∑ m ∈ Finset.Icc 1 M,
          2 * Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * (m : ℝ) * x) := by
        rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = Real.sin (Real.pi * x) + ∑ m ∈ Finset.Icc 1 M,
          (Real.sin ((2 * (m : ℝ) + 1) * Real.pi * x) -
            Real.sin ((2 * (m : ℝ) - 1) * Real.pi * x)) := by
        congr 1; exact Finset.sum_congr rfl fun m _ ↦ hterm m
    _ = Real.sin ((2 * (M : ℝ) + 1) * Real.pi * x) := by rw [htelesc]; ring

private lemma sin_pi_mul_pos_of_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    0 < Real.sin (Real.pi * x) := by
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) ?_
  have : Real.pi * x ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  linarith [Real.pi_pos]

private lemma sawtooth_err_Ioo_bound (M : ℕ) {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) :
    |Real.periodicBernoulli 1 u - sawtoothFourierPartial M u| ≤
      ((2 * (M : ℝ) + 1) * Real.pi * u)⁻¹ := by
  have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu0.le, by linarith⟩
  have hB_u : Real.periodicBernoulli 1 u = u - 1 / 2 := by
    rw [Real.periodicBernoulli_one, ite_eq_right_iff.mpr (fun h ↦ absurd (hfr ▸ h) hu0.ne'), hfr]
  let f : ℝ → ℝ := fun x ↦ (x - 1 / 2) - sawtoothFourierPartial M x
  have hf_half : f (1 / 2) = 0 := by
    dsimp only [f]; rw [sawtoothFourierPartial_def]
    have hsum0 : ∑ m ∈ Finset.Icc 1 M,
        Real.sin (2 * Real.pi * (m : ℝ) * (1 / 2 : ℝ)) / (m : ℝ) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        rw [show 2 * Real.pi * (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) * Real.pi by ring,
          Real.sin_nat_mul_pi, zero_div]
    rw [hsum0]; ring
  have hf_deriv : ∀ x ∈ Set.Icc u (1 / 2),
      HasDerivAt f (Real.sin ((2 * (M : ℝ) + 1) * Real.pi * x) / Real.sin (Real.pi * x)) x :=
    fun x hx ↦ by
      have hsin_ne := (sin_pi_mul_pos_of_mem_Ioc (lt_of_lt_of_le hu0 hx.1) hx.2).ne'
      refine (((hasDerivAt_id x).sub_const (1 / 2)).sub
        (hasDerivAt_sawtoothFourierPartial M x)).congr_deriv ?_
      rw [eq_div_iff hsin_ne, show (1 - -2 * ∑ m ∈ Finset.Icc 1 M,
          Real.cos (2 * Real.pi * (m : ℝ) * x)) =
          1 + 2 * ∑ m ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (m : ℝ) * x) by ring,
        mul_comm]
      exact dirichlet_kernel_sin_mul M x
  have hint_g : IntervalIntegrable
      (fun x ↦ Real.sin ((2 * (M : ℝ) + 1) * Real.pi * x) / Real.sin (Real.pi * x))
      volume u (1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hu_half.le ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x (hx : x ∈ Set.Icc u (1 / 2)) ↦ ?_
    exact (sin_pi_mul_pos_of_mem_Ioc (lt_of_lt_of_le hu0 hx.1) hx.2).ne'
  have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hf_deriv x (Set.uIcc_of_le hu_half.le ▸ hx)) hint_g).symm
  rw [hf_half, zero_sub] at hftc
  let U : ℝ → ℝ := fun x ↦ (Real.sin (Real.pi * x))⁻¹
  let U' : ℝ → ℝ := fun x ↦ -Real.pi * Real.cos (Real.pi * x) / (Real.sin (Real.pi * x)) ^ 2
  let kM : ℝ := (2 * (M : ℝ) + 1) * Real.pi
  have hkM_pos : 0 < kM := by positivity
  let V : ℝ → ℝ := fun x ↦ -Real.cos (kM * x) / kM
  let V' : ℝ → ℝ := fun x ↦ Real.sin (kM * x)
  have hU_deriv : ∀ x ∈ Set.uIcc u (1 / 2), HasDerivAt U (U' x) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hu_half.le] at hx
    have hsin_d : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
        (Real.cos (Real.pi * x) * Real.pi) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact (Real.hasDerivAt_sin _).comp x hlin
    refine (hsin_d.inv
      (sin_pi_mul_pos_of_mem_Ioc (lt_of_lt_of_le hu0 hx.1) hx.2).ne').congr_deriv ?_
    dsimp only [U']; ring
  have hV_deriv : ∀ x ∈ Set.uIcc u (1 / 2), HasDerivAt V (V' x) x := fun x _ ↦ by
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (kM * y)) (-Real.sin (kM * x) * kM) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ kM * y) kM x := by
        simpa using (hasDerivAt_id x).const_mul kM
      exact (Real.hasDerivAt_cos _).comp x hlin
    refine (hcos.neg.div_const kM).congr_deriv ?_
    dsimp only [V']; field_simp
  have hU'_int : IntervalIntegrable U' volume u (1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hu_half.le ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x (hx : x ∈ Set.Icc u (1 / 2)) ↦ ?_
    exact pow_ne_zero 2 (sin_pi_mul_pos_of_mem_Ioc (lt_of_lt_of_le hu0 hx.1) hx.2).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU_deriv hV_deriv hU'_int
    ((by fun_prop : Continuous V').intervalIntegrable u (1 / 2))
  have hV_half : V (1 / 2) = 0 := by
    dsimp only [V, kM]
    rw [show (2 * (M : ℝ) + 1) * Real.pi * (1 / 2 : ℝ) = (M : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]; ring
  rw [hV_half, mul_zero, zero_sub] at hibp
  have hV_bd : ∀ x : ℝ, |V x| ≤ kM⁻¹ := fun x ↦ by
    dsimp only [V]; rw [abs_div, abs_neg, abs_of_pos hkM_pos, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hkM_pos.le) (Real.abs_cos_le_one _)
  have hUu_pos : 0 ≤ U u := inv_nonneg.mpr (sin_pi_mul_pos_of_mem_Ioc hu0 hu_half.le).le
  have hbd_bdry : |U u * V u| ≤ U u * kM⁻¹ := by
    rw [abs_mul, abs_of_nonneg hUu_pos]; exact mul_le_mul_of_nonneg_left (hV_bd u) hUu_pos
  have hbd_int : |∫ x in u..(1 / 2), U' x * V x| ≤ kM⁻¹ * (U u - U (1 / 2)) := by
    have hmono : ∀ x ∈ Set.Icc u (1 / 2), |U' x * V x| ≤ kM⁻¹ * (-U' x) := fun x hx ↦ by
      have hpx_lo : -(Real.pi / 2) ≤ Real.pi * x := by
        have : 0 < Real.pi * x := mul_pos Real.pi_pos (lt_of_lt_of_le hu0 hx.1)
        linarith [Real.pi_pos]
      have hpx_hi : Real.pi * x ≤ Real.pi / 2 := by nlinarith [hx.2, Real.pi_pos]
      have hcos_nn : 0 ≤ Real.cos (Real.pi * x) := Real.cos_nonneg_of_mem_Icc ⟨hpx_lo, hpx_hi⟩
      have hU'_neg : U' x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hcos_nn) (sq_nonneg _)
      rw [abs_mul, abs_of_nonpos hU'_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hV_bd x) (by linarith)
    have hftc_U : ∫ x in u..(1 / 2), (-U' x) = U u - U (1 / 2) := by
      have h1' := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ (hU_deriv x hx).neg) hU'_int.neg
      simp only [Pi.neg_apply] at h1'; linarith
    refine (intervalIntegral.abs_integral_le_integral_abs hu_half.le).trans
      ((intervalIntegral.integral_mono_on hu_half.le
        (hU'_int.mul_continuousOn ((by fun_prop : Continuous V).continuousOn)).abs
        (hU'_int.neg.const_mul kM⁻¹) hmono).trans_eq ?_)
    rw [intervalIntegral.integral_const_mul, show (∫ x in u..(1 / 2), (-U') x) =
      ∫ x in u..(1 / 2), -U' x from rfl, hftc_U]
  have hU_half : 0 ≤ U (1 / 2) := by
    dsimp only [U]; rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have hfu_eq : |f u| = |-(U u * V u) - ∫ x in u..(1 / 2), U' x * V x| := by
    have h1 : f u = -∫ x in u..(1 / 2), U x * V' x := by
      have : f u = -(-f u) := by ring
      rw [this, hftc]; congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [h1, abs_neg, hibp]
  have htri : |-(U u * V u) - ∫ x in u..(1 / 2), U' x * V x| ≤
      |U u * V u| + |∫ x in u..(1 / 2), U' x * V x| := by
    simpa [sub_eq_add_neg, abs_neg] using
      abs_add_le (-(U u * V u)) (-∫ x in u..(1 / 2), U' x * V x)
  have hsub_le : kM⁻¹ * (U u - U (1 / 2)) ≤ kM⁻¹ * U u :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hkM_pos.le)
  have hjordan : 2 * u ≤ Real.sin (Real.pi * u) := by
    have hpu_pos : 0 < Real.pi * u := mul_pos Real.pi_pos hu0
    have hj := Real.mul_abs_le_abs_sin
      (by rw [abs_of_pos hpu_pos]; nlinarith [Real.pi_pos] : |Real.pi * u| ≤ Real.pi / 2)
    rw [abs_of_pos hpu_pos, abs_of_pos (sin_pi_mul_pos_of_mem_Ioc hu0 hu_half.le)] at hj
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc 2 * u = 2 / Real.pi * (Real.pi * u) := by field_simp
      _ ≤ Real.sin (Real.pi * u) := hj
  have hUu_le : U u ≤ (2 * u)⁻¹ := inv_anti₀ (by positivity) hjordan
  have hfu_b : f u = Real.periodicBernoulli 1 u - sawtoothFourierPartial M u := by
    dsimp only [f]; rw [hB_u]
  rw [← hfu_b, hfu_eq]
  calc |-(U u * V u) - ∫ x in u..(1 / 2), U' x * V x| ≤ 2 * U u * kM⁻¹ := by linarith
    _ ≤ 2 * (2 * u)⁻¹ * kM⁻¹ := by gcongr
    _ = ((2 * (M : ℝ) + 1) * Real.pi * u)⁻¹ := by
        dsimp only [kM]; have := hu0.ne'; have := Real.pi_pos.ne'; field_simp

private lemma abs_periodicBernoulli_one_sub_sawtoothFourierPartial_distInt (M : ℕ) (t : ℝ) :
    |Real.periodicBernoulli 1 t - sawtoothFourierPartial M t| =
      |Real.periodicBernoulli 1 (Real.distInt t) -
        sawtoothFourierPartial M (Real.distInt t)| := by
  rw [Real.distInt_def]
  set z : ℤ := round t
  rcases le_or_gt 0 (t - (z : ℝ)) with hge | hlt
  · rw [abs_of_nonneg hge]
    conv_lhs => rw [show t = (t - (z : ℝ)) + (z : ℝ) by ring]
    rw [Real.periodicBernoulli_add_intCast, sawtoothFourierPartial_add_intCast]
  · rw [abs_of_neg hlt]
    conv_lhs => rw [show t = -(-(t - (z : ℝ))) + (z : ℝ) by ring]
    rw [Real.periodicBernoulli_add_intCast, Real.periodicBernoulli_neg,
      sawtoothFourierPartial_add_intCast, sawtoothFourierPartial_neg]
    simp only [pow_one, neg_one_mul]; rw [neg_sub_neg, abs_sub_comm]

private lemma sawtoothFourierPartial_half (M : ℕ) : sawtoothFourierPartial M (1 / 2) = 0 := by
  rw [sawtoothFourierPartial_def, Finset.sum_eq_zero fun m _ ↦ by
    rw [show 2 * Real.pi * (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) * Real.pi by ring,
      Real.sin_nat_mul_pi, zero_div]]
  ring

private lemma periodicBernoulli_one_half : Real.periodicBernoulli 1 (1 / 2) = 0 := by
  have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr (by norm_num)
  rw [Real.periodicBernoulli_one,
    ite_eq_right_iff.mpr (fun h ↦ by rw [hfr] at h; norm_num at h), hfr]
  norm_num

/-- **Fejér–Dirichlet Decay Estimate for $\widetilde{B}_1$**: for $M \ge 1$ and any $t \in
\mathbb{R}$ with $\lVert t \rVert > 0$,
$\lvert \widetilde{B}_1(t) - S_M(t) \rvert \le (2\,M\,\lVert t \rVert)^{-1}$. -/
theorem abs_periodicBernoulli_one_sub_sawtoothFourierPartial_le_inv (M : ℕ) (hM : 1 ≤ M)
    {t : ℝ} (ht : 0 < Real.distInt t) :
    |Real.periodicBernoulli 1 t - sawtoothFourierPartial M t| ≤
      (2 * (M : ℝ) * Real.distInt t)⁻¹ := by
  rw [abs_periodicBernoulli_one_sub_sawtoothFourierPartial_distInt]
  set u : ℝ := Real.distInt t
  rcases eq_or_lt_of_le (Real.distInt_le_half t) with heq | hlt
  · have hu_half : u = 1 / 2 := heq
    rw [hu_half, periodicBernoulli_one_half, sawtoothFourierPartial_half, sub_zero, abs_zero]
    positivity
  · refine (sawtooth_err_Ioo_bound M ht hlt).trans (inv_anti₀ (by positivity) ?_)
    have hpi_gt : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    exact mul_le_mul_of_nonneg_right (by nlinarith) ht.le

/-- **Uniform Gibbs Bound for Sawtooth Fourier Partial Sums**: for every $M \ge 1$ and every
$t \in \mathbb{R}$, $\lvert \widetilde{B}_1(t) - S_M(t) \rvert \le 2$. -/
theorem abs_periodicBernoulli_one_sub_sawtoothFourierPartial_le (M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    |Real.periodicBernoulli 1 t - sawtoothFourierPartial M t| ≤ 2 := by
  rcases lt_or_ge ((2 * (M : ℝ) + 1)⁻¹) (Real.distInt t) with hgt | hle
  · refine (abs_periodicBernoulli_one_sub_sawtoothFourierPartial_le_inv M hM
      (lt_trans (by positivity) hgt)).trans ?_
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h4M : (4 * (M : ℝ))⁻¹ ≤ Real.distInt t :=
      (inv_anti₀ (by positivity) (by linarith)).trans hgt.le
    have hprod : (1 / 2 : ℝ) ≤ 2 * (M : ℝ) * Real.distInt t :=
      (show (1 / 2 : ℝ) = 2 * (M : ℝ) * (4 * (M : ℝ))⁻¹ by field_simp; norm_num).trans_le
        (mul_le_mul_of_nonneg_left h4M (by positivity))
    exact (inv_anti₀ (by norm_num) hprod).trans_eq (by norm_num)
  · rw [abs_periodicBernoulli_one_sub_sawtoothFourierPartial_distInt]
    set u : ℝ := Real.distInt t
    have hu_nn : 0 ≤ u := Real.distInt_nonneg t
    have hS_le : |sawtoothFourierPartial M u| ≤ 1 := by
      rw [sawtoothFourierPartial_def, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      have hsum : |∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * u) / (m : ℝ)| ≤
          (M : ℝ) * (2 * Real.pi * u) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ m ∈ Finset.Icc 1 M, |Real.sin (2 * Real.pi * (m : ℝ) * u) / (m : ℝ)|
            ≤ ∑ _m ∈ Finset.Icc 1 M, (2 * Real.pi * u) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
              rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
              exact Real.abs_sin_le_abs.trans_eq (by rw [abs_of_nonneg (by positivity)]; ring)
          _ = (M : ℝ) * (2 * Real.pi * u) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h2Mu : 2 * (M : ℝ) * u ≤ 1 :=
        (mul_le_mul_of_nonneg_left hle (by positivity)).trans
          ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
            (mul_inv_cancel₀ (by positivity)))
      calc (Real.pi)⁻¹ * |∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (m : ℝ) * u) / (m : ℝ)|
          ≤ (Real.pi)⁻¹ * ((M : ℝ) * (2 * Real.pi * u)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * (M : ℝ) * u := by field_simp
        _ ≤ 1 := h2Mu
    linarith [abs_sub (Real.periodicBernoulli 1 u) (sawtoothFourierPartial M u),
      abs_periodicBernoulli_one_le_half u]

/-! ### Section 2: Davenport's Uniform Dyadic Block Estimate -/

private noncomputable def sawtoothTerm (θ : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ)

private noncomputable def sawtoothRemTerm (M₀ : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
    (Real.periodicBernoulli 1 ((k : ℝ) * θ) - sawtoothFourierPartial M₀ ((k : ℝ) * θ))

private lemma abs_moebius_div_mul_le {k : ℕ} {K x B : ℝ} (hK : 0 < K) (hk : K ≤ k)
    (hx : |x| ≤ B) :
    |(ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * x| ≤ B / K := by
  rw [abs_mul, abs_div, abs_of_pos (lt_of_lt_of_le hK hk)]
  exact (mul_le_mul (div_le_div₀ zero_le_one (abs_moebius_real_le_one k) hK hk) hx
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma pigeonhole_distInt_lt_one_per_block {q R : ℕ} (hq : 0 < q) (hR : 0 < R)
    {a : ℤ} (hcop : IsCoprime a (q : ℤ)) {θ : ℝ}
    (hθ : |θ - (a : ℝ) / q| ≤ 1 / (((R : ℝ) + 1) * q))
    {x₀ k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.Ioc x₀ (x₀ + min (q / 3) (R / 3)))
    (hk₂ : k₂ ∈ Finset.Ioc x₀ (x₀ + min (q / 3) (R / 3)))
    (hd₁ : Real.distInt ((k₁ : ℝ) * θ) < (3 * (q : ℝ))⁻¹)
    (hd₂ : Real.distInt ((k₂ : ℝ) * θ) < (3 * (q : ℝ))⁻¹) :
    k₁ = k₂ := by
  set B : ℕ := min (q / 3) (R / 3)
  set d : ℤ := (k₁ : ℤ) - (k₂ : ℤ)
  set β : ℝ := θ - (a : ℝ) / q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hd_abs_r : |(d : ℝ)| ≤ (B : ℝ) := by
    rcases Finset.mem_Ioc.mp hk₁ with ⟨_, _⟩
    rcases Finset.mem_Ioc.mp hk₂ with ⟨_, _⟩
    exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |d| ≤ (B : ℤ))
  have hdiv3_le (n : ℕ) : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
    have h : 3 * ((n / 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 3
    linarith
  have hBq : (B : ℝ) ≤ (q : ℝ) / 3 :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (hdiv3_le q)
  have hBR : (B : ℝ) ≤ (R : ℝ) / 3 :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (hdiv3_le R)
  have hd_lt_q : |d| < (q : ℤ) := by exact_mod_cast (show |(d : ℝ)| < q by linarith)
  have hβ_le : |β| ≤ 1 / ((R : ℝ) * q) :=
    hθ.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hdβ_le : |(d : ℝ) * β| ≤ 1 / (3 * (q : ℝ)) := by
    rw [abs_mul]
    calc |(d : ℝ)| * |β| ≤ ((R : ℝ) / 3) * (1 / ((R : ℝ) * q)) :=
          mul_le_mul (hd_abs_r.trans hBR) hβ_le (abs_nonneg _) (by positivity)
      _ = 1 / (3 * (q : ℝ)) := by field_simp
  have hdθ_lt : Real.distInt ((d : ℝ) * θ) < 2 / (3 * (q : ℝ)) := by
    have heq : (d : ℝ) * θ = (k₁ : ℝ) * θ + -((k₂ : ℝ) * θ) := by
      dsimp only [d]; push_cast; ring
    rw [heq]
    have htri := (Real.distInt_add_le ((k₁ : ℝ) * θ) (-((k₂ : ℝ) * θ))).trans_eq
      (by rw [Real.distInt_neg])
    linarith [add_lt_add hd₁ hd₂,
      show (3 * (q : ℝ))⁻¹ + (3 * (q : ℝ))⁻¹ = 2 / (3 * (q : ℝ)) by ring]
  have hda_lt : Real.distInt (((d * a : ℤ) : ℝ) / q) < 1 / (q : ℝ) := by
    have heq : ((d * a : ℤ) : ℝ) / q = (d : ℝ) * θ + -((d : ℝ) * β) := by
      dsimp only [β]; push_cast; field_simp; ring
    rw [heq]
    have htri := (Real.distInt_add_le ((d : ℝ) * θ) (-((d : ℝ) * β))).trans_eq
      (by rw [Real.distInt_neg])
    have hβ_dist : Real.distInt ((d : ℝ) * β) ≤ |(d : ℝ) * β| := by
      simpa using Real.distInt_le_abs_sub_int ((d : ℝ) * β) 0
    linarith [show 2 / (3 * (q : ℝ)) + 1 / (3 * (q : ℝ)) = 1 / (q : ℝ) by ring]
  set z : ℤ := round (((d * a : ℤ) : ℝ) / q)
  rw [Real.distInt_def] at hda_lt
  have hint_abs : |d * a - (q : ℤ) * z| < 1 := by
    have hcast : ((|d * a - (q : ℤ) * z| : ℤ) : ℝ) < (1 : ℤ) := by
      push_cast
      rw [show (d : ℝ) * (a : ℝ) - (q : ℝ) * (z : ℝ) =
          (((d * a : ℤ) : ℝ) / q - (z : ℝ)) * (q : ℝ) by push_cast; field_simp,
        abs_mul, abs_of_pos hq_pos]
      exact (mul_lt_mul_of_pos_right hda_lt hq_pos).trans_eq (one_div_mul_cancel hq_pos.ne')
    exact_mod_cast hcast
  have hdvd_d : (q : ℤ) ∣ d :=
    hcop.symm.dvd_of_dvd_mul_right ⟨z, by linarith [Int.abs_lt_one_iff.mp hint_abs]⟩
  have hd_zero : d = 0 := by
    by_contra hne
    have hle : q ≤ d.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.ofNat_dvd_left.mp hdvd_d)
    have hle_z : (q : ℤ) ≤ |d| := by
      simpa [Int.natCast_natAbs] using (Nat.cast_le.mpr hle : ((q : ℕ) : ℤ) ≤ d.natAbs)
    linarith
  dsimp only [d] at hd_zero; omega

private lemma card_filter_Ioc_le_of_block_unique {B M N : ℕ} (hB : 1 ≤ B) (hMN : M ≤ N)
    {P : ℕ → Prop} [DecidablePred P]
    (huniq : ∀ x₀ k₁ k₂, k₁ ∈ Finset.Ioc x₀ (x₀ + B) → k₂ ∈ Finset.Ioc x₀ (x₀ + B) →
      P k₁ → P k₂ → k₁ = k₂) :
    ((Finset.Ioc M N).filter P).card ≤ (N - M) / B + 1 := by
  let f : ℕ → ℕ := fun k ↦ (k - (M + 1)) / B
  have hmaps : Set.MapsTo f (((Finset.Ioc M N).filter P : Finset ℕ) : Set ℕ)
      ((Finset.range ((N - M) / B + 1) : Finset ℕ) : Set ℕ) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hinj : Set.InjOn f (((Finset.Ioc M N).filter P : Finset ℕ) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hk₁ hk₂
    let j : ℕ := (k₁ - (M + 1)) / B
    have hrem₁ : (k₁ - (M + 1)) % B < B := Nat.mod_lt _ hB
    have hrem₂ : (k₂ - (M + 1)) % B < B := Nat.mod_lt _ hB
    have hmul₁ : j * B + (k₁ - (M + 1)) % B = k₁ - (M + 1) := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hmul₂ : j * B + (k₂ - (M + 1)) % B = k₂ - (M + 1) := by
      have hdiv2 : j = (k₂ - (M + 1)) / B := hfeq
      rw [hdiv2, Nat.mul_comm, Nat.div_add_mod]
    exact huniq (M + j * B) k₁ k₂
      (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩) hk₁.2 hk₂.2
  calc ((Finset.Ioc M N).filter P).card
      ≤ (Finset.range ((N - M) / B + 1)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = (N - M) / B + 1 := Finset.card_range _

private lemma telescoping_inv_Ico {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) = (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private lemma minor_arc_dyadic_block_bound {K M N q R : ℕ} {a : ℤ} {θ C₂₀ : ℝ}
    (hK : 16 ≤ K) (hKM : K ≤ M) (hMN : M ≤ N) (hNK : N ≤ 2 * K)
    (hL_ge8 : 8 ≤ Real.log (K : ℝ)) (hL7_le : (Real.log (K : ℝ)) ^ 7 ≤ (K : ℝ))
    (hlog_M₀ : Real.log ((⌈(K : ℝ) * (Real.log (K : ℝ)) ^ (3 : ℝ)⌉₊ : ℕ) : ℝ) ≤
      2 * Real.log (K : ℝ))
    (hcop : IsCoprime a (q : ℤ))
    (hq_gt : (Real.log (K : ℝ)) ^ (3 : ℝ) < (q : ℝ))
    (hqR : q ≤ R) (hR_le : (R : ℝ) ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ (4 : ℝ))
    (hθ : |θ - (a : ℝ) / q| ≤ 1 / (((R : ℝ) + 1) * q))
    (hC₂₀ : 0 < C₂₀)
    (hexp₂₀ : ∀ X : ℝ, 3 ≤ X → ∀ α : ℝ,
      ‖CircleMethod.moebiusExpSum X α‖ ≤ C₂₀ * X / (Real.log X) ^ (20 : ℝ)) :
    |∑ k ∈ Finset.Ioc M N, sawtoothTerm θ k| ≤ (12 + 36 * C₂₀) / (Real.log (K : ℝ)) ^ 2 := by
  set L : ℝ := Real.log (K : ℝ)
  have hK_pos : (0 : ℝ) < K := by positivity
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hq_gt27 : (27 : ℝ) < q := by
    have h1 : (27 : ℝ) ≤ (8 : ℝ) ^ (3 : ℝ) := by norm_num
    linarith [Real.rpow_le_rpow (by norm_num) hL_ge8 (by norm_num : (0 : ℝ) ≤ 3)]
  have hq_pos_nat : 0 < q := by exact_mod_cast (by linarith : (0 : ℝ) < q)
  have hR_pos_nat : 0 < R := lt_of_lt_of_le hq_pos_nat hqR
  set B : ℕ := min (q / 3) (R / 3)
  have hq9 : 9 ≤ q := by exact_mod_cast (by linarith : (9 : ℝ) ≤ q)
  have hR9 : 9 ≤ R := le_trans hq9 hqR
  have hB_pos : 1 ≤ B := by dsimp only [B]; omega
  set δ : ℝ := (3 * (q : ℝ))⁻¹
  have hδ_pos : 0 < δ := by positivity
  set M₀ : ℕ := ⌈(K : ℝ) * L ^ (3 : ℝ)⌉₊
  have hM₀_ge : (K : ℝ) * L ^ (3 : ℝ) ≤ M₀ := Nat.le_ceil _
  have hM₀_pos : 1 ≤ M₀ := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have h1 : (1 : ℝ) ≤ M₀ := by
      nlinarith [Real.one_le_rpow hL1.le (by norm_num : (0 : ℝ) ≤ 3)]
    exact_mod_cast h1
  have hsplit_sum :
      ∑ k ∈ Finset.Ioc M N, sawtoothTerm θ k =
        (∑ k ∈ Finset.Ioc M N, sawtoothRemTerm M₀ θ k) +
          ∑ k ∈ Finset.Ioc M N,
            (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
              sawtoothFourierPartial M₀ ((k : ℝ) * θ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [sawtoothTerm, sawtoothRemTerm]; ring
  rw [hsplit_sum]
  let P : ℕ → Prop := fun k ↦ Real.distInt ((k : ℝ) * θ) < δ
  classical
  have hbad_card : (((Finset.Ioc M N).filter P).card : ℝ) ≤ 5 * (K : ℝ) / L ^ 3 := by
    have hc := card_filter_Ioc_le_of_block_unique (P := P) hB_pos hMN
      fun x₀ k₁ k₂ hk₁ hk₂ hd₁ hd₂ ↦
        pigeonhole_distInt_lt_one_per_block hq_pos_nat hR_pos_nat hcop hθ hk₁ hk₂ hd₁ hd₂
    have hdiv3_ge (n : ℕ) (hn : 9 ≤ n) : (n : ℝ) / 4 ≤ (n / 3 : ℕ) := by
      have h : ((n - 2 : ℕ) : ℝ) ≤ ((3 * (n / 3) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ n)] at h
      have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h
      linarith
    have hB_ge : L ^ (3 : ℝ) / 4 ≤ (B : ℝ) := by
      have hB_min : min (((q / 3 : ℕ) : ℝ)) ((R / 3 : ℕ) : ℝ) = (B : ℝ) := by
        dsimp only [B]; push_cast; rfl
      rw [← hB_min]
      have hqR_r : (q : ℝ) ≤ R := Nat.cast_le.mpr hqR
      exact le_min (by linarith [hdiv3_ge q hq9]) (by linarith [hdiv3_ge R hR9])
    have hKB : (((N - M) / B : ℕ) : ℝ) ≤ 4 * (K : ℝ) / L ^ 3 := by
      have hNM : ((N - M : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : N - M ≤ K)
      calc (((N - M) / B : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) / (B : ℝ) := Nat.cast_div_le
        _ ≤ (K : ℝ) / (B : ℝ) := div_le_div_of_nonneg_right hNM (by positivity)
        _ ≤ (K : ℝ) / (L ^ (3 : ℝ) / 4) :=
            div_le_div_of_nonneg_left hK_pos.le (by positivity) hB_ge
        _ = 4 * (K : ℝ) / L ^ 3 := by
            rw [show L ^ (3 : ℝ) = L ^ 3 by norm_cast]; field_simp
    have h1_le : (1 : ℝ) ≤ (K : ℝ) / L ^ 3 := by
      rw [one_le_div (by positivity)]
      linarith [pow_le_pow_right₀ hL1.le (show 3 ≤ 7 by norm_num)]
    have hc_r : (((Finset.Ioc M N).filter P).card : ℝ) ≤ (((N - M) / B : ℕ) : ℝ) + 1 := by
      exact_mod_cast hc
    linarith [show 4 * (K : ℝ) / L ^ 3 + (K : ℝ) / L ^ 3 = 5 * (K : ℝ) / L ^ 3 by ring]
  have h_err1 : |∑ k ∈ Finset.Ioc M N, sawtoothRemTerm M₀ θ k| ≤ 12 / L ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc M N) P]
    have hbad : |∑ k ∈ (Finset.Ioc M N).filter P, sawtoothRemTerm M₀ θ k| ≤ 10 / L ^ 2 := by
      calc |∑ k ∈ (Finset.Ioc M N).filter P, sawtoothRemTerm M₀ θ k|
          ≤ ∑ k ∈ (Finset.Ioc M N).filter P, |sawtoothRemTerm M₀ θ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ (Finset.Ioc M N).filter P, (2 / (K : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lo : (K : ℝ) ≤ k := by
              have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1; exact_mod_cast (by omega)
            exact abs_moebius_div_mul_le hK_pos hk_lo
              (abs_periodicBernoulli_one_sub_sawtoothFourierPartial_le M₀ hM₀_pos _)
        _ = (((Finset.Ioc M N).filter P).card : ℝ) * (2 / (K : ℝ)) := by simp
        _ ≤ (5 * (K : ℝ) / L ^ 3) * (2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hbad_card (by positivity)
        _ = 10 / L ^ 3 := by field_simp; ring
        _ ≤ 10 / L ^ 2 :=
            div_le_div₀ (by positivity) le_rfl (by positivity)
              (pow_le_pow_right₀ hL1.le (by norm_num))
    have hgood :
        |∑ k ∈ (Finset.Ioc M N).filter (fun k ↦ ¬P k), sawtoothRemTerm M₀ θ k| ≤ 2 / L ^ 2 := by
      have hcard_le : (((Finset.Ioc M N).filter (fun k ↦ ¬P k)).card : ℝ) ≤ K := by
        have h1 : ((Finset.Ioc M N).filter (fun k ↦ ¬P k)).card ≤ (Finset.Ioc M N).card :=
          Finset.card_filter_le _ _
        rw [Nat.card_Ioc] at h1; exact_mod_cast h1.trans (by omega : N - M ≤ K)
      calc |∑ k ∈ (Finset.Ioc M N).filter (fun k ↦ ¬P k), sawtoothRemTerm M₀ θ k|
          ≤ ∑ k ∈ (Finset.Ioc M N).filter (fun k ↦ ¬P k), |sawtoothRemTerm M₀ θ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ (Finset.Ioc M N).filter (fun k ↦ ¬P k), ((2 / (K : ℝ)) / L ^ 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rcases Finset.mem_filter.mp hk with ⟨hk_mem, hk_notP⟩
            have hk_lo : (K : ℝ) ≤ k := by
              have := (Finset.mem_Ioc.mp hk_mem).1; exact_mod_cast (by omega)
            have hδ_le : δ ≤ Real.distInt ((k : ℝ) * θ) := not_lt.mp hk_notP
            have hq_le_K : (q : ℝ) ≤ K := (Nat.cast_le.mpr hqR).trans (hR_le.trans
              (div_le_self hK_pos.le (Real.one_le_rpow hL1.le (by norm_num))))
            have hprod : L ^ 3 / 2 ≤ 2 * (M₀ : ℝ) * Real.distInt ((k : ℝ) * θ) := by
              have h2M₀ : 2 * ((K : ℝ) * L ^ 3) ≤ 2 * (M₀ : ℝ) := by
                rw [← Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left hM₀_ge zero_le_two
              have hmul1 := mul_le_mul h2M₀ hδ_le hδ_pos.le (by positivity)
              have h43 : 1 ≤ 4 * (K : ℝ) / (3 * (q : ℝ)) := by
                rw [one_le_div (by positivity)]; linarith
              have hmul2 : L ^ 3 / 2 ≤ 2 * ((K : ℝ) * L ^ 3) * δ := by
                dsimp only [δ]; rw [div_le_iff₀ zero_lt_two]
                rw [show 2 * ((K : ℝ) * L ^ 3) * (3 * (q : ℝ))⁻¹ * 2 =
                  L ^ 3 * (4 * (K : ℝ) / (3 * (q : ℝ))) by ring]
                nlinarith [pow_pos hL_pos 3]
              linarith
            have hinv_le : (2 * (M₀ : ℝ) * Real.distInt ((k : ℝ) * θ))⁻¹ ≤ 2 / L ^ 2 :=
              (inv_anti₀ (by positivity) hprod).trans
                ((by field_simp : (L ^ 3 / 2)⁻¹ = 2 / L ^ 3).trans_le
                  (div_le_div₀ zero_le_two le_rfl (by positivity)
                    (pow_le_pow_right₀ hL1.le (by norm_num))))
            exact (abs_moebius_div_mul_le hK_pos hk_lo
              ((abs_periodicBernoulli_one_sub_sawtoothFourierPartial_le_inv M₀ hM₀_pos
                (lt_of_lt_of_le hδ_pos hδ_le)).trans hinv_le)).trans_eq (by ring)
        _ = (((Finset.Ioc M N).filter (fun k ↦ ¬P k)).card : ℝ) * ((2 / (K : ℝ)) / L ^ 2) := by
            simp
        _ ≤ (K : ℝ) * ((2 / (K : ℝ)) / L ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 / L ^ 2 := by field_simp
    linarith [abs_add_le
      (∑ k ∈ (Finset.Ioc M N).filter P, sawtoothRemTerm M₀ θ k)
      (∑ k ∈ (Finset.Ioc M N).filter (fun k ↦ ¬P k), sawtoothRemTerm M₀ θ k),
      show 10 / L ^ 2 + 2 / L ^ 2 = 12 / L ^ 2 by ring]
  have h_err2 :
      |∑ k ∈ Finset.Ioc M N,
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
            sawtoothFourierPartial M₀ ((k : ℝ) * θ)| ≤ 36 * C₂₀ / L ^ 2 := by
    have hswap :
        ∑ k ∈ Finset.Ioc M N,
            (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
              sawtoothFourierPartial M₀ ((k : ℝ) * θ) =
          -(Real.pi)⁻¹ * ∑ m ∈ Finset.Icc 1 M₀, (m : ℝ)⁻¹ *
            ∑ k ∈ Finset.Ioc M N,
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.sin (2 * Real.pi * (m : ℝ) * ((k : ℝ) * θ)) := by
      simp_rw [sawtoothFourierPartial_def, mul_left_comm _ (-(Real.pi)⁻¹)]
      rw [← Finset.mul_sum]; congr 1
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hinner : ∀ m ∈ Finset.Icc 1 M₀,
        |∑ k ∈ Finset.Ioc M N,
            (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
              Real.sin (2 * Real.pi * (m : ℝ) * ((k : ℝ) * θ))| ≤ 6 * C₂₀ / L ^ 20 := by
      intro m _
      let αm : ℝ := (m : ℝ) * θ
      let aC : ℕ → ℂ := fun k ↦
        (ArithmeticFunction.moebius k : ℂ) * CircleMethod.stdExp ((k : ℝ) * αm)
      let wC : ℕ → ℂ := fun k ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ)
      let SC : ℕ → ℂ := fun t ↦ ∑ j ∈ Finset.Icc 1 t, aC j
      have hSC_bd : ∀ t : ℕ, K ≤ t → t ≤ 2 * K → ‖SC t‖ ≤ 2 * C₂₀ * (K : ℝ) / L ^ 20 := by
        intro t htK ht2K
        have heq : SC t = CircleMethod.moebiusExpSum (t : ℝ) αm := by
          rw [CircleMethod.moebiusExpSum_def, Nat.floor_natCast]
        rw [heq]
        have hpow_le : L ^ (20 : ℝ) ≤ (Real.log (t : ℝ)) ^ (20 : ℝ) :=
          Real.rpow_le_rpow hL_pos.le
            (Real.log_le_log hK_pos (by exact_mod_cast htK)) (by norm_num)
        refine (hexp₂₀ (t : ℝ) (by exact_mod_cast (by omega : 3 ≤ t)) αm).trans ?_
        calc C₂₀ * (t : ℝ) / (Real.log (t : ℝ)) ^ (20 : ℝ)
            ≤ C₂₀ * (2 * (K : ℝ)) / L ^ (20 : ℝ) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (by exact_mod_cast ht2K) hC₂₀.le)
                (by positivity) hpow_le
          _ = 2 * C₂₀ * (K : ℝ) / L ^ 20 := by
              rw [show L ^ (20 : ℝ) = L ^ 20 by norm_cast]; ring
      have him_eq :
          ∑ k ∈ Finset.Ioc M N,
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.sin (2 * Real.pi * (m : ℝ) * ((k : ℝ) * θ)) =
            (∑ k ∈ Finset.Ioc M N, aC k * wC k).im := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [aC, wC, αm]
        rw [CircleMethod.stdExp_def, show 2 * (Real.pi : ℂ) * Complex.I *
            (((k : ℝ) * ((m : ℝ) * θ) : ℝ) : ℂ) =
            ((2 * Real.pi * (m : ℝ) * ((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        simp only [div_eq_mul_inv, Complex.mul_im, Complex.add_im, Complex.intCast_im,
          Complex.intCast_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      have hnorm_im :
          |∑ k ∈ Finset.Ioc M N,
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.sin (2 * Real.pi * (m : ℝ) * ((k : ℝ) * θ))| ≤
            ‖∑ k ∈ Finset.Ioc M N, aC k * wC k‖ := by
        rw [him_eq]; exact Complex.abs_im_le_norm _
      rw [abel_sum_Ioc aC wC hMN] at hnorm_im
      have hbd_end : ∀ t : ℕ, K ≤ t → t ≤ 2 * K → ‖SC t * wC t‖ ≤ 2 * C₂₀ / L ^ 20 := by
        intro t htK ht2K
        have hwC_norm : ‖wC t‖ = (t : ℝ)⁻¹ := by
          dsimp only [wC]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [norm_mul, hwC_norm]
        calc ‖SC t‖ * (t : ℝ)⁻¹ ≤ (2 * C₂₀ * (K : ℝ) / L ^ 20) * (K : ℝ)⁻¹ :=
              mul_le_mul (hSC_bd t htK ht2K) (inv_anti₀ hK_pos (by exact_mod_cast htK))
                (by positivity) (by positivity)
          _ = 2 * C₂₀ / L ^ 20 := by field_simp
      have hbd_ico :
          ‖∑ n ∈ Finset.Ico M N, SC n * (wC n - wC (n + 1))‖ ≤ 2 * C₂₀ / L ^ 20 := by
        have hdiff_eq : ∀ n ∈ Finset.Ico M N,
            ‖wC n - wC (n + 1)‖ = (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := fun n hn ↦ by
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
          dsimp only [wC]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_sub_succ_inv_nonneg hn1)]
        calc ‖∑ n ∈ Finset.Ico M N, SC n * (wC n - wC (n + 1))‖
            ≤ ∑ n ∈ Finset.Ico M N, ‖SC n * (wC n - wC (n + 1))‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Ico M N,
                (2 * C₂₀ * (K : ℝ) / L ^ 20) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              rcases Finset.mem_Ico.mp hn with ⟨hn_lo, hn_hi⟩
              rw [norm_mul, hdiff_eq n hn]
              exact mul_le_mul (hSC_bd n (hKM.trans hn_lo) (hn_hi.le.trans hNK)) le_rfl
                (inv_sub_succ_inv_nonneg (by omega)) (by positivity)
          _ = (2 * C₂₀ * (K : ℝ) / L ^ 20) * ((M : ℝ)⁻¹ - (N : ℝ)⁻¹) := by
              rw [← Finset.mul_sum, telescoping_inv_Ico hMN]
          _ ≤ (2 * C₂₀ * (K : ℝ) / L ^ 20) * (K : ℝ)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have : (M : ℝ)⁻¹ ≤ (K : ℝ)⁻¹ := inv_anti₀ hK_pos (by exact_mod_cast hKM)
              have : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
              linarith
          _ = 2 * C₂₀ / L ^ 20 := by field_simp
      have htri :
          ‖SC N * wC N - SC M * wC M +
              ∑ n ∈ Finset.Ico M N, SC n * (wC n - wC (n + 1))‖ ≤
            (‖SC N * wC N‖ + ‖SC M * wC M‖) +
              ‖∑ n ∈ Finset.Ico M N, SC n * (wC n - wC (n + 1))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have hbdN := hbd_end N (hKM.trans hMN) hNK
      have hbdM := hbd_end M hKM (hMN.trans hNK)
      linarith [show 2 * C₂₀ / L ^ 20 + 2 * C₂₀ / L ^ 20 + 2 * C₂₀ / L ^ 20 =
        6 * C₂₀ / L ^ 20 by ring]
    have hharm : ∑ m ∈ Finset.Icc 1 M₀, (m : ℝ)⁻¹ ≤ 3 * L := by
      have h1 : (∑ m ∈ Finset.Icc 1 M₀, (m : ℝ)⁻¹) = (harmonic M₀ : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      have h2 : (harmonic M₀ : ℝ) ≤ 1 + Real.log (M₀ : ℝ) := by
        exact_mod_cast harmonic_le_one_add_log M₀
      linarith
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc (Real.pi)⁻¹ * |∑ m ∈ Finset.Icc 1 M₀, (m : ℝ)⁻¹ *
            ∑ k ∈ Finset.Ioc M N,
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.sin (2 * Real.pi * (m : ℝ) * ((k : ℝ) * θ))|
        ≤ 1 * ∑ m ∈ Finset.Icc 1 M₀,
            |(m : ℝ)⁻¹ * ∑ k ∈ Finset.Ioc M N,
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.sin (2 * Real.pi * (m : ℝ) * ((k : ℝ) * θ))| :=
          mul_le_mul (inv_le_one_of_one_le₀ hpi_ge1) (Finset.abs_sum_le_sum_abs _ _)
            (abs_nonneg _) zero_le_one
      _ ≤ ∑ m ∈ Finset.Icc 1 M₀, (m : ℝ)⁻¹ * (6 * C₂₀ / L ^ 20) := by
          rw [one_mul]; refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hinner m hm) (by positivity)
      _ = (∑ m ∈ Finset.Icc 1 M₀, (m : ℝ)⁻¹) * (6 * C₂₀ / L ^ 20) := by rw [← Finset.sum_mul]
      _ ≤ (3 * L) * (6 * C₂₀ / L ^ 20) := mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = 18 * C₂₀ / L ^ 19 := by field_simp; ring
      _ ≤ 36 * C₂₀ / L ^ 2 :=
          div_le_div₀ (by positivity) (by linarith) (by positivity)
            (pow_le_pow_right₀ hL1.le (by norm_num))
  linarith [abs_add_le
    (∑ k ∈ Finset.Ioc M N, sawtoothRemTerm M₀ θ k)
    (∑ k ∈ Finset.Ioc M N,
      (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * sawtoothFourierPartial M₀ ((k : ℝ) * θ)),
    show 12 / L ^ 2 + 36 * C₂₀ / L ^ 2 = (12 + 36 * C₂₀) / L ^ 2 by ring]

private lemma major_arc_piece_bound {K M N q : ℕ} {a : ℤ} {β C_ap : ℝ}
    (hK : 16 ≤ K) (hKM : K ≤ M) (hNK : N ≤ 2 * K)
    (hL_ge16 : 16 ≤ Real.log (K : ℝ)) (hL7_le : (Real.log (K : ℝ)) ^ 7 ≤ (K : ℝ))
    (hq : 1 ≤ q) (hq_le : (q : ℝ) ≤ (Real.log (K : ℝ)) ^ 3)
    (hβ : |β| ≤ (Real.log (K : ℝ)) ^ 4 / ((q : ℝ) * K))
    (hC_ap : 0 < C_ap)
    (hap : ∀ (x : ℝ), 3 ≤ x → ∀ (m : ℕ) [NeZero m], (m : ℝ) ≤ (Real.log x) ^ (4 : ℝ) →
      ∀ (r₀ : ℕ),
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % m = r₀ % m),
            (ArithmeticFunction.moebius n : ℝ)| ≤
          C_ap * x / (Real.log x) ^ (20 : ℝ))
    {r₀ : ℕ} (hr₀_lt : r₀ < q) (c : ℤ) :
    let L : ℝ := Real.log (K : ℝ)
    let φ : ℕ → ℝ := fun k ↦ (r₀ : ℝ) * a / q + (k : ℝ) * β
    |∑ k ∈ ((Finset.Ioc M N).filter (fun k ↦ k % q = r₀)).filter (fun k ↦ ⌊φ k⌋ = c),
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 (φ k)| ≤
      (6 * 2 ^ 20) * C_ap * L ^ 4 / L ^ 20 := by
  intro L φ
  have hK_pos : (0 : ℝ) < K := by positivity
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 < L := by dsimp [L]; linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hNe : NeZero q := ⟨by omega⟩
  let Fc : Finset ℕ := ((Finset.Ioc M N).filter (fun k ↦ k % q = r₀)).filter (fun k ↦ ⌊φ k⌋ = c)
  let Sc : Finset ℕ := Fc.filter (fun k ↦ φ k ≠ (c : ℝ))
  have hFc_eq :
      ∑ k ∈ Fc, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 (φ k) =
        ∑ k ∈ Sc, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * (φ k - (c : ℝ) - 1 / 2) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Fc (fun k ↦ φ k ≠ (c : ℝ))
      (fun k ↦ (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
        Real.periodicBernoulli 1 (φ k))).symm
    have hzero :
        ∑ k ∈ Fc.filter (fun k ↦ ¬φ k ≠ (c : ℝ)),
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 (φ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have heq : φ k = (c : ℝ) := not_ne_iff.mp (Finset.mem_filter.mp hk).2
        rw [Real.periodicBernoulli_one_of_fract_eq_zero
          (by rw [heq]; exact Int.fract_intCast c), mul_zero]
    rw [h1, hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_filter.mp hk with ⟨hkFc, hne⟩
    have hfr : Int.fract (φ k) = φ k - (c : ℝ) := by
      rw [Int.fract, (Finset.mem_filter.mp hkFc).2]
    have hfr_ne : Int.fract (φ k) ≠ 0 := by rw [hfr]; exact sub_ne_zero.mpr hne
    rw [Real.periodicBernoulli_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hfr_ne), hfr]
  rw [hFc_eq]
  by_cases hSc : Sc.Nonempty
  · set u₀ : ℕ := Sc.min' hSc
    set u₁ : ℕ := Sc.max' hSc
    have hu₀_mem : u₀ ∈ Sc := Finset.min'_mem Sc hSc
    have hu₁_mem : u₁ ∈ Sc := Finset.max'_mem Sc hSc
    have hu₀_le_u₁ : u₀ ≤ u₁ := Finset.min'_le Sc u₁ hu₁_mem
    have hu₀_ioc := Finset.mem_Ioc.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₀_mem).1).1).1
    have hu₁_ioc := Finset.mem_Ioc.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁_mem).1).1).1
    have hu₀_geK : K ≤ u₀ := by omega
    have hu₁_le2K : u₁ ≤ 2 * K := by omega
    have hφ_open : ∀ u ∈ Sc, (c : ℝ) < φ u ∧ φ u < (c : ℝ) + 1 := fun u hu ↦ by
      have hfl : ⌊φ u⌋ = c := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hne : φ u ≠ (c : ℝ) := (Finset.mem_filter.mp hu).2
      exact ⟨lt_of_le_of_ne ((Int.floor_le (φ u)).trans_eq' (by exact_mod_cast hfl)) hne.symm,
        (Int.lt_floor_add_one (φ u)).trans_eq (by exact_mod_cast congrArg (· + 1) hfl)⟩
    have hφ_mono_bet : ∀ {k : ℕ}, u₀ ≤ k → k ≤ u₁ → (c : ℝ) < φ k ∧ φ k < (c : ℝ) + 1 := by
      intro k hk0 hk1
      have hk_bet : (u₀ : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (u₁ : ℝ) :=
        ⟨by exact_mod_cast hk0, by exact_mod_cast hk1⟩
      have hφ_u₀ := hφ_open u₀ hu₀_mem
      have hφ_u₁ := hφ_open u₁ hu₁_mem
      rcases le_or_gt 0 β with hβ_nn | hβ_neg
      · have hlo : φ u₀ ≤ φ k := by
          dsimp only [φ]; linarith [mul_le_mul_of_nonneg_right hk_bet.1 hβ_nn]
        have hhi : φ k ≤ φ u₁ := by
          dsimp only [φ]; linarith [mul_le_mul_of_nonneg_right hk_bet.2 hβ_nn]
        exact ⟨lt_of_lt_of_le hφ_u₀.1 hlo, lt_of_le_of_lt hhi hφ_u₁.2⟩
      · have hlo : φ u₁ ≤ φ k := by
          dsimp only [φ]; linarith [mul_le_mul_of_nonpos_right hk_bet.2 hβ_neg.le]
        have hhi : φ k ≤ φ u₀ := by
          dsimp only [φ]; linarith [mul_le_mul_of_nonpos_right hk_bet.1 hβ_neg.le]
        exact ⟨lt_of_lt_of_le hφ_u₁.1 hlo, lt_of_le_of_lt hhi hφ_u₀.2⟩
    have hSc_eq : Sc = (Finset.Ioc (u₀ - 1) u₁).filter (fun k ↦ k % q = r₀) := by
      ext k
      simp only [Sc, Fc, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hk_ioc, hk_mod⟩, hk_fl⟩, hk_ne⟩
        have hkSc : k ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hk_ioc, hk_mod⟩, hk_fl⟩, hk_ne⟩
        exact ⟨⟨by have := Finset.min'_le Sc k hkSc; omega, Finset.le_max' Sc k hkSc⟩, hk_mod⟩
      · rintro ⟨⟨hk_gt, hk_le⟩, hk_mod⟩
        have hφ_k := hφ_mono_bet (by omega) hk_le
        exact ⟨⟨⟨⟨by omega, by omega⟩, hk_mod⟩,
          Int.floor_eq_iff.mpr ⟨hφ_k.1.le, by exact_mod_cast hφ_k.2⟩⟩, hφ_k.1.ne'⟩
    rw [hSc_eq]
    let aR : ℕ → ℝ := fun k ↦ if k % q = r₀ then (ArithmeticFunction.moebius k : ℝ) else 0
    let wR : ℕ → ℝ := fun k ↦ (φ k - (c : ℝ) - 1 / 2) / (k : ℝ)
    let SR : ℕ → ℝ := fun t ↦ ∑ j ∈ Finset.Icc 1 t, aR j
    have hSR_bd : ∀ t : ℕ, u₀ - 1 ≤ t → t ≤ u₁ →
        |SR t| ≤ (2 * 2 ^ 20) * C_ap * (K : ℝ) / L ^ 20 := by
      intro t ht_lo ht_hi
      have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (by omega : 3 ≤ t)
      have hK_le_t2 : (K : ℝ) ≤ (t : ℝ) ^ 2 := by
        have h15 : (15 : ℝ) ≤ t := by exact_mod_cast (by omega : 15 ≤ t)
        have hK_le : (K : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ t + 1)
        nlinarith
      have hlogt_half : L / 2 ≤ Real.log (t : ℝ) := by
        have h1 : L ≤ 2 * Real.log (t : ℝ) :=
          (Real.log_le_log hK_pos hK_le_t2).trans_eq (by rw [Real.log_pow]; norm_num)
        linarith
      have hq_t : (q : ℝ) ≤ (Real.log (t : ℝ)) ^ (4 : ℝ) := by
        have hq_L4 : (q : ℝ) ≤ (L / 2) ^ 4 := by
          calc (q : ℝ) ≤ L ^ 3 := hq_le
            _ ≤ L ^ 3 * (L / 16) := by nlinarith [pow_pos hL_pos 3]
            _ = (L / 2) ^ 4 := by ring
        exact (by exact_mod_cast hq_L4 : (q : ℝ) ≤ (L / 2) ^ (4 : ℝ)).trans
          (Real.rpow_le_rpow (by positivity) hlogt_half (by norm_num))
      have hap_t := hap (t : ℝ) ht3 q hq_t r₀
      rw [Nat.floor_natCast] at hap_t
      have hSR_eq : SR t = ∑ n ∈ (Finset.Icc 1 t).filter (fun n ↦ n % q = r₀ % q),
          (ArithmeticFunction.moebius n : ℝ) := by
        simp only [SR, aR, Nat.mod_eq_of_lt hr₀_lt, Finset.sum_filter]
      rw [hSR_eq]
      refine hap_t.trans ?_
      have hpow20 : (L / 2) ^ (20 : ℝ) ≤ (Real.log (t : ℝ)) ^ (20 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlogt_half (by norm_num)
      calc C_ap * (t : ℝ) / (Real.log (t : ℝ)) ^ (20 : ℝ)
          ≤ C_ap * (2 * (K : ℝ)) / (L / 2) ^ (20 : ℝ) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : t ≤ 2 * K)) hC_ap.le)
              (by positivity) hpow20
        _ = (2 * 2 ^ 20) * C_ap * (K : ℝ) / L ^ 20 := by
            rw [show (L / 2) ^ (20 : ℝ) = (L / 2) ^ 20 by norm_cast]; field_simp
    have hβ_abs_le1 : |β| ≤ 1 := by
      refine hβ.trans ?_
      have hL47 : L ^ 4 ≤ L ^ 7 := pow_le_pow_right₀ hL1.le (by norm_num)
      calc L ^ 4 / ((q : ℝ) * K) ≤ L ^ 4 / (1 * (K : ℝ)) :=
            div_le_div₀ (by positivity) le_rfl (by positivity)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hK_pos.le)
        _ ≤ (K : ℝ) / (1 * (K : ℝ)) := by gcongr; linarith
        _ = 1 := by field_simp
    have hφ_bd : ∀ t : ℕ, u₀ - 1 ≤ t → t ≤ u₁ → |φ t - (c : ℝ) - 1 / 2| ≤ 3 / 2 := by
      intro t ht_lo ht_hi
      have hu₀_r := hφ_open u₀ hu₀_mem
      rcases eq_or_lt_of_le ht_lo with rfl | hgt
      · have hdiff : φ (u₀ - 1) - φ u₀ = -β := by
          dsimp only [φ]; rw [Nat.cast_sub (by omega : 1 ≤ u₀), Nat.cast_one]; ring
        have h1 : |φ (u₀ - 1) - φ u₀| ≤ 1 := by rw [hdiff, abs_neg]; exact hβ_abs_le1
        have h2 : |φ u₀ - (c : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have htri : |φ (u₀ - 1) - (c : ℝ) - 1 / 2| ≤
            |φ (u₀ - 1) - φ u₀| + |φ u₀ - (c : ℝ) - 1 / 2| := by
          simpa [sub_eq_add_neg, add_assoc] using
            abs_add_le (φ (u₀ - 1) - φ u₀) (φ u₀ - (c : ℝ) - 1 / 2)
        linarith
      · have hφ_t := hφ_mono_bet (by omega : u₀ ≤ t) ht_hi
        have h1 : |φ t - (c : ℝ) - 1 / 2| ≤ 1 / 2 :=
          abs_le.mpr ⟨by linarith [hφ_t.1], by linarith [hφ_t.2]⟩
        linarith
    have hwR_bd : ∀ t : ℕ, u₀ - 1 ≤ t → t ≤ u₁ → |wR t| ≤ (3 / 2) / (K : ℝ) := by
      intro t ht_lo ht_hi
      have htK : (K : ℝ) ≤ t := by exact_mod_cast (by omega : K ≤ t)
      dsimp only [wR]; rw [abs_div, abs_of_pos (lt_of_lt_of_le hK_pos htK)]
      exact div_le_div₀ (by norm_num) (hφ_bd t ht_lo ht_hi) hK_pos htK
    have hwR_diff : ∀ n ∈ Finset.Ico (u₀ - 1) u₁,
        |wR n - wR (n + 1)| ≤
          (3 / 2) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) + L ^ 4 / ((q : ℝ) * (K : ℝ) ^ 2) := by
      intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨hn_lo, hn_hi⟩
      have hn1K : (K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        have : (K : ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
        push_cast; linarith
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn1_nat : 1 ≤ n := by omega
      have hdecomp_w : wR n - wR (n + 1) =
          (φ n - (c : ℝ) - 1 / 2) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) +
            (φ n - φ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by dsimp only [wR]; ring
      have hφ_step : |φ n - φ (n + 1)| ≤ L ^ 4 / ((q : ℝ) * K) := by
        have heq : φ n - φ (n + 1) = -β := by dsimp only [φ]; push_cast; ring
        rw [heq, abs_neg]; exact hβ
      rw [hdecomp_w]
      have h1 : |(φ n - (c : ℝ) - 1 / 2) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
          (3 / 2) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
        rw [abs_mul, abs_of_nonneg (inv_sub_succ_inv_nonneg hn1_nat)]
        exact mul_le_mul_of_nonneg_right (hφ_bd n hn_lo hn_hi.le)
          (inv_sub_succ_inv_nonneg hn1_nat)
      have h2 :
          |(φ n - φ (n + 1)) / ((n + 1 : ℕ) : ℝ)| ≤ L ^ 4 / ((q : ℝ) * (K : ℝ) ^ 2) := by
        rw [abs_div, abs_of_pos hn1_pos]
        calc |φ n - φ (n + 1)| / ((n + 1 : ℕ) : ℝ)
            ≤ (L ^ 4 / ((q : ℝ) * K)) / (K : ℝ) :=
              div_le_div₀ (by positivity) hφ_step hK_pos hn1K
          _ = L ^ 4 / ((q : ℝ) * (K : ℝ) ^ 2) := by field_simp
      linarith [abs_add_le
        ((φ n - (c : ℝ) - 1 / 2) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹))
        ((φ n - φ (n + 1)) / ((n + 1 : ℕ) : ℝ))]
    have hfilt_eq :
        ∑ k ∈ (Finset.Ioc (u₀ - 1) u₁).filter (fun k ↦ k % q = r₀),
            (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * (φ k - (c : ℝ) - 1 / 2) =
          ∑ k ∈ Finset.Ioc (u₀ - 1) u₁, aR k * wR k := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [aR, wR]; split_ifs <;> ring
    rw [hfilt_eq, abel_sum_Ioc aR wR (show u₀ - 1 ≤ u₁ by omega)]
    have hbd_end : ∀ t : ℕ, u₀ - 1 ≤ t → t ≤ u₁ →
        |SR t * wR t| ≤ (3 * 2 ^ 20) * C_ap / L ^ 20 := by
      intro t ht_lo ht_hi
      rw [abs_mul]
      calc |SR t| * |wR t|
          ≤ ((2 * 2 ^ 20) * C_ap * (K : ℝ) / L ^ 20) * ((3 / 2) / (K : ℝ)) :=
            mul_le_mul (hSR_bd t ht_lo ht_hi) (hwR_bd t ht_lo ht_hi)
              (abs_nonneg _) (by positivity)
        _ = (3 * 2 ^ 20) * C_ap / L ^ 20 := by field_simp
    have hbd_ico :
        |∑ n ∈ Finset.Ico (u₀ - 1) u₁, SR n * (wR n - wR (n + 1))| ≤
          ((3 + 4 * L ^ 4) * 2 ^ 20) * C_ap / L ^ 20 := by
      have hu₀K : (K : ℝ) ≤ ((u₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ u₀ - 1)
      have hcard_ico : ((u₁ - (u₀ - 1) : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
        exact_mod_cast (by omega : u₁ - (u₀ - 1) ≤ 2 * K)
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      calc |∑ n ∈ Finset.Ico (u₀ - 1) u₁, SR n * (wR n - wR (n + 1))|
          ≤ ∑ n ∈ Finset.Ico (u₀ - 1) u₁, |SR n * (wR n - wR (n + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico (u₀ - 1) u₁,
              ((2 * 2 ^ 20) * C_ap * (K : ℝ) / L ^ 20) *
                ((3 / 2) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) +
                  L ^ 4 / ((q : ℝ) * (K : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rcases Finset.mem_Ico.mp hn with ⟨hn_lo, hn_hi⟩
            rw [abs_mul]
            exact mul_le_mul (hSR_bd n hn_lo hn_hi.le) (hwR_diff n hn)
              (abs_nonneg _) (by positivity)
        _ = ((2 * 2 ^ 20) * C_ap * (K : ℝ) / L ^ 20) *
              ((3 / 2) * (((u₀ - 1 : ℕ) : ℝ)⁻¹ - (u₁ : ℝ)⁻¹) +
                ((u₁ - (u₀ - 1) : ℕ) : ℝ) * (L ^ 4 / ((q : ℝ) * (K : ℝ) ^ 2))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              telescoping_inv_Ico (by omega), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ((2 * 2 ^ 20) * C_ap * (K : ℝ) / L ^ 20) *
              ((3 / 2) / (K : ℝ) + (2 * (K : ℝ)) * (L ^ 4 / (1 * (K : ℝ) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · have h1 : ((u₀ - 1 : ℕ) : ℝ)⁻¹ ≤ (K : ℝ)⁻¹ := inv_anti₀ hK_pos hu₀K
              have h2 : 0 ≤ (u₁ : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
              linarith [show (3 / 2 : ℝ) * (K : ℝ)⁻¹ = (3 / 2) / (K : ℝ) by ring]
            · refine mul_le_mul hcard_ico ?_ (by positivity) (by positivity)
              gcongr
        _ = ((3 + 4 * L ^ 4) * 2 ^ 20) * C_ap / L ^ 20 := by field_simp; ring
    have h9_le : (9 : ℝ) ≤ 2 * L ^ 4 := by
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hL_ge16 4]
    have htri :
        |SR u₁ * wR u₁ - SR (u₀ - 1) * wR (u₀ - 1) +
            ∑ n ∈ Finset.Ico (u₀ - 1) u₁, SR n * (wR n - wR (n + 1))| ≤
          (|SR u₁ * wR u₁| + |SR (u₀ - 1) * wR (u₀ - 1)|) +
            |∑ n ∈ Finset.Ico (u₀ - 1) u₁, SR n * (wR n - wR (n + 1))| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have hbd1 := hbd_end u₁ (by omega) le_rfl
    have hbd0 := hbd_end (u₀ - 1) le_rfl (by omega)
    have hsum_bd : |SR u₁ * wR u₁| + |SR (u₀ - 1) * wR (u₀ - 1)| +
          |∑ n ∈ Finset.Ico (u₀ - 1) u₁, SR n * (wR n - wR (n + 1))| ≤
        ((9 + 4 * L ^ 4) * 2 ^ 20) * C_ap / L ^ 20 := by
      have h01 : |SR u₁ * wR u₁| + |SR (u₀ - 1) * wR (u₀ - 1)| +
            |∑ n ∈ Finset.Ico (u₀ - 1) u₁, SR n * (wR n - wR (n + 1))| ≤
          (3 * 2 ^ 20) * C_ap / L ^ 20 + (3 * 2 ^ 20) * C_ap / L ^ 20 +
            ((3 + 4 * L ^ 4) * 2 ^ 20) * C_ap / L ^ 20 :=
        add_le_add (add_le_add hbd1 hbd0) hbd_ico
      refine h01.trans_eq ?_
      ring
    calc |SR u₁ * wR u₁ - SR (u₀ - 1) * wR (u₀ - 1) +
            ∑ n ∈ Finset.Ico (u₀ - 1) u₁, SR n * (wR n - wR (n + 1))|
        ≤ ((9 + 4 * L ^ 4) * 2 ^ 20) * C_ap / L ^ 20 := htri.trans hsum_bd
      _ ≤ ((6 * L ^ 4) * 2 ^ 20) * C_ap / L ^ 20 := by gcongr; linarith
      _ = (6 * 2 ^ 20) * C_ap * L ^ 4 / L ^ 20 := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSc, Finset.sum_empty, abs_zero]; positivity

private lemma major_arc_dyadic_block_bound {K M N q : ℕ} {a : ℤ} {θ C_ap : ℝ}
    (hK : 16 ≤ K) (hKM : K ≤ M) (hNK : N ≤ 2 * K)
    (hL_ge16 : 16 ≤ Real.log (K : ℝ)) (hL7_le : (Real.log (K : ℝ)) ^ 7 ≤ (K : ℝ))
    (hq : 1 ≤ q) (hq_le : (q : ℝ) ≤ (Real.log (K : ℝ)) ^ 3)
    (hθ : |θ - (a : ℝ) / q| ≤ (Real.log (K : ℝ)) ^ 4 / ((q : ℝ) * K))
    (hC_ap : 0 < C_ap)
    (hap : ∀ (x : ℝ), 3 ≤ x → ∀ (m : ℕ) [NeZero m], (m : ℝ) ≤ (Real.log x) ^ (4 : ℝ) →
      ∀ (r₀ : ℕ),
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % m = r₀ % m),
            (ArithmeticFunction.moebius n : ℝ)| ≤
          C_ap * x / (Real.log x) ^ (20 : ℝ)) :
    |∑ k ∈ Finset.Ioc M N, sawtoothTerm θ k| ≤
      (36 * 2 ^ 20) * C_ap / (Real.log (K : ℝ)) ^ 2 := by
  set L : ℝ := Real.log (K : ℝ)
  set β : ℝ := θ - (a : ℝ) / q
  have hK_pos : (0 : ℝ) < K := by positivity
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hNe : NeZero q := ⟨by omega⟩
  have hθ_eq : θ = (a : ℝ) / q + β := by dsimp only [β]; ring
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range q) (g := fun k ↦ k % q)
    (fun k _ ↦ Finset.mem_range.mpr (Nat.mod_lt k hq))]
  have hclass : ∀ r₀ ∈ Finset.range q,
      |∑ k ∈ (Finset.Ioc M N).filter (fun k ↦ k % q = r₀), sawtoothTerm θ k| ≤
        (36 * 2 ^ 20) * C_ap / ((q : ℝ) * L ^ 2) := by
    intro r₀ hr₀
    have hr₀_lt : r₀ < q := Finset.mem_range.mp hr₀
    let φ : ℕ → ℝ := fun k ↦ (r₀ : ℝ) * a / q + (k : ℝ) * β
    have hB_φ : ∀ k : ℕ, k % q = r₀ →
        Real.periodicBernoulli 1 ((k : ℝ) * θ) = Real.periodicBernoulli 1 (φ k) := by
      intro k hk
      have hdiv : (k : ℝ) = ((k / q : ℕ) : ℝ) * (q : ℝ) + ((k % q : ℕ) : ℝ) := by
        exact_mod_cast (by linarith [Nat.div_add_mod k q] : k = k / q * q + k % q)
      have heq : (k : ℝ) * θ = φ k + ((((k / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
        dsimp only [φ]; rw [hθ_eq, Int.cast_mul, Int.cast_natCast, hdiv, hk]; field_simp; ring
      rw [heq, Real.periodicBernoulli_add_intCast]
    let cMin : ℤ := ⌊(r₀ : ℝ) * a / q - 2 * L ^ 4 / q⌋
    let cMax : ℤ := ⌊(r₀ : ℝ) * a / q + 2 * L ^ 4 / q⌋
    have hcMin_le_cMax : cMin ≤ cMax := by
      refine Int.floor_mono ?_
      have hnonneg : 0 ≤ 2 * L ^ 4 / (q : ℝ) := by positivity
      linarith
    have hφ_range : ∀ k ∈ Finset.Ioc M N, ⌊φ k⌋ ∈ Finset.Icc cMin cMax := by
      intro k hk
      have hk_le : (k : ℝ) ≤ 2 * K := by
        have := (Finset.mem_Ioc.mp hk).2; exact_mod_cast this.trans hNK
      have hkβ : |(k : ℝ) * β| ≤ 2 * L ^ 4 / q := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        calc (k : ℝ) * |β| ≤ (2 * (K : ℝ)) * (L ^ 4 / ((q : ℝ) * K)) :=
              mul_le_mul hk_le hθ (abs_nonneg _) (by positivity)
          _ = 2 * L ^ 4 / q := by field_simp
      have habs := abs_le.mp hkβ
      exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by dsimp only [φ]; linarith),
        Int.floor_mono (by dsimp only [φ]; linarith)⟩
    have hfiber_c :
        ∑ k ∈ (Finset.Ioc M N).filter (fun k ↦ k % q = r₀), sawtoothTerm θ k =
          ∑ c ∈ Finset.Icc cMin cMax,
            ∑ k ∈ ((Finset.Ioc M N).filter (fun k ↦ k % q = r₀)).filter (fun k ↦ ⌊φ k⌋ = c),
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.periodicBernoulli 1 (φ k) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc cMin cMax) (g := fun k ↦ ⌊φ k⌋)
        (fun k hk ↦ hφ_range k (Finset.mem_filter.mp hk).1)]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [sawtoothTerm]
      rw [hB_φ k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2]
    rw [hfiber_c]
    have hpiece_c : ∀ c ∈ Finset.Icc cMin cMax,
        |∑ k ∈ ((Finset.Ioc M N).filter (fun k ↦ k % q = r₀)).filter (fun k ↦ ⌊φ k⌋ = c),
            (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
              Real.periodicBernoulli 1 (φ k)| ≤
          (6 * 2 ^ 20) * C_ap * L ^ 4 / L ^ 20 := fun c _ ↦
      major_arc_piece_bound hK hKM hNK hL_ge16 hL7_le hq hq_le hθ hC_ap hap hr₀_lt c
    have hcard_c : (((Finset.Icc cMin cMax).card : ℕ) : ℝ) ≤ 6 * L ^ 4 / q := by
      have hcard_int : (((Finset.Icc cMin cMax).card : ℕ) : ℝ) = (cMax : ℝ) + 1 - (cMin : ℝ) := by
        rw [Int.card_Icc]
        have hcast : ((cMax + 1 - cMin).toNat : ℝ) = ((cMax + 1 - cMin : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ cMax + 1 - cMin)
        rw [hcast]; push_cast; ring
      have hcMax_le : (cMax : ℝ) ≤ (r₀ : ℝ) * a / q + 2 * L ^ 4 / q := Int.floor_le _
      have hcMin_gt : (r₀ : ℝ) * a / q - 2 * L ^ 4 / q - 1 < (cMin : ℝ) := Int.sub_one_lt_floor _
      have h1_le : (1 : ℝ) ≤ L ^ 4 / q := by
        rw [one_le_div hq_pos]
        linarith [pow_le_pow_right₀ hL1.le (show 3 ≤ 4 by norm_num)]
      rw [hcard_int]
      linarith [show 2 * L ^ 4 / (q : ℝ) + 2 * L ^ 4 / (q : ℝ) + 2 * (L ^ 4 / (q : ℝ)) =
        6 * L ^ 4 / (q : ℝ) by ring]
    calc |∑ c ∈ Finset.Icc cMin cMax,
            ∑ k ∈ ((Finset.Ioc M N).filter (fun k ↦ k % q = r₀)).filter (fun k ↦ ⌊φ k⌋ = c),
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.periodicBernoulli 1 (φ k)|
        ≤ ∑ c ∈ Finset.Icc cMin cMax,
            |∑ k ∈ ((Finset.Ioc M N).filter (fun k ↦ k % q = r₀)).filter (fun k ↦ ⌊φ k⌋ = c),
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.periodicBernoulli 1 (φ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ Finset.Icc cMin cMax, ((6 * 2 ^ 20) * C_ap * L ^ 4 / L ^ 20) :=
          Finset.sum_le_sum hpiece_c
      _ = (((Finset.Icc cMin cMax).card : ℕ) : ℝ) * ((6 * 2 ^ 20) * C_ap * L ^ 4 / L ^ 20) := by
          simp
      _ ≤ (6 * L ^ 4 / q) * ((6 * 2 ^ 20) * C_ap * L ^ 4 / L ^ 20) :=
          mul_le_mul_of_nonneg_right hcard_c (by positivity)
      _ = (36 * 2 ^ 20) * C_ap / ((q : ℝ) * L ^ 12) := by field_simp; ring
      _ ≤ (36 * 2 ^ 20) * C_ap / ((q : ℝ) * L ^ 2) :=
          div_le_div₀ (by positivity) le_rfl (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1.le (by norm_num)) hq_pos.le)
  calc |∑ r₀ ∈ Finset.range q,
          ∑ k ∈ (Finset.Ioc M N).filter (fun k ↦ k % q = r₀), sawtoothTerm θ k|
      ≤ ∑ r₀ ∈ Finset.range q,
          |∑ k ∈ (Finset.Ioc M N).filter (fun k ↦ k % q = r₀), sawtoothTerm θ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r₀ ∈ Finset.range q, ((36 * 2 ^ 20) * C_ap / ((q : ℝ) * L ^ 2)) :=
        Finset.sum_le_sum hclass
    _ = (q : ℝ) * ((36 * 2 ^ 20) * C_ap / ((q : ℝ) * L ^ 2)) := by simp
    _ = (36 * 2 ^ 20) * C_ap / L ^ 2 := by field_simp

/-- **Davenport's Uniform Dyadic Block Estimate**: there exists $C > 0$ such that for all
integers $3 \le K \le M \le N \le 2K$ and all $\theta \in \mathbb{R}$,
$\bigl|\sum_{M < k \le N} (\mu(k)/k)\,\widetilde{B}_1(k\theta)\bigr| \le C / (\log K)^2$. -/
theorem exists_abs_sum_Ioc_moebius_div_periodicBernoulli_le :
    ∃ C : ℝ, 0 < C ∧ ∀ K M N : ℕ, 3 ≤ K → K ≤ M → M ≤ N → N ≤ 2 * K → ∀ θ : ℝ,
      |∑ k ∈ Finset.Ioc M N,
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
            Real.periodicBernoulli 1 ((k : ℝ) * θ)| ≤
        C / (Real.log (K : ℝ)) ^ 2 := by
  obtain ⟨C₂₀, hC₂₀, hexp₂₀⟩ := CircleMethod.exists_norm_moebiusExpSum_poly_bound 20
  obtain ⟨C_ap, hC_ap, hap⟩ :=
    ArithmeticFunction.exists_moebius_ap_poly_bound 4 20 (by norm_num)
  have hEv_all : ∀ᶠ X : ℝ in Filter.atTop,
      16 ≤ X ∧ 16 ≤ Real.log X ∧ (Real.log X) ^ 7 ≤ X ∧
      Real.log (X * (Real.log X) ^ 3 + 2) ≤ 2 * Real.log X := by
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (16 : ℝ)),
      eventually_log_rpow_le_rpow (p := 7) (c := (1 : ℝ)) one_pos,
      eventually_log_rpow_le_rpow (p := 4) (c := (1 : ℝ)) one_pos] with X h16 hlog16 h7 h4
    have hX_pos : 0 < X := by positivity
    have h7' : (Real.log X) ^ 7 ≤ X := by
      rw [← Real.rpow_natCast]; exact h7.trans_eq (Real.rpow_one X)
    have h4' : (Real.log X) ^ 4 ≤ X := by
      rw [← Real.rpow_natCast]; exact h4.trans_eq (Real.rpow_one X)
    have h3_le : 2 * (Real.log X) ^ 3 ≤ X :=
      (show 2 * (Real.log X) ^ 3 ≤ (Real.log X) ^ 4 by
        nlinarith [pow_pos (by linarith : 0 < Real.log X) 3]).trans h4'
    have hlog_sq : Real.log (X * (Real.log X) ^ 3 + 2) ≤ 2 * Real.log X :=
      (Real.log_le_log (by positivity) (by nlinarith : X * (Real.log X) ^ 3 + 2 ≤ X ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    exact ⟨h16, hlog16, h7', hlog_sq⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hEv_all
  let K₀ : ℕ := max 16 ⌈X₀⌉₊
  have hK₀_ge16 : 16 ≤ K₀ := le_max_left _ _
  let C₁ : ℝ := max (12 + 36 * C₂₀) ((36 * 2 ^ 20) * C_ap)
  let C : ℝ := max C₁ ((Real.log (K₀ : ℝ)) ^ 2)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (sq_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < K₀))))
      (le_max_right _ _)
  refine ⟨C, hC_pos, fun K M N hK3 hKM hMN hNK θ ↦ ?_⟩
  change |∑ k ∈ Finset.Ioc M N, sawtoothTerm θ k| ≤ C / (Real.log (K : ℝ)) ^ 2
  have hK_pos : (0 : ℝ) < K := by positivity
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  rcases lt_or_ge K K₀ with hK_lt | hK_ge
  · have htriv : |∑ k ∈ Finset.Ioc M N, sawtoothTerm θ k| ≤ 1 := by
      calc |∑ k ∈ Finset.Ioc M N, sawtoothTerm θ k|
          ≤ ∑ k ∈ Finset.Ioc M N, |sawtoothTerm θ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ioc M N, (1 / (K : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkK : (K : ℝ) ≤ k := by
              have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : K ≤ k)
            exact abs_moebius_div_mul_le hK_pos hkK
              ((abs_periodicBernoulli_one_le_half _).trans (by norm_num))
        _ = ((N - M : ℕ) : ℝ) * (1 / (K : ℝ)) := by simp [Nat.card_Ioc]
        _ ≤ (K : ℝ) * (1 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N - M ≤ K)) (by positivity)
        _ = 1 := by field_simp
    have hlogK₀_pos : 0 < Real.log (K₀ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < K₀))
    have hlog_le : (Real.log (K : ℝ)) ^ 2 ≤ (Real.log (K₀ : ℝ)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_pos hlogK_pos, abs_of_pos hlogK₀_pos]
        exact Real.log_le_log hK_pos (by exact_mod_cast hK_lt.le))
    calc |∑ k ∈ Finset.Ioc M N, sawtoothTerm θ k| ≤ 1 := htriv
      _ = (Real.log (K : ℝ)) ^ 2 / (Real.log (K : ℝ)) ^ 2 :=
          (div_self (sq_pos_of_pos hlogK_pos).ne').symm
      _ ≤ (Real.log (K₀ : ℝ)) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by gcongr
      _ ≤ C / (Real.log (K : ℝ)) ^ 2 := by gcongr; exact le_max_right _ _
  · have hX₀_le : X₀ ≤ (K : ℝ) :=
      (Nat.le_ceil X₀).trans (Nat.cast_le.mpr ((le_max_right 16 _).trans hK_ge))
    obtain ⟨_, hL_ge16, hL7_le, hlog_M₀_arg⟩ := hX₀ (K : ℝ) hX₀_le
    have hK16 : 16 ≤ K := hK₀_ge16.trans hK_ge
    set L : ℝ := Real.log (K : ℝ)
    have hL1 : 1 < L := by linarith
    have hL4_le_K : L ^ 4 ≤ (K : ℝ) := by
      linarith [pow_le_pow_right₀ hL1.le (show 4 ≤ 7 by norm_num)]
    set R : ℕ := max 1 ⌊(K : ℝ) / L ^ 4⌋₊
    have hR_pos : 0 < R := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    obtain ⟨r, hr_approx, hqR⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hR_pos
    set q : ℕ := r.den
    set a : ℤ := r.num
    have hq_pos : 1 ≤ q := r.pos
    have hcop : IsCoprime a (q : ℤ) := rat_isCoprime_num_den r
    rw [Rat.cast_def] at hr_approx
    have hR_le : (R : ℝ) ≤ (K : ℝ) / L ^ 4 := by
      have h1 : (1 : ℝ) ≤ (K : ℝ) / L ^ 4 := by rw [one_le_div (by positivity)]; exact hL4_le_K
      dsimp only [R]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le h1 (Nat.floor_le (by positivity))
    rcases lt_or_ge (L ^ (3 : ℝ)) (q : ℝ) with hq_gt | hq_le
    · have hlog_M₀ : Real.log ((⌈(K : ℝ) * L ^ (3 : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * L := by
        rw [show L ^ (3 : ℝ) = L ^ 3 by norm_cast]
        have hceil_lt : ((⌈(K : ℝ) * L ^ 3⌉₊ : ℕ) : ℝ) ≤ (K : ℝ) * L ^ 3 + 2 :=
          (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
        exact (Real.log_le_log (by positivity) hceil_lt).trans hlog_M₀_arg
      have hR_le' : (R : ℝ) ≤ (K : ℝ) / L ^ (4 : ℝ) := by convert hR_le using 2; norm_cast
      refine (minor_arc_dyadic_block_bound hK16 hKM hMN hNK (by linarith) hL7_le hlog_M₀ hcop
        hq_gt hqR hR_le' hr_approx hC₂₀ hexp₂₀).trans ?_
      gcongr; exact (le_max_left (12 + 36 * C₂₀) _).trans (le_max_left C₁ _)
    · have hq_le' : (q : ℝ) ≤ L ^ 3 := by convert hq_le using 1; norm_cast
      have hθ_maj : |θ - (a : ℝ) / q| ≤ L ^ 4 / ((q : ℝ) * K) := by
        have hR1 : (K : ℝ) / L ^ 4 < (R : ℝ) + 1 := by
          have : (⌊(K : ℝ) / L ^ 4⌋₊ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
          linarith [Nat.lt_floor_add_one ((K : ℝ) / L ^ 4)]
        calc |θ - (a : ℝ) / q| ≤ 1 / (((R : ℝ) + 1) * q) := hr_approx
          _ ≤ 1 / (((K : ℝ) / L ^ 4) * q) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_right hR1.le (Nat.cast_pos.mpr hq_pos).le)
          _ = L ^ 4 / ((q : ℝ) * K) := by field_simp
      refine (major_arc_dyadic_block_bound hK16 hKM hNK hL_ge16 hL7_le hq_pos hq_le'
        hθ_maj hC_ap hap).trans ?_
      gcongr; exact (le_max_right (12 + 36 * C₂₀) _).trans (le_max_left C₁ _)

end Real
