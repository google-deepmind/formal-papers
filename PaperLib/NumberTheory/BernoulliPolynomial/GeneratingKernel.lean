module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Complex Bernoulli Exponential Generating Kernel and Uniform Factorial Decay

This module develops the removable-singularity complex exponential generating kernel of the
Bernoulli polynomials, its holomorphic and real-analytic regularity on $\{z \in \mathbb{C} :
\|z\| < 2\pi\}$, its iterated complex derivatives and convergent Taylor series, uniform Cauchy
coefficient estimates on compact subsets of $\mathbb{C}$, and sharp Fourier factorial decay bounds
and uniform convergence on closed subdisks, following:
* the complex Bernoulli exponential generating kernel `Bernoulli.bernoulliGenKernel`, equal to $1$
  at $z = 0$ and $\frac{z e^{x z}}{e^z - 1}$ for $z \ne 0$;
* characterization of the roots of $e^z - 1 = 0$, factorization via `dslope Complex.exp 0`,
  holomorphicity and analyticity in $z$ on $\|z\| < 2\pi$, and joint complex differentiability and
  continuity on $\mathbb{C} \times \{z \in \mathbb{C} : \|z\| < 2\pi\}$;
* identification of the $k$-th complex derivative at $z = 0$ with $B_k(x)$, absolute summability
  and Taylor convergence of $\sum_{k=0}^\infty B_k(x) \frac{z^k}{k!} = g(x, z)$ on $\|z\| < 2\pi$,
  and uniform Cauchy coefficient bounds on bounded sets $\|x\| \le M$ and on $[0, 1]$;
* the sharp Fourier factorial bound $|B_k(y) / k!| \le 4 / (2\pi)^k$ for $y \in [0, 1]$ and
  $y = \{x\}$, together with uniform convergence of the norm and complex partial sums on
  $\{z \in \mathbb{C} : \|z\| \le R\} \times [0, 1]$ and
  $\{z \in \mathbb{C} : \|z\| \le R\} \times \mathbb{R}$ for every $0 \le R < 2\pi$.

## Main declarations

- `Bernoulli.bernoulliGenKernel`: removable-singularity complex exponential generating kernel
  $g(x, z)$ of the Bernoulli polynomials
- `Bernoulli.exp_sub_one_eq_zero_iff`, `Bernoulli.differentiableOn_bernoulliGenKernel`,
  `Bernoulli.analyticOnNhd_bernoulliGenKernel`,
  `Bernoulli.differentiableOn_uncurry_bernoulliGenKernel`: zero locus of $e^z - 1$, slicewise
  analyticity, and joint holomorphicity on $\mathbb{C} \times \{\|z\| < 2\pi\}$
- `Bernoulli.iteratedDeriv_bernoulliGenKernel_zero`,
  `Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial`,
  `Bernoulli.exists_norm_aeval_bernoulli_div_factorial_le_of_norm_le`: Taylor derivatives at
  $z = 0$, convergent exponential generating series on $\|z\| < 2\pi$, and uniform Cauchy bounds
- `Bernoulli.abs_bernoulliFun_div_factorial_le_of_mem_Icc`,
  `Bernoulli.tendstoUniformlyOn_bernoulliFun_gen`,
  `Bernoulli.tendstoUniformlyOn_bernoulliFun_fract_gen`: sharp $4 / (2\pi)^k$ factorial decay on
  $[0, 1]$ and uniform convergence on closed subdisks of radius $R < 2\pi$

## References

* Dae San Kim, Hye Kyun Kim, Taekyun Kim, Hyunseok Lee, Seongho Park, *Multi-Lah numbers and
  multi-Stirling numbers of the first kind*, arXiv:2106.10917 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Bernoulli

section AnalyticKernel

open Complex Topology
open scoped NNReal

/-- The removable-singularity complex exponential generating kernel of the Bernoulli polynomials,
equal to $1$ at $z = 0$ and $\frac{z e^{x z}}{e^z - 1}$ for $z \ne 0$. -/
noncomputable def bernoulliGenKernel (x z : ℂ) : ℂ :=
  if z = 0 then 1 else z * Complex.exp (x * z) / (Complex.exp z - 1)

/-- Definitional formula for `Bernoulli.bernoulliGenKernel`. -/
theorem bernoulliGenKernel_def (x z : ℂ) :
    bernoulliGenKernel x z =
      if z = 0 then 1 else z * Complex.exp (x * z) / (Complex.exp z - 1) := rfl

/-- At $z = 0$, the Bernoulli generating kernel evaluates to $1$ for every $x \in \mathbb{C}$. -/
@[simp, grind =]
theorem bernoulliGenKernel_zero (x : ℂ) : bernoulliGenKernel x 0 = 1 := by
  simp [bernoulliGenKernel]

/-- Away from $z = 0$, `Bernoulli.bernoulliGenKernel` equals $\frac{z e^{x z}}{e^z - 1}$. -/
theorem bernoulliGenKernel_of_ne_zero (x : ℂ) {z : ℂ} (hz : z ≠ 0) :
    bernoulliGenKernel x z = z * Complex.exp (x * z) / (Complex.exp z - 1) := by
  simp [bernoulliGenKernel, hz]

/-- Multiplicative factorization $g(x, z) = e^{x z} g(0, z)$ of `Bernoulli.bernoulliGenKernel`. -/
theorem bernoulliGenKernel_eq_exp_mul_zero (x z : ℂ) :
    bernoulliGenKernel x z = Complex.exp (x * z) * bernoulliGenKernel 0 z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [bernoulliGenKernel_of_ne_zero _ hz, zero_mul, Complex.exp_zero, mul_one]; ring

/-- The complex exponential equation $e^z - 1 = 0$ holds if and only if $z = 2\pi i n$ for some
$n \in \mathbb{Z}$. -/
theorem exp_sub_one_eq_zero_iff (z : ℂ) :
    Complex.exp z - 1 = 0 ↔ ∃ n : ℤ, z = 2 * Real.pi * Complex.I * (n : ℂ) := by
  rw [sub_eq_zero, Complex.exp_eq_one_iff]
  exact exists_congr fun n ↦ by rw [mul_comm (n : ℂ)]

/-- Every nonzero complex number $z$ in the open disk $\|z\| < 2\pi$ satisfies $e^z - 1 \ne 0$. -/
theorem exp_sub_one_ne_zero_of_norm_lt_two_pi {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    Complex.exp z - 1 ≠ 0 := by
  intro h
  rcases (exp_sub_one_eq_zero_iff z).mp h with ⟨n, rfl⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact hz0 (by simp)
  have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  have hnorm : 2 * Real.pi ≤ ‖2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
    nlinarith [Real.pi_pos]
  linarith

/-- For $0 < \|z\| < 2\pi$, the denominator $e^z - 1$ is nonzero. -/
theorem exp_sub_one_ne_zero_of_pos_of_norm_lt_two_pi {z : ℂ} (hz0 : 0 < ‖z‖)
    (hz : ‖z‖ < 2 * Real.pi) : Complex.exp z - 1 ≠ 0 :=
  exp_sub_one_ne_zero_of_norm_lt_two_pi (norm_pos_iff.mp hz0) hz

private lemma differentiable_dslope_exp_zero : Differentiable ℂ (dslope Complex.exp 0) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_exp.differentiableOn

private lemma dslope_exp_zero_ne_zero_of_norm_lt_two_pi {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    dslope Complex.exp 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, Complex.deriv_exp, Complex.exp_zero]; exact one_ne_zero
  · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, Complex.exp_zero]
    exact div_ne_zero (exp_sub_one_ne_zero_of_norm_lt_two_pi hz0 hz) hz0

/-- On $\|z\| < 2\pi$, `Bernoulli.bernoulliGenKernel` factors as
$e^{x z} (\mathrm{dslope}\,\exp\,0\,z)^{-1}$. -/
theorem bernoulliGenKernel_eq_exp_mul_inv_dslope (x : ℂ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    bernoulliGenKernel x z = Complex.exp (x * z) * (dslope Complex.exp 0 z)⁻¹ := by
  rw [bernoulliGenKernel_eq_exp_mul_zero]; congr 1
  by_cases hz0 : z = 0
  · subst hz0; simp [dslope_same, Complex.deriv_exp]
  · rw [bernoulliGenKernel_of_ne_zero 0 hz0, dslope_of_ne _ hz0, slope_def_field, sub_zero,
      Complex.exp_zero, zero_mul, Complex.exp_zero, mul_one, inv_div]

/-- For every $x \in \mathbb{C}$, $z \mapsto g(x, z)$ is complex differentiable at every $z$ with
$\|z\| < 2\pi$. -/
theorem differentiableAt_bernoulliGenKernel (x : ℂ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    DifferentiableAt ℂ (bernoulliGenKernel x) z := by
  have hball : {w : ℂ | ‖w‖ < 2 * Real.pi} ∈ 𝓝 z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  have heq : bernoulliGenKernel x =ᶠ[𝓝 z]
      fun w : ℂ ↦ Complex.exp (x * w) * (dslope Complex.exp 0 w)⁻¹ :=
    Filter.eventually_of_mem hball fun w hw ↦ bernoulliGenKernel_eq_exp_mul_inv_dslope x hw
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  exact ((differentiableAt_id.const_mul x).cexp).mul
    ((differentiable_dslope_exp_zero z).inv (dslope_exp_zero_ne_zero_of_norm_lt_two_pi hz))

/-- For every $x \in \mathbb{C}$, $z \mapsto g(x, z)$ is complex differentiable on the open disk
$\{z \in \mathbb{C} : \|z\| < 2\pi\}$. -/
theorem differentiableOn_bernoulliGenKernel (x : ℂ) :
    DifferentiableOn ℂ (bernoulliGenKernel x) {z : ℂ | ‖z‖ < 2 * Real.pi} :=
  fun _ hz ↦ (differentiableAt_bernoulliGenKernel x hz).differentiableWithinAt

/-- For every $x \in \mathbb{C}$, $z \mapsto g(x, z)$ is complex analytic on a neighborhood of
$\{z \in \mathbb{C} : \|z\| < 2\pi\}$. -/
theorem analyticOnNhd_bernoulliGenKernel (x : ℂ) :
    AnalyticOnNhd ℂ (bernoulliGenKernel x) {z : ℂ | ‖z‖ < 2 * Real.pi} :=
  (differentiableOn_bernoulliGenKernel x).analyticOnNhd
    (isOpen_lt continuous_norm continuous_const)

/-- For every $x \in \mathbb{C}$ and $\|z\| < 2\pi$, $z \mapsto g(x, z)$ is complex analytic at
$z$. -/
theorem analyticAt_bernoulliGenKernel (x : ℂ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    AnalyticAt ℂ (bernoulliGenKernel x) z :=
  analyticOnNhd_bernoulliGenKernel x z hz

/-- Joint complex differentiability of $(x, z) \mapsto g(x, z)$ at every point
$p \in \mathbb{C} \times \mathbb{C}$ with $\|p.2\| < 2\pi$. -/
theorem differentiableAt_uncurry_bernoulliGenKernel {p : ℂ × ℂ} (hp : ‖p.2‖ < 2 * Real.pi) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ bernoulliGenKernel q.1 q.2) p := by
  have hopen : IsOpen {q : ℂ × ℂ | ‖q.2‖ < 2 * Real.pi} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have heq : (fun q : ℂ × ℂ ↦ bernoulliGenKernel q.1 q.2) =ᶠ[𝓝 p]
      fun q : ℂ × ℂ ↦ Complex.exp (q.1 * q.2) * (dslope Complex.exp 0 q.2)⁻¹ :=
    Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq ↦
      bernoulliGenKernel_eq_exp_mul_inv_dslope q.1 hq
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hd1 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ Complex.exp (q.1 * q.2)) p :=
    (differentiableAt_fst.mul differentiableAt_snd).cexp
  have hd2 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ dslope Complex.exp 0 q.2) p :=
    (differentiable_dslope_exp_zero p.2).comp p differentiableAt_snd
  exact hd1.mul (hd2.inv (dslope_exp_zero_ne_zero_of_norm_lt_two_pi hp))

/-- Joint complex differentiability of $(x, z) \mapsto g(x, z)$ on
$\mathbb{C} \times \{z \in \mathbb{C} : \|z\| < 2\pi\}$. -/
theorem differentiableOn_uncurry_bernoulliGenKernel :
    DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ bernoulliGenKernel q.1 q.2)
      (Set.univ ×ˢ {z : ℂ | ‖z‖ < 2 * Real.pi}) :=
  fun _ hp ↦ (differentiableAt_uncurry_bernoulliGenKernel hp.2).differentiableWithinAt

/-- Joint continuity of $(x, z) \mapsto g(x, z)$ on
$\mathbb{C} \times \{z \in \mathbb{C} : \|z\| < 2\pi\}$. -/
theorem continuousOn_uncurry_bernoulliGenKernel :
    ContinuousOn (fun q : ℂ × ℂ ↦ bernoulliGenKernel q.1 q.2)
      (Set.univ ×ˢ {z : ℂ | ‖z‖ < 2 * Real.pi}) :=
  differentiableOn_uncurry_bernoulliGenKernel.continuousOn

private lemma bernoulliGenKernel_mul_exp_sub_one (x : ℂ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    bernoulliGenKernel x z * (Complex.exp z - 1) = z * Complex.exp (x * z) := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · rw [bernoulliGenKernel_of_ne_zero x hz0]
    exact div_mul_cancel₀ _ (exp_sub_one_ne_zero_of_norm_lt_two_pi hz0 hz)

private lemma iteratedDeriv_exp_sub_one_zero (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ Complex.exp z - 1) 0 = if k = 0 then 0 else 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun z : ℂ ↦ Complex.exp z - 1) = Complex.exp := by
      ext z; exact ((Complex.hasDerivAt_exp z).sub_const (1 : ℂ)).deriv
    rw [hderiv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]; simp

private lemma iteratedDeriv_mul_exp_zero (x : ℂ) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ ↦ z * Complex.exp (x * z)) 0 =
      if m = 0 then 0 else (m : ℂ) * x ^ (m - 1) := by
  suffices h : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ z * Complex.exp (x * z)) =
      fun z : ℂ ↦ (k : ℂ) * x ^ (k - 1) * Complex.exp (x * z) +
        z * x ^ k * Complex.exp (x * z) by
    rw [h m]; cases m <;> simp
  intro k
  induction k with
  | zero => ext z; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext z
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (x * w)) (Complex.exp (x * z) * x) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul x).cexp
    have h1 := hexp.const_mul ((k : ℂ) * x ^ (k - 1))
    have h2 := ((hasDerivAt_id' z).mul_const (x ^ k)).fun_mul hexp
    refine ((h1.fun_add h2).congr_deriv ?_).deriv
    cases k with
    | zero => simp; ring
    | succ k => simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma sum_choose_mul_aeval_bernoulli (k : ℕ) (x : ℂ) :
    (∑ i ∈ Finset.range (k + 1),
      ((k + 1).choose i : ℂ) * Polynomial.aeval x (Polynomial.bernoulli i)) =
      ((k + 1 : ℕ) : ℂ) * x ^ k := by
  have h := congr_arg (Polynomial.aeval x) (Polynomial.sum_bernoulli k)
  rw [map_sum, Polynomial.aeval_monomial] at h
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (h.trans ?_)
  · simp [Algebra.smul_def]
  · simp

/-- At $z = 0$, the $k$-th complex derivative of $z \mapsto g(x, z)$ equals the $k$-th Bernoulli
polynomial evaluated at $x \in \mathbb{C}$. -/
theorem iteratedDeriv_bernoulliGenKernel_zero (x : ℂ) (k : ℕ) :
    iteratedDeriv k (bernoulliGenKernel x) 0 = Polynomial.aeval x (Polynomial.bernoulli k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hball : {z : ℂ | ‖z‖ < 2 * Real.pi} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [Real.pi_pos])
    have hev : (fun z : ℂ ↦ bernoulliGenKernel x z * (Complex.exp z - 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ ↦ z * Complex.exp (x * z) :=
      Filter.eventually_of_mem hball fun z hz ↦ bernoulliGenKernel_mul_exp_sub_one x hz
    have hideriv := hev.iteratedDeriv_eq (k + 1)
    have hcd1 : ContDiffAt ℂ ((k + 1 : ℕ) : WithTop ℕ∞) (bernoulliGenKernel x) 0 :=
      (analyticAt_bernoulliGenKernel x (by simp [Real.pi_pos])).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ ((k + 1 : ℕ) : WithTop ℕ∞) (fun z : ℂ ↦ Complex.exp z - 1) 0 :=
      (Complex.contDiff_exp.sub contDiff_const).contDiffAt
    have hmul := iteratedDeriv_mul (x := (0 : ℂ)) hcd1 hcd2
    rw [Pi.mul_def] at hmul
    rw [hmul, iteratedDeriv_mul_exp_zero x (k + 1)] at hideriv
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hideriv
    rw [Finset.sum_range_succ] at hideriv
    simp only [Nat.sub_self, iteratedDeriv_exp_sub_one_zero, ↓reduceIte, mul_zero, add_zero]
      at hideriv
    have hsum_lhs : (∑ i ∈ Finset.range (k + 1),
        ((k + 1).choose i : ℂ) * iteratedDeriv i (bernoulliGenKernel x) 0 *
          if k + 1 - i = 0 then (0 : ℂ) else 1) =
        ∑ i ∈ Finset.range (k + 1),
          ((k + 1).choose i : ℂ) * iteratedDeriv i (bernoulliGenKernel x) 0 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [ite_eq_right (by rw [Finset.mem_range] at hi; omega), mul_one]
    rw [hsum_lhs] at hideriv
    have hbern := sum_choose_mul_aeval_bernoulli k x
    rw [Finset.sum_range_succ] at hideriv hbern
    have hprev : (∑ i ∈ Finset.range k,
        ((k + 1).choose i : ℂ) * iteratedDeriv i (bernoulliGenKernel x) 0) =
        ∑ i ∈ Finset.range k,
          ((k + 1).choose i : ℂ) * Polynomial.aeval x (Polynomial.bernoulli i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
    rw [hprev, ← hbern] at hideriv
    have hcancel := add_left_cancel hideriv
    simp only [Nat.choose_succ_self_right] at hcancel
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hcancel

private lemma cauchyPowerSeries_bernoulliGenKernel_apply (x : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hR : R < 2 * Real.pi) (k : ℕ) (w : ℂ) :
    cauchyPowerSeries (bernoulliGenKernel x) 0 R k (fun _ ↦ w) =
      Polynomial.aeval x (Polynomial.bernoulli k) * w ^ k / (k.factorial : ℂ) := by
  have hd : DifferentiableOn ℂ (bernoulliGenKernel x) (Metric.closedBall 0 R) := by
    refine (differentiableOn_bernoulliGenKernel x).mono fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact lt_of_le_of_lt hz hR
  have hRnn : (0 : ℝ≥0) < ⟨R, hR0.le⟩ := by exact_mod_cast hR0
  have hfac := (hd.hasFPowerSeriesOnBall hRnn).factorial_smul 1 k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    iteratedDeriv_bernoulliGenKernel_zero] at hfac
  have hone : cauchyPowerSeries (bernoulliGenKernel x) 0 R k (fun _ ↦ (1 : ℂ)) =
      Polynomial.aeval x (Polynomial.bernoulli k) / (k.factorial : ℂ) := by
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [nsmul_eq_mul] at hfac
    rwa [eq_div_iff hfk, mul_comm]
  have hw : cauchyPowerSeries (bernoulliGenKernel x) 0 R k (fun _ ↦ w) =
      w ^ k * cauchyPowerSeries (bernoulliGenKernel x) 0 R k (fun _ ↦ (1 : ℂ)) := by
    have hfun : (fun _ : Fin k ↦ w) = fun _ : Fin k ↦ w • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfun]
    rw [(cauchyPowerSeries (bernoulliGenKernel x) 0 R k).map_smul_univ]; simp
  rw [hw, hone]; ring

/-- Convergent exponential generating series of the Bernoulli polynomials on the open disk
$\|z\| < 2\pi$: for every $x \in \mathbb{C}$ and $\|z\| < 2\pi$,
$\sum_{k=0}^\infty B_k(x) \frac{z^k}{k!} = g(x, z)$. -/
theorem hasSum_aeval_bernoulli_mul_pow_div_factorial (x : ℂ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ Polynomial.aeval x (Polynomial.bernoulli k) * z ^ k / (k.factorial : ℂ))
      (bernoulliGenKernel x z) := by
  let R : ℝ := (‖z‖ + 2 * Real.pi) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
  have hR : R < 2 * Real.pi := by dsimp only [R]; linarith
  have hzR : ‖z‖ < R := by dsimp only [R]; linarith
  have hd : DifferentiableOn ℂ (bernoulliGenKernel x) (Metric.closedBall 0 R) := by
    refine (differentiableOn_bernoulliGenKernel x).mono fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact lt_of_le_of_lt hw hR
  let Rnn : ℝ≥0 := ⟨R, hR0.le⟩
  have hRnn : (0 : ℝ≥0) < Rnn := by exact_mod_cast hR0
  have hmem : z ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hzR
  have hsum := (hd.hasFPowerSeriesOnBall hRnn).hasSum hmem
  rw [zero_add] at hsum
  exact hsum.congr_fun fun k ↦ (cauchyPowerSeries_bernoulliGenKernel_apply x hR0 hR k z).symm

/-- `tsum` evaluation of the Bernoulli polynomial exponential generating series on $\|z\| < 2\pi$:
$\sum_{k=0}^\infty B_k(x) \frac{z^k}{k!} = g(x, z)$. -/
theorem tsum_aeval_bernoulli_mul_pow_div_factorial (x : ℂ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    (∑' k : ℕ, Polynomial.aeval x (Polynomial.bernoulli k) * z ^ k / (k.factorial : ℂ)) =
      bernoulliGenKernel x z :=
  (hasSum_aeval_bernoulli_mul_pow_div_factorial x hz).tsum_eq

/-- Uniform Cauchy coefficient estimate on bounded subsets of $\mathbb{C}$: for every radius
$0 < R' < 2\pi$ and bound $M \in \mathbb{R}$, there exists $C > 0$ such that
$\|B_k(x) / k!\| \le C / (R')^k$ for all $x \in \mathbb{C}$ with $\|x\| \le M$ and all
$k \in \mathbb{N}$. -/
theorem exists_norm_aeval_bernoulli_div_factorial_le_of_norm_le (M : ℝ) {R' : ℝ}
    (hR0 : 0 < R') (hR : R' < 2 * Real.pi) :
    ∃ C > (0 : ℝ), ∀ x : ℂ, ‖x‖ ≤ M → ∀ k : ℕ,
      ‖Polynomial.aeval x (Polynomial.bernoulli k) / (k.factorial : ℂ)‖ ≤ C / R' ^ k := by
  let K : Set (ℂ × ℂ) := Metric.closedBall 0 M ×ˢ Metric.sphere 0 R'
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) M).prod (isCompact_sphere (0 : ℂ) R')
  have hK_cont : ContinuousOn (fun q : ℂ × ℂ ↦ bernoulliGenKernel q.1 q.2) K := by
    refine continuousOn_uncurry_bernoulliGenKernel.mono fun q hq ↦ ⟨trivial, ?_⟩
    have hsp : ‖q.2‖ = R' := by simpa [Metric.mem_sphere, dist_zero_right] using hq.2
    exact hsp.trans_lt hR
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  let C : ℝ := max B 0 + 1
  refine ⟨C, by dsimp only [C]; positivity, fun x hx k ↦ ?_⟩
  have hcoeff := cauchyPowerSeries_bernoulliGenKernel_apply x hR0 hR k 1
  rw [one_pow, mul_one] at hcoeff
  have hop : ‖cauchyPowerSeries (bernoulliGenKernel x) 0 R' k (fun _ ↦ (1 : ℂ))‖ ≤
      ‖cauchyPowerSeries (bernoulliGenKernel x) 0 R' k‖ := by
    simpa only [Finset.prod_const_one, norm_one, one_pow, mul_one] using
      (cauchyPowerSeries (bernoulliGenKernel x) 0 R' k).le_opNorm (fun _ ↦ (1 : ℂ))
  rw [← hcoeff]
  refine hop.trans ((norm_cauchyPowerSeries_le (bernoulliGenKernel x) 0 R' k).trans ?_)
  have hcircle : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      ‖bernoulliGenKernel x (circleMap 0 R' θ)‖ ≤ C := fun θ _ ↦ by
    have hmem : (x, circleMap 0 R' θ) ∈ K :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx, by simp [abs_of_pos hR0]⟩
    have hleB := hB (x, circleMap 0 R' θ) hmem
    dsimp only [C]; linarith [le_max_left B 0]
  have hint_le : (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖bernoulliGenKernel x (circleMap 0 R' θ)‖) ≤
      ∫ _ : ℝ in (0 : ℝ)..2 * Real.pi, C := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ intervalIntegrable_const ?_
    · have hcont_x : ContinuousOn (bernoulliGenKernel x) (Metric.sphere 0 R') :=
        (differentiableOn_bernoulliGenKernel x).continuousOn.mono fun z hz ↦ by
          have hsp : ‖z‖ = R' := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          exact hsp.trans_lt hR
      exact (continuous_norm.comp_continuousOn
        (hcont_x.comp (continuous_circleMap 0 R').continuousOn fun _ _ ↦ by
          simp [abs_of_pos hR0])).intervalIntegrable
    · intro θ hθ; exact hcircle θ (Set.uIcc_of_le Real.two_pi_pos.le ▸ hθ)
  have hint_const : (∫ _ : ℝ in (0 : ℝ)..2 * Real.pi, C) = 2 * Real.pi * C := by simp [mul_comm]
  have havg : (2 * Real.pi)⁻¹ *
      (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖bernoulliGenKernel x (circleMap 0 R' θ)‖) ≤ C := by
    calc (2 * Real.pi)⁻¹ *
          (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖bernoulliGenKernel x (circleMap 0 R' θ)‖)
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * C) := by
          rw [← hint_const]
          exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = C := inv_mul_cancel_left₀ Real.two_pi_pos.ne' C
  calc ((2 * Real.pi)⁻¹ *
        ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖bernoulliGenKernel x (circleMap 0 R' θ)‖) *
        |R'|⁻¹ ^ k
    _ ≤ C * |R'|⁻¹ ^ k := mul_le_mul_of_nonneg_right havg (by positivity)
    _ = C / R' ^ k := by rw [abs_of_pos hR0, inv_pow, div_eq_mul_inv]

/-- Absolute summability of the Bernoulli polynomial exponential generating series for every
$x \in \mathbb{C}$ and $\|z\| < 2\pi$. -/
theorem summable_norm_aeval_bernoulli_mul_pow_div_factorial (x : ℂ) {z : ℂ}
    (hz : ‖z‖ < 2 * Real.pi) :
    Summable (fun k : ℕ ↦ ‖Polynomial.aeval x (Polynomial.bernoulli k) * z ^ k /
      (k.factorial : ℂ)‖) := by
  obtain ⟨R', hR0, hR, hzR⟩ : ∃ R' : ℝ, 0 < R' ∧ R' < 2 * Real.pi ∧ ‖z‖ < R' :=
    ⟨(‖z‖ + 2 * Real.pi) / 2, by linarith [norm_nonneg z], by linarith, by linarith⟩
  obtain ⟨C, _, hC⟩ := exists_norm_aeval_bernoulli_div_factorial_le_of_norm_le ‖x‖ hR0 hR
  have hgeom : Summable (fun k : ℕ ↦ C * (‖z‖ / R') ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hR0.le)
      ((div_lt_one hR0).mpr hzR)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  rw [mul_div_right_comm, norm_mul, norm_pow]
  calc ‖Polynomial.aeval x (Polynomial.bernoulli k) / (k.factorial : ℂ)‖ * ‖z‖ ^ k
    _ ≤ (C / R' ^ k) * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right (hC x le_rfl k) (pow_nonneg (norm_nonneg z) k)
    _ = C * (‖z‖ / R') ^ k := by rw [div_pow]; ring

/-- Uniform Cauchy coefficient estimate on $[0, 1]$: for every radius $0 < R' < 2\pi$, there
exists $C > 0$ such that $\|B_k(x) / k!\| \le C / (R')^k$ for all $x \in [0, 1]$ and
$k \in \mathbb{N}$. -/
theorem exists_norm_aeval_bernoulli_div_factorial_le_Icc {R' : ℝ} (hR0 : 0 < R')
    (hR : R' < 2 * Real.pi) :
    ∃ C > (0 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℕ,
      ‖Polynomial.aeval (x : ℂ) (Polynomial.bernoulli k) / (k.factorial : ℂ)‖ ≤ C / R' ^ k := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_aeval_bernoulli_div_factorial_le_of_norm_le 1 hR0 hR
  refine ⟨C, hC_pos, fun x hx k ↦ hC (x : ℂ) ?_ k⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

/-- Real-valued uniform Cauchy coefficient estimate on $[0, 1]$: for every radius
$0 < R' < 2\pi$, there exists $C > 0$ such that $|B_k(x) / k!| \le C / (R')^k$ for all
$x \in [0, 1]$ and $k \in \mathbb{N}$. -/
theorem exists_abs_bernoulliFun_div_factorial_le_Icc {R' : ℝ} (hR0 : 0 < R')
    (hR : R' < 2 * Real.pi) :
    ∃ C > (0 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℕ,
      |bernoulliFun k x / (k.factorial : ℝ)| ≤ C / R' ^ k := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_aeval_bernoulli_div_factorial_le_Icc hR0 hR
  refine ⟨C, hC_pos, fun x hx k ↦ ?_⟩
  have hcast : ‖Polynomial.aeval (x : ℂ) (Polynomial.bernoulli k) / (k.factorial : ℂ)‖ =
      |bernoulliFun k x / (k.factorial : ℝ)| := by
    rw [← ofReal_bernoulliFun_eq_aeval]
    have hdiv : ((bernoulliFun k x : ℂ) / (k.factorial : ℂ)) =
        ((bernoulliFun k x / (k.factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.norm_real, Real.norm_eq_abs]
  rw [← hcast]; exact hC x hx k

end AnalyticKernel

section SharpDecayAndUniformConvergence

open Complex Real Set

/-- Sharp uniform factorial decay bound $|B_k(y) / k!| \le 4 / (2\pi)^k$ for all $k \in \mathbb{N}$
and $y \in [0, 1]$. -/
theorem abs_bernoulliFun_div_factorial_le_of_mem_Icc (k : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun k y / (k.factorial : ℝ)| ≤ 4 / (2 * Real.pi) ^ k := by
  rcases k with _ | _ | k
  · simp [bernoulliFun_zero]
  · simp only [zero_add, bernoulliFun_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    rcases hy with ⟨hy0, hy1⟩
    refine (abs_le.mpr ⟨by linarith, by linarith⟩ : |y - 1 / 2| ≤ 1 / 2).trans ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.pi_lt_four]
  · have hk2 : 2 ≤ k + 2 := by omega
    have hsum := hasSum_one_div_nat_pow_mul_fourier hk2 hy
    let u : ℕ → ℂ := fun n ↦
      (1 : ℂ) / (n : ℂ) ^ (k + 2) *
        (AddCircle.fourier (n : ℤ) (y : UnitAddCircle) + (-1 : ℂ) ^ (k + 2) *
          AddCircle.fourier (-(n : ℤ)) (y : UnitAddCircle))
    have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ 2 * (1 / (n : ℝ) ^ 2) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [u]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hpow : (1 : ℝ) / (n : ℝ) ^ (k + 2) ≤ 1 / (n : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 hk2)
        have hf1 : ‖AddCircle.fourier (n : ℤ) (y : UnitAddCircle)‖ = 1 := by
          rw [AddCircle.fourier_coe_apply]; simp only [ofReal_one, div_one, Int.cast_natCast]
          rw [show 2 * (Real.pi : ℂ) * I * (n : ℂ) * (y : ℂ) =
            2 * (Real.pi : ℂ) * I * (((n : ℝ) * y : ℝ) : ℂ) by push_cast; ring]
          exact Complex.norm_exp_two_pi_mul_I_mul_ofReal _
        have hf2 : ‖AddCircle.fourier (-(n : ℤ)) (y : UnitAddCircle)‖ = 1 := by
          rw [AddCircle.fourier_coe_apply]
          simp only [ofReal_one, div_one, Int.cast_neg, Int.cast_natCast]
          rw [show 2 * (Real.pi : ℂ) * I * -(n : ℂ) * (y : ℂ) =
            2 * (Real.pi : ℂ) * I * ((-((n : ℝ) * y) : ℝ) : ℂ) by push_cast; ring]
          exact Complex.norm_exp_two_pi_mul_I_mul_ofReal _
        have htri : ‖AddCircle.fourier (n : ℤ) (y : UnitAddCircle) +
            (-1 : ℂ) ^ (k + 2) * AddCircle.fourier (-(n : ℤ)) (y : UnitAddCircle)‖ ≤ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hf1, hf2]; norm_num
        dsimp [u]; rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
        exact (mul_le_mul hpow htri (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hmaj_sum : HasSum (fun n : ℕ ↦ 2 * (1 / (n : ℝ) ^ 2)) (2 * (Real.pi ^ 2 / 6)) :=
      hasSum_zeta_two.mul_left 2
    have hu_summable : Summable (fun n : ℕ ↦ ‖u n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_norm hmaj_sum.summable
    have htsum_norm : ‖-(2 * (Real.pi : ℂ) * I) ^ (k + 2) / ((k + 2).factorial : ℂ) *
        (bernoulliFun (k + 2) y : ℂ)‖ ≤ 4 := by
      rw [← hsum.tsum_eq]
      calc ‖∑' n : ℕ, u n‖
        _ ≤ ∑' n : ℕ, ‖u n‖ := norm_tsum_le_tsum_norm hu_summable
        _ ≤ ∑' n : ℕ, 2 * (1 / (n : ℝ) ^ 2) :=
            hu_summable.tsum_le_tsum hu_norm hmaj_sum.summable
        _ = 2 * (Real.pi ^ 2 / 6) := hmaj_sum.tsum_eq
        _ ≤ 4 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hlhs : ‖-(2 * (Real.pi : ℂ) * I) ^ (k + 2) / ((k + 2).factorial : ℂ) *
        (bernoulliFun (k + 2) y : ℂ)‖ =
        (2 * Real.pi) ^ (k + 2) * |bernoulliFun (k + 2) y / ((k + 2).factorial : ℝ)| := by
      have hnorm_2pi : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
          norm_I, mul_one]
      have hfac_abs : |((k + 2).factorial : ℝ)| = ((k + 2).factorial : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (k + 2)))
      rw [norm_mul, norm_div, norm_neg, norm_pow, hnorm_2pi, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_div, hfac_abs]; ring
    rw [hlhs] at htsum_norm; exact (le_div_iff₀' (by positivity)).mpr htsum_norm

/-- Sharp uniform factorial decay bound $|B_k(\{x\}) / k!| \le 4 / (2\pi)^k$ across all
$k \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem abs_bernoulliFun_fract_div_factorial_le (k : ℕ) (x : ℝ) :
    |bernoulliFun k (Int.fract x) / (k.factorial : ℝ)| ≤ 4 / (2 * Real.pi) ^ k :=
  abs_bernoulliFun_div_factorial_le_of_mem_Icc k ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- Existence of a global positive constant $C > 0$ bounding $|B_k(\{x\}) / k!| \le C / (2\pi)^k$
for all $k \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem exists_abs_bernoulliFun_fract_div_factorial_le :
    ∃ C > (0 : ℝ), ∀ (k : ℕ) (x : ℝ),
      |bernoulliFun k (Int.fract x) / (k.factorial : ℝ)| ≤ C / (2 * Real.pi) ^ k :=
  ⟨4, by norm_num, abs_bernoulliFun_fract_div_factorial_le⟩

/-- For every radius $0 \le R < 2\pi$, the geometric Weierstrass majorant
$k \mapsto 4 (R / (2\pi))^k$ is summable. -/
theorem summable_bernoulliGenMajorant {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 2 * Real.pi) :
    Summable (fun k : ℕ ↦ 4 * (R / (2 * Real.pi)) ^ k) :=
  (summable_geometric_of_lt_one (div_nonneg hR0 (by positivity))
    ((div_lt_one (by positivity)).mpr hR)).mul_left 4

/-- Termwise Weierstrass majorant bound $\|(B_k(y) / k!) z^k\| \le 4 (R / (2\pi))^k$ for all
$z \in \mathbb{C}$ with $\|z\| \le R$, $y \in [0, 1]$, and $k \in \mathbb{N}$. -/
theorem norm_bernoulliFun_term_le_of_mem_Icc {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ‖(bernoulliFun k y : ℂ) / (k.factorial : ℂ) * z ^ k‖ ≤ 4 * (R / (2 * Real.pi)) ^ k := by
  have hcast : ‖(bernoulliFun k y : ℂ) / (k.factorial : ℂ)‖ =
      |bernoulliFun k y / (k.factorial : ℝ)| := by
    rw [show (bernoulliFun k y : ℂ) / (k.factorial : ℂ) =
      ((bernoulliFun k y / (k.factorial : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, hcast, norm_pow, div_pow]
  exact (mul_le_mul (abs_bernoulliFun_div_factorial_le_of_mem_Icc k hy)
    (pow_le_pow_left₀ (norm_nonneg z) hz k) (pow_nonneg (norm_nonneg z) k)
    (by positivity)).trans_eq (by ring)

/-- Uniform convergence of the norm partial sums of the Bernoulli exponential generating series on
$\{z \in \mathbb{C} : \|z\| \le R\} \times [0, 1]$ for every $0 \le R < 2\pi$. -/
theorem tendstoUniformlyOn_norm_bernoulliFun_gen {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 2 * Real.pi) :
    TendstoUniformlyOn
      (fun N (p : ℂ × ℝ) ↦
        ∑ k ∈ Finset.range N, ‖(bernoulliFun k p.2 : ℂ) / (k.factorial : ℂ) * p.1 ^ k‖)
      (fun p : ℂ × ℝ ↦ ∑' k : ℕ, ‖(bernoulliFun k p.2 : ℂ) / (k.factorial : ℂ) * p.1 ^ k‖)
      Filter.atTop {p : ℂ × ℝ | ‖p.1‖ ≤ R ∧ p.2 ∈ Icc (0 : ℝ) 1} := by
  refine tendstoUniformlyOn_tsum_nat (summable_bernoulliGenMajorant hR0 hR) fun k p hp ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_bernoulliFun_term_le_of_mem_Icc hp.1 hp.2 k

/-- Uniform convergence of the Bernoulli polynomial exponential generating series to
`Bernoulli.bernoulliGenKernel` on $\{z \in \mathbb{C} : \|z\| \le R\} \times [0, 1]$ for every
$0 \le R < 2\pi$. -/
theorem tendstoUniformlyOn_bernoulliFun_gen {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 2 * Real.pi) :
    TendstoUniformlyOn
      (fun N (p : ℂ × ℝ) ↦
        ∑ k ∈ Finset.range N, (bernoulliFun k p.2 : ℂ) / (k.factorial : ℂ) * p.1 ^ k)
      (fun p : ℂ × ℝ ↦ bernoulliGenKernel (p.2 : ℂ) p.1)
      Filter.atTop {p : ℂ × ℝ | ‖p.1‖ ≤ R ∧ p.2 ∈ Icc (0 : ℝ) 1} := by
  have hunif := tendstoUniformlyOn_tsum_nat
    (f := fun k (p : ℂ × ℝ) ↦ (bernoulliFun k p.2 : ℂ) / (k.factorial : ℂ) * p.1 ^ k)
    (summable_bernoulliGenMajorant hR0 hR)
    (s := {p : ℂ × ℝ | ‖p.1‖ ≤ R ∧ p.2 ∈ Icc (0 : ℝ) 1})
    (fun k p hp ↦ norm_bernoulliFun_term_le_of_mem_Icc hp.1 hp.2 k)
  refine hunif.congr_right fun p hp ↦ ?_
  have hsum := hasSum_aeval_bernoulli_mul_pow_div_factorial (p.2 : ℂ) (lt_of_le_of_lt hp.1 hR)
  refine (hsum.congr_fun fun k ↦ ?_).tsum_eq
  rw [← ofReal_bernoulliFun_eq_aeval, mul_div_right_comm]

/-- Uniform convergence of $\sum_{k=0}^{N-1} \frac{B_k(\{x\})}{k!} z^k$ to
`Bernoulli.bernoulliGenKernel` on $\{z \in \mathbb{C} : \|z\| \le R\} \times \mathbb{R}$ for every
$0 \le R < 2\pi$. -/
theorem tendstoUniformlyOn_bernoulliFun_fract_gen {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 2 * Real.pi) :
    TendstoUniformlyOn
      (fun N (p : ℂ × ℝ) ↦ ∑ k ∈ Finset.range N,
        (bernoulliFun k (Int.fract p.2) : ℂ) / (k.factorial : ℂ) * p.1 ^ k)
      (fun p : ℂ × ℝ ↦ bernoulliGenKernel ((Int.fract p.2 : ℝ) : ℂ) p.1)
      Filter.atTop {p : ℂ × ℝ | ‖p.1‖ ≤ R} := by
  have hunif := tendstoUniformlyOn_tsum_nat
    (f := fun k (p : ℂ × ℝ) ↦
      (bernoulliFun k (Int.fract p.2) : ℂ) / (k.factorial : ℂ) * p.1 ^ k)
    (summable_bernoulliGenMajorant hR0 hR)
    (s := {p : ℂ × ℝ | ‖p.1‖ ≤ R})
    (fun k p hp ↦ norm_bernoulliFun_term_le_of_mem_Icc hp
      ⟨Int.fract_nonneg p.2, (Int.fract_lt_one p.2).le⟩ k)
  refine hunif.congr_right fun p hp ↦ ?_
  have hsum := hasSum_aeval_bernoulli_mul_pow_div_factorial ((Int.fract p.2 : ℝ) : ℂ)
    (lt_of_le_of_lt hp hR)
  refine (hsum.congr_fun fun k ↦ ?_).tsum_eq
  rw [← ofReal_bernoulliFun_eq_aeval, mul_div_right_comm]

end SharpDecayAndUniformConvergence

end Bernoulli
