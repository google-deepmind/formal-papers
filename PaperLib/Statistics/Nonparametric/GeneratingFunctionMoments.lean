/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.HigherMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Empirical Power Generating Functions and Central-Moment Euler Operators

Relates empirical power generating functions $f(t) = |\iota|^{-1} \sum_{i \in \iota} t^{x_i}$ and
trivariate product generating functions $f(a, p, c) = |\iota|^{-1} \sum_{i \in \iota} a^{x_i}
p^{y_i} c^{z_i}$ ($a, p, c > 0$) to finite-sample means, central moments, standard deviations,
skewnesses, kurtoses, covariances, and Pearson correlations via iterated Euler differential
operators $(t \, \mathrm{d}/\mathrm{d}t)^k$ evaluated at $1$.

## Main definitions

* `ProbabilityTheory.eulerDeriv`: Euler differential operator $t \mapsto t \, f'(t)$.
* `ProbabilityTheory.samplePowerGeneratingFunction`: empirical power generating function
  $t \mapsto |\iota|^{-1} \sum_{i \in \iota} t^{x_i}$.
* `ProbabilityTheory.centeredPowerGeneratingFunction`: mean-centered normalization
  $t \mapsto f(t) / t^{\bar{x}}$.
* `ProbabilityTheory.trivariatePowerGeneratingFunction`: trivariate empirical power generating
  function $(a, p, c) \mapsto |\iota|^{-1} \sum_{i \in \iota} a^{x_i} p^{y_i} c^{z_i}$.
* `ProbabilityTheory.centeredTrivariatePGF`: mean-centered trivariate empirical generating
  function $(a, p, c) \mapsto f(a, p, c) / (a^{\bar{x}} p^{\bar{y}} c^{\bar{z}})$.
* `ProbabilityTheory.trivariateMixedCentralMoment`: trivariate mixed empirical central moment
  $M_{r,s,t} = |\iota|^{-1} \sum_{i \in \iota} (x_i - \bar{x})^r (y_i - \bar{y})^s
  (z_i - \bar{z})^t$.

## Main results

* `ProbabilityTheory.eulerDeriv_rpow`, `ProbabilityTheory.eulerDeriv_iterate_rpow`: eigenfunction
  identities $(t \, \mathrm{d}/\mathrm{d}t)^k (t^\alpha) = \alpha^k t^\alpha$ for $t > 0$.
* `ProbabilityTheory.centeredPowerGeneratingFunction_eq_sum`,
  `ProbabilityTheory.eulerDeriv_samplePowerGeneratingFunction_one`,
  `ProbabilityTheory.eulerDeriv_iterate_centeredPowerGeneratingFunction_one`: shifted sum
  representation on $(0, \infty)$ and recovery of `ProbabilityTheory.sampleMean` and
  `ProbabilityTheory.sampleCentralMoment` at $t = 1$.
* `ProbabilityTheory.centeredTrivariatePGF_eq_sum`,
  `ProbabilityTheory.trivariateEuler_iterate_centeredTrivariatePGF_one`: shifted sum
  representation on $(0, \infty)^3$ and recovery of
  `ProbabilityTheory.trivariateMixedCentralMoment` at $(1, 1, 1)$.
* `ProbabilityTheory.trivariateMixedCentralMoment_left_eq_sampleCentralMoment`,
  `ProbabilityTheory.trivariateMixedCentralMoment_mid_eq_sampleCentralMoment`,
  `ProbabilityTheory.trivariateMixedCentralMoment_right_eq_sampleCentralMoment`,
  `ProbabilityTheory.sqrt_trivariateMixedCentralMoment_two_zero_zero_eq_sampleStdDev`,
  `ProbabilityTheory.trivariateMixedCentralMoment_three_zero_zero_div_eq_sampleSkewness`,
  `trivariateMixedCentralMoment_four_zero_zero_div_eq_sampleExcessKurtosis_add_three`,
  `ProbabilityTheory.trivariateMixedCentralMoment_one_one_zero_eq_sampleCovariance`,
  `ProbabilityTheory.trivariateMixedCentralMoment_one_zero_one_eq_sampleCovariance`,
  `ProbabilityTheory.trivariateMixedCentralMoment_zero_one_one_eq_sampleCovariance`,
  `ProbabilityTheory.trivariateMixedCentralMoment_one_one_zero_div_eq_empiricalCorrelation`:
  bridges to `ProbabilityTheory.sampleStdDev`, `ProbabilityTheory.sampleSkewness`,
  `ProbabilityTheory.sampleExcessKurtosis`, `ProbabilityTheory.sampleCovariance`, and
  `ProbabilityTheory.empiricalCorrelation`.

## References

* L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer, New York,
  2004, `ISBN 0-387-40272-1`, `doi:10.1007/978-0-387-21736-9`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  `doi:10.1017/cbo9780511802256`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probab. Theory Stoch. Model. **99**,
  Springer, 2021, `ISBN 978-3-030-61870-4`, `doi:10.1007/978-3-030-61871-1`.
* Livia A. Stone, Doron Zeilberger, *The Average AMS fellow who died before Aug. 2022 lived
  83.36 years, published 98.53 papers, and was cited 2473.23 times*, arXiv:2209.15083 (2022)
  (source licensed under CC BY 4.0).

## Tags

empirical generating function, Euler operator, central moments, skewness, kurtosis,
empirical correlation
-/

public section

namespace ProbabilityTheory

section EulerOperator

/-- Euler differential operator $(D f)(t) = t \, f'(t)$ on $\mathbb{R}$. -/
@[expose] noncomputable def eulerDeriv (f : ℝ → ℝ) (t : ℝ) : ℝ := t * deriv f t

/-- Unfolding lemma for `ProbabilityTheory.eulerDeriv`. -/
lemma eulerDeriv_def (f : ℝ → ℝ) : eulerDeriv f = fun t ↦ t * deriv f t := rfl

/-- Pointwise evaluation of `ProbabilityTheory.eulerDeriv`. -/
lemma eulerDeriv_apply (f : ℝ → ℝ) (t : ℝ) : eulerDeriv f t = t * deriv f t := rfl

private lemma hasDerivAt_rpow_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ α) (α * t ^ (α - 1)) t :=
  Real.hasDerivAt_rpow_const (Or.inl ht.ne')

private lemma mul_rpow_sub_one {t : ℝ} (ht : t ≠ 0) (α : ℝ) : t * t ^ (α - 1) = t ^ α := by
  rw [mul_comm, ← Real.rpow_add_one ht, sub_add_cancel]

/-- For $t > 0$ and $\alpha \in \mathbb{R}$,
$t \frac{\mathrm{d}}{\mathrm{d}t}(t^\alpha) = \alpha t^\alpha$. -/
theorem eulerDeriv_rpow (α : ℝ) {t : ℝ} (ht : 0 < t) :
    eulerDeriv (fun u : ℝ ↦ u ^ α) t = α * t ^ α := by
  rw [eulerDeriv_apply, (hasDerivAt_rpow_of_pos α ht).deriv, mul_left_comm,
    mul_rpow_sub_one ht.ne' α]

/-- Iterating the Euler operator $k$ times on $t^\alpha$ multiplies by $\alpha^k$ for $t > 0$. -/
theorem eulerDeriv_iterate_rpow (k : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    (eulerDeriv^[k]) (fun u : ℝ ↦ u ^ α) t = α ^ k * t ^ α := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hcongr : deriv ((eulerDeriv^[k]) (fun v : ℝ ↦ v ^ α)) t =
        deriv (fun u : ℝ ↦ α ^ k * u ^ α) t :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hu ↦ ih hu)
    rw [eulerDeriv_apply, hcongr,
      deriv_const_mul _ (hasDerivAt_rpow_of_pos α ht).differentiableAt,
      (hasDerivAt_rpow_of_pos α ht).deriv]
    calc
      t * (α ^ k * (α * t ^ (α - 1))) = α ^ (k + 1) * (t * t ^ (α - 1)) := by ring
      _ = α ^ (k + 1) * t ^ α := by rw [mul_rpow_sub_one ht.ne' α]

private lemma eulerDeriv_iterate_linear_comb {ι : Type*} (s : Finset ι) (c a : ι → ℝ) (d : ℝ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (eulerDeriv^[k]) (fun u : ℝ ↦ (∑ i ∈ s, c i * u ^ a i) / d) t =
      (∑ i ∈ s, c i * a i ^ k * t ^ a i) / d := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hcongr : deriv ((eulerDeriv^[k]) (fun u : ℝ ↦ (∑ i ∈ s, c i * u ^ a i) / d)) t =
        deriv (fun u : ℝ ↦ (∑ i ∈ s, c i * a i ^ k * u ^ a i) / d) t :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hu ↦ ih hu)
    have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (fun u : ℝ ↦ c i * a i ^ k * u ^ a i) t :=
      fun i _ ↦ (hasDerivAt_rpow_of_pos (a i) ht).differentiableAt.const_mul _
    rw [eulerDeriv_apply, hcongr, deriv_div_const, deriv_fun_sum hdiff]
    have hterm : ∀ i ∈ s,
        deriv (fun u : ℝ ↦ c i * a i ^ k * u ^ a i) t =
          c i * a i ^ k * (a i * t ^ (a i - 1)) := by
      intro i _
      rw [deriv_const_mul _ (hasDerivAt_rpow_of_pos (a i) ht).differentiableAt,
        (hasDerivAt_rpow_of_pos (a i) ht).deriv]
    rw [Finset.sum_congr rfl hterm, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      t * (c i * a i ^ k * (a i * t ^ (a i - 1))) =
          c i * a i ^ (k + 1) * (t * t ^ (a i - 1)) := by ring
      _ = c i * a i ^ (k + 1) * t ^ a i := by rw [mul_rpow_sub_one ht.ne' (a i)]

private lemma eulerDeriv_iterate_congr_on_Ioi {f g : ℝ → ℝ}
    (hfg : ∀ u ∈ Set.Ioi (0 : ℝ), f u = g u) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (eulerDeriv^[k]) f t = (eulerDeriv^[k]) g t := by
  induction k generalizing t with
  | zero => exact hfg t ht
  | succ k ih =>
    simp only [Function.iterate_succ_apply', eulerDeriv_apply]
    congr 1
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hu ↦ ih hu)

private lemma eulerDeriv_iterate_eq_of_eq_linear_comb {ι : Type*} (s : Finset ι)
    (c a : ι → ℝ) (d : ℝ) (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ u ∈ Set.Ioi (0 : ℝ), f u = (∑ i ∈ s, c i * u ^ a i) / d) :
    (eulerDeriv^[k]) f 1 = (∑ i ∈ s, c i * a i ^ k) / d := by
  rw [eulerDeriv_iterate_congr_on_Ioi hf k zero_lt_one,
    eulerDeriv_iterate_linear_comb s c a d k zero_lt_one]
  simp only [Real.one_rpow, mul_one]

end EulerOperator

section UnivariateGeneratingFunction

variable {ι : Type*} [Fintype ι]

/-- Empirical power generating function $f(t) = |\iota|^{-1} \sum_{i \in \iota} t^{x_i}$. -/
@[expose] noncomputable def samplePowerGeneratingFunction (x : ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i : ι, t ^ x i) / (Fintype.card ι : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.samplePowerGeneratingFunction`. -/
lemma samplePowerGeneratingFunction_def (x : ι → ℝ) :
    samplePowerGeneratingFunction x = fun t ↦ (∑ i : ι, t ^ x i) / (Fintype.card ι : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.samplePowerGeneratingFunction`. -/
lemma samplePowerGeneratingFunction_apply (x : ι → ℝ) (t : ℝ) :
    samplePowerGeneratingFunction x t = (∑ i : ι, t ^ x i) / (Fintype.card ι : ℝ) := rfl

/-- Mean-centered empirical power generating function $\bar{f}(t) = f(t) / t^{\bar{x}}$. -/
@[expose] noncomputable def centeredPowerGeneratingFunction (x : ι → ℝ) (t : ℝ) : ℝ :=
  samplePowerGeneratingFunction x t / t ^ sampleMean x

/-- Unfolding lemma for `ProbabilityTheory.centeredPowerGeneratingFunction`. -/
lemma centeredPowerGeneratingFunction_def (x : ι → ℝ) :
    centeredPowerGeneratingFunction x =
      fun t ↦ samplePowerGeneratingFunction x t / t ^ sampleMean x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.centeredPowerGeneratingFunction`. -/
lemma centeredPowerGeneratingFunction_apply (x : ι → ℝ) (t : ℝ) :
    centeredPowerGeneratingFunction x t =
      samplePowerGeneratingFunction x t / t ^ sampleMean x := rfl

/-- For $t > 0$, $\bar{f}(t) = |\iota|^{-1} \sum_{i \in \iota} t^{x_i - \bar{x}}$. -/
theorem centeredPowerGeneratingFunction_eq_sum (x : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    centeredPowerGeneratingFunction x t =
      (∑ i : ι, t ^ (x i - sampleMean x)) / (Fintype.card ι : ℝ) := by
  rw [centeredPowerGeneratingFunction_apply, samplePowerGeneratingFunction_apply, div_right_comm,
    Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_sub ht]

/-- Evaluating $t f'(t)$ at $t = 1$ recovers the empirical sample mean $\bar{x}$. -/
theorem eulerDeriv_samplePowerGeneratingFunction_one (x : ι → ℝ) :
    eulerDeriv (samplePowerGeneratingFunction x) 1 = sampleMean x := by
  rw [← Function.iterate_one eulerDeriv,
    eulerDeriv_iterate_eq_of_eq_linear_comb Finset.univ (fun _ ↦ 1) x (Fintype.card ι : ℝ) 1
      fun u _ ↦ by simp only [samplePowerGeneratingFunction_apply, one_mul]]
  simp only [one_mul, pow_one, sampleMean_apply]

/-- Evaluating $(t \frac{\mathrm{d}}{\mathrm{d}t})^k \bar{f}(t)$ at $t = 1$ recovers the
$k$-th empirical central moment `ProbabilityTheory.sampleCentralMoment`. -/
theorem eulerDeriv_iterate_centeredPowerGeneratingFunction_one (k : ℕ) (x : ι → ℝ) :
    (eulerDeriv^[k]) (centeredPowerGeneratingFunction x) 1 = sampleCentralMoment k x := by
  rw [eulerDeriv_iterate_eq_of_eq_linear_comb Finset.univ (fun _ ↦ 1)
      (fun i ↦ x i - sampleMean x) (Fintype.card ι : ℝ) k
      fun u hu ↦ by simp only [centeredPowerGeneratingFunction_eq_sum x hu, one_mul]]
  simp only [one_mul, sampleCentralMoment_def]

end UnivariateGeneratingFunction

section TrivariateGeneratingFunction

variable {ι : Type*} [Fintype ι]

/-- Trivariate empirical power generating function
$f(a, p, c) = |\iota|^{-1} \sum_{i \in \iota} a^{x_i} p^{y_i} c^{z_i}$. -/
@[expose] noncomputable def trivariatePowerGeneratingFunction (x y z : ι → ℝ) (a p c : ℝ) : ℝ :=
  (∑ i : ι, a ^ x i * p ^ y i * c ^ z i) / (Fintype.card ι : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.trivariatePowerGeneratingFunction`. -/
lemma trivariatePowerGeneratingFunction_def (x y z : ι → ℝ) :
    trivariatePowerGeneratingFunction x y z =
      fun a p c ↦ (∑ i : ι, a ^ x i * p ^ y i * c ^ z i) / (Fintype.card ι : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.trivariatePowerGeneratingFunction`. -/
lemma trivariatePowerGeneratingFunction_apply (x y z : ι → ℝ) (a p c : ℝ) :
    trivariatePowerGeneratingFunction x y z a p c =
      (∑ i : ι, a ^ x i * p ^ y i * c ^ z i) / (Fintype.card ι : ℝ) := rfl

/-- Mean-centered trivariate empirical generating function
$\bar{f}(a, p, c) = f(a, p, c) / (a^{\bar{x}} p^{\bar{y}} c^{\bar{z}})$. -/
@[expose] noncomputable def centeredTrivariatePGF (x y z : ι → ℝ) (a p c : ℝ) : ℝ :=
  trivariatePowerGeneratingFunction x y z a p c /
    (a ^ sampleMean x * p ^ sampleMean y * c ^ sampleMean z)

/-- Unfolding lemma for `ProbabilityTheory.centeredTrivariatePGF`. -/
lemma centeredTrivariatePGF_def (x y z : ι → ℝ) :
    centeredTrivariatePGF x y z =
      fun a p c ↦ trivariatePowerGeneratingFunction x y z a p c /
        (a ^ sampleMean x * p ^ sampleMean y * c ^ sampleMean z) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.centeredTrivariatePGF`. -/
lemma centeredTrivariatePGF_apply (x y z : ι → ℝ) (a p c : ℝ) :
    centeredTrivariatePGF x y z a p c =
      trivariatePowerGeneratingFunction x y z a p c /
        (a ^ sampleMean x * p ^ sampleMean y * c ^ sampleMean z) := rfl

/-- For $a, p, c > 0$, $\bar{f}(a, p, c) = |\iota|^{-1} \sum_{i \in \iota}
a^{x_i - \bar{x}} p^{y_i - \bar{y}} c^{z_i - \bar{z}}$. -/
theorem centeredTrivariatePGF_eq_sum (x y z : ι → ℝ) {a p c : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hc : 0 < c) :
    centeredTrivariatePGF x y z a p c =
      (∑ i : ι, a ^ (x i - sampleMean x) * p ^ (y i - sampleMean y) * c ^ (z i - sampleMean z)) /
        (Fintype.card ι : ℝ) := by
  rw [centeredTrivariatePGF_apply, trivariatePowerGeneratingFunction_apply, div_right_comm,
    Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_sub ha, Real.rpow_sub hp, Real.rpow_sub hc]
  ring

/-- Mixed trivariate empirical central moment
$M_{r,s,t} = |\iota|^{-1} \sum_{i \in \iota} (x_i - \bar{x})^r (y_i - \bar{y})^s
(z_i - \bar{z})^t$. -/
@[expose] noncomputable def trivariateMixedCentralMoment (x y z : ι → ℝ) (r s t : ℕ) : ℝ :=
  (∑ i : ι, (x i - sampleMean x) ^ r * (y i - sampleMean y) ^ s * (z i - sampleMean z) ^ t) /
    (Fintype.card ι : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.trivariateMixedCentralMoment`. -/
lemma trivariateMixedCentralMoment_def (x y z : ι → ℝ) (r s t : ℕ) :
    trivariateMixedCentralMoment x y z r s t =
      (∑ i : ι, (x i - sampleMean x) ^ r * (y i - sampleMean y) ^ s * (z i - sampleMean z) ^ t) /
        (Fintype.card ι : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.trivariateMixedCentralMoment`. -/
lemma trivariateMixedCentralMoment_apply (x y z : ι → ℝ) (r s t : ℕ) :
    trivariateMixedCentralMoment x y z r s t =
      (∑ i : ι, (x i - sampleMean x) ^ r * (y i - sampleMean y) ^ s * (z i - sampleMean z) ^ t) /
        (Fintype.card ι : ℝ) := rfl

/-- Iterated partial Euler operators $(a \partial_a)^r (p \partial_p)^s (c \partial_c)^t$ applied
to $\bar{f}(a, p, c)$ at $(a, p, c) = (1, 1, 1)$ equal $M_{r,s,t}$. -/
theorem trivariateEuler_iterate_centeredTrivariatePGF_one (x y z : ι → ℝ) (r s t : ℕ) :
    (eulerDeriv^[r]) (fun a ↦
      (eulerDeriv^[s]) (fun p ↦
        (eulerDeriv^[t]) (fun c ↦ centeredTrivariatePGF x y z a p c) 1) 1) 1 =
      trivariateMixedCentralMoment x y z r s t := by
  -- Step 1: Evaluate the innermost `t`-fold Euler derivative in `c` at `c = 1` for `a, p > 0`.
  have hinner_c : ∀ {a p : ℝ}, 0 < a → 0 < p →
      (eulerDeriv^[t]) (fun c ↦ centeredTrivariatePGF x y z a p c) 1 =
        (∑ i : ι, (a ^ (x i - sampleMean x) * p ^ (y i - sampleMean y)) *
          (z i - sampleMean z) ^ t) / (Fintype.card ι : ℝ) := fun {a p} ha hp ↦
    eulerDeriv_iterate_eq_of_eq_linear_comb Finset.univ
      (fun i ↦ a ^ (x i - sampleMean x) * p ^ (y i - sampleMean y))
      (fun i ↦ z i - sampleMean z) (Fintype.card ι : ℝ) t
      fun _ hc ↦ centeredTrivariatePGF_eq_sum x y z ha hp hc
  -- Step 2: Evaluate the middle `s`-fold Euler derivative in `p` at `p = 1` for `a > 0`.
  have hinner_p : ∀ {a : ℝ}, 0 < a →
      (eulerDeriv^[s]) (fun p ↦
        (eulerDeriv^[t]) (fun c ↦ centeredTrivariatePGF x y z a p c) 1) 1 =
        (∑ i : ι, (a ^ (x i - sampleMean x) * (z i - sampleMean z) ^ t) *
          (y i - sampleMean y) ^ s) / (Fintype.card ι : ℝ) := by
    intro a ha
    refine eulerDeriv_iterate_eq_of_eq_linear_comb Finset.univ
      (fun i ↦ a ^ (x i - sampleMean x) * (z i - sampleMean z) ^ t)
      (fun i ↦ y i - sampleMean y) (Fintype.card ι : ℝ) s fun p hp ↦ ?_
    rw [hinner_c ha hp]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  -- Step 3: Evaluate the outer `r`-fold Euler derivative in `a` at `a = 1`.
  rw [eulerDeriv_iterate_eq_of_eq_linear_comb Finset.univ
      (fun i ↦ (y i - sampleMean y) ^ s * (z i - sampleMean z) ^ t)
      (fun i ↦ x i - sampleMean x) (Fintype.card ι : ℝ) r fun a ha ↦ ?_,
    trivariateMixedCentralMoment_apply]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [hinner_p ha]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- $M_{r,0,0}$ equals `ProbabilityTheory.sampleCentralMoment r x`. -/
theorem trivariateMixedCentralMoment_left_eq_sampleCentralMoment (x y z : ι → ℝ) (r : ℕ) :
    trivariateMixedCentralMoment x y z r 0 0 = sampleCentralMoment r x := by
  simp only [trivariateMixedCentralMoment_apply, pow_zero, mul_one, sampleCentralMoment_def]

/-- $M_{0,s,0}$ equals `ProbabilityTheory.sampleCentralMoment s y`. -/
theorem trivariateMixedCentralMoment_mid_eq_sampleCentralMoment (x y z : ι → ℝ) (s : ℕ) :
    trivariateMixedCentralMoment x y z 0 s 0 = sampleCentralMoment s y := by
  simp only [trivariateMixedCentralMoment_apply, pow_zero, one_mul, mul_one,
    sampleCentralMoment_def]

/-- $M_{0,0,t}$ equals `ProbabilityTheory.sampleCentralMoment t z`. -/
theorem trivariateMixedCentralMoment_right_eq_sampleCentralMoment (x y z : ι → ℝ) (t : ℕ) :
    trivariateMixedCentralMoment x y z 0 0 t = sampleCentralMoment t z := by
  simp only [trivariateMixedCentralMoment_apply, pow_zero, one_mul, sampleCentralMoment_def]

/-- $\sqrt{M_{2,0,0}}$ equals `ProbabilityTheory.sampleStdDev x`. -/
theorem sqrt_trivariateMixedCentralMoment_two_zero_zero_eq_sampleStdDev (x y z : ι → ℝ) :
    √(trivariateMixedCentralMoment x y z 2 0 0) = sampleStdDev x := by
  rw [trivariateMixedCentralMoment_left_eq_sampleCentralMoment, ← sampleVariance_def,
    sampleStdDev_def]

/-- $M_{3,0,0} / (\sqrt{M_{2,0,0}})^3$ equals `ProbabilityTheory.sampleSkewness x`. -/
theorem trivariateMixedCentralMoment_three_zero_zero_div_eq_sampleSkewness (x y z : ι → ℝ) :
    trivariateMixedCentralMoment x y z 3 0 0 /
      (√(trivariateMixedCentralMoment x y z 2 0 0)) ^ 3 = sampleSkewness x := by
  rw [trivariateMixedCentralMoment_left_eq_sampleCentralMoment,
    sqrt_trivariateMixedCentralMoment_two_zero_zero_eq_sampleStdDev, sampleSkewness_def]

/-- $M_{4,0,0} / M_{2,0,0}^2$ equals `ProbabilityTheory.sampleExcessKurtosis x + 3`. -/
theorem trivariateMixedCentralMoment_four_zero_zero_div_eq_sampleExcessKurtosis_add_three
    (x y z : ι → ℝ) :
    trivariateMixedCentralMoment x y z 4 0 0 / (trivariateMixedCentralMoment x y z 2 0 0) ^ 2 =
      sampleExcessKurtosis x + 3 := by
  rw [trivariateMixedCentralMoment_left_eq_sampleCentralMoment,
    trivariateMixedCentralMoment_left_eq_sampleCentralMoment, ← sampleVariance_def,
    sampleExcessKurtosis_def]
  ring

/-- $M_{1,1,0}$ equals `ProbabilityTheory.sampleCovariance x y`. -/
theorem trivariateMixedCentralMoment_one_one_zero_eq_sampleCovariance (x y z : ι → ℝ) :
    trivariateMixedCentralMoment x y z 1 1 0 = sampleCovariance x y := by
  simp only [trivariateMixedCentralMoment_apply, pow_one, pow_zero, mul_one, sampleCovariance_def]

/-- $M_{1,0,1}$ equals `ProbabilityTheory.sampleCovariance x z`. -/
theorem trivariateMixedCentralMoment_one_zero_one_eq_sampleCovariance (x y z : ι → ℝ) :
    trivariateMixedCentralMoment x y z 1 0 1 = sampleCovariance x z := by
  simp only [trivariateMixedCentralMoment_apply, pow_one, pow_zero, mul_one, sampleCovariance_def]

/-- $M_{0,1,1}$ equals `ProbabilityTheory.sampleCovariance y z`. -/
theorem trivariateMixedCentralMoment_zero_one_one_eq_sampleCovariance (x y z : ι → ℝ) :
    trivariateMixedCentralMoment x y z 0 1 1 = sampleCovariance y z := by
  simp only [trivariateMixedCentralMoment_apply, pow_zero, pow_one, one_mul, sampleCovariance_def]

/-- $M_{1,1,0} / (\sqrt{M_{2,0,0}} \sqrt{M_{0,2,0}})$ equals
`ProbabilityTheory.empiricalCorrelation x y`. -/
theorem trivariateMixedCentralMoment_one_one_zero_div_eq_empiricalCorrelation (x y z : ι → ℝ) :
    trivariateMixedCentralMoment x y z 1 1 0 /
      (√(trivariateMixedCentralMoment x y z 2 0 0) *
        √(trivariateMixedCentralMoment x y z 0 2 0)) =
      empiricalCorrelation x y := by
  rw [trivariateMixedCentralMoment_one_one_zero_eq_sampleCovariance,
    trivariateMixedCentralMoment_left_eq_sampleCentralMoment,
    trivariateMixedCentralMoment_mid_eq_sampleCentralMoment,
    ← sampleVariance_def, ← sampleVariance_def, ← sampleStdDev_def, ← sampleStdDev_def,
    empiricalCorrelation_def]

end TrivariateGeneratingFunction

end ProbabilityTheory
