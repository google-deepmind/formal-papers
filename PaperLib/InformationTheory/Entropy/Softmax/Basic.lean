/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.LogisticNormal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Tempered Softmax, Partition Functions, Escort Distributions, and Log-Partition Calculus

Boltzmann–Gibbs (tempered softmax) and power-tempered (escort) probability distributions on finite
state spaces: partition and log-partition potentials, simplex normalization and shift invariance,
bridges to `ProbabilityTheory.gibbsWeight` and `TauCeti.Probability.logisticNormalChart`,
logit vs log-probability equivalence, semigroup composition, exponential-family geodesic
interpolation, tempered moments and cumulant calculus, $C^\infty$ smoothness and strict convexity
of the log-partition function, and Shannon entropy dissipation along the inverse-temperature flow.

## Main definitions

* `PaperLib.InformationTheory.partitionFun`, `PaperLib.InformationTheory.logPartition`:
  Boltzmann–Gibbs partition function and log-partition potential.
* `PaperLib.InformationTheory.softmax`, `PaperLib.InformationTheory.temperedSoftmax`,
  `PaperLib.InformationTheory.temperedProb`: unit-temperature softmax, inverse-temperature softmax,
  and power-tempered (escort) distributions.
* `PaperLib.InformationTheory.temperedExpectation`, `PaperLib.InformationTheory.temperedVariance`:
  first and second cumulant moments under tempered softmax.

## Main results

* Normalization, shift invariance, bijection invariance, and bridges to
  `ProbabilityTheory.gibbsWeight` and `TauCeti.Probability.logisticNormalChart`:
  `partitionFun_pos`, `isProbDist_softmax`, `isProbDist_temperedSoftmax`,
  `isProbDist_temperedProb`, `softmax_eq_gibbsWeight`, `softmax_eq_logisticNormalChart`,
  `logPartition_add_const`, `temperedSoftmax_add_const`, `log_temperedSoftmax`.
* Log-probability equivalence, semigroup laws, and exponential-family geodesics:
  `temperedSoftmax_log_softmax`, `temperedSoftmax_log_eq_temperedProb`,
  `temperedProb_eq_temperedSoftmax_log`, `temperedSoftmax_temperedSoftmax`,
  `temperedProb_temperedProb`, `temperedSoftmax_convex_comb`, `temperedProb_convex_comb`.
* Cumulant calculus, smoothness, convexity, and Shannon entropy dissipation:
  `hasDerivAt_partitionFun`, `hasDerivAt_logPartition`, `hasDerivAt_temperedSoftmax`,
  `hasDerivAt_temperedExpectation`, `hasDerivAt_second_logPartition`, `contDiff_partitionFun`,
  `contDiff_logPartition`, `convexOn_logPartition`, `strictConvexOn_logPartition`,
  `not_strictConvexOn_logPartition_const`, `finiteShannonEntropy_temperedSoftmax`,
  `hasDerivAt_finiteShannonEntropy_temperedSoftmax`,
  `antitoneOn_finiteShannonEntropy_temperedSoftmax`,
  `strictAntiOn_finiteShannonEntropy_temperedSoftmax`,
  `monotoneOn_finiteShannonEntropy_temperedSoftmax`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006 (ISBN `978-0-471-24195-9`, DOI `10.1002/047174882x`).
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004
  (ISBN `978-0-521-83378-3`, DOI `10.1017/cbo9780511804441`).
* S. Amari, *Information Geometry and Its Applications*, Springer, Tokyo, 2016
  (DOI `10.1007/978-4-431-55978-8`).
* Pierre-Alexandre Mattei, Bruno Loureiro, *The Well-Tempered Classifier: Some Elementary
  Properties of Temperature Scaling*, arXiv:2602.14862 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ContDiff Topology
open Finset ProbabilityTheory Set

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### 1. Partition Function and Log-Partition Potential -/

section PartitionFun

variable {Y : Type*} [Fintype Y]

/-- Boltzmann–Gibbs partition function $\mathcal{Z}(\beta, z) = \sum_{y \in Y} \exp(\beta z_y)$. -/
def partitionFun (β : ℝ) (z : Y → ℝ) : ℝ := ∑ y : Y, Real.exp (β * z y)

/-- Definitional unfolding of `PaperLib.InformationTheory.partitionFun`. -/
lemma partitionFun_def (β : ℝ) (z : Y → ℝ) :
    partitionFun β z = ∑ y : Y, Real.exp (β * z y) := by rfl

/-- Evaluation formula for `PaperLib.InformationTheory.partitionFun`. -/
@[simp, grind =] lemma partitionFun_apply (β : ℝ) (z : Y → ℝ) :
    partitionFun β z = ∑ y : Y, Real.exp (β * z y) := by rfl

/-- Log-partition potential $\psi(\beta, z) = \log \mathcal{Z}(\beta, z)$. -/
def logPartition (β : ℝ) (z : Y → ℝ) : ℝ := Real.log (partitionFun β z)

/-- Definitional unfolding of `PaperLib.InformationTheory.logPartition`. -/
lemma logPartition_def (β : ℝ) (z : Y → ℝ) :
    logPartition β z = Real.log (partitionFun β z) := by rfl

/-- Evaluation formula for `PaperLib.InformationTheory.logPartition`. -/
@[simp, grind =] lemma logPartition_apply (β : ℝ) (z : Y → ℝ) :
    logPartition β z = Real.log (partitionFun β z) := by rfl

/-- The partition function is everywhere nonnegative. -/
theorem partitionFun_nonneg (β : ℝ) (z : Y → ℝ) : 0 ≤ partitionFun β z := by
  rw [partitionFun_def]; positivity

/-- On a nonempty finite type, the partition function is strictly positive. -/
theorem partitionFun_pos [Nonempty Y] (β : ℝ) (z : Y → ℝ) : 0 < partitionFun β z :=
  Finset.sum_pos (fun y _ ↦ Real.exp_pos (β * z y)) Finset.univ_nonempty

/-- At zero inverse temperature $\beta = 0$, `partitionFun 0 z` equals $|Y|$. -/
@[simp high, grind =]
theorem partitionFun_zero (z : Y → ℝ) : partitionFun 0 z = Fintype.card Y := by simp

/-- At zero inverse temperature $\beta = 0$, `logPartition 0 z` equals $\log |Y|$. -/
@[simp high, grind =]
theorem logPartition_zero (z : Y → ℝ) : logPartition 0 z = Real.log (Fintype.card Y) := by simp

/-- Shifting logits by a constant $c$ scales `partitionFun β` by $\exp(\beta c)$. -/
theorem partitionFun_add_const (β : ℝ) (z : Y → ℝ) (c : ℝ) :
    partitionFun β (fun y ↦ z y + c) = partitionFun β z * Real.exp (β * c) := by
  rw [partitionFun_def, partitionFun_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_add, Real.exp_add]

/-- On a nonempty finite type, shifting logits by $c$ shifts `logPartition β` by $\beta c$. -/
theorem logPartition_add_const [Nonempty Y] (β : ℝ) (z : Y → ℝ) (c : ℝ) :
    logPartition β (fun y ↦ z y + c) = logPartition β z + β * c := by
  rw [logPartition_def, partitionFun_add_const,
    Real.log_mul (partitionFun_pos β z).ne' (Real.exp_pos _).ne', Real.log_exp, logPartition_def]

/-- Bijection invariance of `PaperLib.InformationTheory.partitionFun`. -/
theorem partitionFun_comp_equiv {X : Type*} [Fintype X] (e : X ≃ Y) (β : ℝ) (z : Y → ℝ) :
    partitionFun β (z ∘ e) = partitionFun β z :=
  Equiv.sum_comp e fun y ↦ Real.exp (β * z y)

/-- Bijection invariance of `PaperLib.InformationTheory.logPartition`. -/
theorem logPartition_comp_equiv {X : Type*} [Fintype X] (e : X ≃ Y) (β : ℝ) (z : Y → ℝ) :
    logPartition β (z ∘ e) = logPartition β z := by
  rw [logPartition_def, partitionFun_comp_equiv, logPartition_def]

end PartitionFun

/-! ### 2. Unit-Temperature and Tempered Softmax Distributions -/

section Softmax

variable {Y : Type*} [Fintype Y]

/-- Unit-temperature softmax distribution $\sigma(z)_y = \exp(z_y) / \sum_{y'} \exp(z_{y'})$. -/
def softmax (z : Y → ℝ) (y : Y) : ℝ := Real.exp (z y) / ∑ y' : Y, Real.exp (z y')

/-- Definitional unfolding of `PaperLib.InformationTheory.softmax`. -/
lemma softmax_def (z : Y → ℝ) :
    softmax z = fun y ↦ Real.exp (z y) / ∑ y' : Y, Real.exp (z y') := by rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.softmax`. -/
@[simp, grind =] lemma softmax_apply (z : Y → ℝ) (y : Y) :
    softmax z y = Real.exp (z y) / ∑ y' : Y, Real.exp (z y') := by rfl

/-- Inverse-temperature softmax distribution
$\sigma_\beta(z)_y = \exp(\beta z_y) / \sum_{y'} \exp(\beta z_{y'})$. -/
def temperedSoftmax (β : ℝ) (z : Y → ℝ) (y : Y) : ℝ :=
  Real.exp (β * z y) / ∑ y' : Y, Real.exp (β * z y')

/-- Definitional unfolding of `PaperLib.InformationTheory.temperedSoftmax`. -/
lemma temperedSoftmax_def (β : ℝ) (z : Y → ℝ) :
    temperedSoftmax β z = fun y ↦ Real.exp (β * z y) / ∑ y' : Y, Real.exp (β * z y') := by rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.temperedSoftmax`. -/
@[simp, grind =] lemma temperedSoftmax_apply (β : ℝ) (z : Y → ℝ) (y : Y) :
    temperedSoftmax β z y = Real.exp (β * z y) / ∑ y' : Y, Real.exp (β * z y') := by rfl

/-- `temperedSoftmax β z` coincides with `softmax` evaluated on scaled logits `β * z`. -/
theorem temperedSoftmax_eq_softmax (β : ℝ) (z : Y → ℝ) :
    temperedSoftmax β z = softmax (fun y ↦ β * z y) := by rfl

/-- At unit inverse temperature $\beta = 1$, `temperedSoftmax 1 z` reduces to `softmax z`. -/
@[simp high, grind =]
theorem temperedSoftmax_one (z : Y → ℝ) : temperedSoftmax 1 z = softmax z := by ext y; simp

/-- At zero inverse temperature $\beta = 0$, `temperedSoftmax 0 z` is uniform $|Y|^{-1}$. -/
@[simp high, grind =]
theorem temperedSoftmax_zero (z : Y → ℝ) :
    temperedSoftmax 0 z = fun _ ↦ (Fintype.card Y : ℝ)⁻¹ := by ext y; simp [one_div]

/-- Every coordinate of `softmax z` is nonnegative. -/
theorem softmax_nonneg (z : Y → ℝ) (y : Y) : 0 ≤ softmax z y := by rw [softmax_apply]; positivity

/-- On a nonempty finite type, every coordinate of `softmax z` is strictly positive. -/
theorem softmax_pos [Nonempty Y] (z : Y → ℝ) (y : Y) : 0 < softmax z y :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Every coordinate of `softmax z` is at most $1$. -/
theorem softmax_le_one (z : Y → ℝ) (y : Y) : softmax z y ≤ 1 := by
  have _ : Nonempty Y := ⟨y⟩
  rw [softmax_apply, div_le_one (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)]
  exact Finset.single_le_sum (fun y' _ ↦ (Real.exp_pos (z y')).le) (Finset.mem_univ y)

/-- On a nonempty finite type, `softmax z` sums to $1$. -/
@[grind =]
theorem sum_softmax [Nonempty Y] (z : Y → ℝ) : ∑ y : Y, softmax z y = 1 := by
  have hZ : 0 < ∑ y' : Y, Real.exp (z y') :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  simp only [softmax_apply, ← Finset.sum_div, div_self hZ.ne']

/-- On a nonempty finite type, `softmax z` is a finite probability distribution. -/
theorem isProbDist_softmax [Nonempty Y] (z : Y → ℝ) : IsProbDist (softmax z) :=
  isProbDist_iff.mpr ⟨softmax_nonneg z, sum_softmax z⟩

/-- Shifting logits by a constant leaves `softmax` invariant. -/
@[simp high]
theorem softmax_add_const (z : Y → ℝ) (c : ℝ) : softmax (fun y ↦ z y + c) = softmax z := by
  ext y
  have hsum : ∑ y' : Y, Real.exp (z y' + c) = (∑ y' : Y, Real.exp (z y')) * Real.exp c := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y' _ ↦ Real.exp_add (z y') c
  rw [softmax_apply, softmax_apply, Real.exp_add, hsum, mul_div_mul_right _ _ (Real.exp_pos c).ne']

/-- Constant-function shift invariance of `softmax` for `grind` E-matching. -/
@[grind =]
theorem softmax_add_fun_const (z : Y → ℝ) (c : ℝ) :
    softmax (z + Function.const Y c) = softmax z := softmax_add_const z c

/-- Unit-temperature `softmax z` equals `ProbabilityTheory.gibbsWeight 1 z`. -/
theorem softmax_eq_gibbsWeight (z : Y → ℝ) : softmax z = ProbabilityTheory.gibbsWeight 1 z := by
  ext y; rw [softmax_apply, ProbabilityTheory.gibbsWeight_def]; simp

/-- Identification of `softmax z` with `TauCeti.Probability.logisticNormalChart r` applied to the
additive log-ratio coordinates $z_y - z_r$ relative to any reference category $r \in Y$. -/
theorem softmax_eq_logisticNormalChart [DecidableEq Y] (r : Y) (z : Y → ℝ) :
    softmax z =
      TauCeti.Probability.logisticNormalChart r
        (WithLp.toLp 2 (fun j : {y // y ≠ r} ↦ z j - z r)) := by
  ext y
  let w : EuclideanSpace ℝ {y // y ≠ r} := WithLp.toLp 2 (fun j : {y // y ≠ r} ↦ z j - z r)
  have hchart := TauCeti.Probability.logisticNormalChart_apply r w y
  have hden : ∑ y' : Y, Real.exp (z y' - z r) = 1 + ∑ j : {y // y ≠ r}, Real.exp (w j) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun y' : Y ↦ Real.exp (z y' - z r)) r,
      sub_self, Real.exp_zero]
  have hnum : (Equiv.funSplitAt r ℝ).symm (1, fun j : {y // y ≠ r} ↦ Real.exp (w j)) y =
      Real.exp (z y - z r) := by
    simp only [Equiv.funSplitAt_symm_apply]
    split_ifs with hy
    · subst hy; simp
    · rfl
  have hshift : softmax z y = softmax (fun y' ↦ z y' - z r) y := by simp [sub_eq_add_neg]
  rw [hchart, hnum, ← hden, hshift, softmax_apply]

/-- Every coordinate of `temperedSoftmax β z` is nonnegative. -/
theorem temperedSoftmax_nonneg (β : ℝ) (z : Y → ℝ) (y : Y) : 0 ≤ temperedSoftmax β z y :=
  softmax_nonneg (fun y' ↦ β * z y') y

/-- On a nonempty finite type, every coordinate of `temperedSoftmax β z` is strictly positive. -/
theorem temperedSoftmax_pos [Nonempty Y] (β : ℝ) (z : Y → ℝ) (y : Y) :
    0 < temperedSoftmax β z y := softmax_pos (fun y' ↦ β * z y') y

/-- Every coordinate of `temperedSoftmax β z` is at most $1$. -/
theorem temperedSoftmax_le_one (β : ℝ) (z : Y → ℝ) (y : Y) : temperedSoftmax β z y ≤ 1 :=
  softmax_le_one (fun y' ↦ β * z y') y

/-- On a nonempty finite type, `temperedSoftmax β z` sums to $1$. -/
@[grind =]
theorem sum_temperedSoftmax [Nonempty Y] (β : ℝ) (z : Y → ℝ) :
    ∑ y : Y, temperedSoftmax β z y = 1 := sum_softmax (fun y' ↦ β * z y')

/-- On a nonempty finite type, `temperedSoftmax β z` is a finite probability distribution. -/
theorem isProbDist_temperedSoftmax [Nonempty Y] (β : ℝ) (z : Y → ℝ) :
    IsProbDist (temperedSoftmax β z) := isProbDist_softmax (fun y' ↦ β * z y')

/-- Shifting logits by a constant leaves `temperedSoftmax β` invariant. -/
@[simp high]
theorem temperedSoftmax_add_const (β : ℝ) (z : Y → ℝ) (c : ℝ) :
    temperedSoftmax β (fun y ↦ z y + c) = temperedSoftmax β z := by
  have h : (fun y ↦ β * (z y + c)) = fun y ↦ β * z y + β * c := funext fun y ↦ mul_add β (z y) c
  rw [temperedSoftmax_eq_softmax, h, softmax_add_const, ← temperedSoftmax_eq_softmax]

/-- Constant-function shift invariance of `temperedSoftmax β` for `grind` E-matching. -/
@[grind =]
theorem temperedSoftmax_add_fun_const (β : ℝ) (z : Y → ℝ) (c : ℝ) :
    temperedSoftmax β (z + Function.const Y c) = temperedSoftmax β z :=
  temperedSoftmax_add_const β z c

/-- Log-probability identity $\log \sigma_\beta(z)_y = \beta z_y - \log \mathcal{Z}(\beta, z)$. -/
theorem log_temperedSoftmax [Nonempty Y] (β : ℝ) (z : Y → ℝ) (y : Y) :
    Real.log (temperedSoftmax β z y) = β * z y - logPartition β z := by
  have hZ : (∑ y' : Y, Real.exp (β * z y')) ≠ 0 := (partitionFun_pos β z).ne'
  rw [temperedSoftmax_apply, Real.log_div (Real.exp_pos _).ne' hZ, Real.log_exp,
    logPartition_apply, partitionFun_apply]

/-- Log-probability identity $\log \sigma(z)_y = z_y - \log \mathcal{Z}(1, z)$. -/
theorem log_softmax [Nonempty Y] (z : Y → ℝ) (y : Y) :
    Real.log (softmax z y) = z y - logPartition 1 z := by
  simpa using log_temperedSoftmax 1 z y

/-- `temperedSoftmax β z` equals `ProbabilityTheory.gibbsWeight β⁻¹ z` for all
$\beta \in \mathbb{R}$. -/
theorem temperedSoftmax_eq_gibbsWeight (β : ℝ) (z : Y → ℝ) :
    temperedSoftmax β z = ProbabilityTheory.gibbsWeight β⁻¹ z := by
  ext y
  rw [temperedSoftmax_apply, ProbabilityTheory.gibbsWeight_def]
  simp [div_inv_eq_mul, mul_comm]

/-- Bijection invariance of `PaperLib.InformationTheory.softmax`. -/
theorem softmax_comp_equiv {X : Type*} [Fintype X] (e : X ≃ Y) (z : Y → ℝ) :
    softmax (z ∘ e) = softmax z ∘ e := by
  ext x; simp only [Function.comp_apply, softmax_apply]
  rw [Equiv.sum_comp e fun y ↦ Real.exp (z y)]

/-- Bijection invariance of `PaperLib.InformationTheory.temperedSoftmax`. -/
theorem temperedSoftmax_comp_equiv {X : Type*} [Fintype X] (e : X ≃ Y) (β : ℝ) (z : Y → ℝ) :
    temperedSoftmax β (z ∘ e) = temperedSoftmax β z ∘ e := by
  ext x; simp only [Function.comp_apply, temperedSoftmax_apply]
  rw [Equiv.sum_comp e fun y ↦ Real.exp (β * z y)]

end Softmax

/-! ### 3. Power-Tempered (Escort) Distributions -/

section TemperedProb

variable {Y : Type*} [Fintype Y]

/-- Power-tempered (escort) distribution $p_\beta(y) = p(y)^\beta / \sum_{y'} p(y')^\beta$. -/
def temperedProb (β : ℝ) (p : Y → ℝ) (y : Y) : ℝ := p y ^ β / ∑ y' : Y, p y' ^ β

/-- Definitional unfolding of `PaperLib.InformationTheory.temperedProb`. -/
lemma temperedProb_def (β : ℝ) (p : Y → ℝ) :
    temperedProb β p = fun y ↦ p y ^ β / ∑ y' : Y, p y' ^ β := by rfl

/-- Pointwise evaluation of `PaperLib.InformationTheory.temperedProb`. -/
@[simp, grind =] lemma temperedProb_apply (β : ℝ) (p : Y → ℝ) (y : Y) :
    temperedProb β p y = p y ^ β / ∑ y' : Y, p y' ^ β := by rfl

private lemma sum_rpow_pos_of_nonneg {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y)
    (hp_pos : ∃ y, 0 < p y) (β : ℝ) : 0 < ∑ y' : Y, p y' ^ β := by
  obtain ⟨y₀, hy₀⟩ := hp_pos
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hy₀ β)
    (Finset.single_le_sum (fun y' _ ↦ Real.rpow_nonneg (hp y') β) (Finset.mem_univ y₀))

/-- Every coordinate of `temperedProb β p` is nonnegative whenever $p \ge 0$. -/
theorem temperedProb_nonneg (β : ℝ) {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (y : Y) :
    0 ≤ temperedProb β p y :=
  div_nonneg (Real.rpow_nonneg (hp y) β)
    (Finset.sum_nonneg fun y' _ ↦ Real.rpow_nonneg (hp y') β)

/-- Every coordinate of `temperedProb β p` is strictly positive when $p > 0$ everywhere. -/
theorem temperedProb_pos (β : ℝ) {p : Y → ℝ} (hp : ∀ y, 0 < p y) (y : Y) :
    0 < temperedProb β p y :=
  div_pos (Real.rpow_pos_of_pos (hp y) β)
    (sum_rpow_pos_of_nonneg (fun y' ↦ (hp y').le) ⟨y, hp y⟩ β)

/-- A coordinate $y$ with $p(y) > 0$ has strictly positive mass under `temperedProb β p` whenever
$p \ge 0$ everywhere. -/
theorem temperedProb_pos_of_pos (β : ℝ) {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) {y : Y} (hy : 0 < p y) :
    0 < temperedProb β p y :=
  div_pos (Real.rpow_pos_of_pos hy β) (sum_rpow_pos_of_nonneg hp ⟨y, hy⟩ β)

/-- Every coordinate of `temperedProb β p` is at most $1$ whenever $p \ge 0$. -/
theorem temperedProb_le_one (β : ℝ) {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (y : Y) :
    temperedProb β p y ≤ 1 := by
  rw [temperedProb_apply]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun y' _ ↦ Real.rpow_nonneg (hp y') β) with hZ | hZ
  · rw [← hZ, div_zero]; exact zero_le_one
  · rw [div_le_one hZ]
    exact Finset.single_le_sum (fun y' _ ↦ Real.rpow_nonneg (hp y') β) (Finset.mem_univ y)

/-- For $p \ge 0$ with at least one strictly positive coordinate, `temperedProb β p` sums to $1$. -/
theorem sum_temperedProb (β : ℝ) {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp_pos : ∃ y, 0 < p y) :
    ∑ y : Y, temperedProb β p y = 1 := by
  have hZ := sum_rpow_pos_of_nonneg hp hp_pos β
  simp only [temperedProb_apply, ← Finset.sum_div, div_self hZ.ne']

/-- For $p \ge 0$ with at least one strictly positive coordinate, `temperedProb β p` is a finite
probability distribution. -/
theorem isProbDist_temperedProb (β : ℝ) {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y)
    (hp_pos : ∃ y, 0 < p y) : IsProbDist (temperedProb β p) :=
  isProbDist_iff.mpr ⟨temperedProb_nonneg β hp, sum_temperedProb β hp hp_pos⟩

/-- At unit order $\beta = 1$, `temperedProb 1 p` recovers $p$ whenever $\sum_y p(y) = 1$. -/
@[simp high, grind =]
theorem temperedProb_one_of_sum_eq_one {p : Y → ℝ} (hsum : ∑ y : Y, p y = 1) :
    temperedProb 1 p = p := by
  ext y
  have h1 : ∑ y' : Y, p y' ^ (1 : ℝ) = 1 := by simpa only [Real.rpow_one] using hsum
  rw [temperedProb_apply, Real.rpow_one, h1, div_one]

/-- At unit order $\beta = 1$, `temperedProb 1 p` recovers any finite probability distribution
$p$. -/
@[grind =]
theorem temperedProb_one_of_isProbDist {p : Y → ℝ} (hp : IsProbDist p) : temperedProb 1 p = p :=
  temperedProb_one_of_sum_eq_one hp.sum_eq_one

/-- At zero order $\beta = 0$, `temperedProb 0 p` is the uniform weight $|Y|^{-1}$. -/
@[simp high, grind =]
theorem temperedProb_zero (p : Y → ℝ) :
    temperedProb 0 p = fun _ ↦ (Fintype.card Y : ℝ)⁻¹ := by ext y; simp [one_div]

/-- Positive scalar homogeneity of `temperedProb β` on nonnegative vectors. -/
theorem temperedProb_const_mul (β : ℝ) {c : ℝ} (hc : 0 < c) {p : Y → ℝ}
    (hp : ∀ y, 0 ≤ p y) : temperedProb β (fun y ↦ c * p y) = temperedProb β p := by
  ext y
  have hsum : ∑ y' : Y, (c * p y') ^ β = c ^ β * ∑ y' : Y, p y' ^ β := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y' _ ↦ Real.mul_rpow hc.le (hp y')
  rw [temperedProb_apply, temperedProb_apply, Real.mul_rpow hc.le (hp y), hsum,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc β).ne']

/-- Bijection invariance of `PaperLib.InformationTheory.temperedProb`. -/
theorem temperedProb_comp_equiv {X : Type*} [Fintype X] (e : X ≃ Y) (β : ℝ) (p : Y → ℝ) :
    temperedProb β (p ∘ e) = temperedProb β p ∘ e := by
  ext x; simp only [Function.comp_apply, temperedProb_apply]
  rw [Equiv.sum_comp e fun y ↦ p y ^ β]

end TemperedProb

/-! ### 4. Logit Equivalence, Semigroup Composition, and Geodesic Interpolation -/

section GeodesicsAndSemigroup

variable {Y : Type*} [Fintype Y]

/-- **Semigroup composition for tempered softmax**: tempering the log-probabilities of
`temperedSoftmax β₁ z` by $\beta_2$ yields `temperedSoftmax (β₂ * β₁) z`. -/
theorem temperedSoftmax_temperedSoftmax (β₁ β₂ : ℝ) (z : Y → ℝ) :
    temperedSoftmax β₂ (fun y ↦ Real.log (temperedSoftmax β₁ z y)) =
      temperedSoftmax (β₂ * β₁) z := by
  ext y
  have _ : Nonempty Y := ⟨y⟩
  have hlog : (fun y' ↦ Real.log (temperedSoftmax β₁ z y')) =
      fun y' ↦ β₁ * z y' + (-logPartition β₁ z) :=
    funext fun y' ↦ by rw [log_temperedSoftmax β₁ z y', sub_eq_add_neg]
  rw [hlog, temperedSoftmax_add_const]
  simp only [temperedSoftmax_apply, mul_assoc]

/-- **Logit vs log-probability equivalence for softmax**: applying `temperedSoftmax β` to
`fun y ↦ Real.log (softmax z y)` recovers `temperedSoftmax β z`. -/
theorem temperedSoftmax_log_softmax (β : ℝ) (z : Y → ℝ) :
    temperedSoftmax β (fun y ↦ Real.log (softmax z y)) = temperedSoftmax β z := by
  simpa using temperedSoftmax_temperedSoftmax 1 β z

/-- **Log-probability bridge**: for any strictly positive vector $p > 0$, `temperedSoftmax β` of
`fun y ↦ Real.log (p y)` equals `temperedProb β p`. -/
theorem temperedSoftmax_log_eq_temperedProb (β : ℝ) {p : Y → ℝ} (hp : ∀ y, 0 < p y) :
    temperedSoftmax β (fun y ↦ Real.log (p y)) = temperedProb β p := by
  ext y
  have hexp : ∀ y', Real.exp (β * Real.log (p y')) = p y' ^ β := fun y' ↦ by
    rw [mul_comm, ← Real.rpow_def_of_pos (hp y') β]
  simp only [temperedSoftmax_apply, temperedProb_apply, hexp]

/-- Symmetric form of `temperedSoftmax_log_eq_temperedProb`. -/
theorem temperedProb_eq_temperedSoftmax_log (β : ℝ) {p : Y → ℝ} (hp : ∀ y, 0 < p y) :
    temperedProb β p = temperedSoftmax β (fun y ↦ Real.log (p y)) :=
  (temperedSoftmax_log_eq_temperedProb β hp).symm

/-- **Semigroup composition for power-tempered distributions**: for $\beta_1, \beta_2 \ge 0$ and a
nonnegative vector $p$ with at least one positive coordinate,
`temperedProb β₂ (temperedProb β₁ p) = temperedProb (β₂ * β₁) p`. -/
theorem temperedProb_temperedProb {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {p : Y → ℝ}
    (hp : ∀ y, 0 ≤ p y) (hp_pos : ∃ y, 0 < p y) :
    temperedProb β₂ (temperedProb β₁ p) = temperedProb (β₂ * β₁) p := by
  rcases eq_or_lt_of_le hβ₂ with rfl | _
  · simp
  rcases eq_or_lt_of_le hβ₁ with rfl | _
  · rw [mul_zero, temperedProb_zero]
    ext y
    have _ : Nonempty Y := ⟨y⟩
    have hcard : (0 : ℝ) < (Fintype.card Y : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hconst := congr_fun (temperedProb_const_mul β₂ hcard (fun _ : Y ↦ zero_le_one)) y
    simpa [one_div] using hconst
  · set Z₁ : ℝ := ∑ y' : Y, p y' ^ β₁
    have hZ₁ : 0 < Z₁ := sum_rpow_pos_of_nonneg hp hp_pos β₁
    have hscale : temperedProb β₁ p = fun y ↦ Z₁⁻¹ * p y ^ β₁ :=
      funext fun y ↦ by rw [temperedProb_apply, div_eq_inv_mul]
    rw [hscale, temperedProb_const_mul β₂ (inv_pos.mpr hZ₁) fun y ↦ Real.rpow_nonneg (hp y) β₁]
    ext y
    simp_rw [temperedProb_apply, ← Real.rpow_mul (hp _), mul_comm β₁ β₂]

/-- For $\beta > 0$ and a probability distribution $p$, inverse-order tempering inverts
`temperedProb β`: `temperedProb β⁻¹ (temperedProb β p) = p`. -/
theorem temperedProb_temperedProb_inv {β : ℝ} (hβ : 0 < β) {p : Y → ℝ} (hp : IsProbDist p) :
    temperedProb β⁻¹ (temperedProb β p) = p := by
  rw [temperedProb_temperedProb hβ.le (inv_pos.mpr hβ).le hp.nonneg hp.exists_pos,
    inv_mul_cancel₀ hβ.ne']
  simp [hp.sum_eq_one]

/-- **Exponential-family geodesic interpolation for tempered softmax**: at inverse temperature
$(1 - \alpha)\beta_1 + \alpha\beta_2$, `temperedSoftmax` is the normalized geometric mean of
`temperedSoftmax β₁ z` and `temperedSoftmax β₂ z`. -/
theorem temperedSoftmax_convex_comb (α β₁ β₂ : ℝ) (z : Y → ℝ) (y : Y) :
    temperedSoftmax ((1 - α) * β₁ + α * β₂) z y =
      (temperedSoftmax β₁ z y) ^ (1 - α) * (temperedSoftmax β₂ z y) ^ α /
        ∑ y' : Y, (temperedSoftmax β₁ z y') ^ (1 - α) * (temperedSoftmax β₂ z y') ^ α := by
  have _ : Nonempty Y := ⟨y⟩
  set Z₁ : ℝ := ∑ y' : Y, Real.exp (β₁ * z y')
  set Z₂ : ℝ := ∑ y' : Y, Real.exp (β₂ * z y')
  have hZ₁ : 0 < Z₁ := partitionFun_pos β₁ z
  have hZ₂ : 0 < Z₂ := partitionFun_pos β₂ z
  have hC : 0 < Z₁ ^ (1 - α) * Z₂ ^ α := by positivity
  have hterm : ∀ y' : Y, (temperedSoftmax β₁ z y') ^ (1 - α) * (temperedSoftmax β₂ z y') ^ α =
      Real.exp (((1 - α) * β₁ + α * β₂) * z y') / (Z₁ ^ (1 - α) * Z₂ ^ α) := fun y' ↦ by
    rw [temperedSoftmax_apply, temperedSoftmax_apply,
      Real.div_rpow (Real.exp_pos _).le hZ₁.le (1 - α),
      Real.div_rpow (Real.exp_pos _).le hZ₂.le α,
      ← Real.exp_mul, ← Real.exp_mul, div_mul_div_comm, ← Real.exp_add]
    congr 2; ring
  simp_rw [hterm, ← Finset.sum_div, div_div_div_cancel_right₀ hC.ne', temperedSoftmax_apply]

private lemma rpow_convex_comb_of_nonneg {x α β₁ β₂ : ℝ} (hx : 0 ≤ x)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    (x ^ β₁) ^ (1 - α) * (x ^ β₂) ^ α = x ^ ((1 - α) * β₁ + α * β₂) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hβ : 0 < (1 - α) * β₁ + α * β₂ := by
      rcases eq_or_lt_of_le hα₀ with rfl | hα₀'
      · simpa using hβ₁
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hα₁) hβ₁.le) (mul_pos hα₀' hβ₂)
    rw [Real.zero_rpow hβ.ne']
    rcases eq_or_lt_of_le hα₀ with rfl | hα₀'
    · simp [Real.zero_rpow hβ₁.ne']
    · rw [Real.zero_rpow hβ₂.ne', Real.zero_rpow hα₀'.ne', mul_zero]
  · rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
    congr 1; ring

/-- **Exponential-family geodesic interpolation for power-tempered distributions**: for
$\alpha \in [0, 1]$, $\beta_1, \beta_2 > 0$, and $p \ge 0$ with a positive coordinate,
`temperedProb ((1 - α) * β₁ + α * β₂) p` is the normalized geometric mean of `temperedProb β₁ p`
and `temperedProb β₂ p`. -/
theorem temperedProb_convex_comb {α β₁ β₂ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y)
    (hp_pos : ∃ y, 0 < p y) (y : Y) :
    temperedProb ((1 - α) * β₁ + α * β₂) p y =
      (temperedProb β₁ p y) ^ (1 - α) * (temperedProb β₂ p y) ^ α /
        ∑ y' : Y, (temperedProb β₁ p y') ^ (1 - α) * (temperedProb β₂ p y') ^ α := by
  set Z₁ : ℝ := ∑ y' : Y, p y' ^ β₁
  set Z₂ : ℝ := ∑ y' : Y, p y' ^ β₂
  have hZ₁ : 0 < Z₁ := sum_rpow_pos_of_nonneg hp hp_pos β₁
  have hZ₂ : 0 < Z₂ := sum_rpow_pos_of_nonneg hp hp_pos β₂
  have hC : 0 < Z₁ ^ (1 - α) * Z₂ ^ α := by positivity
  have hterm : ∀ y' : Y, (temperedProb β₁ p y') ^ (1 - α) * (temperedProb β₂ p y') ^ α =
      p y' ^ ((1 - α) * β₁ + α * β₂) / (Z₁ ^ (1 - α) * Z₂ ^ α) := fun y' ↦ by
    rw [temperedProb_apply, temperedProb_apply,
      Real.div_rpow (Real.rpow_nonneg (hp y') β₁) hZ₁.le (1 - α),
      Real.div_rpow (Real.rpow_nonneg (hp y') β₂) hZ₂.le α,
      div_mul_div_comm, rpow_convex_comb_of_nonneg (hp y') hα₀ hα₁ hβ₁ hβ₂]
  simp_rw [hterm, ← Finset.sum_div, div_div_div_cancel_right₀ hC.ne', temperedProb_apply]

end GeodesicsAndSemigroup

/-! ### 5. Tempered Moments, Cumulant Calculus, Convexity, and Entropy Dissipation -/

section MomentsAndCalculus

variable {Y : Type*} [Fintype Y]

/-- Expectation $\mathbb{E}_{\sigma_\beta(z)}[f] = \sum_{y \in Y} \sigma_\beta(z)_y f(y)$ of an
observable $f : Y \to \mathbb{R}$ under `temperedSoftmax β z`. -/
def temperedExpectation (β : ℝ) (z f : Y → ℝ) : ℝ := ∑ y : Y, temperedSoftmax β z y * f y

/-- Definitional unfolding of `PaperLib.InformationTheory.temperedExpectation`. -/
lemma temperedExpectation_def (β : ℝ) (z f : Y → ℝ) :
    temperedExpectation β z f = ∑ y : Y, temperedSoftmax β z y * f y := by rfl

/-- Evaluation formula for `PaperLib.InformationTheory.temperedExpectation`. -/
@[simp, grind =] lemma temperedExpectation_apply (β : ℝ) (z f : Y → ℝ) :
    temperedExpectation β z f = ∑ y : Y, temperedSoftmax β z y * f y := by rfl

/-- Variance $\mathrm{Var}_{\sigma_\beta(z)}(f) =
\sum_{y \in Y} \sigma_\beta(z)_y (f(y) - \mathbb{E}_{\sigma_\beta(z)}[f])^2$. -/
def temperedVariance (β : ℝ) (z f : Y → ℝ) : ℝ :=
  ∑ y : Y, temperedSoftmax β z y * (f y - temperedExpectation β z f) ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.temperedVariance`. -/
lemma temperedVariance_def (β : ℝ) (z f : Y → ℝ) :
    temperedVariance β z f =
      ∑ y : Y, temperedSoftmax β z y * (f y - temperedExpectation β z f) ^ 2 := by rfl

/-- Evaluation formula for `PaperLib.InformationTheory.temperedVariance`. -/
@[simp, grind =] lemma temperedVariance_apply (β : ℝ) (z f : Y → ℝ) :
    temperedVariance β z f =
      ∑ y : Y, temperedSoftmax β z y * (f y - temperedExpectation β z f) ^ 2 := by rfl

/-- Tempered variance is everywhere nonnegative. -/
theorem temperedVariance_nonneg (β : ℝ) (z f : Y → ℝ) : 0 ≤ temperedVariance β z f :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (temperedSoftmax_nonneg β z y) (sq_nonneg _)

/-- Computational identity
$\mathrm{Var}_{\sigma_\beta(z)}(f) = \mathbb{E}_{\sigma_\beta(z)}[f^2] -
(\mathbb{E}_{\sigma_\beta(z)}[f])^2$ on a nonempty finite type. -/
theorem temperedVariance_eq_sum_sq_sub [Nonempty Y] (β : ℝ) (z f : Y → ℝ) :
    temperedVariance β z f =
      (∑ y : Y, temperedSoftmax β z y * f y ^ 2) - temperedExpectation β z f ^ 2 := by
  have hterm : ∀ y : Y, temperedSoftmax β z y * (f y - temperedExpectation β z f) ^ 2 =
      temperedSoftmax β z y * f y ^ 2 -
        2 * temperedExpectation β z f * (temperedSoftmax β z y * f y) +
        temperedExpectation β z f ^ 2 * temperedSoftmax β z y := fun y ↦ by ring
  have hexp : ∑ y : Y, temperedSoftmax β z y * f y = temperedExpectation β z f := rfl
  rw [temperedVariance_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, sum_temperedSoftmax]; ring

/-- Because `temperedSoftmax β z` has full support on a nonempty finite type $Y$,
`temperedVariance β z f = 0` if and only if $f$ is constant on $Y$. -/
theorem temperedVariance_eq_zero_iff [Nonempty Y] (β : ℝ) (z f : Y → ℝ) :
    temperedVariance β z f = 0 ↔ ∀ y₁ y₂ : Y, f y₁ = f y₂ := by
  rw [temperedVariance_def, Finset.sum_eq_zero_iff_of_nonneg
    fun y _ ↦ mul_nonneg (temperedSoftmax_nonneg β z y) (sq_nonneg _)]
  constructor
  · intro hall y₁ y₂
    have hpt : ∀ y : Y, f y = temperedExpectation β z f := fun y ↦ sub_eq_zero.mp <|
      sq_eq_zero_iff.mp <| (mul_eq_zero.mp (hall y (Finset.mem_univ y))).resolve_left
        (temperedSoftmax_pos β z y).ne'
    exact (hpt y₁).trans (hpt y₂).symm
  · intro hconst y _
    have hμ : temperedExpectation β z f = f y := by
      rw [temperedExpectation_def]
      calc ∑ y' : Y, temperedSoftmax β z y' * f y'
          = ∑ y' : Y, temperedSoftmax β z y' * f y :=
            Finset.sum_congr rfl fun y' _ ↦ by rw [hconst y' y]
        _ = (∑ y' : Y, temperedSoftmax β z y') * f y := (Finset.sum_mul _ _ _).symm
        _ = f y := by rw [sum_temperedSoftmax, one_mul]
    rw [hμ, sub_self, sq, mul_zero, mul_zero]

/-- On a nonempty finite type, `temperedVariance β z f` is strictly positive whenever $f$ is
nonconstant. -/
theorem temperedVariance_pos [Nonempty Y] (β : ℝ) (z : Y → ℝ) {f : Y → ℝ}
    (hf : ∃ y₁ y₂ : Y, f y₁ ≠ f y₂) : 0 < temperedVariance β z f := by
  refine lt_of_le_of_ne (temperedVariance_nonneg β z f) fun heq ↦ ?_
  obtain ⟨y₁, y₂, hne⟩ := hf
  exact hne ((temperedVariance_eq_zero_iff β z f).mp heq.symm y₁ y₂)

private lemma hasDerivAt_exp_mul (β c : ℝ) :
    HasDerivAt (fun b ↦ Real.exp (b * c)) (Real.exp (β * c) * c) β := by
  have hlin : HasDerivAt (fun b : ℝ ↦ b * c) c β := by simpa using (hasDerivAt_id β).mul_const c
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (β * c)).comp β hlin

/-- First derivative of the partition function with respect to inverse temperature:
$\frac{d}{d\beta} \mathcal{Z}(\beta, z) = \sum_{y \in Y} \exp(\beta z_y) z_y$. -/
theorem hasDerivAt_partitionFun (β : ℝ) (z : Y → ℝ) :
    HasDerivAt (fun b ↦ partitionFun b z) (∑ y : Y, Real.exp (β * z y) * z y) β := by
  simp only [partitionFun_def]
  exact HasDerivAt.fun_sum fun y _ ↦ hasDerivAt_exp_mul β (z y)

/-- First derivative of the log-partition function with respect to inverse temperature:
$\frac{d}{d\beta} \log \mathcal{Z}(\beta, z) = \mathbb{E}_{\sigma_\beta(z)}[z]$. -/
theorem hasDerivAt_logPartition (β : ℝ) (z : Y → ℝ) :
    HasDerivAt (fun b ↦ logPartition b z) (temperedExpectation β z z) β := by
  by_cases hY : Nonempty Y
  · have hsum : (∑ y : Y, Real.exp (β * z y) * z y) / partitionFun β z =
        temperedExpectation β z z := by
      rw [temperedExpectation_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [temperedSoftmax_apply, partitionFun_def]; ring
    rw [← hsum]
    simpa [logPartition_def] using (hasDerivAt_partitionFun β z).log (partitionFun_pos β z).ne'
  · have hEmpty : IsEmpty Y := not_nonempty_iff.mp hY
    simp [hasDerivAt_const]

/-- Derivative of `temperedSoftmax b z y` with respect to inverse temperature $\beta$:
$\frac{d}{d\beta} \sigma_\beta(z)_y = \sigma_\beta(z)_y (z_y - \mathbb{E}_{\sigma_\beta(z)}[z])$. -/
theorem hasDerivAt_temperedSoftmax (β : ℝ) (z : Y → ℝ) (y : Y) :
    HasDerivAt (fun b ↦ temperedSoftmax b z y)
      (temperedSoftmax β z y * (z y - temperedExpectation β z z)) β := by
  have _ : Nonempty Y := ⟨y⟩
  have hZ : partitionFun β z ≠ 0 := (partitionFun_pos β z).ne'
  refine ((hasDerivAt_exp_mul β (z y)).div (hasDerivAt_partitionFun β z) hZ).congr_deriv ?_
  have hsum : (∑ y' : Y, Real.exp (β * z y') * z y') =
      partitionFun β z * temperedExpectation β z z := by
    rw [temperedExpectation_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [temperedSoftmax_apply, partitionFun_def]; field_simp [hZ]
  rw [hsum, temperedSoftmax_apply, partitionFun_def]; field_simp [hZ]

/-- Derivative of `temperedExpectation b z f` with respect to inverse temperature $\beta$:
$\frac{d}{d\beta} \mathbb{E}_{\sigma_\beta(z)}[f] =
\sum_{y \in Y} \sigma_\beta(z)_y (z_y - \mathbb{E}_{\sigma_\beta(z)}[z])
(f_y - \mathbb{E}_{\sigma_\beta(z)}[f])$. -/
theorem hasDerivAt_temperedExpectation (β : ℝ) (z f : Y → ℝ) :
    HasDerivAt (fun b ↦ temperedExpectation b z f)
      (∑ y : Y, temperedSoftmax β z y *
        (z y - temperedExpectation β z z) * (f y - temperedExpectation β z f)) β := by
  have hsum : HasDerivAt (fun b ↦ ∑ y : Y, temperedSoftmax b z y * f y)
      (∑ y : Y, (temperedSoftmax β z y * (z y - temperedExpectation β z z)) * f y) β :=
    HasDerivAt.fun_sum fun y _ ↦ (hasDerivAt_temperedSoftmax β z y).mul_const (f y)
  refine hsum.congr_deriv ?_
  by_cases hY : Nonempty Y
  · have h1 : ∑ y : Y, temperedSoftmax β z y * (z y - temperedExpectation β z z) = 0 := by
      have hsub : ∀ y : Y, temperedSoftmax β z y * (z y - temperedExpectation β z z) =
          temperedSoftmax β z y * z y - temperedExpectation β z z * temperedSoftmax β z y :=
        fun y ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← temperedExpectation_def,
        sum_temperedSoftmax, mul_one, sub_self]
    have hsplit : ∀ y : Y, temperedSoftmax β z y *
        (z y - temperedExpectation β z z) * (f y - temperedExpectation β z f) =
        temperedSoftmax β z y * (z y - temperedExpectation β z z) * f y -
          temperedExpectation β z f *
            (temperedSoftmax β z y * (z y - temperedExpectation β z z)) := fun y ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_zero, sub_zero]
  · have hEmpty : IsEmpty Y := not_nonempty_iff.mp hY
    simp

private lemma hasDerivAt_temperedExpectation_self (β : ℝ) (z : Y → ℝ) :
    HasDerivAt (fun b ↦ temperedExpectation b z z) (temperedVariance β z z) β := by
  refine (hasDerivAt_temperedExpectation β z z).congr_deriv ?_
  rw [temperedVariance_def]; exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Second derivative of the log-partition function with respect to inverse temperature:
$\frac{d^2}{d\beta^2} \log \mathcal{Z}(\beta, z) = \mathrm{Var}_{\sigma_\beta(z)}(z)$. -/
theorem hasDerivAt_second_logPartition (β : ℝ) (z : Y → ℝ) :
    HasDerivAt (deriv (fun b ↦ logPartition b z)) (temperedVariance β z z) β := by
  have hderiv : deriv (fun b ↦ logPartition b z) = fun b ↦ temperedExpectation b z z :=
    funext fun b ↦ (hasDerivAt_logPartition b z).deriv
  rw [hderiv]; exact hasDerivAt_temperedExpectation_self β z

/-- Smoothness ($C^\infty$) of $\beta \mapsto \mathcal{Z}(\beta, z)$ on $\mathbb{R}$. -/
theorem contDiff_partitionFun (z : Y → ℝ) : ContDiff ℝ ∞ (fun β ↦ partitionFun β z) := by
  simp only [partitionFun_def]
  exact ContDiff.sum fun y _ ↦ ContDiff.exp (contDiff_id.mul contDiff_const)

/-- Smoothness ($C^\infty$) of $\beta \mapsto \log \mathcal{Z}(\beta, z)$ on $\mathbb{R}$. -/
theorem contDiff_logPartition (z : Y → ℝ) : ContDiff ℝ ∞ (fun β ↦ logPartition β z) := by
  by_cases hY : Nonempty Y
  · exact (contDiff_partitionFun z).log fun β ↦ (partitionFun_pos β z).ne'
  · have hEmpty : IsEmpty Y := not_nonempty_iff.mp hY
    have hconst : (fun β ↦ logPartition β z) = fun _ ↦ 0 := funext fun β ↦ by simp
    rw [hconst]; exact contDiff_const

/-- Convexity of $\beta \mapsto \log \mathcal{Z}(\beta, z)$ on $\mathbb{R}$. -/
theorem convexOn_logPartition (z : Y → ℝ) : ConvexOn ℝ Set.univ (fun β ↦ logPartition β z) := by
  refine convexOn_univ_of_deriv2_nonneg
    (fun b ↦ (hasDerivAt_logPartition b z).differentiableAt)
    (fun b ↦ (hasDerivAt_second_logPartition b z).differentiableAt) fun b ↦ ?_
  change 0 ≤ deriv (deriv fun b' ↦ logPartition b' z) b
  rw [(hasDerivAt_second_logPartition b z).deriv]; exact temperedVariance_nonneg b z z

/-- Strict convexity of $\beta \mapsto \log \mathcal{Z}(\beta, z)$ on $\mathbb{R}$ whenever $z$
takes at least two distinct values on $Y$. -/
theorem strictConvexOn_logPartition {z : Y → ℝ} (hz : ∃ y₁ y₂ : Y, z y₁ ≠ z y₂) :
    StrictConvexOn ℝ Set.univ (fun β ↦ logPartition β z) := by
  have ⟨y₁, _, _⟩ := hz
  have _ : Nonempty Y := ⟨y₁⟩
  refine strictConvexOn_univ_of_deriv2_pos
    (Differentiable.continuous fun b ↦ (hasDerivAt_logPartition b z).differentiableAt) fun b ↦ ?_
  change 0 < deriv (deriv fun b' ↦ logPartition b' z) b
  rw [(hasDerivAt_second_logPartition b z).deriv]; exact temperedVariance_pos b z hz

/-- When $z$ is constant on $Y$, $\beta \mapsto \log \mathcal{Z}(\beta, z)$ is affine and
therefore not strictly convex on $\mathbb{R}$. -/
theorem not_strictConvexOn_logPartition_const (c : ℝ) :
    ¬ StrictConvexOn ℝ Set.univ (fun β ↦ logPartition β (fun _ : Y ↦ c)) := by
  intro hsc
  have h := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  by_cases hY : Nonempty Y
  · have heval : ∀ b : ℝ, logPartition b (fun _ : Y ↦ c) = Real.log (Fintype.card Y) + b * c :=
      fun b ↦ by simpa using logPartition_add_const b (fun _ : Y ↦ (0 : ℝ)) c
    simp only [smul_eq_mul, heval] at h; linarith
  · have hEmpty : IsEmpty Y := not_nonempty_iff.mp hY
    simp at h

/-- Discrete Shannon entropy of `temperedSoftmax β z`:
$H(\sigma_\beta(z)) = \log \mathcal{Z}(\beta, z) - \beta\,\mathbb{E}_{\sigma_\beta(z)}[z]$. -/
theorem finiteShannonEntropy_temperedSoftmax (β : ℝ) (z : Y → ℝ) :
    finiteShannonEntropy (temperedSoftmax β z) =
      logPartition β z - β * temperedExpectation β z z := by
  by_cases hY : Nonempty Y
  · rw [finiteShannonEntropy_def]
    have hterm : ∀ y : Y, temperedSoftmax β z y * Real.log (temperedSoftmax β z y) =
        β * (temperedSoftmax β z y * z y) - logPartition β z * temperedSoftmax β z y :=
      fun y ↦ by rw [log_temperedSoftmax β z y]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← temperedExpectation_def,
      sum_temperedSoftmax, mul_one]; ring
  · have hEmpty : IsEmpty Y := not_nonempty_iff.mp hY
    simp [finiteShannonEntropy_def]

/-- Entropy dissipation identity along the inverse-temperature flow:
$\frac{d}{d\beta} H(\sigma_\beta(z)) = -\beta\,\mathrm{Var}_{\sigma_\beta(z)}(z)$. -/
theorem hasDerivAt_finiteShannonEntropy_temperedSoftmax (β : ℝ) (z : Y → ℝ) :
    HasDerivAt (fun b ↦ finiteShannonEntropy (temperedSoftmax b z))
      (-(β * temperedVariance β z z)) β := by
  have hfun : (fun b ↦ finiteShannonEntropy (temperedSoftmax b z)) =
      fun b ↦ logPartition b z - b * temperedExpectation b z z :=
    funext fun b ↦ finiteShannonEntropy_temperedSoftmax b z
  rw [hfun]
  have hmul := (hasDerivAt_id β).mul (hasDerivAt_temperedExpectation_self β z)
  refine ((hasDerivAt_logPartition β z).sub hmul).congr_deriv ?_
  simp only [id_eq, one_mul]; ring

private lemma differentiableAt_entropy_temperedSoftmax (b : ℝ) (z : Y → ℝ) :
    DifferentiableAt ℝ (fun b' ↦ finiteShannonEntropy (temperedSoftmax b' z)) b :=
  (hasDerivAt_finiteShannonEntropy_temperedSoftmax b z).differentiableAt

private lemma continuousOn_entropy_temperedSoftmax (z : Y → ℝ) (s : Set ℝ) :
    ContinuousOn (fun β ↦ finiteShannonEntropy (temperedSoftmax β z)) s :=
  (Differentiable.continuous fun b ↦ differentiableAt_entropy_temperedSoftmax b z).continuousOn

/-- For any logit vector $z$, $\beta \mapsto H(\sigma_\beta(z))$ is antitone on $[0, \infty)$. -/
theorem antitoneOn_finiteShannonEntropy_temperedSoftmax (z : Y → ℝ) :
    AntitoneOn (fun β ↦ finiteShannonEntropy (temperedSoftmax β z)) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuousOn_entropy_temperedSoftmax z _)
    (fun b _ ↦ (differentiableAt_entropy_temperedSoftmax b z).differentiableWithinAt) fun b hb ↦ ?_
  rw [interior_Ici] at hb; rw [(hasDerivAt_finiteShannonEntropy_temperedSoftmax b z).deriv]
  exact neg_nonpos.mpr (mul_nonneg hb.le (temperedVariance_nonneg b z z))

/-- When $z$ is nonconstant on $Y$, $\beta \mapsto H(\sigma_\beta(z))$ is strictly antitone on
$[0, \infty)$. -/
theorem strictAntiOn_finiteShannonEntropy_temperedSoftmax {z : Y → ℝ}
    (hz : ∃ y₁ y₂ : Y, z y₁ ≠ z y₂) :
    StrictAntiOn (fun β ↦ finiteShannonEntropy (temperedSoftmax β z)) (Set.Ici 0) := by
  have ⟨y₁, _, _⟩ := hz
  have _ : Nonempty Y := ⟨y₁⟩
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuousOn_entropy_temperedSoftmax z _)
    fun b hb ↦ ?_
  rw [interior_Ici] at hb; rw [(hasDerivAt_finiteShannonEntropy_temperedSoftmax b z).deriv]
  exact neg_lt_zero.mpr (mul_pos hb (temperedVariance_pos b z hz))

/-- For any logit vector $z$, $\beta \mapsto H(\sigma_\beta(z))$ is monotone on $(-\infty, 0]$. -/
theorem monotoneOn_finiteShannonEntropy_temperedSoftmax (z : Y → ℝ) :
    MonotoneOn (fun β ↦ finiteShannonEntropy (temperedSoftmax β z)) (Set.Iic 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Iic 0) (continuousOn_entropy_temperedSoftmax z _)
    (fun b _ ↦ (differentiableAt_entropy_temperedSoftmax b z).differentiableWithinAt) fun b hb ↦ ?_
  rw [interior_Iic] at hb; rw [(hasDerivAt_finiteShannonEntropy_temperedSoftmax b z).deriv]
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hb.le (temperedVariance_nonneg b z z))

end MomentsAndCalculus

/-! ### 6. Concrete Separation Witnesses on `Fin 2` -/

section Witnesses

/-- Binary logit witness `![0, Real.log 2]` on `Fin 2` produces `(1 / 3, 2 / 3)`. -/
private theorem softmax_fin_two_witness :
    softmax ![0, Real.log 2] 0 = 1 / 3 ∧ softmax ![0, Real.log 2] 1 = 2 / 3 := by
  simp only [softmax_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Non-constant binary logits `![0, 1]` yield strict convexity and strict entropy decrease. -/
private theorem strictConvexOn_logPartition_fin_two_witness :
    StrictConvexOn ℝ Set.univ (fun β ↦ logPartition β ![0, (1 : ℝ)]) ∧
      StrictAntiOn (fun β ↦ finiteShannonEntropy (temperedSoftmax β ![0, (1 : ℝ)]))
        (Set.Ici 0) := by
  have hz : ∃ y₁ y₂ : Fin 2, (![0, (1 : ℝ)] : Fin 2 → ℝ) y₁ ≠ ![0, (1 : ℝ)] y₂ :=
    ⟨0, 1, by norm_num⟩
  exact ⟨strictConvexOn_logPartition hz, strictAntiOn_finiteShannonEntropy_temperedSoftmax hz⟩

/-- Constant binary logits on `Fin 2` have zero variance and non-strictly-convex log-partition. -/
private theorem not_strictConvexOn_logPartition_fin_two_const :
    temperedVariance 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 ∧
      ¬ StrictConvexOn ℝ Set.univ (fun β ↦ logPartition β (fun _ : Fin 2 ↦ (1 : ℝ))) :=
  ⟨(temperedVariance_eq_zero_iff 1 (fun _ : Fin 2 ↦ (1 : ℝ)) _).mpr fun _ _ ↦ rfl,
    not_strictConvexOn_logPartition_const 1⟩

end Witnesses

end PaperLib.InformationTheory

end
end
