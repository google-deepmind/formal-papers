/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.Analysis.Convex.Majorization

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# Majorization, Variational Principles, and Monotonicity for Tempered Softmax

Variational, convex-analytic, and majorization theory of Boltzmann–Gibbs (tempered softmax) and
power-tempered (escort) distributions on finite state spaces: the Gibbs variational principle and
log-sum-exp smoothing bounds, exponential-family geodesic KL divergence, Karamata's
characterization of majorization and strict Schur-concavity of discrete Shannon and Rényi
entropies, inverse-temperature majorization chains with monotonicity of entropy, power sums, and
modal probability, and escort reference KL and cumulant identities.

## Main definitions

* `PaperLib.InformationTheory.discreteRenyiEntropy`: discrete Rényi entropy
  $H_\alpha(p) = (1 - \alpha)^{-1} \log \sum_{y \in Y} p(y)^\alpha$ of real order
  $\alpha \in (0, 1) \cup (1, \infty)$ on a finite type $Y$.

## Main results

* Gibbs variational principle, log-sum-exp smoothing bounds, and geodesic KL divergence:
  `PaperLib.InformationTheory.logPartition_sub_gibbs_eq_discreteKLDiv`,
  `PaperLib.InformationTheory.gibbs_le_logPartition`,
  `PaperLib.InformationTheory.gibbs_eq_logPartition_iff`,
  `PaperLib.InformationTheory.inv_mul_logPartition_bounds`,
  `PaperLib.InformationTheory.lt_inv_mul_logPartition_of_one_lt_card`,
  `PaperLib.InformationTheory.inv_mul_logPartition_lt_of_ne`,
  `PaperLib.InformationTheory.discreteKLDiv_temperedSoftmax`.
* Karamata / Hardy–Littlewood–Pólya equivalence and strict Schur-concavity of Shannon entropy:
  `PaperLib.InformationTheory.majorizedBy_iff_forall_convex_sum`,
  `PaperLib.InformationTheory.sum_comp_lt_of_majorizedBy_of_strictConvexOn`,
  `PaperLib.InformationTheory.sum_comp_lt_of_majorizedBy_of_strictConcaveOn`,
  `PaperLib.InformationTheory.finiteShannonEntropy_le_of_majorizedBy`,
  `PaperLib.InformationTheory.finiteShannonEntropy_lt_of_majorizedBy`,
  `PaperLib.InformationTheory.finiteShannonEntropy_le_of_majorizedBy_equiv`,
  `PaperLib.InformationTheory.finiteShannonEntropy_lt_of_majorizedBy_equiv`.
* Temperature-scaling majorization and monotonicity of Shannon entropy, power sums, and modal
  mass: `PaperLib.InformationTheory.majorizedBy_temperedProb`,
  `PaperLib.InformationTheory.majorizedBy_uniform_of_isProbDist`,
  `PaperLib.InformationTheory.majorizedBy_uniform_temperedProb`,
  `PaperLib.InformationTheory.majorizedBy_temperedProb_of_nonneg`,
  `PaperLib.InformationTheory.majorizedBy_temperedSoftmax`,
  `PaperLib.InformationTheory.finiteShannonEntropy_temperedProb_anti`,
  `PaperLib.InformationTheory.finiteShannonEntropy_temperedProb_strictAnti`,
  `PaperLib.InformationTheory.sum_rpow_temperedProb_mono_of_one_lt`,
  `PaperLib.InformationTheory.sum_rpow_temperedProb_anti_of_pos_lt_one`,
  `PaperLib.InformationTheory.sum_rpow_temperedSoftmax_mono_of_one_lt`,
  `PaperLib.InformationTheory.sum_rpow_temperedSoftmax_anti_of_pos_lt_one`,
  `PaperLib.InformationTheory.sup'_temperedProb_mono`,
  `PaperLib.InformationTheory.sup'_temperedSoftmax_mono`.
* Rényi entropy Schur-concavity, temperature monotonicity, and escort reference identities:
  `PaperLib.InformationTheory.discreteRenyiEntropy_def`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_apply`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_comp_equiv`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_le_of_majorizedBy`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_lt_of_majorizedBy`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_le_of_majorizedBy_equiv`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_lt_of_majorizedBy_equiv`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_temperedProb_anti`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_temperedProb_strictAnti`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_temperedSoftmax_anti`,
  `PaperLib.InformationTheory.discreteRenyiEntropy_temperedSoftmax_strictAnti`,
  `PaperLib.InformationTheory.discreteKLDiv_temperedProb_uniform`,
  `PaperLib.InformationTheory.discreteKLDiv_temperedProb_supportUniform`,
  `PaperLib.InformationTheory.log_sum_rpow_eq_add_finiteShannonEntropy`.

## References

* A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, New York, 2010 (DOI `10.1007/978-0-387-68276-1`).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006 (ISBN `978-0-471-24195-9`, DOI `10.1002/047174882x`).
* A. Rényi, *On measures of entropy and information*, Proc. Fourth Berkeley Symp. on Math.
  Statist. and Prob., Vol. 1, 1961, pp. 547–561.
* D. Petz, G. A. Raggio, and A. F. Verbeure, *Asymptotics of Varadhan-type and the Gibbs
  variational principle*, Comm. Math. Phys. **121** (1989), 271–282 (DOI `10.1007/bf01217806`).
* Pierre-Alexandre Mattei, Bruno Loureiro, *The Well-Tempered Classifier: Some Elementary
  Properties of Temperature Scaling*, arXiv:2602.14862 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators
open Finset ProbabilityTheory Set

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### 1. Gibbs Variational Principle, Log-Sum-Exp Bounds, and Geodesic KL Divergence -/

section GibbsVariational

variable {X Y : Type*}

private lemma discreteKL_summand_nonneg' {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : 0 ≤ u * Real.log (u / v) - (u - v) := by
  by_cases hu0 : u = 0
  · simp [hu0, hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu0))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

private lemma discreteKL_summand_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : u * Real.log (u / v) - (u - v) = 0 ↔ u = v := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; by_cases hu0 : u = 0 <;> simp [hu0]⟩
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_mul, zero_sub, neg_eq_zero] at heq; exact heq.symm
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu0))
    by_contra hne
    have hdiv_pos : 0 < v / u := div_pos hv_pos hu_pos
    have hdiv_ne : v / u ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hu_pos.ne').mp h1).symm
    have hlog_ne : Real.log (v / u) ≠ 0 :=
      fun h0 ↦ hdiv_ne (by rw [← Real.exp_log hdiv_pos, h0, Real.exp_zero])
    have hexp := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hdiv_pos] at hexp
    have hlog_lt : Real.log (v / u) < v / u - 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hlog_lt hu_pos
    rw [show Real.log (v / u) = -Real.log (u / v) by rw [← inv_div, Real.log_inv]] at hmul
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith

private lemma discreteKLDiv_eq_zero_iff [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ x, q x = 0 → p x = 0) :
    discreteKLDiv p q = 0 ↔ p = q := by
  have hsum :
      ∑ x : X, (p x * Real.log (p x / q x) - (p x - q x)) = discreteKLDiv p q := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum,
      hp.sum_eq_one, hq.sum_eq_one, sub_self, sub_zero]
  rw [← hsum, Finset.sum_eq_zero_iff_of_nonneg
    fun x _ ↦ discreteKL_summand_nonneg' (hp.nonneg x) (hq.nonneg x) (hsupp x)]
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h x _ ↦ ?_⟩
  · exact (discreteKL_summand_eq_zero_iff (hp.nonneg x) (hq.nonneg x) (hsupp x)).mp
      (h x (Finset.mem_univ x))
  · exact (discreteKL_summand_eq_zero_iff (hp.nonneg x) (hq.nonneg x) (hsupp x)).mpr
      (congrFun h x)

/-- **Exact Gibbs–KL variational identity**: for any inverse temperature $\beta \in \mathbb{R}$,
logit vector $z : Y \to \mathbb{R}$, and probability distribution $q$ on $Y$,
$\log \mathcal{Z}(\beta, z) - (\beta \mathbb{E}_q[z] + H(q)) =
D_{\mathrm{KL}}(q \Vert \sigma_\beta(z))$. -/
theorem logPartition_sub_gibbs_eq_discreteKLDiv [Fintype Y] [Nonempty Y]
    (β : ℝ) (z : Y → ℝ) {q : Y → ℝ} (hq : IsProbDist q) :
    logPartition β z - (β * ∑ y : Y, q y * z y + finiteShannonEntropy q) =
      discreteKLDiv q (temperedSoftmax β z) := by
  rw [discreteKLDiv_eq_sum, finiteShannonEntropy_def]
  have hterm : ∀ y : Y, q y * Real.log (q y / temperedSoftmax β z y) =
      q y * Real.log (q y) - β * (q y * z y) + logPartition β z * q y := fun y ↦ by
    rcases eq_or_ne (q y) 0 with hqy | hqy
    · simp [hqy]
    · rw [Real.log_div hqy (temperedSoftmax_pos β z y).ne', log_temperedSoftmax β z y]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hq.sum_eq_one, mul_one]
  ring

/-- **Gibbs variational principle**: for any inverse temperature $\beta \in \mathbb{R}$,
logit vector $z : Y \to \mathbb{R}$, and probability distribution $q$ on $Y$,
$\beta \mathbb{E}_q[z] + H(q) \le \log \mathcal{Z}(\beta, z)$. -/
theorem gibbs_le_logPartition [Fintype Y] [Nonempty Y]
    (β : ℝ) (z : Y → ℝ) {q : Y → ℝ} (hq : IsProbDist q) :
    β * ∑ y : Y, q y * z y + finiteShannonEntropy q ≤ logPartition β z := by
  have hkl := discreteKLDiv_nonneg hq.nonneg (temperedSoftmax_nonneg β z)
    hq.sum_eq_one (sum_temperedSoftmax β z)
    fun y hy ↦ absurd hy (temperedSoftmax_pos β z y).ne'
  rw [← logPartition_sub_gibbs_eq_discreteKLDiv β z hq] at hkl
  linarith

/-- **Unique maximizer in the Gibbs variational principle**: equality
$\beta \mathbb{E}_q[z] + H(q) = \log \mathcal{Z}(\beta, z)$ holds if and only if
$q = \sigma_\beta(z)$. -/
theorem gibbs_eq_logPartition_iff [Fintype Y] [Nonempty Y]
    (β : ℝ) (z : Y → ℝ) {q : Y → ℝ} (hq : IsProbDist q) :
    β * ∑ y : Y, q y * z y + finiteShannonEntropy q = logPartition β z ↔
      q = temperedSoftmax β z := by
  have hsub := logPartition_sub_gibbs_eq_discreteKLDiv β z hq
  have hkl := discreteKLDiv_eq_zero_iff hq (isProbDist_temperedSoftmax β z)
    fun y hy ↦ absurd hy (temperedSoftmax_pos β z y).ne'
  rw [← hsub, sub_eq_zero, eq_comm] at hkl
  exact hkl

/-- **Log-sum-exp smoothing bounds**: for $\beta > 0$,
$\max_y z_y \le \beta^{-1} \log \mathcal{Z}(\beta, z) \le \max_y z_y + \beta^{-1} \log |Y|$. -/
theorem inv_mul_logPartition_bounds [Fintype Y] [Nonempty Y]
    {β : ℝ} (hβ : 0 < β) (z : Y → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty z ≤ β⁻¹ * logPartition β z ∧
      β⁻¹ * logPartition β z ≤
        Finset.univ.sup' Finset.univ_nonempty z + β⁻¹ * Real.log (Fintype.card Y) := by
  set zMax := Finset.univ.sup' Finset.univ_nonempty z
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have hZ_pos : 0 < partitionFun β z := partitionFun_pos β z
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · have hle : Real.exp (β * z y₀) ≤ partitionFun β z := by
      rw [partitionFun_def]
      exact Finset.single_le_sum (fun y _ ↦ (Real.exp_pos (β * z y)).le) (Finset.mem_univ y₀)
    have hlog : β * z y₀ ≤ logPartition β z := by
      rw [logPartition_def, ← Real.log_exp (β * z y₀)]
      exact Real.log_le_log (Real.exp_pos _) hle
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hβ).le
    rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, ← hy₀] at hmul
  · have hle : partitionFun β z ≤ (Fintype.card Y : ℝ) * Real.exp (β * zMax) := by
      rw [partitionFun_def, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_le_sum fun y _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Finset.le_sup' z (Finset.mem_univ y)) hβ.le)
    have hlog : logPartition β z ≤ Real.log (Fintype.card Y) + β * zMax := by
      rw [logPartition_def]
      calc Real.log (partitionFun β z)
          ≤ Real.log ((Fintype.card Y : ℝ) * Real.exp (β * zMax)) :=
            Real.log_le_log hZ_pos hle
        _ = Real.log (Fintype.card Y) + β * zMax := by
            rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hβ).le
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm] at hmul
    exact hmul

/-- **Strict lower bound in log-sum-exp smoothing**: when $|Y| \ge 2$ and $\beta > 0$,
$\max_y z_y < \beta^{-1} \log \mathcal{Z}(\beta, z)$. -/
theorem lt_inv_mul_logPartition_of_one_lt_card [Fintype Y] [Nonempty Y]
    (hcard : 1 < Fintype.card Y) {β : ℝ} (hβ : 0 < β) (z : Y → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty z < β⁻¹ * logPartition β z := by
  classical
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have herase : (Finset.univ.erase y₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ]
    omega
  obtain ⟨y₁, hy₁⟩ := herase
  have hlt : Real.exp (β * z y₀) < partitionFun β z := by
    rw [partitionFun_def, ← Finset.add_sum_erase Finset.univ (fun y ↦ Real.exp (β * z y))
      (Finset.mem_univ y₀)]
    have hpos : 0 < ∑ y ∈ Finset.univ.erase y₀, Real.exp (β * z y) :=
      lt_of_lt_of_le (Real.exp_pos _)
        (Finset.single_le_sum (fun y _ ↦ (Real.exp_pos (β * z y)).le) hy₁)
    linarith
  have hlog : β * z y₀ < logPartition β z := by
    rw [logPartition_def, ← Real.log_exp (β * z y₀)]
    exact Real.log_lt_log (Real.exp_pos _) hlt
  have hmul := mul_lt_mul_of_pos_left hlog (inv_pos.mpr hβ)
  rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, ← hy₀] at hmul

/-- **Strict upper bound in log-sum-exp smoothing**: when $z$ is nonconstant on $Y$ and
$\beta > 0$, $\beta^{-1} \log \mathcal{Z}(\beta, z) < \max_y z_y + \beta^{-1} \log |Y|$. -/
theorem inv_mul_logPartition_lt_of_ne [Fintype Y] [Nonempty Y]
    {β : ℝ} (hβ : 0 < β) {z : Y → ℝ} (hz : ∃ y₁ y₂ : Y, z y₁ ≠ z y₂) :
    β⁻¹ * logPartition β z <
      Finset.univ.sup' Finset.univ_nonempty z + β⁻¹ * Real.log (Fintype.card Y) := by
  set zMax := Finset.univ.sup' Finset.univ_nonempty z
  obtain ⟨y₁, y₂, hne⟩ := hz
  have hy_lt : ∃ y' : Y, z y' < zMax := by
    by_cases h1 : z y₁ = zMax
    · exact ⟨y₂, lt_of_le_of_ne (Finset.le_sup' z (Finset.mem_univ y₂))
        (fun h2 ↦ hne (h1.trans h2.symm))⟩
    · exact ⟨y₁, lt_of_le_of_ne (Finset.le_sup' z (Finset.mem_univ y₁)) h1⟩
  obtain ⟨y', hy'⟩ := hy_lt
  have hZ_pos : 0 < partitionFun β z := partitionFun_pos β z
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : partitionFun β z < (Fintype.card Y : ℝ) * Real.exp (β * zMax) := by
    rw [partitionFun_def, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_lt_sum
      (fun y _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Finset.le_sup' z (Finset.mem_univ y)) hβ.le))
      ⟨y', Finset.mem_univ y', Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy' hβ)⟩
  have hlog : logPartition β z < Real.log (Fintype.card Y) + β * zMax := by
    rw [logPartition_def]
    calc Real.log (partitionFun β z)
        < Real.log ((Fintype.card Y : ℝ) * Real.exp (β * zMax)) :=
          Real.log_lt_log hZ_pos hlt
      _ = Real.log (Fintype.card Y) + β * zMax := by
          rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hmul := mul_lt_mul_of_pos_left hlog (inv_pos.mpr hβ)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm] at hmul
  exact hmul

/-- **KL divergence along the exponential-family geodesic**: for $\beta_1, \beta_2 \in \mathbb{R}$
and logit vector $z : Y \to \mathbb{R}$,
$D_{\mathrm{KL}}(\sigma_{\beta_1}(z) \Vert \sigma_{\beta_2}(z)) =
\log \mathcal{Z}(\beta_2, z) - \log \mathcal{Z}(\beta_1, z) -
(\beta_2 - \beta_1) \mathbb{E}_{\sigma_{\beta_1}(z)}[z]$. -/
theorem discreteKLDiv_temperedSoftmax [Fintype Y] [Nonempty Y]
    (β₁ β₂ : ℝ) (z : Y → ℝ) :
    discreteKLDiv (temperedSoftmax β₁ z) (temperedSoftmax β₂ z) =
      logPartition β₂ z - logPartition β₁ z - (β₂ - β₁) * temperedExpectation β₁ z z := by
  have h := logPartition_sub_gibbs_eq_discreteKLDiv β₂ z (isProbDist_temperedSoftmax β₁ z)
  have hexp : ∑ y : Y, temperedSoftmax β₁ z y * z y = temperedExpectation β₁ z z := by
    rw [temperedExpectation_def]
  rw [← h, hexp, finiteShannonEntropy_temperedSoftmax β₁ z]
  ring

end GibbsVariational

/-! ### 2. Karamata Equivalence and Strict Schur-Concavity of Entropy -/

section KaramataAndSchurConcavity

private lemma convexOn_hinge_sub (c : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ max (t - c) 0) := by
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, max_le_iff]
  have h1 : (u * a + v * b) - c = u * (a - c) + v * (b - c) := by
    calc (u * a + v * b) - c
        = (u * a + v * b) - (u + v) * c := by rw [huv, one_mul]
      _ = u * (a - c) + v * (b - c) := by ring
  constructor
  · rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)
  · calc (0 : ℝ)
        = u * 0 + v * 0 := by ring
      _ ≤ u * max (a - c) 0 + v * max (b - c) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)

/-- **Karamata and Hardy–Littlewood–Pólya equivalence**: for
$x, y : \mathrm{Fin}\,n \to \mathbb{R}$, $x \prec y$ (`TauCeti.MajorizedBy x y`) if and only if
$\sum_i \varphi(x_i) \le \sum_i \varphi(y_i)$ for every convex function
$\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem majorizedBy_iff_forall_convex_sum {n : ℕ} (x y : Fin n → ℝ) :
    TauCeti.MajorizedBy x y ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  refine ⟨fun hxy φ hφ ↦ hxy.sum_comp_le_of_convexOn hφ fun _ ↦ Set.mem_univ _, fun h ↦ ?_⟩
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_iff_forall_fin.mpr fun k ↦ ?_, ?_⟩
  · set c : ℝ := TauCeti.decSort y k
    set φ : ℝ → ℝ := fun t ↦ max (t - c) 0
    have hφ_sum : ∑ i : Fin n, φ (x i) ≤ ∑ i : Fin n, φ (y i) := h φ (convexOn_hinge_sub c)
    have hx_sort : ∑ i : Fin n, φ (TauCeti.decSort x i) = ∑ i : Fin n, φ (x i) := by
      rw [TauCeti.decSort_eq_comp_sortDesc]
      exact Equiv.sum_comp (Tuple.sortDesc x) (fun i ↦ φ (x i))
    have hy_sort : ∑ i : Fin n, φ (TauCeti.decSort y i) = ∑ i : Fin n, φ (y i) := by
      rw [TauCeti.decSort_eq_comp_sortDesc]
      exact Equiv.sum_comp (Tuple.sortDesc y) (fun i ↦ φ (y i))
    have hx_le : (∑ i ∈ Finset.Iic k, TauCeti.decSort x i) -
        ((Finset.Iic k).card : ℝ) * c ≤ ∑ i : Fin n, φ (TauCeti.decSort x i) := by
      have hsub : (∑ i ∈ Finset.Iic k, TauCeti.decSort x i) -
          ((Finset.Iic k).card : ℝ) * c =
          ∑ i ∈ Finset.Iic k, (TauCeti.decSort x i - c) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hsub]
      refine (Finset.sum_le_sum fun i _ ↦ le_max_left (TauCeti.decSort x i - c) 0).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ le_max_right (TauCeti.decSort x i - c) 0
    have hy_eq : ∑ i : Fin n, φ (TauCeti.decSort y i) =
        (∑ i ∈ Finset.Iic k, TauCeti.decSort y i) - ((Finset.Iic k).card : ℝ) * c := by
      rw [← Finset.sum_add_sum_compl (Finset.Iic k)]
      have h1 : ∑ i ∈ Finset.Iic k, φ (TauCeti.decSort y i) =
          ∑ i ∈ Finset.Iic k, (TauCeti.decSort y i - c) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Finset.mem_Iic.mp hi
        exact max_eq_left (sub_nonneg.mpr (TauCeti.decSort_antitone y hik))
      have h2 : ∑ i ∈ (Finset.Iic k)ᶜ, φ (TauCeti.decSort y i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hki : k ≤ i :=
          le_of_not_ge (fun hik ↦ (Finset.mem_compl.mp hi) (Finset.mem_Iic.mpr hik))
        exact max_eq_right (sub_nonpos.mpr (TauCeti.decSort_antitone y hki))
      rw [h1, h2, add_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  · have hid : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t) :=
      ⟨convex_univ, fun a _ b _ u v _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
    have hneg : ConvexOn ℝ Set.univ (fun t : ℝ ↦ -t) :=
      ⟨convex_univ, fun a _ b _ u v _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
    have h1 := h (fun t : ℝ ↦ t) hid
    have h2 := h (fun t : ℝ ↦ -t) hneg
    simp only [Finset.sum_neg_distrib] at h2
    linarith

private lemma robinHood_zero_of_ne {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    TauCeti.robinHood a i j 0 = a := by
  ext l
  by_cases hli : l = i
  · subst hli; simp [TauCeti.robinHood_apply_left a hij]
  · by_cases hlj : l = j
    · subst hlj; simp [TauCeti.robinHood_apply_right a hij]
    · exact TauCeti.robinHood_apply_of_ne a hli hlj 0

private lemma sum_comp_lt_of_antitoneRobinHoodStep {n : ℕ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) {a b : Fin n → ℝ}
    (ha0 : ∀ l, 0 ≤ a l) (hstep : TauCeti.IsAntitoneRobinHoodStep a b) (hab : a ≠ b) :
    ∑ l, f (b l) < ∑ l, f (a l) := by
  rcases TauCeti.isAntitoneRobinHoodStep_iff.mp hstep with
    ⟨_, hb, i, j, δ, hij, hδ0, hδij, rfl⟩
  have hij_ne : i ≠ j := hij.ne
  have hδ_pos : 0 < δ := by
    refine lt_of_le_of_ne hδ0 fun h0 ↦ hab ?_
    rw [← h0, robinHood_zero_of_ne a hij_ne]
  have hanti_step : TauCeti.robinHood a i j δ j ≤ TauCeti.robinHood a i j δ i := hb hij.le
  rw [TauCeti.robinHood_apply_right a hij_ne, TauCeti.robinHood_apply_left a hij_ne] at hanti_step
  have hdiff_pos : 0 < a i - a j := by linarith
  have hδ_lt : δ < a i - a j := by linarith
  set t : ℝ := 1 - δ / (a i - a j)
  have ht0 : 0 < t := sub_pos.mpr ((div_lt_one hdiff_pos).mpr hδ_lt)
  have h1t0 : 0 < 1 - t := by simp only [t, sub_sub_cancel]; exact div_pos hδ_pos hdiff_pos
  have ht1 : t + (1 - t) = 1 := by ring
  have hpt : ∀ l : Fin n,
      TauCeti.robinHood a i j δ l = t * a l + (1 - t) * a (Equiv.swap i j l) := fun l ↦ by
    by_cases hli : l = i
    · subst hli; rw [TauCeti.robinHood_apply_left a hij_ne, Equiv.swap_apply_left]
      dsimp only [t]; field_simp; ring
    · by_cases hlj : l = j
      · subst hlj; rw [TauCeti.robinHood_apply_right a hij_ne, Equiv.swap_apply_right]
        dsimp only [t]; field_simp; ring
      · rw [TauCeti.robinHood_apply_of_ne a hli hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]
        ring
  have haij_ne : a i ≠ a j := by linarith
  have hstrict_i : f (TauCeti.robinHood a i j δ i) < t * f (a i) + (1 - t) * f (a j) := by
    rw [hpt i, Equiv.swap_apply_left]
    simpa [smul_eq_mul] using hf.2 (ha0 i) (ha0 j) haij_ne ht0 h1t0 ht1
  have hle_all : ∀ l : Fin n,
      f (TauCeti.robinHood a i j δ l) ≤ t * f (a l) + (1 - t) * f (a (Equiv.swap i j l)) :=
    fun l ↦ by
      rw [hpt l]
      simpa [smul_eq_mul] using hf.convexOn.2 (ha0 l) (ha0 (Equiv.swap i j l))
        ht0.le h1t0.le ht1
  have hsum_lt : ∑ l : Fin n, f (TauCeti.robinHood a i j δ l) <
      ∑ l : Fin n, (t * f (a l) + (1 - t) * f (a (Equiv.swap i j l))) := by
    refine Finset.sum_lt_sum (fun l _ ↦ hle_all l) ⟨i, Finset.mem_univ i, ?_⟩
    simpa [Equiv.swap_apply_left] using hstrict_i
  have hsum_eq : ∑ l : Fin n, (t * f (a l) + (1 - t) * f (a (Equiv.swap i j l))) =
      ∑ l : Fin n, f (a l) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Equiv.sum_comp (Equiv.swap i j) (fun l ↦ f (a l)), ← add_mul, ht1, one_mul]
  linarith

/-- **Strict Karamata inequality for strictly convex functions on $[0, \infty)$**: if $x \prec y$
on $[0, \infty)^n$ and $x$ is not a permutation of $y$, then $\sum_i f(x_i) < \sum_i f(y_i)$. -/
theorem sum_comp_lt_of_majorizedBy_of_strictConvexOn {n : ℕ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) {x y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hxy : TauCeti.MajorizedBy x y)
    (hne : ¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) :
    ∑ i, f (x i) < ∑ i, f (y i) := by
  set x' := TauCeti.decSort x
  set y' := TauCeti.decSort y
  have hx'_anti : Antitone x' := TauCeti.decSort_antitone x
  have hy'_anti : Antitone y' := TauCeti.decSort_antitone y
  have hx'y' : TauCeti.MajorizedBy x' y' := by
    dsimp only [x', y']
    rw [TauCeti.decSort_eq_comp_sortDesc, TauCeti.decSort_eq_comp_sortDesc]
    exact (hxy.comp_perm_left (Tuple.sortDesc x)).comp_perm_right (Tuple.sortDesc y)
  have hy'0 : ∀ l, 0 ≤ y' l := fun l ↦ by
    dsimp only [y']
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact hy _
  have hne' : x' ≠ y' := fun heq ↦ hne (TauCeti.decSort_eq_iff_exists_perm.mp heq)
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy hx'_anti hy'_anti hx'y'
  have hu_nonneg : ∀ (k : ℕ) (hk : k ≤ m) (l : Fin n),
      0 ≤ u ⟨k, Nat.lt_succ_of_le hk⟩ l := by
    intro k
    induction k with
    | zero => intro _ l; simpa [hu0] using hy'0 l
    | succ k ih =>
      intro hk l
      have hmaj := (hustep ⟨k, hk⟩).majorizedBy
      exact hmaj.mem_of_convex (convex_Ici (0 : ℝ)) (ih (Nat.le_of_lt hk)) l
  have hchain : ∀ (k : ℕ) (hk : k ≤ m),
      ∑ l, f (u ⟨k, Nat.lt_succ_of_le hk⟩ l) ≤ ∑ l, f (u 0 l) ∧
        (u 0 ≠ u ⟨k, Nat.lt_succ_of_le hk⟩ →
          ∑ l, f (u ⟨k, Nat.lt_succ_of_le hk⟩ l) < ∑ l, f (u 0 l)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih_le, ih_lt⟩ := ih (Nat.le_of_lt hk)
      set kFin : Fin m := ⟨k, hk⟩
      have hstep_le : ∑ l, f (u kFin.succ l) ≤ ∑ l, f (u kFin.castSucc l) :=
        (hustep kFin).majorizedBy.sum_comp_le_of_convexOn hf.convexOn
          (hu_nonneg k (Nat.le_of_lt hk))
      refine ⟨hstep_le.trans ih_le, fun hne_k ↦ ?_⟩
      by_cases heq0 : u 0 = u kFin.castSucc
      · have hne_step : u kFin.castSucc ≠ u kFin.succ := fun h ↦ hne_k (heq0.trans h)
        have hlt_step := sum_comp_lt_of_antitoneRobinHoodStep hf
          (hu_nonneg k (Nat.le_of_lt hk)) (hustep kFin) hne_step
        change ∑ l, f (u kFin.succ l) < ∑ l, f (u 0 l)
        rw [heq0]; exact hlt_step
      · exact lt_of_le_of_lt hstep_le (ih_lt heq0)
  have hlt_sorted : ∑ l, f (x' l) < ∑ l, f (y' l) := by
    have h0last : u 0 ≠ u (Fin.last m) := by rw [hu0, hulast]; exact hne'.symm
    have hres := (hchain m le_rfl).2 h0last
    change ∑ l, f (u (Fin.last m) l) < ∑ l, f (u 0 l) at hres
    rwa [hu0, hulast] at hres
  have hx_eq : ∑ l, f (x' l) = ∑ l, f (x l) := by
    dsimp only [x']
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact Equiv.sum_comp (Tuple.sortDesc x) (fun i ↦ f (x i))
  have hy_eq : ∑ l, f (y' l) = ∑ l, f (y l) := by
    dsimp only [y']
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact Equiv.sum_comp (Tuple.sortDesc y) (fun i ↦ f (y i))
  linarith

/-- **Strict Karamata inequality for strictly concave functions on $[0, \infty)$**: if $x \prec y$
on $[0, \infty)^n$ and $x$ is not a permutation of $y$, then $\sum_i f(y_i) < \sum_i f(x_i)$. -/
theorem sum_comp_lt_of_majorizedBy_of_strictConcaveOn {n : ℕ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) {x y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hxy : TauCeti.MajorizedBy x y)
    (hne : ¬ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) :
    ∑ i, f (y i) < ∑ i, f (x i) := by
  have hlt := sum_comp_lt_of_majorizedBy_of_strictConvexOn hf.neg hy hxy hne
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hlt
  linarith

private lemma discreteKLDiv_uniform_eq {n : ℕ} {r : Fin n → ℝ} (hr : IsProbDist r) :
    discreteKLDiv r (fun _ : Fin n ↦ (n : ℝ)⁻¹) =
      (∑ i : Fin n, -Real.negMulLog (r i)) + Real.log n := by
  have _ : Nonempty (Fin n) := hr.nonempty
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos (Classical.arbitrary (Fin n)))
  rw [discreteKLDiv_eq_sum]
  have hterm : ∀ i : Fin n, r i * Real.log (r i / (n : ℝ)⁻¹) =
      -Real.negMulLog (r i) + r i * Real.log n := fun i ↦ by
    rcases eq_or_ne (r i) 0 with hri | hri
    · simp [hri]
    · rw [Real.log_div hri (inv_pos.mpr hn_pos).ne', Real.log_inv, Real.negMulLog]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hr.sum_eq_one, one_mul]

/-- **Strict Schur-concavity of discrete Shannon entropy**: if $p, q \in \Delta(\mathrm{Fin}\,n)$
satisfy $p \prec q$ and $p$ is not a permutation of $q$, then $H(q) < H(p)$. -/
theorem finiteShannonEntropy_lt_of_majorizedBy {n : ℕ} {p q : Fin n → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : TauCeti.MajorizedBy p q)
    (hne : ¬ ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ) :
    finiteShannonEntropy q < finiteShannonEntropy p := by
  have hkl_lt : discreteKLDiv p (fun _ : Fin n ↦ (n : ℝ)⁻¹) <
      discreteKLDiv q (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
    rw [discreteKLDiv_uniform_eq hp, discreteKLDiv_uniform_eq hq]
    have hsum_lt := sum_comp_lt_of_majorizedBy_of_strictConvexOn
      Real.strictConcaveOn_negMulLog.neg hq.nonneg hpq hne
    simp only [Pi.neg_apply] at hsum_lt
    linarith
  have hdiff : finiteShannonEntropy p - finiteShannonEntropy q =
      discreteKLDiv q (fun _ : Fin n ↦ (n : ℝ)⁻¹) -
        discreteKLDiv p (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
    rw [discreteKLDiv_uniform_eq hp, discreteKLDiv_uniform_eq hq,
      finiteShannonEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog]
    simp only [Finset.sum_neg_distrib]
    ring
  linarith

/-- **Schur-concavity of discrete Shannon entropy**: if $p, q \in \Delta(\mathrm{Fin}\,n)$ satisfy
$p \prec q$, then $H(q) \le H(p)$. -/
theorem finiteShannonEntropy_le_of_majorizedBy {n : ℕ} {p q : Fin n → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : TauCeti.MajorizedBy p q) :
    finiteShannonEntropy q ≤ finiteShannonEntropy p := by
  by_cases hperm : ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ
  · obtain ⟨σ, rfl⟩ := hperm
    rw [finiteShannonEntropy_comp_equiv]
  · exact (finiteShannonEntropy_lt_of_majorizedBy hp hq hpq hperm).le

/-- **Schur-concavity of discrete Shannon entropy on arbitrary finite types**: if
$p, q \in \Delta_Y$ satisfy $p \prec q$ via `Fintype.equivFin Y`, then $H(q) \le H(p)$. -/
theorem finiteShannonEntropy_le_of_majorizedBy_equiv {Y : Type*} [Fintype Y]
    {p q : Y → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hpq : TauCeti.MajorizedBy (p ∘ (Fintype.equivFin Y).symm)
      (q ∘ (Fintype.equivFin Y).symm)) :
    finiteShannonEntropy q ≤ finiteShannonEntropy p := by
  have hle := finiteShannonEntropy_le_of_majorizedBy
    (hp.comp_equiv (Fintype.equivFin Y).symm) (hq.comp_equiv (Fintype.equivFin Y).symm) hpq
  rwa [finiteShannonEntropy_comp_equiv, finiteShannonEntropy_comp_equiv] at hle

/-- **Strict Schur-concavity of discrete Shannon entropy on arbitrary finite types**: if
$p, q \in \Delta_Y$ satisfy $p \prec q$ via `Fintype.equivFin Y` and $p$ is not a permutation of
$q$, then $H(q) < H(p)$. -/
theorem finiteShannonEntropy_lt_of_majorizedBy_equiv {Y : Type*} [Fintype Y]
    {p q : Y → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hpq : TauCeti.MajorizedBy (p ∘ (Fintype.equivFin Y).symm)
      (q ∘ (Fintype.equivFin Y).symm))
    (hne : ¬ ∃ σ : Equiv.Perm Y, p = q ∘ σ) :
    finiteShannonEntropy q < finiteShannonEntropy p := by
  set e := (Fintype.equivFin Y).symm
  have hne' : ¬ ∃ σ : Equiv.Perm (Fin (Fintype.card Y)), p ∘ e = (q ∘ e) ∘ σ := by
    rintro ⟨σ, hσ⟩
    refine hne ⟨e.symm.trans (σ.trans e), funext fun y ↦ ?_⟩
    simpa [e, Function.comp_apply] using congrFun hσ (e.symm y)
  have hlt := finiteShannonEntropy_lt_of_majorizedBy
    (hp.comp_equiv e) (hq.comp_equiv e) hpq hne'
  rwa [finiteShannonEntropy_comp_equiv, finiteShannonEntropy_comp_equiv] at hlt

end KaramataAndSchurConcavity

/-! ### 3. Temperature-Scaling Majorization and Monotonicity -/

section TemperatureMajorization

private lemma sum_rpow_pos' {Y : Type*} [Fintype Y] {p : Y → ℝ}
    (hp : ∀ y, 0 ≤ p y) (hp_pos : ∃ y, 0 < p y) (β : ℝ) :
    0 < ∑ y : Y, p y ^ β := by
  obtain ⟨y₀, hy₀⟩ := hp_pos
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hy₀ β)
    (Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (hp y) β) (Finset.mem_univ y₀))

private lemma antitone_temperedProb_of_antitone {n : ℕ} {q : Fin n → ℝ}
    (hq_anti : Antitone q) (hq_nn : ∀ i, 0 ≤ q i) {β : ℝ} (hβ : 0 < β) :
    Antitone (temperedProb β q) := by
  intro i j hij
  rw [temperedProb_apply, temperedProb_apply]
  have hZ : 0 ≤ ∑ l : Fin n, q l ^ β :=
    Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (hq_nn l) β
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (hq_nn j) (hq_anti hij) hβ.le) hZ

/-- **Simplex tempering majorization**: for a nonnegative tuple $p : \mathrm{Fin}\,n \to \mathbb{R}$
with at least one positive coordinate and $0 < \beta_1 \le \beta_2$, one has
$p_{\beta_1} \prec p_{\beta_2}$. -/
theorem majorizedBy_temperedProb {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp_pos : ∃ i, 0 < p i)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) :
    TauCeti.MajorizedBy (temperedProb β₁ p) (temperedProb β₂ p) := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ₁₂
  set σ := Tuple.sortDesc p
  set q : Fin n → ℝ := p ∘ σ
  have hq_anti : Antitone q := by
    dsimp only [q]
    rw [← TauCeti.decSort_eq_comp_sortDesc]; exact TauCeti.decSort_antitone p
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ hp (σ i)
  have hq_pos : ∃ i, 0 < q i := by
    obtain ⟨i₀, hi₀⟩ := hp_pos
    exact ⟨σ.symm i₀, by simp [q, hi₀]⟩
  suffices hmaj : TauCeti.MajorizedBy (temperedProb β₁ q) (temperedProb β₂ q) by
    have h1 : temperedProb β₁ p = temperedProb β₁ q ∘ σ.symm := by
      rw [← temperedProb_comp_equiv σ.symm β₁ q]
      congr 1; ext i; simp [q]
    have h2 : temperedProb β₂ p = temperedProb β₂ q ∘ σ.symm := by
      rw [← temperedProb_comp_equiv σ.symm β₂ q]
      congr 1; ext i; simp [q]
    rw [h1, h2]
    exact (hmaj.comp_perm_left σ.symm).comp_perm_right σ.symm
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_,
    (sum_temperedProb β₁ hq_nn hq_pos).trans (sum_temperedProb β₂ hq_nn hq_pos).symm⟩
  rw [TauCeti.decSort_eq_self_of_antitone (antitone_temperedProb_of_antitone hq_anti hq_nn hβ₁),
    TauCeti.decSort_eq_self_of_antitone (antitone_temperedProb_of_antitone hq_anti hq_nn hβ₂)]
  set Z₁ : ℝ := ∑ j : Fin n, q j ^ β₁
  set Z₂ : ℝ := ∑ j : Fin n, q j ^ β₂
  have hZ₁ : 0 < Z₁ := sum_rpow_pos' hq_nn hq_pos β₁
  have hZ₂ : 0 < Z₂ := sum_rpow_pos' hq_nn hq_pos β₂
  have hps : ∀ β : ℝ, TauCeti.prefixSum k (temperedProb β q) =
      (∑ i : Fin n with i.val < k, q i ^ β) / (∑ j : Fin n, q j ^ β) := fun β ↦ by
    rw [TauCeti.prefixSum_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ temperedProb_apply β q i
  rw [hps β₁, hps β₂, div_le_div_iff₀ hZ₁ hZ₂]
  set A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  have hsplit : ∀ β : ℝ, ∑ j : Fin n, q j ^ β =
      (∑ j ∈ A, q j ^ β) + ∑ j ∈ Aᶜ, q j ^ β :=
    fun β ↦ (Finset.sum_add_sum_compl A (fun j : Fin n ↦ q j ^ β)).symm
  change (∑ i ∈ A, q i ^ β₁) * Z₂ ≤ (∑ i ∈ A, q i ^ β₂) * Z₁
  dsimp only [Z₁, Z₂]
  rw [hsplit β₁, hsplit β₂, mul_add, mul_add,
    mul_comm (∑ i ∈ A, q i ^ β₁) (∑ j ∈ A, q j ^ β₂)]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hik : i.val < k := (Finset.mem_filter.mp hi).2
  have hjk : ¬ j.val < k :=
    fun h ↦ (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
  have hij : i ≤ j := Fin.le_def.mpr (by omega)
  have hqji : q j ≤ q i := hq_anti hij
  rcases eq_or_lt_of_le (hq_nn j) with hqj0 | hqj_pos
  · simp [← hqj0, Real.zero_rpow hβ₁.ne', Real.zero_rpow hβ₂.ne']
  · have hqi_pos : 0 < q i := lt_of_lt_of_le hqj_pos hqji
    have hrpow : q j ^ (β₂ - β₁) ≤ q i ^ (β₂ - β₁) :=
      Real.rpow_le_rpow hqj_pos.le hqji (sub_nonneg.mpr hβ₁₂)
    have hmul := mul_le_mul_of_nonneg_left hrpow
      (mul_nonneg (Real.rpow_nonneg hqi_pos.le β₁) (Real.rpow_nonneg hqj_pos.le β₁))
    have hlhs : q i ^ β₁ * q j ^ β₁ * q j ^ (β₂ - β₁) = q i ^ β₁ * q j ^ β₂ := by
      rw [mul_assoc, ← Real.rpow_add hqj_pos, add_sub_cancel]
    have hrhs : q i ^ β₁ * q j ^ β₁ * q i ^ (β₂ - β₁) = q i ^ β₂ * q j ^ β₁ := by
      rw [mul_comm (q i ^ β₁) (q j ^ β₁), mul_assoc, ← Real.rpow_add hqi_pos, add_sub_cancel,
        mul_comm]
    linarith

/-- **Uniform distribution is minimal in majorization**: for every probability distribution
$q : \mathrm{Fin}\,n \to \mathbb{R}$, the uniform distribution $(n^{-1}, \dots, n^{-1})$ is
majorized by $q$. -/
theorem majorizedBy_uniform_of_isProbDist {n : ℕ} {q : Fin n → ℝ} (hq : IsProbDist q) :
    TauCeti.MajorizedBy (fun _ : Fin n ↦ (n : ℝ)⁻¹) q := by
  have _ : Nonempty (Fin n) := hq.nonempty
  have hn_pos : 0 < n := Fin.pos (Classical.arbitrary (Fin n))
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  set u : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hu_anti : Antitone u := fun _ _ _ ↦ le_rfl
  have hu_sum : ∑ i : Fin n, u i = 1 := by
    simp only [u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_real.ne']
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hu_sum.trans hq.sum_eq_one.symm⟩
  set d := TauCeti.decSort q
  have hd_anti : Antitone d := TauCeti.decSort_antitone q
  have hd_sum : ∑ i : Fin n, d i = 1 := (TauCeti.sum_decSort q).trans hq.sum_eq_one
  rw [TauCeti.decSort_eq_self_of_antitone hu_anti, ← TauCeti.prefixSum_min k u,
    ← TauCeti.prefixSum_min k d]
  set m := min k n
  have hm_le : m ≤ n := min_le_right k n
  set A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
  have hA_card : A.card = m := by
    have hbij : A = Finset.univ.map (Fin.castLEEmb hm_le) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hAc_card : Aᶜ.card = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, hA_card]
  have hu_ps : TauCeti.prefixSum m u = (m : ℝ) * (n : ℝ)⁻¹ := by
    rw [TauCeti.prefixSum_def]
    change ∑ _ ∈ A, (n : ℝ)⁻¹ = (m : ℝ) * (n : ℝ)⁻¹
    rw [Finset.sum_const, hA_card, nsmul_eq_mul]
  have hd_ps : TauCeti.prefixSum m d = ∑ i ∈ A, d i := TauCeti.prefixSum_def m d
  rw [hu_ps, hd_ps, mul_inv_le_iff₀ hn_real, mul_comm (∑ i ∈ A, d i) (n : ℝ)]
  have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i ↦ by
    dsimp only [d]; rw [TauCeti.decSort_eq_comp_sortDesc]; exact hq.nonneg _
  rcases Nat.eq_zero_or_pos m with hm0 | _
  · rw [hm0, CharP.cast_eq_zero]
    exact mul_nonneg hn_real.le (Finset.sum_nonneg fun i _ ↦ hd_nn i)
  · rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · have hA_univ : A = Finset.univ := by ext i; simp [A, hm_eq]
      rw [hm_eq, hA_univ, hd_sum, mul_one]
    · set pivot : Fin n := ⟨m, hm_lt⟩
      have hA_ge : (m : ℝ) * d pivot ≤ ∑ i ∈ A, d i := by
        rw [← hA_card, ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum A d (d pivot) fun i hi ↦ ?_
        have him : i.val < m := (Finset.mem_filter.mp hi).2
        exact hd_anti (Fin.le_def.mpr him.le)
      have hAc_le : ∑ j ∈ Aᶜ, d j ≤ ((n - m : ℕ) : ℝ) * d pivot := by
        rw [← hAc_card, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul Aᶜ d (d pivot) fun j hj ↦ ?_
        have hjm : ¬ j.val < m :=
          fun h ↦ (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        exact hd_anti (Fin.le_def.mpr (le_of_not_gt hjm))
      have hsplit : ∑ i : Fin n, d i = (∑ i ∈ A, d i) + ∑ i ∈ Aᶜ, d i :=
        (Finset.sum_add_sum_compl A d).symm
      have hn_eq : (n : ℝ) = (m : ℝ) + ((n - m : ℕ) : ℝ) := by
        have hnat : n = m + (n - m) := (Nat.add_sub_of_le hm_le).symm
        exact_mod_cast hnat
      have h1 := mul_le_mul_of_nonneg_left hAc_le (Nat.cast_nonneg m)
      have h2 := mul_le_mul_of_nonneg_left hA_ge (Nat.cast_nonneg (n - m))
      have hcross : (m : ℝ) * ∑ j ∈ Aᶜ, d j ≤ ((n - m : ℕ) : ℝ) * ∑ i ∈ A, d i := by
        linarith
      calc (m : ℝ)
          = (m : ℝ) * ∑ i : Fin n, d i := by rw [hd_sum, mul_one]
        _ = (m : ℝ) * ∑ i ∈ A, d i + (m : ℝ) * ∑ j ∈ Aᶜ, d j := by rw [hsplit, mul_add]
        _ ≤ (m : ℝ) * ∑ i ∈ A, d i + ((n - m : ℕ) : ℝ) * ∑ i ∈ A, d i :=
            add_le_add le_rfl hcross
        _ = (n : ℝ) * ∑ i ∈ A, d i := by rw [← add_mul, ← hn_eq]

/-- **Uniform majorization for power-tempered distributions**: for every probability distribution
$p : \mathrm{Fin}\,n \to \mathbb{R}$ and $\beta \ge 0$, the uniform distribution
$(n^{-1}, \dots, n^{-1})$ is majorized by `temperedProb β p`. -/
theorem majorizedBy_uniform_temperedProb {n : ℕ} {p : Fin n → ℝ}
    (hp : IsProbDist p) {β : ℝ} (hβ : 0 ≤ β) :
    TauCeti.MajorizedBy (fun _ : Fin n ↦ (n : ℝ)⁻¹) (temperedProb β p) := by
  rcases eq_or_lt_of_le hβ with rfl | _
  · simp
  · exact majorizedBy_uniform_of_isProbDist (isProbDist_temperedProb β hp.nonneg hp.exists_pos)

/-- **Simplex tempering majorization for all nonnegative temperatures**: for
$p \in \Delta(\mathrm{Fin}\,n)$ and $0 \le \beta_1 \le \beta_2$, one has
$p_{\beta_1} \prec p_{\beta_2}$. -/
theorem majorizedBy_temperedProb_of_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp : IsProbDist p) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    TauCeti.MajorizedBy (temperedProb β₁ p) (temperedProb β₂ p) := by
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ₁_pos
  · rw [temperedProb_zero, Fintype.card_fin]
    exact majorizedBy_uniform_temperedProb hp hβ₁₂
  · exact majorizedBy_temperedProb hp.nonneg hp.exists_pos hβ₁_pos hβ₁₂

/-- **Softmax temperature majorization**: for every logit vector
$z : \mathrm{Fin}\,n \to \mathbb{R}$ and $0 \le \beta_1 \le \beta_2$, one has
$\sigma_{\beta_1}(z) \prec \sigma_{\beta_2}(z)$. -/
theorem majorizedBy_temperedSoftmax {n : ℕ} (z : Fin n → ℝ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    TauCeti.MajorizedBy (temperedSoftmax β₁ z) (temperedSoftmax β₂ z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (temperedSoftmax β₁ z) (temperedSoftmax β₂ z)]
    exact TauCeti.MajorizedBy.refl _
  · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rcases eq_or_lt_of_le hβ₁ with rfl | hβ₁_pos
    · rw [temperedSoftmax_zero, Fintype.card_fin]
      exact majorizedBy_uniform_of_isProbDist (isProbDist_temperedSoftmax β₂ z)
    · have hsoft : ∀ β : ℝ, temperedSoftmax β z = temperedProb β (softmax z) := fun β ↦ by
        rw [temperedProb_eq_temperedSoftmax_log β (softmax_pos z), temperedSoftmax_log_softmax]
      rw [hsoft β₁, hsoft β₂]
      exact majorizedBy_temperedProb (softmax_nonneg z) ⟨⟨0, hn⟩, softmax_pos z _⟩
        hβ₁_pos hβ₁₂

private lemma not_exists_perm_temperedProb {n : ℕ} {p : Fin n → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_pos : ∃ i, 0 < p i)
    (hnonunif : ∃ i₁ i₂ : Fin n, 0 < p i₁ ∧ 0 < p i₂ ∧ p i₁ ≠ p i₂)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ < β₂) :
    ¬ ∃ σ : Equiv.Perm (Fin n), temperedProb β₁ p = temperedProb β₂ p ∘ σ := by
  obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ := hnonunif
  rintro ⟨σ, hσ⟩
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ₁_pos
  · have hβ₂ : 0 < β₂ := hβ₁₂
    have h1 := congrFun hσ (σ.symm i₁)
    have h2 := congrFun hσ (σ.symm i₂)
    simp only [temperedProb_zero, Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
    have heq : temperedProb β₂ p i₁ = temperedProb β₂ p i₂ := h1.symm.trans h2
    rw [temperedProb_apply, temperedProb_apply] at heq
    have hZ : (∑ j : Fin n, p j ^ β₂) ≠ 0 := (sum_rpow_pos' hp_nn hp_pos β₂).ne'
    have hrpow : p i₁ ^ β₂ = p i₂ ^ β₂ := (div_left_inj₀ hZ).mp heq
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (Real.rpow_lt_rpow hi₁.le hlt hβ₂).ne hrpow
    · exact (Real.rpow_lt_rpow hi₂.le hlt hβ₂).ne hrpow.symm
  · have hβ₂ : 0 < β₂ := hβ₁_pos.trans hβ₁₂
    set τ := Tuple.sortDesc p
    set q : Fin n → ℝ := p ∘ τ
    have hq_anti : Antitone q := by
      dsimp only [q]
      rw [← TauCeti.decSort_eq_comp_sortDesc]; exact TauCeti.decSort_antitone p
    have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ hp_nn (τ i)
    have hq_pos : ∃ i, 0 < q i := ⟨τ.symm i₁, by simp [q, hi₁]⟩
    have hperm_q :
        ∃ σ' : Equiv.Perm (Fin n), temperedProb β₁ q = temperedProb β₂ q ∘ σ' := by
      refine ⟨τ.symm * σ * τ, ?_⟩
      ext i
      have hσi := congrFun hσ (τ i)
      simp only [temperedProb_apply, q, Function.comp_apply, Equiv.Perm.coe_mul,
        Equiv.apply_symm_apply] at hσi ⊢
      rwa [Equiv.sum_comp τ (fun j ↦ p j ^ β₁), Equiv.sum_comp τ (fun j ↦ p j ^ β₂)]
    have hdec_eq := TauCeti.decSort_eq_iff_exists_perm.mpr hperm_q
    rw [TauCeti.decSort_eq_self_of_antitone
        (antitone_temperedProb_of_antitone hq_anti hq_nn hβ₁_pos),
      TauCeti.decSort_eq_self_of_antitone
        (antitone_temperedProb_of_antitone hq_anti hq_nn hβ₂)]
      at hdec_eq
    set k₁ := τ.symm i₁
    set k₂ := τ.symm i₂
    have hk₁ : 0 < q k₁ := by simpa [q, k₁] using hi₁
    have hk₂ : 0 < q k₂ := by simpa [q, k₂] using hi₂
    have hkne : q k₁ ≠ q k₂ := by simpa [q, k₁, k₂] using hne
    set Z₁ := ∑ j : Fin n, q j ^ β₁
    set Z₂ := ∑ j : Fin n, q j ^ β₂
    have hZ₁ : 0 < Z₁ := sum_rpow_pos' hq_nn hq_pos β₁
    have hZ₂ : 0 < Z₂ := sum_rpow_pos' hq_nn hq_pos β₂
    have heq₁ := congrFun hdec_eq k₁
    have heq₂ := congrFun hdec_eq k₂
    rw [temperedProb_apply, temperedProb_apply] at heq₁ heq₂
    have hcross₁ : q k₁ ^ β₁ * Z₂ = q k₁ ^ β₂ * Z₁ := (div_eq_div_iff hZ₁.ne' hZ₂.ne').mp heq₁
    have hcross₂ : q k₂ ^ β₁ * Z₂ = q k₂ ^ β₂ * Z₁ := (div_eq_div_iff hZ₁.ne' hZ₂.ne').mp heq₂
    have hmul : q k₁ ^ β₂ * q k₂ ^ β₁ * Z₁ = q k₂ ^ β₂ * q k₁ ^ β₁ * Z₁ := by
      calc q k₁ ^ β₂ * q k₂ ^ β₁ * Z₁
          = (q k₁ ^ β₂ * Z₁) * q k₂ ^ β₁ := by ring
        _ = (q k₁ ^ β₁ * Z₂) * q k₂ ^ β₁ := by rw [hcross₁]
        _ = (q k₂ ^ β₁ * Z₂) * q k₁ ^ β₁ := by ring
        _ = (q k₂ ^ β₂ * Z₁) * q k₁ ^ β₁ := by rw [hcross₂]
        _ = q k₂ ^ β₂ * q k₁ ^ β₁ * Z₁ := by ring
    have hpow_eq : q k₁ ^ β₂ * q k₂ ^ β₁ = q k₂ ^ β₂ * q k₁ ^ β₁ :=
      mul_right_cancel₀ hZ₁.ne' hmul
    have hsplit₁ : q k₁ ^ β₂ = q k₁ ^ β₁ * q k₁ ^ (β₂ - β₁) := by
      rw [← Real.rpow_add hk₁, add_sub_cancel]
    have hsplit₂ : q k₂ ^ β₂ = q k₂ ^ β₁ * q k₂ ^ (β₂ - β₁) := by
      rw [← Real.rpow_add hk₂, add_sub_cancel]
    rw [hsplit₁, hsplit₂] at hpow_eq
    have hcomm : (q k₁ ^ β₁ * q k₂ ^ β₁) * q k₁ ^ (β₂ - β₁) =
        (q k₁ ^ β₁ * q k₂ ^ β₁) * q k₂ ^ (β₂ - β₁) := by linarith
    have hpos_prod : 0 < q k₁ ^ β₁ * q k₂ ^ β₁ :=
      mul_pos (Real.rpow_pos_of_pos hk₁ β₁) (Real.rpow_pos_of_pos hk₂ β₁)
    have hdiff_pow : q k₁ ^ (β₂ - β₁) = q k₂ ^ (β₂ - β₁) :=
      mul_left_cancel₀ hpos_prod.ne' hcomm
    rcases lt_or_gt_of_ne hkne with hlt | hlt
    · exact (Real.rpow_lt_rpow hk₁.le hlt (sub_pos.mpr hβ₁₂)).ne hdiff_pow
    · exact (Real.rpow_lt_rpow hk₂.le hlt (sub_pos.mpr hβ₁₂)).ne hdiff_pow.symm

/-- **Monotonicity of Shannon entropy under power tempering**: for every probability distribution
$p \in \Delta_Y$ and $0 \le \beta_1 \le \beta_2$, $H(p_{\beta_2}) \le H(p_{\beta_1})$. -/
theorem finiteShannonEntropy_temperedProb_anti {Y : Type*} [Fintype Y]
    {p : Y → ℝ} (hp : IsProbDist p) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    finiteShannonEntropy (temperedProb β₂ p) ≤ finiteShannonEntropy (temperedProb β₁ p) := by
  set e := (Fintype.equivFin Y).symm
  have hp1 : IsProbDist (temperedProb β₁ (p ∘ e)) :=
    isProbDist_temperedProb β₁ (hp.comp_equiv e).nonneg (hp.comp_equiv e).exists_pos
  have hp2 : IsProbDist (temperedProb β₂ (p ∘ e)) :=
    isProbDist_temperedProb β₂ (hp.comp_equiv e).nonneg (hp.comp_equiv e).exists_pos
  have hle := finiteShannonEntropy_le_of_majorizedBy hp1 hp2
    (majorizedBy_temperedProb_of_nonneg (hp.comp_equiv e) hβ₁ hβ₁₂)
  simpa only [temperedProb_comp_equiv, finiteShannonEntropy_comp_equiv] using hle

/-- **Strict monotonicity of Shannon entropy under power tempering**: if $p \in \Delta_Y$ is not
uniform on its support and $0 \le \beta_1 < \beta_2$, then $H(p_{\beta_2}) < H(p_{\beta_1})$. -/
theorem finiteShannonEntropy_temperedProb_strictAnti {Y : Type*} [Fintype Y]
    {p : Y → ℝ} (hp : IsProbDist p)
    (hnonunif : ∃ y₁ y₂ : Y, 0 < p y₁ ∧ 0 < p y₂ ∧ p y₁ ≠ p y₂)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ < β₂) :
    finiteShannonEntropy (temperedProb β₂ p) < finiteShannonEntropy (temperedProb β₁ p) := by
  set e := (Fintype.equivFin Y).symm
  set q := p ∘ e
  have hq : IsProbDist q := hp.comp_equiv e
  have hnonunif_q : ∃ i₁ i₂, 0 < q i₁ ∧ 0 < q i₂ ∧ q i₁ ≠ q i₂ := by
    obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := hnonunif
    exact ⟨e.symm y₁, e.symm y₂, by simpa [q] using hy₁, by simpa [q] using hy₂,
      by simpa [q] using hne⟩
  have hp1 : IsProbDist (temperedProb β₁ q) := isProbDist_temperedProb β₁ hq.nonneg hq.exists_pos
  have hp2 : IsProbDist (temperedProb β₂ q) := isProbDist_temperedProb β₂ hq.nonneg hq.exists_pos
  have hlt := finiteShannonEntropy_lt_of_majorizedBy hp1 hp2
    (majorizedBy_temperedProb_of_nonneg hq hβ₁ hβ₁₂.le)
    (not_exists_perm_temperedProb hq.nonneg hq.exists_pos hnonunif_q hβ₁ hβ₁₂)
  simpa only [q, temperedProb_comp_equiv, finiteShannonEntropy_comp_equiv] using hlt

/-- **Monotonicity of power sums for $\alpha > 1$ under power tempering**: for $p \in \Delta_Y$,
$\alpha > 1$, and $0 \le \beta_1 \le \beta_2$,
$\sum_{y \in Y} p_{\beta_1}(y)^\alpha \le \sum_{y \in Y} p_{\beta_2}(y)^\alpha$. -/
theorem sum_rpow_temperedProb_mono_of_one_lt {Y : Type*} [Fintype Y]
    {p : Y → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : 1 < α)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    ∑ y : Y, temperedProb β₁ p y ^ α ≤ ∑ y : Y, temperedProb β₂ p y ^ α := by
  set e := (Fintype.equivFin Y).symm
  have hmaj := majorizedBy_temperedProb_of_nonneg (hp.comp_equiv e) hβ₁ hβ₁₂
  have hle := hmaj.sum_comp_le_of_convexOn (strictConvexOn_rpow hα).convexOn
    (temperedProb_nonneg β₂ (hp.comp_equiv e).nonneg)
  have h1 : ∑ i : Fin (Fintype.card Y), temperedProb β₁ (p ∘ e) i ^ α =
      ∑ y : Y, temperedProb β₁ p y ^ α := by
    simp_rw [temperedProb_comp_equiv]
    exact Equiv.sum_comp e (fun y ↦ temperedProb β₁ p y ^ α)
  have h2 : ∑ i : Fin (Fintype.card Y), temperedProb β₂ (p ∘ e) i ^ α =
      ∑ y : Y, temperedProb β₂ p y ^ α := by
    simp_rw [temperedProb_comp_equiv]
    exact Equiv.sum_comp e (fun y ↦ temperedProb β₂ p y ^ α)
  exact h1 ▸ h2 ▸ hle

/-- **Antitonicity of power sums for $0 < \alpha < 1$ under power tempering**: for $p \in \Delta_Y$,
$0 < \alpha < 1$, and $0 \le \beta_1 \le \beta_2$,
$\sum_{y \in Y} p_{\beta_2}(y)^\alpha \le \sum_{y \in Y} p_{\beta_1}(y)^\alpha$. -/
theorem sum_rpow_temperedProb_anti_of_pos_lt_one {Y : Type*} [Fintype Y]
    {p : Y → ℝ} (hp : IsProbDist p) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    ∑ y : Y, temperedProb β₂ p y ^ α ≤ ∑ y : Y, temperedProb β₁ p y ^ α := by
  set e := (Fintype.equivFin Y).symm
  have hmaj := majorizedBy_temperedProb_of_nonneg (hp.comp_equiv e) hβ₁ hβ₁₂
  have hle := hmaj.sum_comp_ge_of_concaveOn (Real.strictConcaveOn_rpow hα₀ hα₁).concaveOn
    (temperedProb_nonneg β₂ (hp.comp_equiv e).nonneg)
  have h1 : ∑ i : Fin (Fintype.card Y), temperedProb β₁ (p ∘ e) i ^ α =
      ∑ y : Y, temperedProb β₁ p y ^ α := by
    simp_rw [temperedProb_comp_equiv]
    exact Equiv.sum_comp e (fun y ↦ temperedProb β₁ p y ^ α)
  have h2 : ∑ i : Fin (Fintype.card Y), temperedProb β₂ (p ∘ e) i ^ α =
      ∑ y : Y, temperedProb β₂ p y ^ α := by
    simp_rw [temperedProb_comp_equiv]
    exact Equiv.sum_comp e (fun y ↦ temperedProb β₂ p y ^ α)
  exact h1 ▸ h2 ▸ hle

/-- **Monotonicity of power sums for $\alpha > 1$ under tempered softmax**: for
$z : Y \to \mathbb{R}$, $\alpha > 1$, and $0 \le \beta_1 \le \beta_2$,
$\sum_{y \in Y} \sigma_{\beta_1}(z)_y^\alpha \le \sum_{y \in Y} \sigma_{\beta_2}(z)_y^\alpha$. -/
theorem sum_rpow_temperedSoftmax_mono_of_one_lt {Y : Type*} [Fintype Y]
    (z : Y → ℝ) {α : ℝ} (hα : 1 < α)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    ∑ y : Y, temperedSoftmax β₁ z y ^ α ≤ ∑ y : Y, temperedSoftmax β₂ z y ^ α := by
  set e := (Fintype.equivFin Y).symm
  have hmaj := majorizedBy_temperedSoftmax (z ∘ e) hβ₁ hβ₁₂
  have hle := hmaj.sum_comp_le_of_convexOn (strictConvexOn_rpow hα).convexOn
    (temperedSoftmax_nonneg β₂ (z ∘ e))
  have h1 : ∑ i : Fin (Fintype.card Y), temperedSoftmax β₁ (z ∘ e) i ^ α =
      ∑ y : Y, temperedSoftmax β₁ z y ^ α := by
    simp_rw [temperedSoftmax_comp_equiv]
    exact Equiv.sum_comp e (fun y ↦ temperedSoftmax β₁ z y ^ α)
  have h2 : ∑ i : Fin (Fintype.card Y), temperedSoftmax β₂ (z ∘ e) i ^ α =
      ∑ y : Y, temperedSoftmax β₂ z y ^ α := by
    simp_rw [temperedSoftmax_comp_equiv]
    exact Equiv.sum_comp e (fun y ↦ temperedSoftmax β₂ z y ^ α)
  exact h1 ▸ h2 ▸ hle

/-- **Antitonicity of power sums for $0 < \alpha < 1$ under tempered softmax**: for
$z : Y \to \mathbb{R}$, $0 < \alpha < 1$, and $0 \le \beta_1 \le \beta_2$,
$\sum_{y \in Y} \sigma_{\beta_2}(z)_y^\alpha \le \sum_{y \in Y} \sigma_{\beta_1}(z)_y^\alpha$. -/
theorem sum_rpow_temperedSoftmax_anti_of_pos_lt_one {Y : Type*} [Fintype Y]
    (z : Y → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    ∑ y : Y, temperedSoftmax β₂ z y ^ α ≤ ∑ y : Y, temperedSoftmax β₁ z y ^ α := by
  set e := (Fintype.equivFin Y).symm
  have hmaj := majorizedBy_temperedSoftmax (z ∘ e) hβ₁ hβ₁₂
  have hle := hmaj.sum_comp_ge_of_concaveOn (Real.strictConcaveOn_rpow hα₀ hα₁).concaveOn
    (temperedSoftmax_nonneg β₂ (z ∘ e))
  have h1 : ∑ i : Fin (Fintype.card Y), temperedSoftmax β₁ (z ∘ e) i ^ α =
      ∑ y : Y, temperedSoftmax β₁ z y ^ α := by
    simp_rw [temperedSoftmax_comp_equiv]
    exact Equiv.sum_comp e (fun y ↦ temperedSoftmax β₁ z y ^ α)
  have h2 : ∑ i : Fin (Fintype.card Y), temperedSoftmax β₂ (z ∘ e) i ^ α =
      ∑ y : Y, temperedSoftmax β₂ z y ^ α := by
    simp_rw [temperedSoftmax_comp_equiv]
    exact Equiv.sum_comp e (fun y ↦ temperedSoftmax β₂ z y ^ α)
  exact h1 ▸ h2 ▸ hle

private lemma sup'_eq_decSort_zero {Y : Type*} [Fintype Y] [Nonempty Y] {n : ℕ}
    (e : Fin n ≃ Y) (hn : 0 < n) (h : Y → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty h = TauCeti.decSort (h ∘ e) ⟨0, hn⟩ := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun y _ ↦ ?_
    simpa using TauCeti.le_decSort_zero (h ∘ e) hn (e.symm y)
  · rw [TauCeti.decSort_eq_comp_sortDesc]
    exact Finset.le_sup' h (Finset.mem_univ _)

private lemma sup'_le_of_majorizedBy {Y : Type*} [Fintype Y] [Nonempty Y] {n : ℕ}
    (e : Fin n ≃ Y) {f g : Y → ℝ} (hfg : TauCeti.MajorizedBy (f ∘ e) (g ∘ e)) :
    Finset.univ.sup' Finset.univ_nonempty f ≤ Finset.univ.sup' Finset.univ_nonempty g := by
  have _ : Nonempty (Fin n) := ⟨e.symm (Classical.arbitrary Y)⟩
  have hn : 0 < n := Fin.pos (Classical.arbitrary (Fin n))
  rw [sup'_eq_decSort_zero e hn f, sup'_eq_decSort_zero e hn g]
  have h1 := TauCeti.weaklySubmajorizedBy_def.mp hfg.weaklySubmajorizedBy 1
  rwa [TauCeti.prefixSum_succ hn, TauCeti.prefixSum_succ hn,
    TauCeti.prefixSum_zero, TauCeti.prefixSum_zero, zero_add, zero_add] at h1

/-- **Monotonicity of maximum class probability under power tempering**: for $p \in \Delta_Y$ and
$0 \le \beta_1 \le \beta_2$, $\max_y p_{\beta_1}(y) \le \max_y p_{\beta_2}(y)$. -/
theorem sup'_temperedProb_mono {Y : Type*} [Fintype Y] [Nonempty Y]
    {p : Y → ℝ} (hp : IsProbDist p) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    Finset.univ.sup' Finset.univ_nonempty (temperedProb β₁ p) ≤
      Finset.univ.sup' Finset.univ_nonempty (temperedProb β₂ p) := by
  set e := (Fintype.equivFin Y).symm
  refine sup'_le_of_majorizedBy e ?_
  rw [← temperedProb_comp_equiv e β₁ p, ← temperedProb_comp_equiv e β₂ p]
  exact majorizedBy_temperedProb_of_nonneg (hp.comp_equiv e) hβ₁ hβ₁₂

/-- **Monotonicity of maximum class probability under tempered softmax**: for $z : Y \to \mathbb{R}$
and $0 \le \beta_1 \le \beta_2$, $\max_y \sigma_{\beta_1}(z)_y \le \max_y \sigma_{\beta_2}(z)_y$. -/
theorem sup'_temperedSoftmax_mono {Y : Type*} [Fintype Y] [Nonempty Y]
    (z : Y → ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    Finset.univ.sup' Finset.univ_nonempty (temperedSoftmax β₁ z) ≤
      Finset.univ.sup' Finset.univ_nonempty (temperedSoftmax β₂ z) := by
  set e := (Fintype.equivFin Y).symm
  refine sup'_le_of_majorizedBy e ?_
  rw [← temperedSoftmax_comp_equiv e β₁ z, ← temperedSoftmax_comp_equiv e β₂ z]
  exact majorizedBy_temperedSoftmax (z ∘ e) hβ₁ hβ₁₂

end TemperatureMajorization

/-! ### 4. Rényi Entropy Schur-Concavity, Temperature Monotonicity, and Escort Reference Identity -/

section RenyiAndEscort

variable {X Y : Type*}

/-- Discrete Rényi entropy $H_\alpha(p) = (1 - \alpha)^{-1} \log \sum_{y \in Y} p(y)^\alpha$ of
real order $\alpha \in (0, 1) \cup (1, \infty)$ on a finite type $Y$. -/
def discreteRenyiEntropy [Fintype Y] (α : ℝ) (p : Y → ℝ) : ℝ :=
  (1 - α)⁻¹ * Real.log (∑ y : Y, p y ^ α)

/-- Definitional unfolding of `PaperLib.InformationTheory.discreteRenyiEntropy`. -/
lemma discreteRenyiEntropy_def [Fintype Y] (α : ℝ) (p : Y → ℝ) :
    discreteRenyiEntropy α p = (1 - α)⁻¹ * Real.log (∑ y : Y, p y ^ α) := by rfl

/-- Evaluation formula for `PaperLib.InformationTheory.discreteRenyiEntropy`. -/
@[simp, grind =]
lemma discreteRenyiEntropy_apply [Fintype Y] (α : ℝ) (p : Y → ℝ) :
    discreteRenyiEntropy α p = (1 - α)⁻¹ * Real.log (∑ y : Y, p y ^ α) := by rfl

/-- Permutation invariance of `PaperLib.InformationTheory.discreteRenyiEntropy` along a
bijection. -/
theorem discreteRenyiEntropy_comp_equiv [Fintype X] [Fintype Y]
    (α : ℝ) (e : X ≃ Y) (p : Y → ℝ) :
    discreteRenyiEntropy α (p ∘ e) = discreteRenyiEntropy α p := by
  rw [discreteRenyiEntropy_def, discreteRenyiEntropy_def]
  congr 2
  exact Equiv.sum_comp e fun y ↦ p y ^ α

/-- **Strict Schur-concavity of discrete Rényi entropy**: for $\alpha \in (0, 1) \cup (1, \infty)$,
if $p, q \in \Delta(\mathrm{Fin}\,n)$ satisfy $p \prec q$ and $p$ is not a permutation of $q$, then
$H_\alpha(q) < H_\alpha(p)$. -/
theorem discreteRenyiEntropy_lt_of_majorizedBy {n : ℕ} {p q : Fin n → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : TauCeti.MajorizedBy p q)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hne : ¬ ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ) :
    discreteRenyiEntropy α q < discreteRenyiEntropy α p := by
  rw [discreteRenyiEntropy_def, discreteRenyiEntropy_def]
  have hp_pos : 0 < ∑ i : Fin n, p i ^ α := sum_rpow_pos' hp.nonneg hp.exists_pos α
  have hq_pos : 0 < ∑ i : Fin n, q i ^ α := sum_rpow_pos' hq.nonneg hq.exists_pos α
  rcases lt_trichotomy α 1 with hα_lt | rfl | hα_gt
  · have hsum_lt : ∑ i : Fin n, q i ^ α < ∑ i : Fin n, p i ^ α :=
      sum_comp_lt_of_majorizedBy_of_strictConcaveOn
        (Real.strictConcaveOn_rpow hα₀ hα_lt) hq.nonneg hpq hne
    exact mul_lt_mul_of_pos_left (Real.log_lt_log hq_pos hsum_lt)
      (inv_pos.mpr (sub_pos.mpr hα_lt))
  · exact absurd rfl hα₁
  · have hsum_lt : ∑ i : Fin n, p i ^ α < ∑ i : Fin n, q i ^ α :=
      sum_comp_lt_of_majorizedBy_of_strictConvexOn
        (strictConvexOn_rpow hα_gt) hq.nonneg hpq hne
    exact mul_lt_mul_of_neg_left (Real.log_lt_log hp_pos hsum_lt)
      (inv_lt_zero.mpr (sub_neg.mpr hα_gt))

/-- **Schur-concavity of discrete Rényi entropy**: for $\alpha \in (0, 1) \cup (1, \infty)$,
if $p, q \in \Delta(\mathrm{Fin}\,n)$ satisfy $p \prec q$, then $H_\alpha(q) \le H_\alpha(p)$. -/
theorem discreteRenyiEntropy_le_of_majorizedBy {n : ℕ} {p q : Fin n → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hpq : TauCeti.MajorizedBy p q)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    discreteRenyiEntropy α q ≤ discreteRenyiEntropy α p := by
  by_cases hperm : ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ
  · obtain ⟨σ, rfl⟩ := hperm
    rw [discreteRenyiEntropy_comp_equiv]
  · exact (discreteRenyiEntropy_lt_of_majorizedBy hp hq hpq hα₀ hα₁ hperm).le

/-- **Schur-concavity of discrete Rényi entropy on arbitrary finite types**: for
$\alpha \in (0, 1) \cup (1, \infty)$, if $p, q \in \Delta_Y$ satisfy $p \prec q$ via
`Fintype.equivFin Y`, then $H_\alpha(q) \le H_\alpha(p)$. -/
theorem discreteRenyiEntropy_le_of_majorizedBy_equiv [Fintype Y]
    {p q : Y → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hpq : TauCeti.MajorizedBy (p ∘ (Fintype.equivFin Y).symm)
      (q ∘ (Fintype.equivFin Y).symm))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    discreteRenyiEntropy α q ≤ discreteRenyiEntropy α p := by
  have hle := discreteRenyiEntropy_le_of_majorizedBy
    (hp.comp_equiv (Fintype.equivFin Y).symm) (hq.comp_equiv (Fintype.equivFin Y).symm)
    hpq hα₀ hα₁
  rwa [discreteRenyiEntropy_comp_equiv, discreteRenyiEntropy_comp_equiv] at hle

/-- **Strict Schur-concavity of discrete Rényi entropy on arbitrary finite types**: for
$\alpha \in (0, 1) \cup (1, \infty)$, if $p, q \in \Delta_Y$ satisfy $p \prec q$ via
`Fintype.equivFin Y` and $p$ is not a permutation of $q$, then $H_\alpha(q) < H_\alpha(p)$. -/
theorem discreteRenyiEntropy_lt_of_majorizedBy_equiv [Fintype Y]
    {p q : Y → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hpq : TauCeti.MajorizedBy (p ∘ (Fintype.equivFin Y).symm)
      (q ∘ (Fintype.equivFin Y).symm))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hne : ¬ ∃ σ : Equiv.Perm Y, p = q ∘ σ) :
    discreteRenyiEntropy α q < discreteRenyiEntropy α p := by
  set e := (Fintype.equivFin Y).symm
  have hne' : ¬ ∃ σ : Equiv.Perm (Fin (Fintype.card Y)), p ∘ e = (q ∘ e) ∘ σ := by
    rintro ⟨σ, hσ⟩
    refine hne ⟨e.symm.trans (σ.trans e), funext fun y ↦ ?_⟩
    simpa [e, Function.comp_apply] using congrFun hσ (e.symm y)
  have hlt := discreteRenyiEntropy_lt_of_majorizedBy
    (hp.comp_equiv e) (hq.comp_equiv e) hpq hα₀ hα₁ hne'
  rwa [discreteRenyiEntropy_comp_equiv, discreteRenyiEntropy_comp_equiv] at hlt

/-- **Temperature monotonicity of discrete Rényi entropy under power tempering**: for
$p \in \Delta_Y$, $\alpha \in (0, 1) \cup (1, \infty)$, and $0 \le \beta_1 \le \beta_2$,
$H_\alpha(p_{\beta_2}) \le H_\alpha(p_{\beta_1})$. -/
theorem discreteRenyiEntropy_temperedProb_anti [Fintype Y]
    {p : Y → ℝ} (hp : IsProbDist p) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    discreteRenyiEntropy α (temperedProb β₂ p) ≤ discreteRenyiEntropy α (temperedProb β₁ p) := by
  set e := (Fintype.equivFin Y).symm
  have hp1 := isProbDist_temperedProb β₁ (hp.comp_equiv e).nonneg (hp.comp_equiv e).exists_pos
  have hp2 := isProbDist_temperedProb β₂ (hp.comp_equiv e).nonneg (hp.comp_equiv e).exists_pos
  have hle := discreteRenyiEntropy_le_of_majorizedBy hp1 hp2
    (majorizedBy_temperedProb_of_nonneg (hp.comp_equiv e) hβ₁ hβ₁₂) hα₀ hα₁
  simpa only [temperedProb_comp_equiv, discreteRenyiEntropy_comp_equiv] using hle

/-- **Strict temperature monotonicity of discrete Rényi entropy under power tempering**: if
$p \in \Delta_Y$ is not uniform on its support, $\alpha \in (0, 1) \cup (1, \infty)$, and
$0 \le \beta_1 < \beta_2$, then $H_\alpha(p_{\beta_2}) < H_\alpha(p_{\beta_1})$. -/
theorem discreteRenyiEntropy_temperedProb_strictAnti [Fintype Y]
    {p : Y → ℝ} (hp : IsProbDist p)
    (hnonunif : ∃ y₁ y₂ : Y, 0 < p y₁ ∧ 0 < p y₂ ∧ p y₁ ≠ p y₂)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ < β₂) :
    discreteRenyiEntropy α (temperedProb β₂ p) < discreteRenyiEntropy α (temperedProb β₁ p) := by
  set e := (Fintype.equivFin Y).symm
  set q := p ∘ e
  have hq : IsProbDist q := hp.comp_equiv e
  have hnonunif_q : ∃ i₁ i₂, 0 < q i₁ ∧ 0 < q i₂ ∧ q i₁ ≠ q i₂ := by
    obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := hnonunif
    exact ⟨e.symm y₁, e.symm y₂, by simpa [q] using hy₁, by simpa [q] using hy₂,
      by simpa [q] using hne⟩
  have hp1 := isProbDist_temperedProb β₁ hq.nonneg hq.exists_pos
  have hp2 := isProbDist_temperedProb β₂ hq.nonneg hq.exists_pos
  have hlt := discreteRenyiEntropy_lt_of_majorizedBy hp1 hp2
    (majorizedBy_temperedProb_of_nonneg hq hβ₁ hβ₁₂.le) hα₀ hα₁
    (not_exists_perm_temperedProb hq.nonneg hq.exists_pos hnonunif_q hβ₁ hβ₁₂)
  simpa only [q, temperedProb_comp_equiv, discreteRenyiEntropy_comp_equiv] using hlt

/-- **Temperature monotonicity of discrete Rényi entropy under tempered softmax**: for
$z : Y \to \mathbb{R}$, $\alpha \in (0, 1) \cup (1, \infty)$, and $0 \le \beta_1 \le \beta_2$,
$H_\alpha(\sigma_{\beta_2}(z)) \le H_\alpha(\sigma_{\beta_1}(z))$. -/
theorem discreteRenyiEntropy_temperedSoftmax_anti [Fintype Y]
    (z : Y → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) :
    discreteRenyiEntropy α (temperedSoftmax β₂ z) ≤
      discreteRenyiEntropy α (temperedSoftmax β₁ z) := by
  by_cases hY : Nonempty Y
  · set e := (Fintype.equivFin Y).symm
    have hle := discreteRenyiEntropy_le_of_majorizedBy
      (isProbDist_temperedSoftmax β₁ (z ∘ e)) (isProbDist_temperedSoftmax β₂ (z ∘ e))
      (majorizedBy_temperedSoftmax (z ∘ e) hβ₁ hβ₁₂) hα₀ hα₁
    simpa only [temperedSoftmax_comp_equiv, discreteRenyiEntropy_comp_equiv] using hle
  · have hEmpty : IsEmpty Y := not_nonempty_iff.mp hY
    simp

/-- **Strict temperature monotonicity of discrete Rényi entropy under tempered softmax**: when $z$
is nonconstant on $Y$, $\alpha \in (0, 1) \cup (1, \infty)$, and $0 \le \beta_1 < \beta_2$,
$H_\alpha(\sigma_{\beta_2}(z)) < H_\alpha(\sigma_{\beta_1}(z))$. -/
theorem discreteRenyiEntropy_temperedSoftmax_strictAnti [Fintype Y]
    {z : Y → ℝ} (hz : ∃ y₁ y₂ : Y, z y₁ ≠ z y₂)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ < β₂) :
    discreteRenyiEntropy α (temperedSoftmax β₂ z) <
      discreteRenyiEntropy α (temperedSoftmax β₁ z) := by
  obtain ⟨y₁, y₂, hne⟩ := hz
  have _ : Nonempty Y := ⟨y₁⟩
  have hsoft : ∀ β : ℝ, temperedSoftmax β z = temperedProb β (softmax z) := fun β ↦ by
    rw [temperedProb_eq_temperedSoftmax_log β (softmax_pos z), temperedSoftmax_log_softmax]
  have hnonunif : ∃ a b : Y, 0 < softmax z a ∧ 0 < softmax z b ∧ softmax z a ≠ softmax z b := by
    refine ⟨y₁, y₂, softmax_pos z y₁, softmax_pos z y₂, fun heq ↦ hne ?_⟩
    have hlog := congrArg Real.log heq
    rwa [log_softmax z y₁, log_softmax z y₂, sub_left_inj] at hlog
  rw [hsoft β₁, hsoft β₂]
  exact discreteRenyiEntropy_temperedProb_strictAnti (isProbDist_softmax z)
    hnonunif hα₀ hα₁ hβ₁ hβ₁₂

/-- **Escort reference KL identity against global uniform distribution**: for every
$p \in \Delta_Y$ and $\beta \in \mathbb{R}$,
$D_{\mathrm{KL}}(p_\beta \Vert u_Y) = \log |Y| - H(p_\beta)$. -/
theorem discreteKLDiv_temperedProb_uniform [Fintype Y]
    (β : ℝ) {p : Y → ℝ} (hp : IsProbDist p) :
    discreteKLDiv (temperedProb β p) (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹) =
      Real.log (Fintype.card Y) - finiteShannonEntropy (temperedProb β p) := by
  have _ : Nonempty Y := hp.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  rw [discreteKLDiv_eq_sum, finiteShannonEntropy_def]
  have hterm : ∀ y : Y,
      temperedProb β p y * Real.log (temperedProb β p y / (Fintype.card Y : ℝ)⁻¹) =
        temperedProb β p y * Real.log (temperedProb β p y) +
          temperedProb β p y * Real.log (Fintype.card Y) := fun y ↦ by
    rcases eq_or_ne (temperedProb β p y) 0 with hy0 | hy0
    · rw [hy0]; ring
    · rw [Real.log_div hy0 (inv_pos.mpr hcard_pos).ne', Real.log_inv]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_temperedProb β hp.nonneg hp.exists_pos, one_mul]
  ring

/-- **Escort reference KL identity against support-restricted uniform distribution**: for
$p \in \Delta_Y$ with support $S = \{y \in Y \mid p(y) > 0\}$ and $\beta \ne 0$,
$D_{\mathrm{KL}}(p_\beta \Vert p_0) = \log |S| - H(p_\beta)$ where
$p_0(y) = \mathbf{1}_{y \in S} / |S|$. -/
theorem discreteKLDiv_temperedProb_supportUniform [Fintype Y] [DecidableEq Y]
    {β : ℝ} (hβ : β ≠ 0) {p : Y → ℝ} (hp : IsProbDist p) :
    let S : Finset Y := Finset.univ.filter fun y : Y ↦ 0 < p y
    let p₀ : Y → ℝ := fun y ↦ if y ∈ S then (S.card : ℝ)⁻¹ else 0
    discreteKLDiv (temperedProb β p) p₀ =
      Real.log S.card - finiteShannonEntropy (temperedProb β p) := by
  intro S p₀
  obtain ⟨y₀, hy₀⟩ := hp.exists_pos
  have hS_pos : (0 : ℝ) < S.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩)
  rw [discreteKLDiv_eq_sum, finiteShannonEntropy_def]
  have hterm : ∀ y : Y, temperedProb β p y * Real.log (temperedProb β p y / p₀ y) =
      temperedProb β p y * Real.log (temperedProb β p y) +
        temperedProb β p y * Real.log S.card := fun y ↦ by
    by_cases hyS : y ∈ S
    · have hp0_ne : p₀ y ≠ 0 := by simp [p₀, hyS, hS_pos.ne']
      rcases eq_or_ne (temperedProb β p y) 0 with hpy | hpy
      · rw [hpy]; ring
      · rw [Real.log_div hpy hp0_ne]
        simp only [p₀, hyS, ↓reduceIte, Real.log_inv]
        ring
    · have hpy0 : p y = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
          (hp.nonneg y)
      have htp0 : temperedProb β p y = 0 := by
        rw [temperedProb_apply, hpy0, Real.zero_rpow hβ, zero_div]
      rw [htp0]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_temperedProb β hp.nonneg hp.exists_pos, one_mul]
  ring

/-- **Escort cumulant identity**: for $p \in \Delta_Y$ and $\beta \ne 0$,
$\log \sum_{y \in Y} p(y)^\beta = \beta \sum_{y \in Y} p_\beta(y) \log p(y) + H(p_\beta)$. -/
theorem log_sum_rpow_eq_add_finiteShannonEntropy [Fintype Y]
    {β : ℝ} (hβ : β ≠ 0) {p : Y → ℝ} (hp : IsProbDist p) :
    Real.log (∑ y : Y, p y ^ β) =
      β * (∑ y : Y, temperedProb β p y * Real.log (p y)) +
        finiteShannonEntropy (temperedProb β p) := by
  set Z : ℝ := ∑ y : Y, p y ^ β
  have hZ : 0 < Z := sum_rpow_pos' hp.nonneg hp.exists_pos β
  rw [finiteShannonEntropy_def]
  have hterm : ∀ y : Y, temperedProb β p y * Real.log (temperedProb β p y) =
      β * (temperedProb β p y * Real.log (p y)) - Real.log Z * temperedProb β p y := fun y ↦ by
    rcases eq_or_lt_of_le (hp.nonneg y) with hy0 | hy_pos
    · have htp0 : temperedProb β p y = 0 := by
        rw [temperedProb_apply, ← hy0, Real.zero_rpow hβ, zero_div]
      rw [htp0]; ring
    · rw [temperedProb_apply, Real.log_div (Real.rpow_pos_of_pos hy_pos β).ne' hZ.ne',
        Real.log_rpow hy_pos]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_temperedProb β hp.nonneg hp.exists_pos, mul_one]
  ring

end RenyiAndEscort

/-! ### 5. Concrete Separation Witnesses -/

section Witnesses

/-- Binary witness on `Fin 2`: `![3 / 4, 1 / 4]` is non-uniform on its support, yielding strict
Shannon and Rényi entropy decrease under power tempering. -/
private theorem binary_temperedProb_strictAnti_witness :
    finiteShannonEntropy (temperedProb 2 ![(3 / 4 : ℝ), 1 / 4]) <
      finiteShannonEntropy (temperedProb 1 ![(3 / 4 : ℝ), 1 / 4]) ∧
      discreteRenyiEntropy 2 (temperedProb 2 ![(3 / 4 : ℝ), 1 / 4]) <
        discreteRenyiEntropy 2 (temperedProb 1 ![(3 / 4 : ℝ), 1 / 4]) := by
  set p : Fin 2 → ℝ := ![(3 / 4 : ℝ), 1 / 4]
  have hp : IsProbDist p := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ ?_, by simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num⟩
    fin_cases i <;> norm_num [p]
  have hnonunif : ∃ i₁ i₂ : Fin 2, 0 < p i₁ ∧ 0 < p i₂ ∧ p i₁ ≠ p i₂ :=
    ⟨0, 1, by simp [p], by simp [p], by simp [p]; norm_num⟩
  exact ⟨finiteShannonEntropy_temperedProb_strictAnti hp hnonunif zero_le_one (by norm_num),
    discreteRenyiEntropy_temperedProb_strictAnti hp hnonunif (by norm_num) (by norm_num)
      zero_le_one (by norm_num)⟩

/-- Ternary majorization chain witness on `Fin 3`: for $p = (1 / 2, 1 / 3, 1 / 6)$,
`temperedProb 1 p ≺ temperedProb 2 p` with strictly smaller Shannon entropy at $\beta = 2$. -/
private theorem ternary_temperedProb_majorizedBy_witness :
    TauCeti.MajorizedBy (temperedProb 1 ![(1 / 2 : ℝ), 1 / 3, 1 / 6])
      (temperedProb 2 ![(1 / 2 : ℝ), 1 / 3, 1 / 6]) ∧
      finiteShannonEntropy (temperedProb 2 ![(1 / 2 : ℝ), 1 / 3, 1 / 6]) <
        finiteShannonEntropy (temperedProb 1 ![(1 / 2 : ℝ), 1 / 3, 1 / 6]) := by
  set p : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 3, 1 / 6]
  have hp : IsProbDist p := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun i ↦ ?_, by simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num⟩
    fin_cases i <;> norm_num [p]
  have hnonunif : ∃ i₁ i₂ : Fin 3, 0 < p i₁ ∧ 0 < p i₂ ∧ p i₁ ≠ p i₂ :=
    ⟨0, 1, by simp [p], by simp [p], by simp [p]⟩
  exact ⟨majorizedBy_temperedProb hp.nonneg hp.exists_pos zero_lt_one (by norm_num),
    finiteShannonEntropy_temperedProb_strictAnti hp hnonunif zero_le_one (by norm_num)⟩

/-- Ternary majorization incomparability witness on `Fin 3`: `![3 / 5, 1 / 5, 1 / 5]` and
`![1 / 2, 1 / 2, 0]` are probability distributions on `Fin 3` with neither majorizing the
other. -/
private theorem ternary_incomparable_witness :
    IsProbDist ![(3 / 5 : ℝ), 1 / 5, 1 / 5] ∧
      IsProbDist ![(1 / 2 : ℝ), 1 / 2, 0] ∧
      ¬ TauCeti.MajorizedBy ![(3 / 5 : ℝ), 1 / 5, 1 / 5] ![(1 / 2 : ℝ), 1 / 2, 0] ∧
      ¬ TauCeti.MajorizedBy ![(1 / 2 : ℝ), 1 / 2, 0] ![(3 / 5 : ℝ), 1 / 5, 1 / 5] := by
  set q : Fin 3 → ℝ := ![(3 / 5 : ℝ), 1 / 5, 1 / 5]
  set r : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 2, 0]
  have hq : IsProbDist q := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun i ↦ ?_, by simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num⟩
    fin_cases i <;> norm_num [q]
  have hr : IsProbDist r := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun i ↦ ?_, by simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num⟩
    fin_cases i <;> norm_num [r]
  have hq_anti : Antitone q := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [q]
  have hr_anti : Antitone r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [r]
  refine ⟨hq, hr, fun hqr ↦ ?_, fun hrq ↦ ?_⟩
  · have h1 := TauCeti.weaklySubmajorizedBy_def.mp hqr.weaklySubmajorizedBy 1
    rw [TauCeti.decSort_eq_self_of_antitone hq_anti, TauCeti.decSort_eq_self_of_antitone hr_anti,
      TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_succ (by decide),
      TauCeti.prefixSum_zero, TauCeti.prefixSum_zero] at h1
    simp [q, r] at h1
    linarith
  · have h2 := TauCeti.weaklySubmajorizedBy_def.mp hrq.weaklySubmajorizedBy 2
    rw [TauCeti.decSort_eq_self_of_antitone hr_anti, TauCeti.decSort_eq_self_of_antitone hq_anti,
      TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_succ (by decide),
      TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_succ (by decide),
      TauCeti.prefixSum_zero, TauCeti.prefixSum_zero] at h2
    simp [q, r] at h2
    linarith

end Witnesses

end PaperLib.InformationTheory

end
end
