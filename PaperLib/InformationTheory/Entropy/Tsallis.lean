/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.ParametricEntropy.DegreeAlphaEntropy
public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Shannon Entropy, Markov Entropy Rate, Tsallis Entropy, and Submodular Composition

Natural-base discrete Shannon entropy on finite real distributions (`ProbabilityTheory.IsProbDist`),
stationary Markov entropy rate, Tsallis entropy $H_q(\nu)$ of arbitrary real order
$q \in \mathbb{R}$, continuity at the Shannon limit $q = 1$, bridge to the bit-normalized
Havrda–Charvát–Daróczy entropy of degree $\alpha$, strict convexity/concavity and sharp uniform
extremal characterizations across all order regimes, and Bach's submodularity/supermodularity rule
for concave/convex compositions with nonnegative modular set functions.

## Main declarations

- `finiteShannonEntropy`,
  `ProbabilityTheory.IsProbDist.finiteShannonEntropy_eq_pmfShannonEntropyReal`,
  `finiteShannonEntropy_nonneg`, `finiteShannonEntropy_le_log_card`,
  `finiteShannonEntropy_eq_log_card_iff`.
- `markovEntropyRate`, `markovEntropyRate_nonneg`, `markovEntropyRate_stationaryProj`,
  `markovEntropyRate_le_finiteShannonEntropy`.
- `tsallisEntropy`, `tsallisEntropy_one`, `tsallisEntropy_of_ne_one`, `tsallisEntropy_zero`,
  `tsallisEntropy_comp_equiv`, `one_sub_mul_tsallisEntropy`, `sub_one_mul_tsallisEntropy_two_sub`,
  `tendsto_tsallisEntropy_one`, `tendsto_powerSum_sub_one_div_sub_one`,
  `tsallisEntropy_eq_mul_degreeAlphaEntropy`.
- `strictConvexOn_tsallisEntropy_of_neg`, `strictConcaveOn_tsallisEntropy_of_pos_lt_one`,
  `strictConcaveOn_tsallisEntropy_of_one_lt`, `card_rpow_one_sub_le_sum_rpow`,
  `sum_rpow_eq_card_rpow_one_sub_iff`, `le_tsallisEntropy_of_neg`,
  `tsallisEntropy_eq_uniform_of_neg_iff`, `tsallisEntropy_nonneg`,
  `tsallisEntropy_le_uniform_of_lt_one`, `tsallisEntropy_eq_uniform_of_lt_one_iff`,
  `tsallisEntropy_le_uniform_of_one_lt`, `tsallisEntropy_eq_uniform_of_one_lt_iff`.
- `isSubmodular_comp_sum_of_concaveOn`, `isSubmodular_neg_comp_sum_of_convexOn`,
  `comp_sum_le_union_add_inter_of_convexOn`.

## References

* Wuchen Li, Hansol Park, *Mean field Kuramoto models on graphs*, arXiv:2203.00142 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset ProbabilityTheory Set

namespace InformationTheory

open PaperLib.InformationTheory

/-! ### 1. Finite-distribution Shannon entropy, Markov entropy rate, and Tsallis entropy -/

section Definitions

variable {X Y : Type*}

/-- Natural-base discrete Shannon entropy $H(\nu) = -\sum_{x \in X} \nu(x) \log \nu(x)$ of a
real-valued vector $\nu : X \to \mathbb{R}$ on a finite type $X$ (with $0 \log 0 = 0$). -/
def finiteShannonEntropy [Fintype X] (ν : X → ℝ) : ℝ := -∑ x : X, ν x * Real.log (ν x)

/-- Definitional unfolding of `InformationTheory.finiteShannonEntropy`. -/
lemma finiteShannonEntropy_def [Fintype X] (ν : X → ℝ) :
    finiteShannonEntropy ν = -∑ x : X, ν x * Real.log (ν x) := rfl

/-- Expression of `InformationTheory.finiteShannonEntropy` as a sum of `Real.negMulLog`. -/
lemma finiteShannonEntropy_eq_sum_negMulLog [Fintype X] (ν : X → ℝ) :
    finiteShannonEntropy ν = ∑ x : X, Real.negMulLog (ν x) := by
  rw [finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]; ring

@[simp, grind =] lemma finiteShannonEntropy_zero [Fintype X] :
    finiteShannonEntropy (0 : X → ℝ) = 0 := by simp [finiteShannonEntropy_def]

@[simp, grind =] lemma finiteShannonEntropy_pi_single [Fintype X] [DecidableEq X] (a : X) :
    finiteShannonEntropy (Pi.single a (1 : ℝ)) = 0 := by
  rw [finiteShannonEntropy_def, neg_eq_zero]
  exact Finset.sum_eq_zero fun x _ ↦ by by_cases h : x = a <;> simp [h]

/-- Permutation invariance of `InformationTheory.finiteShannonEntropy` along a bijection. -/
theorem finiteShannonEntropy_comp_equiv [Fintype X] [Fintype Y] (e : X ≃ Y) (ν : Y → ℝ) :
    finiteShannonEntropy (ν ∘ e) = finiteShannonEntropy ν := by
  rw [finiteShannonEntropy_def, finiteShannonEntropy_def]
  exact congrArg Neg.neg (Equiv.sum_comp e fun y ↦ ν y * Real.log (ν y))

/-- Bridge between `InformationTheory.finiteShannonEntropy` and
`InformationTheory.pmfShannonEntropyReal` for a finite probability distribution. -/
theorem _root_.ProbabilityTheory.IsProbDist.finiteShannonEntropy_eq_pmfShannonEntropyReal
    [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    finiteShannonEntropy ν = pmfShannonEntropyReal hν.toPMF := by
  rw [finiteShannonEntropy_eq_sum_negMulLog, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hν.toReal_toPMF_apply x]

/-- Bridge between `InformationTheory.finiteShannonEntropy` on `p.toProbDist` and
`InformationTheory.pmfShannonEntropyReal p`. -/
@[simp, grind =] theorem _root_.PMF.finiteShannonEntropy_toProbDist [Fintype X] (p : PMF X) :
    finiteShannonEntropy p.toProbDist = pmfShannonEntropyReal p := by
  rw [finiteShannonEntropy_eq_sum_negMulLog, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [PMF.toProbDist_apply]

/-- Entropy rate $H(\pi, Q) = -\sum_{x, y \in X} \pi(x) Q(x, y) \log Q(x, y)$ of a transition
matrix $Q$ weighted by a distribution $\pi$ on a finite state space $X$. -/
def markovEntropyRate [Fintype X] (π : X → ℝ) (Q : Matrix X X ℝ) : ℝ :=
  -∑ x : X, ∑ y : X, π x * Q x y * Real.log (Q x y)

/-- Definitional unfolding of `InformationTheory.markovEntropyRate`. -/
lemma markovEntropyRate_def [Fintype X] (π : X → ℝ) (Q : Matrix X X ℝ) :
    markovEntropyRate π Q = -∑ x : X, ∑ y : X, π x * Q x y * Real.log (Q x y) := rfl

/-- The Markov entropy rate is the $\pi$-weighted average of the row Shannon entropies. -/
theorem markovEntropyRate_eq_sum_finiteShannonEntropy [Fintype X] (π : X → ℝ) (Q : Matrix X X ℝ) :
    markovEntropyRate π Q = ∑ x : X, π x * finiteShannonEntropy (Q x) := by
  rw [markovEntropyRate_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [finiteShannonEntropy_def, mul_neg, Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun y _ ↦ by ring)

@[simp, grind =] lemma markovEntropyRate_zero_left [Fintype X] (Q : Matrix X X ℝ) :
    markovEntropyRate (0 : X → ℝ) Q = 0 := by simp [markovEntropyRate_def]

@[simp, grind =] lemma markovEntropyRate_zero_right [Fintype X] (π : X → ℝ) :
    markovEntropyRate π (0 : Matrix X X ℝ) = 0 := by simp [markovEntropyRate_def]

@[simp, grind =] lemma markovEntropyRate_one [Fintype X] [DecidableEq X] (π : X → ℝ) :
    markovEntropyRate π (1 : Matrix X X ℝ) = 0 := by
  rw [markovEntropyRate_def, neg_eq_zero]
  exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
    by_cases h : x = y <;> simp [Matrix.one_apply, h]

/-- Tsallis entropy of real order $q \in \mathbb{R}$ on a finite type $X$:
$H_q(\nu) = (1 - \sum_{x \in X} \nu(x)^q) / (q - 1)$ for $q \ne 1$, and
$H_1(\nu) = H(\nu)$ at the Shannon limit $q = 1$. -/
def tsallisEntropy [Fintype X] (q : ℝ) (ν : X → ℝ) : ℝ :=
  if q = 1 then finiteShannonEntropy ν else (1 - ∑ x : X, (ν x) ^ q) / (q - 1)

/-- Definitional unfolding of `InformationTheory.tsallisEntropy`. -/
lemma tsallisEntropy_def [Fintype X] (q : ℝ) (ν : X → ℝ) :
    tsallisEntropy q ν =
      if q = 1 then finiteShannonEntropy ν else (1 - ∑ x : X, (ν x) ^ q) / (q - 1) := rfl

@[simp, grind =] lemma tsallisEntropy_one [Fintype X] (ν : X → ℝ) :
    tsallisEntropy 1 ν = finiteShannonEntropy ν := by simp [tsallisEntropy_def]

/-- Evaluation of `InformationTheory.tsallisEntropy` for order $q \ne 1$. -/
@[simp, grind =] lemma tsallisEntropy_of_ne_one [Fintype X] {q : ℝ} (hq : q ≠ 1) (ν : X → ℝ) :
    tsallisEntropy q ν = (1 - ∑ x : X, (ν x) ^ q) / (q - 1) := by simp [tsallisEntropy_def, hq]

/-- Order-zero Tsallis entropy equals $|X| - 1$ (under Mathlib's `0 ^ (0 : ℝ) = 1` convention,
matching the standard full-support value when $\nu(x) > 0$ for all $x \in X$). -/
@[grind =] theorem tsallisEntropy_zero [Fintype X] (ν : X → ℝ) :
    tsallisEntropy 0 ν = (Fintype.card X : ℝ) - 1 := by
  rw [tsallisEntropy_of_ne_one zero_ne_one]
  simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring

/-- For any positive order $q > 0$, a Dirac point-mass vector has zero Tsallis entropy. -/
@[simp, grind =] theorem tsallisEntropy_pi_single [Fintype X] [DecidableEq X] {q : ℝ}
    (hq : 0 < q) (a : X) : tsallisEntropy q (Pi.single a (1 : ℝ)) = 0 := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [tsallisEntropy_of_ne_one hq1]
    have hsum : ∑ x : X, ((Pi.single a (1 : ℝ) : X → ℝ) x) ^ q = 1 := by
      rw [Fintype.sum_eq_single a fun x hx ↦ by simp [hx, Real.zero_rpow hq.ne']]; simp
    rw [hsum, sub_self, zero_div]

/-- Permutation invariance of `InformationTheory.tsallisEntropy` along a bijection. -/
theorem tsallisEntropy_comp_equiv [Fintype X] [Fintype Y] (q : ℝ) (e : X ≃ Y) (ν : Y → ℝ) :
    tsallisEntropy q (ν ∘ e) = tsallisEntropy q ν := by
  by_cases hq1 : q = 1
  · subst hq1; simp [finiteShannonEntropy_comp_equiv]
  · rw [tsallisEntropy_of_ne_one hq1, tsallisEntropy_of_ne_one hq1]
    congr 2; exact Equiv.sum_comp e fun y ↦ (ν y) ^ q

/-- Value of `InformationTheory.tsallisEntropy` at the uniform distribution on a nonempty finite
type $X$ for order $q \ne 1$. -/
theorem tsallisEntropy_uniform [Fintype X] [Nonempty X] {q : ℝ} (hq : q ≠ 1) :
    tsallisEntropy q (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      (1 - (Fintype.card X : ℝ) ^ (1 - q)) / (q - 1) := by
  rw [tsallisEntropy_of_ne_one hq]
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ _ : X, ((Fintype.card X : ℝ)⁻¹) ^ q = (Fintype.card X : ℝ) ^ (1 - q) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.inv_rpow hcard.le,
      ← Real.rpow_neg hcard.le, show (1 : ℝ) - q = 1 + (-q) by ring, Real.rpow_add hcard,
      Real.rpow_one]
  rw [hsum]

end Definitions

/-! ### 2. Shannon bounds, Markov entropy rate, continuity at $q = 1$, and degree-$\alpha$ bridge -/

section BasicProperties

variable {X : Type*}

/-- Natural-base Shannon entropy of a finite probability distribution is nonnegative. -/
theorem finiteShannonEntropy_nonneg [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    0 ≤ finiteShannonEntropy ν := by
  rw [hν.finiteShannonEntropy_eq_pmfShannonEntropyReal]; exact pmfShannonEntropyReal_nonneg hν.toPMF

/-- Natural-base Shannon entropy of a finite probability distribution is at most $\log |X|$. -/
theorem finiteShannonEntropy_le_log_card [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    finiteShannonEntropy ν ≤ Real.log (Fintype.card X) := by
  rw [hν.finiteShannonEntropy_eq_pmfShannonEntropyReal]
  exact pmfShannonEntropyReal_le_log_card hν.toPMF

/-- Natural-base Shannon entropy of a finite probability distribution attains $\log |X|$ if and only
if $\nu$ is the uniform distribution on $X$. -/
theorem finiteShannonEntropy_eq_log_card_iff [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    finiteShannonEntropy ν = Real.log (Fintype.card X) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hν.nonempty
  rw [hν.finiteShannonEntropy_eq_pmfShannonEntropyReal, pmfShannonEntropyReal_eq_log_card_iff,
    PMF.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [hν.toPMF_apply, PMF.uniformFintype_apply]
  exact ⟨fun h ↦ by
      have h' := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_ofReal (hν.nonneg x), ENNReal.toReal_inv, ENNReal.toReal_natCast] at h',
    fun h ↦ by
      rw [h, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
        ENNReal.ofReal_natCast]⟩

/-- The Markov entropy rate of a row-stochastic matrix weighted by a probability distribution is
nonnegative. -/
theorem markovEntropyRate_nonneg [Fintype X] {π : X → ℝ} {Q : Matrix X X ℝ}
    (hπ : IsProbDist π) (hQ : IsStochasticMatrix Q) : 0 ≤ markovEntropyRate π Q := by
  rw [markovEntropyRate_eq_sum_finiteShannonEntropy]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x)
    (finiteShannonEntropy_nonneg (isProbDist_iff.mpr ⟨hQ.nonneg x, hQ.row_sum x⟩))

/-- Markov entropy rate against a rank-one matrix `stationaryProj ν` scales `finiteShannonEntropy ν`
by $\sum_x \pi(x)$. -/
theorem markovEntropyRate_stationaryProj_right [Fintype X] (π ν : X → ℝ) :
    markovEntropyRate π (stationaryProj ν) = (∑ x : X, π x) * finiteShannonEntropy ν := by
  rw [markovEntropyRate_eq_sum_finiteShannonEntropy, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- For a probability distribution $\pi$, the Markov entropy rate of the stationary projection
`stationaryProj π` equals `finiteShannonEntropy π`. -/
theorem markovEntropyRate_stationaryProj [Fintype X] {π : X → ℝ} (hπ : IsProbDist π) :
    markovEntropyRate π (stationaryProj π) = finiteShannonEntropy π := by
  rw [markovEntropyRate_stationaryProj_right, hπ.sum_eq_one, one_mul]

/-- The entropy rate of a $\pi$-stationary stochastic matrix is bounded above by the Shannon entropy
of its stationary distribution $\pi$. -/
theorem markovEntropyRate_le_finiteShannonEntropy [Fintype X] {π : X → ℝ} {Q : Matrix X X ℝ}
    (hπ : IsProbDist π) (hQ : IsStochasticMatrix Q) (hstat : IsStationaryMeasure Q π) :
    markovEntropyRate π Q ≤ finiteShannonEntropy π := by
  have hinv : ∀ y : X, ∑ x : X, π x * Q x y = π y := fun y ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun ((isStationaryMeasure_iff Q π).mp hstat) y
  rw [markovEntropyRate_eq_sum_finiteShannonEntropy, finiteShannonEntropy_eq_sum_negMulLog]
  simp_rw [finiteShannonEntropy_eq_sum_negMulLog, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hle := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := π) (p := fun x ↦ Q x y)
    (fun x _ ↦ hπ.nonneg x) hπ.sum_eq_one (fun x _ ↦ hQ.nonneg x y)
  simpa [smul_eq_mul, hinv y] using hle

/-- The entropy rate of a $\pi$-stationary stochastic matrix is at most $\log |X|$. -/
theorem markovEntropyRate_le_log_card [Fintype X] {π : X → ℝ} {Q : Matrix X X ℝ}
    (hπ : IsProbDist π) (hQ : IsStochasticMatrix Q) (hstat : IsStationaryMeasure Q π) :
    markovEntropyRate π Q ≤ Real.log (Fintype.card X) :=
  (markovEntropyRate_le_finiteShannonEntropy hπ hQ hstat).trans
    (finiteShannonEntropy_le_log_card hπ)

/-- Power-sum identity $(1 - q) H_q(\nu) = \sum_{x \in X} \nu(x)^q - 1$ for $q \ne 1$. -/
theorem one_sub_mul_tsallisEntropy [Fintype X] {q : ℝ} (hq : q ≠ 1) (ν : X → ℝ) :
    (1 - q) * tsallisEntropy q ν = (∑ x : X, (ν x) ^ q) - 1 := by
  rw [tsallisEntropy_of_ne_one hq, show 1 - q = -(q - 1) by ring, neg_mul,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hq)]; ring

/-- Power-sum identity $(q - 1) H_q(\nu) = 1 - \sum_{x \in X} \nu(x)^q$ for $q \ne 1$. -/
theorem mul_tsallisEntropy_of_ne_one [Fintype X] {q : ℝ} (hq : q ≠ 1) (ν : X → ℝ) :
    (q - 1) * tsallisEntropy q ν = 1 - ∑ x : X, (ν x) ^ q := by
  rw [tsallisEntropy_of_ne_one hq]; exact mul_div_cancel₀ _ (sub_ne_zero.mpr hq)

/-- Power-sum identity $(p - 1) H_{2 - p}(\nu) = \sum_{x \in X} \nu(x)^{2 - p} - 1$ for
$p \ne 1$. -/
theorem sub_one_mul_tsallisEntropy_two_sub [Fintype X] {p : ℝ} (hp : p ≠ 1) (ν : X → ℝ) :
    (p - 1) * tsallisEntropy (2 - p) ν = (∑ x : X, (ν x) ^ (2 - p)) - 1 := by
  simpa [show (1 : ℝ) - (2 - p) = p - 1 by ring] using
    one_sub_mul_tsallisEntropy (show 2 - p ≠ 1 from fun h ↦ hp (by linarith)) ν

/-- Explicit formula $H_{2 - p}(\nu) = (\sum_{x \in X} \nu(x)^{2 - p} - 1) / (p - 1)$ for
$p \ne 1$. -/
theorem tsallisEntropy_two_sub_eq [Fintype X] {p : ℝ} (hp : p ≠ 1) (ν : X → ℝ) :
    tsallisEntropy (2 - p) ν = ((∑ x : X, (ν x) ^ (2 - p)) - 1) / (p - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hp), mul_comm]; exact sub_one_mul_tsallisEntropy_two_sub hp ν

private lemma hasDerivAt_rpow_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun q : ℝ ↦ a ^ q) (a * Real.log a) 1 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp only [zero_mul]
    refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with q hq; exact Real.zero_rpow (ne_of_gt hq)
  · simpa [Real.rpow_one] using (Real.hasStrictDerivAt_const_rpow hpos 1).hasDerivAt

/-- **Continuity of Tsallis entropy at the Shannon limit**: for every finite probability
distribution $\nu$, $\lim_{q \to 1} H_q(\nu) = H(\nu)$. -/
theorem tendsto_tsallisEntropy_one [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun q : ℝ ↦ tsallisEntropy q ν) (𝓝 1) (𝓝 (finiteShannonEntropy ν)) := by
  have hderiv : HasDerivAt (fun q : ℝ ↦ ∑ x : X, (ν x) ^ q) (∑ x : X, ν x * Real.log (ν x)) 1 :=
    HasDerivAt.fun_sum fun x _ ↦ hasDerivAt_rpow_one_of_nonneg (hν.nonneg x)
  have hval : ∑ x : X, (ν x) ^ (1 : ℝ) = 1 := by simp only [Real.rpow_one]; exact hν.sum_eq_one
  have hwithin : ContinuousWithinAt (fun q : ℝ ↦ tsallisEntropy q ν) {1}ᶜ 1 := by
    rw [ContinuousWithinAt, tsallisEntropy_one, finiteShannonEntropy_def]
    refine hderiv.tendsto_slope.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [tsallisEntropy_of_ne_one hq, slope_def_field, hval]; ring
  simpa [ContinuousAt, tsallisEntropy_one] using continuousWithinAt_compl_self.mp hwithin

/-- For every finite probability distribution $\nu$, $q \mapsto H_q(\nu)$ is continuous at
$q = 1$. -/
theorem continuousAt_tsallisEntropy_one [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    ContinuousAt (fun q : ℝ ↦ tsallisEntropy q ν) 1 := by
  rw [ContinuousAt, tsallisEntropy_one]; exact tendsto_tsallisEntropy_one hν

/-- Normalized power-sum limit as $p \downarrow 1$: for every finite probability distribution $\nu$,
$(\sum_{x \in X} \nu(x)^{2 - p} - 1) / (p - 1) \to H(\nu)$ as $p \to 1^+$. -/
theorem tendsto_powerSum_sub_one_div_sub_one [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun p : ℝ ↦ ((∑ x : X, (ν x) ^ (2 - p)) - 1) / (p - 1))
      (𝓝[>] 1) (𝓝 (finiteShannonEntropy ν)) := by
  have hmap : Tendsto (fun p : ℝ ↦ (2 : ℝ) - p) (𝓝[>] 1) (𝓝 1) := by
    have hlim : Tendsto (fun p : ℝ ↦ (2 : ℝ) - p) (𝓝 (1 : ℝ)) (𝓝 ((2 : ℝ) - 1)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at hlim; exact hlim.mono_left nhdsWithin_le_nhds
  refine ((tendsto_tsallisEntropy_one hν).comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp; exact tsallisEntropy_two_sub_eq (ne_of_gt hp) ν

/-- Normalization bridge from `PaperLib.InformationTheory.degreeAlphaEntropy` to
`InformationTheory.tsallisEntropy` for $q \ne 1$. -/
theorem tsallisEntropy_eq_mul_degreeAlphaEntropy {q : ℝ} (hq : q ≠ 1) (n : ℕ) (ν : Fin n → ℝ) :
    tsallisEntropy q ν = (((2 : ℝ) ^ (1 - q) - 1) / (1 - q)) * degreeAlphaEntropy q n ν := by
  rw [tsallisEntropy_of_ne_one hq, degreeAlphaEntropy_of_ne_one hq]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have h2q := two_rpow_one_sub_sub_one_ne_zero hq; have hq1 := sub_ne_zero.mpr hq
  field_simp [h1q, h2q, hq1]; ring

/-- Normalization bridge from `InformationTheory.tsallisEntropy` to
`PaperLib.InformationTheory.degreeAlphaEntropy` for $q \ne 1$. -/
theorem degreeAlphaEntropy_eq_mul_tsallisEntropy {q : ℝ} (hq : q ≠ 1) (n : ℕ) (ν : Fin n → ℝ) :
    degreeAlphaEntropy q n ν = ((1 - q) / ((2 : ℝ) ^ (1 - q) - 1)) * tsallisEntropy q ν := by
  rw [tsallisEntropy_eq_mul_degreeAlphaEntropy hq]
  have h1q := sub_ne_zero.mpr hq.symm; have h2q := two_rpow_one_sub_sub_one_ne_zero hq
  field_simp [h1q, h2q]

/-- At the Shannon limit $q = 1$, bit-normalized `degreeAlphaEntropy 1 n ν` equals
$(\log 2)^{-1} H_1(\nu)$. -/
theorem degreeAlphaEntropy_one_eq_inv_log_two_mul_tsallisEntropy (n : ℕ) (ν : Fin n → ℝ) :
    degreeAlphaEntropy 1 n ν = (Real.log 2)⁻¹ * tsallisEntropy 1 ν := by
  rw [degreeAlphaEntropy_one, tsallisEntropy_one, finiteShannonEntropy_def]; ring

end BasicProperties

/-! ### 3. Convexity, concavity, sharp uniform bounds, and Bach's submodularity rule -/

section ExtremalAndSubmodularity

variable {X : Type*}

/-- For every negative exponent $q < 0$, the power function $x \mapsto x^q$ is strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_rpow_Ioi_of_neg {q : ℝ} (hq : q < 0) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi (0 : ℝ))
    (fun x hx ↦ (Real.continuousAt_rpow_const x q (Or.inl (ne_of_gt hx))).continuousWithinAt)
    fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  have hderiv_eq : deriv (fun t : ℝ ↦ t ^ q) =ᶠ[𝓝 x] fun t : ℝ ↦ q * t ^ (q - 1) := by
    filter_upwards [Ioi_mem_nhds hx_pos] with t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ q * t ^ (q - 1)) (q * ((q - 1) * x ^ (q - 1 - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).const_mul q
  have hiter : deriv^[2] (fun t : ℝ ↦ t ^ q) x = q * ((q - 1) * x ^ (q - 1 - 1)) := by
    change deriv (deriv fun t : ℝ ↦ t ^ q) x = _; rw [hderiv_eq.deriv_eq, hd2.deriv]
  rw [hiter]
  have hqq : 0 < q * (q - 1) := mul_pos_of_neg_of_neg hq (by linarith)
  have hpow : 0 < x ^ (q - 1 - 1) := Real.rpow_pos_of_pos hx_pos _
  nlinarith

private lemma strictConvexOn_sum_comp [Fintype X] {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) :
    StrictConvexOn ℝ {ν : X → ℝ | ∀ x, ν x ∈ s} (fun ν ↦ ∑ x : X, f (ν x)) := by
  refine ⟨fun u hu v hv a b ha hb hab x ↦ hf.1 (hu x) (hv x) ha hb hab,
    fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, u x₀ ≠ v x₀ := by by_contra! h; exact huv (funext h)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · simpa [smul_eq_mul] using hf.convexOn.2 (hu x) (hv x) ha.le hb.le hab
  · simpa [smul_eq_mul] using hf.2 (hu x₀) (hv x₀) hx₀ ha hb hab

private lemma strictConcaveOn_sum_comp [Fintype X] {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ s f) :
    StrictConcaveOn ℝ {ν : X → ℝ | ∀ x, ν x ∈ s} (fun ν ↦ ∑ x : X, f (ν x)) := by
  refine ⟨fun u hu v hv a b ha hb hab x ↦ hf.1 (hu x) (hv x) ha hb hab,
    fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, u x₀ ≠ v x₀ := by by_contra! h; exact huv (funext h)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · simpa [smul_eq_mul] using hf.concaveOn.2 (hu x) (hv x) ha.le hb.le hab
  · simpa [smul_eq_mul] using hf.2 (hu x₀) (hv x₀) hx₀ ha hb hab

/-- For every negative order $q < 0$, Tsallis entropy $H_q$ is strictly convex on the positive
orthant $\{\nu : X \to \mathbb{R} \mid \forall x, 0 < \nu(x)\}$. -/
theorem strictConvexOn_tsallisEntropy_of_neg [Fintype X] {q : ℝ} (hq : q < 0) :
    StrictConvexOn ℝ {ν : X → ℝ | ∀ x, 0 < ν x} (tsallisEntropy q) := by
  have hsum := strictConvexOn_sum_comp (X := X) (strictConvexOn_rpow_Ioi_of_neg hq)
  refine ⟨hsum.1, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hlt := hsum.2 hu hv huv ha hb hab; have hne : q ≠ 1 := by linarith
  refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ 1 - q by linarith)
  rw [one_sub_mul_tsallisEntropy hne, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc,
    mul_comm (1 - q) a, mul_assoc, one_sub_mul_tsallisEntropy hne, ← mul_assoc,
    mul_comm (1 - q) b, mul_assoc, one_sub_mul_tsallisEntropy hne]
  simp only [smul_eq_mul] at hlt
  linarith [show a * ((∑ x : X, (u x) ^ q) - 1) + b * ((∑ x : X, (v x) ^ q) - 1) =
    a * (∑ x : X, (u x) ^ q) + b * (∑ x : X, (v x) ^ q) - (a + b) by ring, hab]

/-- For every order $q \in (0, 1)$, Tsallis entropy $H_q$ is strictly concave on the nonnegative
orthant $\{\nu : X \to \mathbb{R} \mid \forall x, 0 \le \nu(x)\}$. -/
theorem strictConcaveOn_tsallisEntropy_of_pos_lt_one [Fintype X] {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    StrictConcaveOn ℝ {ν : X → ℝ | ∀ x, 0 ≤ ν x} (tsallisEntropy q) := by
  have hsum := strictConcaveOn_sum_comp (X := X) (Real.strictConcaveOn_rpow hq0 hq1)
  refine ⟨hsum.1, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hlt := hsum.2 hu hv huv ha hb hab
  refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ 1 - q by linarith)
  rw [one_sub_mul_tsallisEntropy hq1.ne, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc,
    mul_comm (1 - q) a, mul_assoc, one_sub_mul_tsallisEntropy hq1.ne, ← mul_assoc,
    mul_comm (1 - q) b, mul_assoc, one_sub_mul_tsallisEntropy hq1.ne]
  simp only [smul_eq_mul] at hlt
  linarith [show a * ((∑ x : X, (u x) ^ q) - 1) + b * ((∑ x : X, (v x) ^ q) - 1) =
    a * (∑ x : X, (u x) ^ q) + b * (∑ x : X, (v x) ^ q) - (a + b) by ring, hab]

/-- For every order $q > 1$, Tsallis entropy $H_q$ is strictly concave on the nonnegative orthant
$\{\nu : X \to \mathbb{R} \mid \forall x, 0 \le \nu(x)\}$. -/
theorem strictConcaveOn_tsallisEntropy_of_one_lt [Fintype X] {q : ℝ} (hq : 1 < q) :
    StrictConcaveOn ℝ {ν : X → ℝ | ∀ x, 0 ≤ ν x} (tsallisEntropy q) := by
  have hsum := strictConvexOn_sum_comp (X := X) (strictConvexOn_rpow hq)
  refine ⟨hsum.1, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hlt := hsum.2 hu hv huv ha hb hab
  refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ q - 1 by linarith)
  rw [mul_tsallisEntropy_of_ne_one hq.ne', smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc,
    mul_comm (q - 1) a, mul_assoc, mul_tsallisEntropy_of_ne_one hq.ne', ← mul_assoc,
    mul_comm (q - 1) b, mul_assoc, mul_tsallisEntropy_of_ne_one hq.ne']
  simp only [smul_eq_mul] at hlt
  linarith [show a * (1 - ∑ x : X, (u x) ^ q) + b * (1 - ∑ x : X, (v x) ^ q) =
    (a + b) - (a * (∑ x : X, (u x) ^ q) + b * (∑ x : X, (v x) ^ q)) by ring, hab]

/-- Natural-base Shannon entropy `finiteShannonEntropy` is strictly concave on the nonnegative
orthant $\{\nu : X \to \mathbb{R} \mid \forall x, 0 \le \nu(x)\}$. -/
theorem strictConcaveOn_finiteShannonEntropy [Fintype X] :
    StrictConcaveOn ℝ {ν : X → ℝ | ∀ x, 0 ≤ ν x} (finiteShannonEntropy (X := X)) := by
  rw [show (finiteShannonEntropy (X := X)) = fun ν ↦ ∑ x : X, Real.negMulLog (ν x) from
    funext finiteShannonEntropy_eq_sum_negMulLog]
  exact strictConcaveOn_sum_comp Real.strictConcaveOn_negMulLog

private lemma card_mul_inv_rpow [Fintype X] [Nonempty X] (q : ℝ) :
    (Fintype.card X : ℝ) * ((Fintype.card X : ℝ)⁻¹) ^ q = (Fintype.card X : ℝ) ^ (1 - q) := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.inv_rpow hcard.le, ← Real.rpow_neg hcard.le, show (1 : ℝ) - q = 1 + (-q) by ring,
    Real.rpow_add hcard, Real.rpow_one]

private lemma sum_inv_card_eq_one [Fintype X] [Nonempty X] :
    ∑ _ : X, ((Fintype.card X : ℝ)⁻¹) = 1 := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

private lemma sum_inv_card_mul_eq_inv_card [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    ∑ x : X, ((Fintype.card X : ℝ)⁻¹) • ν x = (Fintype.card X : ℝ)⁻¹ := by
  simp only [smul_eq_mul, ← Finset.mul_sum, hν.sum_eq_one, mul_one]

private lemma card_rpow_le_sum_of_strictConvexOn [Fintype X] {s : Set ℝ} {q : ℝ}
    (hf : StrictConvexOn ℝ s (fun x : ℝ ↦ x ^ q)) {ν : X → ℝ} (hν : IsProbDist ν)
    (hmem : ∀ x, ν x ∈ s) : (Fintype.card X : ℝ) ^ (1 - q) ≤ ∑ x : X, (ν x) ^ q := by
  have _ : Nonempty X := hν.nonempty
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hj := hf.convexOn.map_sum_le (t := Finset.univ)
    (w := fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) (p := ν)
    (fun _ _ ↦ inv_nonneg.mpr hcard.le) sum_inv_card_eq_one (fun x _ ↦ hmem x)
  rw [sum_inv_card_mul_eq_inv_card hν] at hj; simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcard.le
  rwa [card_mul_inv_rpow q, mul_inv_cancel_left₀ hcard.ne'] at hmul

private lemma sum_rpow_eq_card_iff_of_strictConvexOn [Fintype X] {s : Set ℝ} {q : ℝ}
    (hf : StrictConvexOn ℝ s (fun x : ℝ ↦ x ^ q)) {ν : X → ℝ} (hν : IsProbDist ν)
    (hmem : ∀ x, ν x ∈ s) :
    ∑ x : X, (ν x) ^ q = (Fintype.card X : ℝ) ^ (1 - q) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hν.nonempty
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have heq := hf.map_sum_eq_iff (t := Finset.univ)
    (w := fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) (p := ν)
    (fun _ _ ↦ inv_pos.mpr hcard) sum_inv_card_eq_one (fun x _ ↦ hmem x)
  rw [sum_inv_card_mul_eq_inv_card hν] at heq
  simp only [smul_eq_mul, ← Finset.mul_sum, Finset.mem_univ, forall_const] at heq
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ heq
  · rw [← card_mul_inv_rpow q] at h; rw [h, inv_mul_cancel_left₀ hcard.ne']
  · rw [← card_mul_inv_rpow q, h, mul_inv_cancel_left₀ hcard.ne']

/-- **Jensen lower bound for negative-order power sums**: for $q < 0$ and every strictly positive
probability distribution $\nu$ on $X$, $|X|^{1 - q} \le \sum_{x \in X} \nu(x)^q$. -/
theorem card_rpow_one_sub_le_sum_rpow [Fintype X] {q : ℝ} (hq : q < 0)
    {ν : X → ℝ} (hν : IsProbDist ν) (hpos : ∀ x, 0 < ν x) :
    (Fintype.card X : ℝ) ^ (1 - q) ≤ ∑ x : X, (ν x) ^ q :=
  card_rpow_le_sum_of_strictConvexOn (strictConvexOn_rpow_Ioi_of_neg hq) hν hpos

/-- **Equality in the negative-order power-sum bound**: for $q < 0$ and strictly positive
$\nu \in \Delta(X)$, $\sum_{x \in X} \nu(x)^q = |X|^{1 - q}$ if and only if $\nu$ is uniform. -/
theorem sum_rpow_eq_card_rpow_one_sub_iff [Fintype X] {q : ℝ} (hq : q < 0)
    {ν : X → ℝ} (hν : IsProbDist ν) (hpos : ∀ x, 0 < ν x) :
    ∑ x : X, (ν x) ^ q = (Fintype.card X : ℝ) ^ (1 - q) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ :=
  sum_rpow_eq_card_iff_of_strictConvexOn (strictConvexOn_rpow_Ioi_of_neg hq) hν hpos

/-- **Uniform minimum of negative-order Tsallis entropy**: for $q < 0$ and strictly positive
$\nu \in \Delta(X)$, $(|X|^{1 - q} - 1) / (1 - q) \le H_q(\nu)$. -/
theorem le_tsallisEntropy_of_neg [Fintype X] {q : ℝ} (hq : q < 0)
    {ν : X → ℝ} (hν : IsProbDist ν) (hpos : ∀ x, 0 < ν x) :
    ((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q) ≤ tsallisEntropy q ν := by
  rw [div_le_iff₀ (by linarith : 0 < 1 - q), mul_comm, one_sub_mul_tsallisEntropy (by linarith)]
  linarith [card_rpow_one_sub_le_sum_rpow hq hν hpos]

/-- **Rigidity for negative-order Tsallis entropy**: for $q < 0$ and strictly positive
$\nu \in \Delta(X)$, $H_q(\nu) = (|X|^{1 - q} - 1) / (1 - q)$ if and only if $\nu$ is uniform. -/
theorem tsallisEntropy_eq_uniform_of_neg_iff [Fintype X] {q : ℝ} (hq : q < 0)
    {ν : X → ℝ} (hν : IsProbDist ν) (hpos : ∀ x, 0 < ν x) :
    tsallisEntropy q ν = ((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  rw [← sum_rpow_eq_card_rpow_one_sub_iff hq hν hpos,
    eq_div_iff (by linarith : 1 - q ≠ 0), mul_comm, one_sub_mul_tsallisEntropy (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Negative-order Tsallis entropy of a strictly positive probability distribution is
nonnegative. -/
theorem tsallisEntropy_nonneg_of_neg [Fintype X] {q : ℝ} (hq : q < 0)
    {ν : X → ℝ} (hν : IsProbDist ν) (hpos : ∀ x, 0 < ν x) :
    0 ≤ tsallisEntropy q ν := by
  have _ : Nonempty X := hν.nonempty
  have h1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) ^ (1 - q) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr Fintype.card_pos) (by linarith)
  exact (div_nonneg (sub_nonneg.mpr h1) (by linarith)).trans (le_tsallisEntropy_of_neg hq hν hpos)

/-- For every positive order $q > 0$, Tsallis entropy of a finite probability distribution is
nonnegative. -/
theorem tsallisEntropy_nonneg [Fintype X] {q : ℝ} (hq : 0 < q)
    {ν : X → ℝ} (hν : IsProbDist ν) : 0 ≤ tsallisEntropy q ν := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · have hsum : 1 ≤ ∑ x : X, (ν x) ^ q := hν.sum_eq_one ▸ Finset.sum_le_sum fun x _ ↦ by
      rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
      · simp [← hx0, Real.zero_rpow hq.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hxpos (hν.le_one x) hlt.le
    exact nonneg_of_mul_nonneg_right
      (by rw [one_sub_mul_tsallisEntropy hlt.ne]; linarith) (by linarith)
  · rw [tsallisEntropy_one]; exact finiteShannonEntropy_nonneg hν
  · have hsum : ∑ x : X, (ν x) ^ q ≤ 1 := hν.sum_eq_one ▸ Finset.sum_le_sum fun x _ ↦ by
      rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
      · simp [← hx0, Real.zero_rpow hq.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hxpos (hν.le_one x) hgt.le
    exact nonneg_of_mul_nonneg_right
      (by rw [mul_tsallisEntropy_of_ne_one hgt.ne']; linarith) (by linarith)

/-- **Uniform maximum of Tsallis entropy for $0 < q < 1$**: for every finite probability
distribution $\nu$, $H_q(\nu) \le (|X|^{1 - q} - 1) / (1 - q)$. -/
theorem tsallisEntropy_le_uniform_of_lt_one [Fintype X] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisEntropy q ν ≤ ((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q) := by
  have _ : Nonempty X := hν.nonempty
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hj := (Real.strictConcaveOn_rpow hq0 hq1).concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) (p := ν)
    (fun _ _ ↦ inv_nonneg.mpr hcard.le) sum_inv_card_eq_one (fun x _ ↦ hν.nonneg x)
  rw [sum_inv_card_mul_eq_inv_card hν] at hj; simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcard.le
  rw [card_mul_inv_rpow q, mul_inv_cancel_left₀ hcard.ne'] at hmul
  rw [le_div_iff₀ (by linarith : 0 < 1 - q), mul_comm, one_sub_mul_tsallisEntropy hq1.ne]; linarith

/-- **Rigidity for $0 < q < 1$**: $H_q(\nu) = (|X|^{1 - q} - 1) / (1 - q)$ if and only if $\nu$ is
uniform. -/
theorem tsallisEntropy_eq_uniform_of_lt_one_iff [Fintype X] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisEntropy q ν = ((Fintype.card X : ℝ) ^ (1 - q) - 1) / (1 - q) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hν.nonempty
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have heq := (Real.strictConcaveOn_rpow hq0 hq1).map_sum_eq_iff
    (t := Finset.univ) (w := fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) (p := ν)
    (fun _ _ ↦ inv_pos.mpr hcard) sum_inv_card_eq_one (fun x _ ↦ hν.nonneg x)
  rw [sum_inv_card_mul_eq_inv_card hν] at heq
  simp only [smul_eq_mul, ← Finset.mul_sum, Finset.mem_univ, forall_const] at heq
  rw [eq_div_iff (by linarith : 1 - q ≠ 0), mul_comm, one_sub_mul_tsallisEntropy hq1.ne]
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ heq
  · have hs : ∑ x : X, (ν x) ^ q = (Fintype.card X : ℝ) * ((Fintype.card X : ℝ)⁻¹) ^ q := by
      rw [card_mul_inv_rpow q]; linarith
    rw [hs, inv_mul_cancel_left₀ hcard.ne']
  · have hs : ∑ x : X, (ν x) ^ q = (Fintype.card X : ℝ) ^ (1 - q) := by
      rw [← card_mul_inv_rpow q, h, mul_inv_cancel_left₀ hcard.ne']
    linarith

/-- **Uniform maximum of Tsallis entropy for $q > 1$**: for every finite probability distribution
$\nu$, $H_q(\nu) \le (1 - |X|^{1 - q}) / (q - 1)$. -/
theorem tsallisEntropy_le_uniform_of_one_lt [Fintype X] {q : ℝ} (hq : 1 < q)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisEntropy q ν ≤ (1 - (Fintype.card X : ℝ) ^ (1 - q)) / (q - 1) := by
  have hle := card_rpow_le_sum_of_strictConvexOn (strictConvexOn_rpow hq) hν (fun x ↦ hν.nonneg x)
  rw [le_div_iff₀ (by linarith : 0 < q - 1), mul_comm, mul_tsallisEntropy_of_ne_one hq.ne']
  linarith

/-- **Rigidity for $q > 1$**: $H_q(\nu) = (1 - |X|^{1 - q}) / (q - 1)$ if and only if $\nu$ is
uniform. -/
theorem tsallisEntropy_eq_uniform_of_one_lt_iff [Fintype X] {q : ℝ} (hq : 1 < q)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisEntropy q ν = (1 - (Fintype.card X : ℝ) ^ (1 - q)) / (q - 1) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  rw [← sum_rpow_eq_card_iff_of_strictConvexOn (strictConvexOn_rpow hq) hν (fun x ↦ hν.nonneg x),
    eq_div_iff (by linarith : q - 1 ≠ 0), mul_comm, mul_tsallisEntropy_of_ne_one hq.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma concaveOn_four_point_ineq {s : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ s g)
    {c a b : ℝ} (hc : c ∈ s) (hcab : c + a + b ∈ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    g (c + a + b) + g c ≤ g (c + a) + g (c + b) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  · let t : ℝ := a / (a + b); let r : ℝ := b / (a + b)
    have ht : 0 ≤ t := div_nonneg ha hab_pos.le; have hr : 0 ≤ r := div_nonneg hb hab_pos.le
    have htr : t + r = 1 := by dsimp only [t, r]; rw [← add_div, div_self hab_pos.ne']
    have hca : t * (c + a + b) + r * c = c + a := by
      dsimp only [t, r]; field_simp [hab_pos.ne']; ring
    have hcb : r * (c + a + b) + t * c = c + b := by
      dsimp only [t, r]; field_simp [hab_pos.ne']; ring
    have h1 : t * g (c + a + b) + r * g c ≤ g (c + a) := by
      have h := hg.2 hcab hc ht hr htr; simp only [smul_eq_mul] at h; rwa [hca] at h
    have h2 : r * g (c + a + b) + t * g c ≤ g (c + b) := by
      have h := hg.2 hcab hc hr ht (by linarith); simp only [smul_eq_mul] at h; rwa [hcb] at h
    linarith [show (t + r) * g (c + a + b) + (r + t) * g c = g (c + a + b) + g c by
      rw [htr, show r + t = 1 by linarith]; ring]

/-- **Bach's concave composition submodularity rule**: composing a concave function on $[0, \infty)$
with a nonnegative modular set function $S \mapsto \sum_{x \in S} w(x)$ yields a submodular set
function (`TauCeti.IsSubmodular`). -/
theorem isSubmodular_comp_sum_of_concaveOn [DecidableEq X] {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Ici 0) g) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    TauCeti.IsSubmodular (fun S : Finset X ↦ g (∑ x ∈ S, w x)) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  change g (∑ x ∈ A ∪ B, w x) + g (∑ x ∈ A ∩ B, w x) ≤ g (∑ x ∈ A, w x) + g (∑ x ∈ B, w x)
  set c : ℝ := ∑ x ∈ A ∩ B, w x; set a : ℝ := ∑ x ∈ A \ B, w x; set b : ℝ := ∑ x ∈ B \ A, w x
  have hsum_split : ∀ U V : Finset X, ∑ x ∈ U, w x = (∑ x ∈ U ∩ V, w x) + ∑ x ∈ U \ V, w x :=
    fun U V ↦ by
      have hd : Disjoint (U \ V) (U ∩ V) := Finset.disjoint_left.mpr fun x hxs hx ↦
        (Finset.mem_sdiff.mp hxs).2 (Finset.mem_inter.mp hx).2
      rw [add_comm, ← Finset.sum_union hd, Finset.sdiff_union_inter]
  have hA : ∑ x ∈ A, w x = c + a := hsum_split A B
  have hB : ∑ x ∈ B, w x = c + b := by simpa only [c, b, Finset.inter_comm] using hsum_split B A
  have hAB : ∑ x ∈ A ∪ B, w x = c + a + b := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff, hA]
  have hc : 0 ≤ c := Finset.sum_nonneg fun x _ ↦ hw x
  have ha : 0 ≤ a := Finset.sum_nonneg fun x _ ↦ hw x
  have hb : 0 ≤ b := Finset.sum_nonneg fun x _ ↦ hw x
  rw [hAB, hA, hB]
  exact concaveOn_four_point_ineq hg hc (by change (0 : ℝ) ≤ c + a + b; linarith) ha hb

/-- **Dual convex composition rule**: for a convex function $g$ on $[0, \infty)$ and nonnegative
weights $w$, the negated composition $S \mapsto -g(\sum_{x \in S} w(x))$ is submodular. -/
theorem isSubmodular_neg_comp_sum_of_convexOn [DecidableEq X] {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Ici 0) g) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    TauCeti.IsSubmodular (fun S : Finset X ↦ -g (∑ x ∈ S, w x)) :=
  isSubmodular_comp_sum_of_concaveOn hg.neg hw

/-- **Supermodularity of convex compositions with nonnegative modular set functions**: for a convex
function $g$ on $[0, \infty)$ and nonnegative weights $w$,
$g(\sum_{x \in A} w(x)) + g(\sum_{x \in B} w(x)) \le
g(\sum_{x \in A \cup B} w(x)) + g(\sum_{x \in A \cap B} w(x))$. -/
theorem comp_sum_le_union_add_inter_of_convexOn [DecidableEq X] {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Ici 0) g) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (A B : Finset X) :
    g (∑ x ∈ A, w x) + g (∑ x ∈ B, w x) ≤
      g (∑ x ∈ A ∪ B, w x) + g (∑ x ∈ A ∩ B, w x) := by
  have hsub := (isSubmodular_neg_comp_sum_of_convexOn hg hw).apply A B
  change -g (∑ x ∈ A ∪ B, w x) + -g (∑ x ∈ A ∩ B, w x) ≤
    -g (∑ x ∈ A, w x) + -g (∑ x ∈ B, w x) at hsub
  linarith

end ExtremalAndSubmodularity

/-! ### 4. Concrete `[Nontrivial]` witnesses on `Fin 2` -/

section Witnesses

/-- Uniform binary distribution on `Fin 2` attains Shannon entropy $\log 2$. -/
theorem finiteShannonEntropy_uniform_fin_two :
    finiteShannonEntropy (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = Real.log 2 := by
  rw [finiteShannonEntropy_def, Fin.sum_univ_two]; simp only [one_div, Real.log_inv]; ring

/-- Uniform binary distribution on `Fin 2` attains order-$2$ Tsallis entropy $1/2$. -/
theorem tsallisEntropy_two_uniform_fin_two :
    tsallisEntropy 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 / 2 := by
  rw [tsallisEntropy_of_ne_one (by norm_num), Fin.sum_univ_two]; norm_num

/-- Uniform binary distribution on `Fin 2` attains order-$(-1)$ Tsallis entropy $3/2$. -/
theorem tsallisEntropy_neg_one_uniform_fin_two :
    tsallisEntropy (-1) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 3 / 2 := by
  rw [tsallisEntropy_of_ne_one (by norm_num), Fin.sum_univ_two]; norm_num

/-- Non-uniform witness on `Fin 2`: at $q = 2 > 1$, `![1 / 4, 3 / 4]` has strictly smaller
Tsallis entropy ($3 / 8$) than the uniform distribution ($1 / 2$). -/
theorem tsallisEntropy_two_nonuniform_fin_two_lt :
    tsallisEntropy 2 ![(1 / 4 : ℝ), 3 / 4] < tsallisEntropy 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  rw [tsallisEntropy_two_uniform_fin_two, tsallisEntropy_of_ne_one (by norm_num), Fin.sum_univ_two]
  norm_num

/-- Non-uniform witness on `Fin 2`: at $q = -1 < 0$, `![1 / 4, 3 / 4]` has strictly larger
Tsallis entropy ($13 / 6$) than the uniform distribution ($3 / 2$). -/
theorem tsallisEntropy_neg_one_nonuniform_fin_two_gt :
    tsallisEntropy (-1) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) <
      tsallisEntropy (-1) ![(1 / 4 : ℝ), 3 / 4] := by
  rw [tsallisEntropy_neg_one_uniform_fin_two, tsallisEntropy_of_ne_one (by norm_num),
    Fin.sum_univ_two]; norm_num

/-- Strict Markov entropy-rate witness on `Fin 2`: the identity chain has entropy rate $0$,
strictly below the stationary projection entropy rate $\log 2$. -/
theorem markovEntropyRate_one_lt_stationaryProj_fin_two :
    markovEntropyRate (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ) <
      markovEntropyRate (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        (stationaryProj (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) := by
  have hpi : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    rw [isProbDist_iff, Fin.sum_univ_two]; exact ⟨fun _ ↦ by norm_num, by norm_num⟩
  rw [markovEntropyRate_one, markovEntropyRate_stationaryProj hpi,
    finiteShannonEntropy_uniform_fin_two]; exact Real.log_pos (by norm_num)

/-- Positive `[Nontrivial]` submodularity witness on `Fin 2`: $S \mapsto \sqrt{|S|}$ is submodular
by Bach's concave composition rule. -/
theorem exists_isSubmodular_comp_sum_fin_two :
    ∃ (g : ℝ → ℝ) (w : Fin 2 → ℝ), (∀ x, 0 ≤ w x) ∧
      TauCeti.IsSubmodular (fun S : Finset (Fin 2) ↦ g (∑ x ∈ S, w x)) :=
  ⟨fun t ↦ t ^ ((1 / 2 : ℝ)), fun _ ↦ 1, fun _ ↦ zero_le_one,
    isSubmodular_comp_sum_of_concaveOn
      (Real.concaveOn_rpow (by norm_num) (by norm_num)) (fun _ ↦ zero_le_one)⟩

/-- Negative `[Nontrivial]` submodularity witness on `Fin 2`: $S \mapsto |S|^2$ is strictly
supermodular and fails `TauCeti.IsSubmodular`. -/
theorem exists_not_isSubmodular_comp_sum_fin_two :
    ∃ (g : ℝ → ℝ) (w : Fin 2 → ℝ), (∀ x, 0 ≤ w x) ∧
      ¬ TauCeti.IsSubmodular (fun S : Finset (Fin 2) ↦ g (∑ x ∈ S, w x)) := by
  refine ⟨fun t ↦ t ^ (2 : ℕ), fun _ ↦ 1, fun _ ↦ zero_le_one, fun hsub ↦ ?_⟩
  have h := hsub.apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
  rw [show ({0} : Finset (Fin 2)) ⊔ {1} = Finset.univ by decide,
    show ({0} : Finset (Fin 2)) ⊓ {1} = ∅ by decide] at h; norm_num at h

end Witnesses

end InformationTheory
