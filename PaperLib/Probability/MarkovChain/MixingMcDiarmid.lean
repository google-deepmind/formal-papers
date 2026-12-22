/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Azuma

/-!
# Finite-State Markov Chain Mixing Times and Paulin's McDiarmid Inequality

This module develops total variation mixing distances, mixing times, and Paulin's Markov chain
McDiarmid concentration inequality for functions with bounded coordinate differences on a finite
state space `V`, reusing `ProbabilityTheory.tvDistVec` from
`PaperLib.Probability.MarkovChain.FiniteMixing`.

## Main declarations

- `ProbabilityTheory.tvDistVec_eq_one_sub_sum_min`,
  `ProbabilityTheory.tvDistVec_eq_sum_max_sub_zero`: maximal-coupling and positive-part
  identities for `ProbabilityTheory.tvDistVec`.
- `ProbabilityTheory.mixingDist`, `ProbabilityTheory.pairwiseMixingDist`,
  `ProbabilityTheory.mixingDist_le_pairwiseMixingDist`,
  `ProbabilityTheory.pairwiseMixingDist_le_two_mul_mixingDist`,
  `ProbabilityTheory.pairwiseMixingDist_add_le`, `ProbabilityTheory.pairwiseMixingDist_mul_le_pow`,
  `ProbabilityTheory.mixingTime`, `ProbabilityTheory.paulinMixingConst`:
  mixing distances, submultiplicativity, mixing time, and Paulin's mixing constant.
- `ProbabilityTheory.markovChainLaw_measureReal_abs_sub_integral_ge_le_of_pairwiseMixingDist`,
  `ProbabilityTheory.markovChainLaw_measureReal_abs_sub_integral_ge_le_of_sum_sq_eq_zero`,
  `ProbabilityTheory.markovChainLaw_measureReal_abs_sub_integral_ge_le_of_paulinMixingConst`,
  `ProbabilityTheory.markovChainLaw_measureReal_abs_sub_integral_ge_le_of_mixingDist_le_quarter`,
  `ProbabilityTheory.markovChainLaw_measureReal_abs_sub_integral_ge_le_of_mixingTime`:
  Paulin's Markov chain McDiarmid inequalities.
- `ProbabilityTheory.exists_counterexample_literal_mixingTime_mcdiarmid`:
  two-state reversible chain counterexample refuting the unscaled `mixingTime A μ (1 / 4)` factor.

## References

* Alec Koppel, Amrit Singh Bedi, Bhargav Ganguly, Vaneet Aggarwal, *Convergence Rates of
  Average-Reward Multi-agent Reinforcement Learning via Randomized Linear Programming*,
  arXiv:2110.12929 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### 1. Finite-State Total Variation Distance and Mixing Times -/

section MixingDefs
variable {V : Type*} [Fintype V]

/-- Maximal-coupling identity `tvDistVec p q = 1 - ∑ v, min (p v) (q v)` for probability vectors. -/
theorem tvDistVec_eq_one_sub_sum_min {p q : V → ℝ}
    (hp_sum : ∑ v : V, p v = 1) (hq_sum : ∑ v : V, q v = 1) :
    tvDistVec p q = 1 - ∑ v : V, min (p v) (q v) := by
  have hpt (v : V) : |p v - q v| = p v + q v - 2 * min (p v) (q v) := by
    rcases le_total (p v) (q v) with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.2 h), min_eq_left h];
       rw [abs_of_nonneg (sub_nonneg.2 h), min_eq_right h]] <;> ring
  rw [tvDistVec_apply]; simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp_sum, hq_sum]; ring

/-- Positive-part formula `tvDistVec p q = ∑ v, max (p v - q v) 0` for equal-mass vectors. -/
theorem tvDistVec_eq_sum_max_sub_zero {p q : V → ℝ} (hsum : ∑ v : V, p v = ∑ v : V, q v) :
    tvDistVec p q = ∑ v : V, max (p v - q v) 0 := by
  have hpt (v : V) : |p v - q v| = 2 * max (p v - q v) 0 - (p v - q v) := by
    rcases le_total (p v) (q v) with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h)];
       rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h)]] <;> ring
  rw [tvDistVec_apply]; simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, sub_self,
    sub_zero]; ring

private theorem exists_maximal_coupling [DecidableEq V] {p q : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) (hp_sum : ∑ v, p v = 1) (hq_sum : ∑ v, q v = 1) :
    ∃ W : V → V → ℝ, (∀ u v, 0 ≤ W u v) ∧ (∀ u, ∑ v, W u v = p u) ∧ (∀ v, ∑ u, W u v = q v) ∧
      ∑ u, ∑ v, (if u = v then (0 : ℝ) else W u v) = tvDistVec p q := by
  let d : ℝ := tvDistVec p q; have hd_nonneg : 0 ≤ d := tvDistVec_nonneg p q
  have hd_pos : ∑ u, max (p u - q u) 0 = d :=
    (tvDistVec_eq_sum_max_sub_zero (hp_sum.trans hq_sum.symm)).symm
  have hd_neg : ∑ v, max (q v - p v) 0 = d := by
    have h := tvDistVec_eq_sum_max_sub_zero (hq_sum.trans hp_sum.symm)
    rw [tvDistVec_comm] at h; exact h.symm
  by_cases hd0 : d = 0
  · have hpq : p = q := funext fun v ↦ by
      have hsum0 : ∑ u, |p u - q u| = 0 := by
        have := hd0; rw [show d = (1 / 2 : ℝ) * ∑ u, |p u - q u| from tvDistVec_apply p q] at this
        linarith
      exact sub_eq_zero.1 (abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ ↦ abs_nonneg _)).1 hsum0 v (Finset.mem_univ v)))
    refine ⟨fun u v ↦ if u = v then p u else 0,
      fun u v ↦ by dsimp; split_ifs <;> [exact hp u; exact le_rfl],
      fun u ↦ by simp, fun v ↦ by simp [hpq], ?_⟩
    have h0 (u v : V) : (if u = v then (0 : ℝ) else if u = v then p u else 0) = 0 := by
      split_ifs <;> rfl
    simp_rw [h0, Finset.sum_const_zero]; exact hd0.symm
  · have hdp : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    let W : V → V → ℝ := fun u v ↦
      (if u = v then min (p u) (q u) else 0) + max (p u - q u) 0 * max (q v - p v) 0 / d
    have hdisj (u : V) : max (p u - q u) 0 * max (q u - p u) 0 = 0 := by
      rcases le_total (p u) (q u) with h | h <;>
        [rw [max_eq_right (sub_nonpos.2 h), zero_mul]; rw [max_eq_right (sub_nonpos.2 h), mul_zero]]
    refine ⟨W, fun u v ↦ add_nonneg (by split_ifs <;> [exact le_min (hp u) (hq u); exact le_rfl])
      (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hd_nonneg),
      fun u ↦ ?_, fun v ↦ ?_, ?_⟩
    · dsimp only [W]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ u),
        show ∑ v : V, max (p u - q u) 0 * max (q v - p v) 0 / d = max (p u - q u) 0 by
          simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hd_neg, div_self hdp.ne',
            mul_one]]
      rcases le_total (p u) (q u) with h | h <;>
        [rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero];
         (rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]; ring)]
    · dsimp only [W]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ v),
        show ∑ u : V, max (p u - q u) 0 * max (q v - p v) 0 / d = max (q v - p v) 0 by
          simp_rw [mul_comm (max (p _ - q _) 0), mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div,
            hd_pos, div_self hdp.ne', mul_one]]
      rcases le_total (p v) (q v) with h | h <;>
        [(rw [min_eq_left h, max_eq_left (sub_nonneg.2 h)]; ring);
         rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), add_zero]]
    · have hterm (u v : V) :
          (if u = v then (0 : ℝ) else W u v) = max (p u - q u) 0 * max (q v - p v) 0 / d := by
        by_cases huv : u = v <;> simp [W, huv, hdisj]
      simp_rw [hterm, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, hd_neg,
        div_self hdp.ne', mul_one, hd_pos]; rfl
private theorem tvDistVec_vecMul_le {p q : V → ℝ} {B : Matrix V V ℝ} {δ : ℝ}
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) (hp_sum : ∑ v, p v = 1) (hq_sum : ∑ v, q v = 1)
    (hδ : ∀ u v : V, tvDistVec (fun z ↦ B u z) (fun z ↦ B v z) ≤ δ) :
    tvDistVec (p ᵥ* B) (q ᵥ* B) ≤ tvDistVec p q * δ := by
  classical
  obtain ⟨W, hW_nonneg, hW_row, hW_col, hW_off⟩ := exists_maximal_coupling hp hq hp_sum hq_sum
  have hrep (z : V) : (p ᵥ* B) z - (q ᵥ* B) z = ∑ u : V, ∑ v : V, W u v * (B u z - B v z) := by
    simp only [Matrix.vecMul, dotProduct]; simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
    · exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, hW_row u]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.sum_mul, hW_col v]
  rw [tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ z : V, |(p ᵥ* B) z - (q ᵥ* B) z|
      ≤ (1 / 2 : ℝ) * ∑ z : V, ∑ u : V, ∑ v : V, |W u v * (B u z - B v z)| := by
        simp_rw [hrep]; gcongr with z
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ u : V, ∑ v : V, W u v * tvDistVec (fun z ↦ B u z) (fun z ↦ B v z) := by
        simp_rw [abs_mul, abs_of_nonneg (hW_nonneg _ _)]; rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))
          (f := fun z v ↦ W _ v * |B _ z - B v z|)]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [tvDistVec_apply, ← Finset.mul_sum]; ring
    _ ≤ ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else W u v) * δ :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
          by_cases huv : u = v
          · simp [huv]
          · simp only [huv, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hδ u v) (hW_nonneg u v)
    _ = tvDistVec p q * δ := by simp_rw [← Finset.sum_mul, hW_off]

variable [DecidableEq V]

/-- Total-variation mixing distance $d(t) = \max_{x \in V} \|A^t(x, \cdot) - \mu\|_{\mathrm{TV}}$
of a transition matrix `A` to `μ` at step `t`. -/
noncomputable def mixingDist (A : Matrix V V ℝ) (μ : V → ℝ) (t : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) {r | ∃ x : V, r = tvDistVec (fun y ↦ (A ^ t) x y) μ})

/-- Pairwise total-variation mixing distance
$\bar{d}(t) = \max_{x, y \in V} \|A^t(x, \cdot) - A^t(y, \cdot)\|_{\mathrm{TV}}$. -/
noncomputable def pairwiseMixingDist (A : Matrix V V ℝ) (t : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) {r | ∃ x y : V, r = tvDistVec (fun z ↦ (A ^ t) x z) (fun z ↦ (A ^ t) y z)})

/-- Standard mixing time $t_{\mathrm{mix}}(\varepsilon) = \inf \{t \mid d(t) \le \varepsilon\}$. -/
noncomputable def mixingTime (A : Matrix V V ℝ) (μ : V → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | mixingDist A μ t ≤ ε}

/-- Paulin's mixing constant $\tau_{\min} = \inf \{t \cdot ((2 - \bar{d}(t)) /
(1 - \bar{d}(t)))^2 \mid t > 0,\ \bar{d}(t) < 1\}$. -/
noncomputable def paulinMixingConst (A : Matrix V V ℝ) : ℝ :=
  sInf {τ : ℝ | ∃ t : ℕ, 0 < t ∧ pairwiseMixingDist A t < 1 ∧
    τ = (t : ℝ) * ((2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t)) ^ 2}

theorem mixingDist_def (A : Matrix V V ℝ) (μ : V → ℝ) (t : ℕ) : mixingDist A μ t =
    sSup (insert (0 : ℝ) {r | ∃ x : V, r = tvDistVec (fun y ↦ (A ^ t) x y) μ}) := rfl
theorem pairwiseMixingDist_def (A : Matrix V V ℝ) (t : ℕ) : pairwiseMixingDist A t =
    sSup (insert (0 : ℝ) {r | ∃ x y : V,
      r = tvDistVec (fun z ↦ (A ^ t) x z) (fun z ↦ (A ^ t) y z)}) := rfl
theorem mixingTime_def (A : Matrix V V ℝ) (μ : V → ℝ) (ε : ℝ) :
    mixingTime A μ ε = sInf {t : ℕ | mixingDist A μ t ≤ ε} := rfl
theorem paulinMixingConst_def (A : Matrix V V ℝ) : paulinMixingConst A =
    sInf {τ : ℝ | ∃ t : ℕ, 0 < t ∧ pairwiseMixingDist A t < 1 ∧
      τ = (t : ℝ) * ((2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t)) ^ 2} := rfl

private theorem mixingDist_set_finite (A : Matrix V V ℝ) (μ : V → ℝ) (t : ℕ) :
    (insert (0 : ℝ) {r | ∃ x : V, r = tvDistVec (fun y ↦ (A ^ t) x y) μ}).Finite := by
  rw [show {r | ∃ x : V, r = tvDistVec (fun y ↦ (A ^ t) x y) μ} =
      Set.range (fun x : V ↦ tvDistVec (fun y ↦ (A ^ t) x y) μ) by ext; simp [eq_comm]]
  exact (Set.finite_range _).insert 0
private theorem pairwiseMixingDist_set_finite (A : Matrix V V ℝ) (t : ℕ) :
    (insert (0 : ℝ) {r | ∃ x y : V,
      r = tvDistVec (fun z ↦ (A ^ t) x z) (fun z ↦ (A ^ t) y z)}).Finite := by
  rw [show {r | ∃ x y : V, r = tvDistVec (fun z ↦ (A ^ t) x z) (fun z ↦ (A ^ t) y z)} =
      Set.range (fun p : V × V ↦ tvDistVec (fun z ↦ (A ^ t) p.1 z) (fun z ↦ (A ^ t) p.2 z)) by
    ext; simp [Prod.exists, eq_comm]]
  exact (Set.finite_range _).insert 0

/-- `mixingDist A μ t` is nonnegative. -/
theorem mixingDist_nonneg (A : Matrix V V ℝ) (μ : V → ℝ) (t : ℕ) : 0 ≤ mixingDist A μ t :=
  le_csSup (mixingDist_set_finite A μ t).bddAbove (Set.mem_insert 0 _)

/-- Each row's total variation distance to `μ` is bounded by `mixingDist A μ t`. -/
theorem tvDistVec_pow_le_mixingDist (A : Matrix V V ℝ) (μ : V → ℝ) (t : ℕ) (x : V) :
    tvDistVec (fun y ↦ (A ^ t) x y) μ ≤ mixingDist A μ t :=
  le_csSup (mixingDist_set_finite A μ t).bddAbove (Set.mem_insert_of_mem _ ⟨x, rfl⟩)

theorem mixingDist_le_iff {A : Matrix V V ℝ} {μ : V → ℝ} {t : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    mixingDist A μ t ≤ c ↔ ∀ x : V, tvDistVec (fun y ↦ (A ^ t) x y) μ ≤ c :=
  ⟨fun h x ↦ (tvDistVec_pow_le_mixingDist A μ t x).trans h,
   fun h ↦ csSup_le (Set.insert_nonempty 0 _) (by rintro r (rfl | ⟨x, rfl⟩); exacts [hc, h x])⟩

/-- `pairwiseMixingDist A t` is nonnegative. -/
theorem pairwiseMixingDist_nonneg (A : Matrix V V ℝ) (t : ℕ) : 0 ≤ pairwiseMixingDist A t :=
  le_csSup (pairwiseMixingDist_set_finite A t).bddAbove (Set.mem_insert 0 _)

/-- Each pair of rows has total variation distance bounded by `pairwiseMixingDist A t`. -/
theorem tvDistVec_pow_le_pairwiseMixingDist (A : Matrix V V ℝ) (t : ℕ) (x y : V) :
    tvDistVec (fun z ↦ (A ^ t) x z) (fun z ↦ (A ^ t) y z) ≤ pairwiseMixingDist A t :=
  le_csSup (pairwiseMixingDist_set_finite A t).bddAbove (Set.mem_insert_of_mem _ ⟨x, y, rfl⟩)

theorem pairwiseMixingDist_le_iff {A : Matrix V V ℝ} {t : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    pairwiseMixingDist A t ≤ c ↔
      ∀ x y : V, tvDistVec (fun z ↦ (A ^ t) x z) (fun z ↦ (A ^ t) y z) ≤ c :=
  ⟨fun h x y ↦ (tvDistVec_pow_le_pairwiseMixingDist A t x y).trans h,
   fun h ↦ csSup_le (Set.insert_nonempty 0 _) (by rintro r (rfl | ⟨x, y, rfl⟩); exacts [hc, h x y])⟩

@[simp] theorem mixingDist_of_isEmpty [IsEmpty V] (A : Matrix V V ℝ) (μ : V → ℝ) (t : ℕ) :
    mixingDist A μ t = 0 :=
  le_antisymm ((mixingDist_le_iff le_rfl).2 fun x ↦ isEmptyElim x) (mixingDist_nonneg A μ t)

@[simp] theorem pairwiseMixingDist_of_isEmpty [IsEmpty V] (A : Matrix V V ℝ) (t : ℕ) :
    pairwiseMixingDist A t = 0 :=
  le_antisymm ((pairwiseMixingDist_le_iff le_rfl).2 fun x _ ↦ isEmptyElim x)
    (pairwiseMixingDist_nonneg A t)

private theorem pow_mem_rowStochastic {A : Matrix V V ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1) (t : ℕ) :
    A ^ t ∈ Matrix.rowStochastic ℝ V :=
  Submonoid.pow_mem (Matrix.rowStochastic ℝ V)
    (Matrix.mem_rowStochastic_iff_sum.2 ⟨hA_nonneg, hA_row⟩) t
private theorem stationary_pow {A : Matrix V V ℝ} {μ : V → ℝ}
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (t : ℕ) (v : V) : ∑ u, μ u * (A ^ t) u v = μ v := by
  induction t generalizing v with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ]; simp_rw [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ih]; exact hstat v

/-- For a stochastic matrix `A` with stationary distribution `μ`, $d(t) \le \bar{d}(t)$. -/
theorem mixingDist_le_pairwiseMixingDist {A : Matrix V V ℝ} {μ : V → ℝ}
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v, μ v = 1)
    (hstat : ∀ v, ∑ u, μ u * A u v = μ v) (t : ℕ) : mixingDist A μ t ≤ pairwiseMixingDist A t := by
  rw [mixingDist_le_iff (pairwiseMixingDist_nonneg A t)]; intro x; rw [tvDistVec_apply]
  have hrep (z : V) : (A ^ t) x z - μ z = ∑ y : V, μ y * ((A ^ t) x z - (A ^ t) y z) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum, one_mul,
      stationary_pow hstat t z]
  calc (1 / 2 : ℝ) * ∑ z : V, |(A ^ t) x z - μ z|
      ≤ (1 / 2 : ℝ) * ∑ z : V, ∑ y : V, |μ y * ((A ^ t) x z - (A ^ t) y z)| := by
        simp_rw [hrep]; gcongr with z; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : V, μ y * tvDistVec (fun z ↦ (A ^ t) x z) (fun z ↦ (A ^ t) y z) := by
        simp_rw [abs_mul, abs_of_nonneg (hμ_nonneg _)]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [tvDistVec_apply, ← Finset.mul_sum]; ring
    _ ≤ pairwiseMixingDist A t := (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          (tvDistVec_pow_le_pairwiseMixingDist A t x y) (hμ_nonneg y)).trans
        (by rw [← Finset.sum_mul, hμ_sum, one_mul])

/-- Triangle inequality gives $\bar{d}(t) \le 2 d(t)$ for any `A`, `μ`, `t`. -/
theorem pairwiseMixingDist_le_two_mul_mixingDist (A : Matrix V V ℝ) (μ : V → ℝ) (t : ℕ) :
    pairwiseMixingDist A t ≤ 2 * mixingDist A μ t := by
  rw [pairwiseMixingDist_le_iff (mul_nonneg (by norm_num) (mixingDist_nonneg A μ t))]; intro x y
  refine (tvDistVec_triangle _ μ _).trans ?_; rw [tvDistVec_comm μ]
  linarith [tvDistVec_pow_le_mixingDist A μ t x, tvDistVec_pow_le_mixingDist A μ t y]

/-- For a row-stochastic matrix `A`, `pairwiseMixingDist A t ≤ 1`. -/
theorem pairwiseMixingDist_le_one {A : Matrix V V ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1) (t : ℕ) :
    pairwiseMixingDist A t ≤ 1 := by
  have hAt := pow_mem_rowStochastic hA_nonneg hA_row t
  rw [pairwiseMixingDist_le_iff (by norm_num)]; intro x y
  exact tvDistVec_le_one
    ⟨fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hAt, Matrix.sum_row_of_mem_rowStochastic hAt x⟩
    ⟨fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hAt, Matrix.sum_row_of_mem_rowStochastic hAt y⟩

/-- Submultiplicativity $\bar{d}(s + t) \le \bar{d}(s) \bar{d}(t)$ for row-stochastic `A`. -/
theorem pairwiseMixingDist_add_le {A : Matrix V V ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1) (s t : ℕ) :
    pairwiseMixingDist A (s + t) ≤ pairwiseMixingDist A s * pairwiseMixingDist A t := by
  have hAs := pow_mem_rowStochastic hA_nonneg hA_row s
  rw [pairwiseMixingDist_le_iff
    (mul_nonneg (pairwiseMixingDist_nonneg A s) (pairwiseMixingDist_nonneg A t))]; intro x y
  have hrow (u : V) : (fun z ↦ (A ^ (s + t)) u z) = (fun w ↦ (A ^ s) u w) ᵥ* (A ^ t) := by
    funext z; rw [pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hrow x, hrow y]; exact (tvDistVec_vecMul_le (fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hAs)
      (fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hAs)
      (Matrix.sum_row_of_mem_rowStochastic hAs x) (Matrix.sum_row_of_mem_rowStochastic hAs y)
      (fun u v ↦ tvDistVec_pow_le_pairwiseMixingDist A t u v)).trans
    (mul_le_mul_of_nonneg_right (tvDistVec_pow_le_pairwiseMixingDist A s x y)
      (pairwiseMixingDist_nonneg A t))

/-- Power submultiplicativity $\bar{d}(k \cdot t) \le \bar{d}(t)^k$ for row-stochastic `A`. -/
theorem pairwiseMixingDist_mul_le_pow {A : Matrix V V ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1) (k t : ℕ) :
    pairwiseMixingDist A (k * t) ≤ pairwiseMixingDist A t ^ k := by
  induction k with
  | zero => simpa using pairwiseMixingDist_le_one hA_nonneg hA_row 0
  | succ k ih => rw [Nat.succ_mul, pow_succ]; exact (pairwiseMixingDist_add_le hA_nonneg hA_row
      (k * t) t).trans (mul_le_mul_of_nonneg_right ih (pairwiseMixingDist_nonneg A t))

/-- If `d(t) ≤ ε` for some `t`, then `mixingDist A μ (mixingTime A μ ε) ≤ ε`. -/
theorem mixingDist_mixingTime_le {A : Matrix V V ℝ} {μ : V → ℝ} {ε : ℝ}
    (h : ∃ t : ℕ, mixingDist A μ t ≤ ε) : mixingDist A μ (mixingTime A μ ε) ≤ ε :=
  Nat.sInf_mem (s := {t : ℕ | mixingDist A μ t ≤ ε}) h
/-- Minimality of `mixingTime`: if `mixingDist A μ t ≤ ε`, then `mixingTime A μ ε ≤ t`. -/
theorem mixingTime_le {A : Matrix V V ℝ} {μ : V → ℝ} {ε : ℝ} {t : ℕ} (h : mixingDist A μ t ≤ ε) :
    mixingTime A μ ε ≤ t := Nat.sInf_le (s := {t : ℕ | mixingDist A μ t ≤ ε}) h
/-- `paulinMixingConst A` is bounded above by the value at any witness `t > 0` with `d̄(t) < 1`. -/
theorem paulinMixingConst_le {A : Matrix V V ℝ} {t : ℕ} (ht : 0 < t)
    (hdt : pairwiseMixingDist A t < 1) : paulinMixingConst A ≤
      (t : ℝ) * ((2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t)) ^ 2 :=
  csInf_le ⟨0, by rintro τ ⟨s, _, _, rfl⟩; exact mul_nonneg (Nat.cast_nonneg s) (sq_nonneg _)⟩
    ⟨t, ht, hdt, rfl⟩
/-- Whenever `A` admits some `t > 0` with `pairwiseMixingDist A t < 1`, Paulin's mixing constant
is at least `4` (in particular strictly positive). -/
theorem four_le_paulinMixingConst {A : Matrix V V ℝ}
    (h : ∃ t : ℕ, 0 < t ∧ pairwiseMixingDist A t < 1) : (4 : ℝ) ≤ paulinMixingConst A := by
  obtain ⟨t₀, ht₀, hdt₀⟩ := h; refine le_csInf ⟨_, t₀, ht₀, hdt₀, rfl⟩ ?_
  rintro τ ⟨t, ht, hdt, rfl⟩; have h1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hd0 := pairwiseMixingDist_nonneg A t
  have hfrac : (2 : ℝ) ≤ (2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t) := by
    rw [le_div_iff₀ (sub_pos.2 hdt)]; linarith
  have hsq : (4 : ℝ) ≤ ((2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t)) ^ 2 := by
    nlinarith
  nlinarith
end MixingDefs

/-! ### 2. Paulin's Markov Chain McDiarmid Inequality -/

section PaulinMcDiarmid
section PathWeights
variable {V : Type*}

private noncomputable def suffixWeight (A : Matrix V V ℝ) (x : V) : ∀ {L : ℕ}, (Fin L → V) → ℝ
  | 0, _ => 1
  | L + 1, w => A x (w 0) * suffixWeight A (w 0) (fun i : Fin L ↦ w i.succ)
private noncomputable def pathWeight (ν : V → ℝ) (A : Matrix V V ℝ) : ∀ {n : ℕ}, (Fin n → V) → ℝ
  | 0, _ => 1
  | m + 1, w => ν (w 0) * suffixWeight A (w 0) (fun i : Fin m ↦ w i.succ)
private theorem suffixWeight_nonneg {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v)
    (x : V) {L : ℕ} (w : Fin L → V) : 0 ≤ suffixWeight A x w := by
  induction L generalizing x with
  | zero => exact zero_le_one
  | succ L ih => exact mul_nonneg (hA_nonneg x (w 0)) (ih (w 0) _)
private theorem pathWeight_nonneg {ν : V → ℝ} {A : Matrix V V ℝ}
    (hν_nonneg : ∀ v, 0 ≤ ν v) (hA_nonneg : ∀ u v, 0 ≤ A u v)
    {n : ℕ} (w : Fin n → V) : 0 ≤ pathWeight ν A w := by
  cases n with
  | zero => exact zero_le_one
  | succ m => exact mul_nonneg (hν_nonneg _) (suffixWeight_nonneg hA_nonneg _ _)
private theorem suffixWeight_eq_prod (A : Matrix V V ℝ) : ∀ {m : ℕ} (w : Fin (m + 1) → V),
    suffixWeight A (w 0) (fun i : Fin m ↦ w i.succ) = ∏ i : Fin m, A (w i.castSucc) (w i.succ)
  | 0, _ => by simp [suffixWeight]
  | m + 1, w => by
    rw [Fin.prod_univ_succ]
    change A (w 0) (w 1) * suffixWeight A (w 1) (fun i : Fin m ↦ w i.succ.succ) =
      A (w 0) (w 1) * ∏ j : Fin m, A (w j.succ.castSucc) (w j.succ.succ)
    congr 1; exact (suffixWeight_eq_prod A (fun i : Fin (m + 1) ↦ w i.succ)).trans
      (Finset.prod_congr rfl fun j _ ↦ by simp only [Fin.succ_castSucc])
private theorem suffixWeight_cast (A : Matrix V V ℝ) (x : V) {L₁ L₂ : ℕ} (h : L₁ = L₂)
    (w : Fin L₁ → V) : suffixWeight A x w =
      suffixWeight A x (fun i : Fin L₂ ↦ w (Fin.cast h.symm i)) := by subst h; rfl
private theorem pathWeight_cast (ν : V → ℝ) (A : Matrix V V ℝ) {L₁ L₂ : ℕ} (h : L₁ = L₂)
    (w : Fin L₁ → V) :
    pathWeight ν A w = pathWeight ν A (fun i : Fin L₂ ↦ w (Fin.cast h.symm i)) := by subst h; rfl
private theorem append_tail_cast (a b : ℕ) (hlen : a + 1 + 1 + b = (a + 1 + b) + 1)
    (u : Fin (a + 1 + 1) → V) (v : Fin b → V) :
    (fun i : Fin (a + 1 + b) ↦ Fin.append u v (Fin.cast hlen.symm i.succ)) =
      Fin.append (fun j : Fin (a + 1) ↦ u j.succ) v :=
  funext fun i ↦ Fin.addCases
    (fun j ↦ by
      rw [show Fin.cast hlen.symm (Fin.castAdd b j).succ = Fin.castAdd b j.succ by ext; simp,
        Fin.append_left, Fin.append_left])
    (fun j ↦ by
      rw [show Fin.cast hlen.symm (Fin.natAdd (a + 1) j).succ = Fin.natAdd (a + 1 + 1) j by
        ext; simp; omega, Fin.append_right, Fin.append_right]) i
private theorem suffixWeight_append (A : Matrix V V ℝ) (x : V) (a b : ℕ)
    (u : Fin (a + 1) → V) (v : Fin b → V) :
    suffixWeight A x (Fin.append u v) = suffixWeight A x u * suffixWeight A (u (Fin.last a)) v := by
  induction a generalizing x with
  | zero =>
    have hlen : 0 + 1 + b = b + 1 := by omega
    rw [suffixWeight_cast A x hlen]
    change A x (Fin.append u v (Fin.cast hlen.symm 0)) *
        suffixWeight A (Fin.append u v (Fin.cast hlen.symm 0))
          (fun i : Fin b ↦ Fin.append u v (Fin.cast hlen.symm i.succ)) =
      (A x (u 0) * 1) * suffixWeight A (u (Fin.last 0)) v
    rw [show Fin.append u v (Fin.cast hlen.symm 0) = u 0 by
        rw [show Fin.cast hlen.symm (0 : Fin (b + 1)) = Fin.castAdd b (0 : Fin 1) by ext; simp,
          Fin.append_left],
      show (fun i : Fin b ↦ Fin.append u v (Fin.cast hlen.symm i.succ)) = v from funext fun i ↦ by
        rw [show Fin.cast hlen.symm i.succ = Fin.natAdd 1 i by ext; simp [Nat.add_comm],
          Fin.append_right], mul_one]; rfl
  | succ a ih =>
    have hlen : a + 1 + 1 + b = (a + 1 + b) + 1 := by omega
    rw [suffixWeight_cast A x hlen]
    change A x (Fin.append u v (Fin.cast hlen.symm 0)) *
        suffixWeight A (Fin.append u v (Fin.cast hlen.symm 0))
          (fun i : Fin (a + 1 + b) ↦ Fin.append u v (Fin.cast hlen.symm i.succ)) =
      (A x (u 0) * suffixWeight A (u 0) (fun j : Fin (a + 1) ↦ u j.succ)) *
        suffixWeight A (u (Fin.last (a + 1))) v
    rw [show Fin.append u v (Fin.cast hlen.symm 0) = u 0 by
        rw [show Fin.cast hlen.symm (0 : Fin ((a + 1 + b) + 1)) =
              Fin.castAdd b (0 : Fin (a + 1 + 1)) by ext; simp, Fin.append_left],
      append_tail_cast a b hlen u v, ih (u 0) (fun j ↦ u j.succ), Fin.succ_last, mul_assoc]
private theorem pathWeight_append (ν : V → ℝ) (A : Matrix V V ℝ) (a b : ℕ)
    (u : Fin (a + 1) → V) (v : Fin b → V) :
    pathWeight ν A (Fin.append u v) = pathWeight ν A u * suffixWeight A (u (Fin.last a)) v := by
  have hlen : a + 1 + b = (a + b) + 1 := by omega
  rw [pathWeight_cast ν A hlen]; simp only [pathWeight, mul_assoc]
  rw [show Fin.append u v (Fin.cast hlen.symm 0) = u 0 by
    rw [show Fin.cast hlen.symm (0 : Fin ((a + b) + 1)) = Fin.castAdd b (0 : Fin (a + 1)) by
      ext; simp, Fin.append_left]]; congr 1
  cases a with
  | zero =>
    rw [show (fun i : Fin (0 + b) ↦ Fin.append u v (Fin.cast hlen.symm i.succ)) =
        fun i : Fin (0 + b) ↦ v (Fin.cast (Nat.zero_add b) i) from funext fun i ↦ by
      rw [show Fin.cast hlen.symm i.succ = Fin.natAdd 1 (Fin.cast (Nat.zero_add b) i) by
        ext; simp; omega, Fin.append_right],
      ← suffixWeight_cast A (u 0) (Nat.zero_add b).symm v]; simp [suffixWeight]
  | succ a => rw [append_tail_cast a b hlen u v, suffixWeight_append]; rfl
private def splitEquiv (a b : ℕ) : (Fin (a + b) → V) ≃ (Fin a → V) × (Fin b → V) where
  toFun w := (fun i ↦ w (Fin.castAdd b i), fun j ↦ w (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv w := by funext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  right_inv p := by ext i <;> simp
private theorem append_splitEquiv {a b : ℕ} (w : Fin (a + b) → V) :
    Fin.append (splitEquiv a b w).1 (splitEquiv a b w).2 = w := (splitEquiv a b).left_inv w
private def finFunCastEquiv {L₁ L₂ : ℕ} (h : L₁ = L₂) : (Fin L₁ → V) ≃ (Fin L₂ → V) where
  toFun w i := w (Fin.cast h.symm i); invFun w i := w (Fin.cast h i)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp
private theorem abs_sub_le_sum_of_bounded_diff {L : ℕ} {g : (Fin L → V) → ℝ} {c : Fin L → ℝ}
    (hbd : ∀ x y : Fin L → V, ∀ i : Fin L, (∀ j, j ≠ i → x j = y j) → |g x - g y| ≤ c i)
    (x y : Fin L → V) : |g x - g y| ≤ ∑ i : Fin L, c i := by
  let hybrid : Fin (L + 1) → Fin L → V := fun k j ↦ if j.val < k.val then x j else y j
  have htel (k : ℕ) (hk : k ≤ L) : g (hybrid ⟨k, Nat.lt_succ_of_le hk⟩) - g y =
      ∑ i : Fin L, if i.val < k then g (hybrid i.succ) - g (hybrid i.castSucc) else 0 := by
    induction k with
    | zero =>
      rw [show hybrid ⟨0, Nat.lt_succ_of_le hk⟩ = y from funext fun j ↦ by simp [hybrid], sub_self]
      simp
    | succ k ih =>
      have hkL : k < L := hk
      have hpt (i : Fin L) :
          (if i.val < k + 1 then g (hybrid i.succ) - g (hybrid i.castSucc) else 0) =
            (if i.val < k then g (hybrid i.succ) - g (hybrid i.castSucc) else 0) +
              (if i = ⟨k, hkL⟩ then g (hybrid i.succ) - g (hybrid i.castSucc) else 0) := by
        by_cases hik : i = ⟨k, hkL⟩
        · subst hik; simp
        · have : i.val ≠ k := fun h ↦ hik (Fin.ext h)
          simp only [hik, ↓reduceIte, add_zero]; split_ifs <;> first | rfl | omega
      have hsum : (∑ i : Fin L, if i.val < k + 1 then g (hybrid i.succ) - g (hybrid i.castSucc)
            else 0) = (∑ i : Fin L, if i.val < k then g (hybrid i.succ) - g (hybrid i.castSucc)
            else 0) + (g (hybrid ⟨k + 1, Nat.lt_succ_of_le hk⟩) -
              g (hybrid ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hkL)⟩)) := by
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
        rfl
      linarith [ih (Nat.le_of_lt hkL)]
  have hfull := htel L le_rfl
  rw [show hybrid ⟨L, Nat.lt_succ_self L⟩ = x from funext fun j ↦ by simp [hybrid, j.isLt]] at hfull
  rw [show g x - g y = ∑ i : Fin L, (g (hybrid i.succ) - g (hybrid i.castSucc)) by
    simpa [Fin.is_lt] using hfull]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine hbd (hybrid i.succ) (hybrid i.castSucc) i fun j hj ↦ ?_
  have : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
  simp only [hybrid, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> first | rfl | omega
private theorem bd_append_left {a b : ℕ} {g : (Fin (a + b) → V) → ℝ} {c : Fin (a + b) → ℝ}
    (hbd : ∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |g w - g w'| ≤ c i) (v : Fin b → V) :
    ∀ u u' i, (∀ j, j ≠ i → u j = u' j) →
      |g (Fin.append u v) - g (Fin.append u' v)| ≤ c (Fin.castAdd b i) := fun u u' i hdiff ↦
  hbd (Fin.append u v) (Fin.append u' v) (Fin.castAdd b i) fun k ↦ Fin.addCases (fun j hk ↦ by
      simp only [Fin.append_left]; exact hdiff j fun hEq ↦ hk (congrArg (Fin.castAdd b) hEq))
    (fun _ _ ↦ by simp) k
private theorem bd_append_right {a b : ℕ} {g : (Fin (a + b) → V) → ℝ} {c : Fin (a + b) → ℝ}
    (hbd : ∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |g w - g w'| ≤ c i) (u : Fin a → V) :
    ∀ v v' i, (∀ j, j ≠ i → v j = v' j) →
      |g (Fin.append u v) - g (Fin.append u v')| ≤ c (Fin.natAdd a i) := fun v v' i hdiff ↦
  hbd (Fin.append u v) (Fin.append u v') (Fin.natAdd a i) fun k ↦ Fin.addCases (fun _ _ ↦ by simp)
    (fun j hk ↦ by
      simp only [Fin.append_right]; exact hdiff j fun hEq ↦ hk (congrArg (Fin.natAdd a) hEq)) k
private theorem bd_cast {L₁ L₂ : ℕ} (h : L₁ = L₂) {g : (Fin L₂ → V) → ℝ} {c : Fin L₂ → ℝ}
    (hbd : ∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |g w - g w'| ≤ c i) :
    ∀ (w w' : Fin L₁ → V) (i : Fin L₁), (∀ j, j ≠ i → w j = w' j) →
      |g (fun k ↦ w (Fin.cast h.symm k)) - g (fun k ↦ w' (Fin.cast h.symm k))| ≤
        c (Fin.cast h i) := by subst h; exact hbd
end PathWeights

section FiniteSums
variable {V : Type*} [Fintype V]

private def finSuccEquiv (L : ℕ) : (Fin (L + 1) → V) ≃ V × (Fin L → V) where
  toFun y := (y 0, fun i ↦ y i.succ); invFun p := Fin.cons p.1 p.2
  left_inv y := by funext i; refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by ext <;> simp
private theorem sum_suffixWeight_eq_one {A : Matrix V V ℝ}
    (hA_row : ∀ u, ∑ v, A u v = 1) (x : V) (L : ℕ) : ∑ w : Fin L → V, suffixWeight A x w = 1 := by
  induction L generalizing x with
  | zero => simp [suffixWeight]
  | succ L ih =>
    rw [Fintype.sum_equiv (finSuccEquiv L) (fun w ↦ suffixWeight A x w)
        (fun p ↦ A x p.1 * suffixWeight A p.1 p.2) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih, mul_one]; exact hA_row x
private theorem sum_pathWeight_eq_one {ν : V → ℝ} {A : Matrix V V ℝ}
    (hν_sum : ∑ v, ν v = 1) (hA_row : ∀ u, ∑ v, A u v = 1) (n : ℕ) :
    ∑ w : Fin n → V, pathWeight ν A w = 1 := by
  cases n with
  | zero => simp [pathWeight]
  | succ m =>
    rw [Fintype.sum_equiv (finSuccEquiv m) (fun w ↦ pathWeight ν A w)
        (fun p ↦ ν p.1 * suffixWeight A p.1 p.2) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_suffixWeight_eq_one hA_row, mul_one]; exact hν_sum
private theorem sum_suffixWeight_last_eq_pow [DecidableEq V] {A : Matrix V V ℝ} (x z : V) (k : ℕ) :
    ∑ u : Fin (k + 1) → V, (if u (Fin.last k) = z then suffixWeight A x u else 0) =
      (A ^ (k + 1)) x z := by
  induction k generalizing x with
  | zero =>
    let heq : (Fin 1 → V) ≃ V :=
      { toFun := fun u ↦ u 0, invFun := fun v _ ↦ v,
        left_inv := fun u ↦ by funext i; rw [Fin.fin_one_eq_zero i], right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv heq (fun u ↦ if u (Fin.last 0) = z then suffixWeight A x u else 0)
        (fun v ↦ if v = z then A x v else 0) (fun u ↦ by simp [heq, suffixWeight]),
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ z), pow_one]
  | succ k ih =>
    rw [Fintype.sum_equiv (finSuccEquiv (k + 1))
        (fun u ↦ if u (Fin.last (k + 1)) = z then suffixWeight A x u else 0)
        (fun p ↦ A x p.1 * if p.2 (Fin.last k) = z then suffixWeight A p.1 p.2 else 0) (fun u ↦ by
          change (if u (Fin.last (k + 1)) = z then
              A x (u 0) * suffixWeight A (u 0) (fun i ↦ u i.succ) else 0) =
            A x (u 0) * (if u (Fin.last k).succ = z then
              suffixWeight A (u 0) (fun i ↦ u i.succ) else 0)
          rw [Fin.succ_last]; split_ifs <;> ring), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih]; rw [pow_succ' A (k + 1), Matrix.mul_apply]
private noncomputable def condSuffixExp (A : Matrix V V ℝ) (x : V) {L : ℕ}
    (g : (Fin L → V) → ℝ) : ℝ := ∑ w : Fin L → V, suffixWeight A x w * g w
private theorem condSuffixExp_append_left_sub_le {A : Matrix V V ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1) {a b : ℕ}
    {g : (Fin (a + b) → V) → ℝ} {c : Fin (a + b) → ℝ}
    (hbd : ∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |g w - g w'| ≤ c i) (z : V) (u u' : Fin a → V) :
    |condSuffixExp A z (fun v ↦ g (Fin.append u v)) -
      condSuffixExp A z (fun v ↦ g (Fin.append u' v))| ≤ ∑ j : Fin a, c (Fin.castAdd b j) := by
  simp only [condSuffixExp, ← Finset.sum_sub_distrib, ← mul_sub]
  have hsum : ∑ v : Fin b → V, suffixWeight A z v * ∑ j : Fin a, c (Fin.castAdd b j) =
      ∑ j : Fin a, c (Fin.castAdd b j) := by
    rw [← Finset.sum_mul, sum_suffixWeight_eq_one hA_row, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ ↦ ?_).trans hsum.le)
  rw [abs_mul, abs_of_nonneg (suffixWeight_nonneg hA_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left
    (abs_sub_le_sum_of_bounded_diff (bd_append_left hbd v) u u') (suffixWeight_nonneg hA_nonneg _ _)
private theorem bridge_row_sum [DecidableEq V] {A : Matrix V V ℝ} {W : V → V → ℝ}
    {t₀ : ℕ} {x x' : V} (hW0R : ∀ {z z' : V}, (A ^ (t₀ + 1)) x' z' = 0 → W z z' = 0)
    (hW_row : ∀ z, ∑ z', W z z' = (A ^ (t₀ + 1)) x z)
    (hsw0 : ∀ {u : Fin (t₀ + 1) → V}, (A ^ (t₀ + 1)) x (u (Fin.last t₀)) = 0 →
      suffixWeight A x u = 0) (u : Fin (t₀ + 1) → V) :
    (∑ u' : Fin (t₀ + 1) → V,
      if (A ^ (t₀ + 1)) x (u (Fin.last t₀)) = 0 ∨ (A ^ (t₀ + 1)) x' (u' (Fin.last t₀)) = 0 then 0
      else W (u (Fin.last t₀)) (u' (Fin.last t₀)) *
        (suffixWeight A x u / (A ^ (t₀ + 1)) x (u (Fin.last t₀))) *
        (suffixWeight A x' u' / (A ^ (t₀ + 1)) x' (u' (Fin.last t₀)))) = suffixWeight A x u := by
  let term : (Fin (t₀ + 1) → V) → ℝ := fun u' ↦
    if (A ^ (t₀ + 1)) x (u (Fin.last t₀)) = 0 ∨ (A ^ (t₀ + 1)) x' (u' (Fin.last t₀)) = 0 then 0
    else W (u (Fin.last t₀)) (u' (Fin.last t₀)) *
      (suffixWeight A x u / (A ^ (t₀ + 1)) x (u (Fin.last t₀))) *
      (suffixWeight A x' u' / (A ^ (t₀ + 1)) x' (u' (Fin.last t₀)))
  change ∑ u' : Fin (t₀ + 1) → V, term u' = suffixWeight A x u
  by_cases hp0 : (A ^ (t₀ + 1)) x (u (Fin.last t₀)) = 0
  · simp [term, hp0, hsw0 hp0]
  · have hinner (z' : V) : (∑ u' : Fin (t₀ + 1) → V, if u' (Fin.last t₀) = z' then term u' else 0) =
        W (u (Fin.last t₀)) z' * (suffixWeight A x u / (A ^ (t₀ + 1)) x (u (Fin.last t₀))) := by
      by_cases hq0 : (A ^ (t₀ + 1)) x' z' = 0
      · have h0 (u' : Fin (t₀ + 1) → V) : (if u' (Fin.last t₀) = z' then term u' else 0) = 0 := by
          by_cases h : u' (Fin.last t₀) = z' <;> simp [term, h, hq0]
        simp_rw [h0, Finset.sum_const_zero, hW0R hq0, zero_mul]
      · have hterm (u' : Fin (t₀ + 1) → V) : (if u' (Fin.last t₀) = z' then term u' else 0) =
            (W (u (Fin.last t₀)) z' * (suffixWeight A x u / (A ^ (t₀ + 1)) x (u (Fin.last t₀))) /
              (A ^ (t₀ + 1)) x' z') *
              (if u' (Fin.last t₀) = z' then suffixWeight A x' u' else 0) := by
          by_cases h : u' (Fin.last t₀) = z'
          · simp only [term, h, hp0, hq0, or_self, ↓reduceIte]; ring
          · simp [h]
        simp_rw [hterm, ← Finset.mul_sum, sum_suffixWeight_last_eq_pow x' z' t₀]
        exact div_mul_cancel₀ _ hq0
    rw [show (∑ u' : Fin (t₀ + 1) → V, term u') =
          ∑ z' : V, ∑ u' : Fin (t₀ + 1) → V, if u' (Fin.last t₀) = z' then term u' else 0 by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp,
      show ∑ z' : V, (∑ u' : Fin (t₀ + 1) → V, if u' (Fin.last t₀) = z' then term u' else 0) =
          suffixWeight A x u by
        simp_rw [hinner, ← Finset.sum_mul, hW_row]; exact mul_div_cancel₀ _ hp0]
private theorem exists_bridge_coupling [DecidableEq V] {A : Matrix V V ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1) (t₀ : ℕ) (x x' : V) :
    ∃ J : (Fin (t₀ + 1) → V) → (Fin (t₀ + 1) → V) → ℝ,
      (∀ u u', 0 ≤ J u u') ∧ (∀ u, ∑ u', J u u' = suffixWeight A x u) ∧
      (∀ u', ∑ u, J u u' = suffixWeight A x' u') ∧
      (∑ u, ∑ u', if u (Fin.last t₀) = u' (Fin.last t₀) then (0 : ℝ) else J u u') =
        tvDistVec (fun z ↦ (A ^ (t₀ + 1)) x z) (fun z ↦ (A ^ (t₀ + 1)) x' z) := by
  let p : V → ℝ := fun z ↦ (A ^ (t₀ + 1)) x z; let qd : V → ℝ := fun z ↦ (A ^ (t₀ + 1)) x' z
  have hAt := pow_mem_rowStochastic hA_nonneg hA_row (t₀ + 1)
  obtain ⟨W, hW_nonneg, hW_row, hW_col, hW_off⟩ := exists_maximal_coupling
    (fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hAt)
    (fun _ ↦ Matrix.nonneg_of_mem_rowStochastic hAt)
    (Matrix.sum_row_of_mem_rowStochastic hAt x) (Matrix.sum_row_of_mem_rowStochastic hAt x')
  have hW0L {z z' : V} (hz : p z = 0) : W z z' = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ hW_nonneg z w)).1 ((hW_row z).trans hz) z'
      (Finset.mem_univ z')
  have hW0R {z z' : V} (hz' : qd z' = 0) : W z z' = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ hW_nonneg w z')).1 ((hW_col z').trans hz') z
      (Finset.mem_univ z)
  have hsw0 (y : V) {u : Fin (t₀ + 1) → V} (hz : (A ^ (t₀ + 1)) y (u (Fin.last t₀)) = 0) :
      suffixWeight A y u = 0 := by
    have hsum0 := (sum_suffixWeight_last_eq_pow y (u (Fin.last t₀)) t₀).trans hz
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ ↦ by
      split_ifs <;> [exact suffixWeight_nonneg hA_nonneg y u'; exact le_rfl])).1 hsum0 u
      (Finset.mem_univ u)
  let J : (Fin (t₀ + 1) → V) → (Fin (t₀ + 1) → V) → ℝ := fun u u' ↦
    if p (u (Fin.last t₀)) = 0 ∨ qd (u' (Fin.last t₀)) = 0 then 0
    else W (u (Fin.last t₀)) (u' (Fin.last t₀)) *
      (suffixWeight A x u / p (u (Fin.last t₀))) * (suffixWeight A x' u' / qd (u' (Fin.last t₀)))
  have hcell (z z' : V) : (∑ u : Fin (t₀ + 1) → V, ∑ u' : Fin (t₀ + 1) → V,
      if u (Fin.last t₀) = z ∧ u' (Fin.last t₀) = z' then J u u' else 0) = W z z' := by
    by_cases hp0 : p z = 0
    · have h0 (u u' : Fin (t₀ + 1) → V) :
          (if u (Fin.last t₀) = z ∧ u' (Fin.last t₀) = z' then J u u' else 0) = 0 := by
        split_ifs with h <;> [simp [J, h.1, hp0]; rfl]
      simp_rw [h0, Finset.sum_const_zero, hW0L hp0]
    · by_cases hq0 : qd z' = 0
      · have h0 (u u' : Fin (t₀ + 1) → V) :
            (if u (Fin.last t₀) = z ∧ u' (Fin.last t₀) = z' then J u u' else 0) = 0 := by
          split_ifs with h <;> [simp [J, h.2, hq0]; rfl]
        simp_rw [h0, Finset.sum_const_zero, hW0R hq0]
      · have hfac (u u' : Fin (t₀ + 1) → V) :
            (if u (Fin.last t₀) = z ∧ u' (Fin.last t₀) = z' then J u u' else 0) =
              W z z' * ((if u (Fin.last t₀) = z then suffixWeight A x u else 0) / p z) *
                ((if u' (Fin.last t₀) = z' then suffixWeight A x' u' else 0) / qd z') := by
          by_cases hu : u (Fin.last t₀) = z <;> by_cases hu' : u' (Fin.last t₀) = z' <;>
            simp [J, hu, hu', hp0, hq0]
        simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_div]
        rw [sum_suffixWeight_last_eq_pow x' z' t₀, show (A ^ (t₀ + 1)) x' z' = qd z' from rfl,
          div_self hq0]
        simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_div]
        rw [sum_suffixWeight_last_eq_pow x z t₀, show (A ^ (t₀ + 1)) x z = p z from rfl,
          div_self hp0, mul_one]
  refine ⟨J, fun u u' ↦ by
      dsimp only [J]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (hW_nonneg _ _)
          (div_nonneg (suffixWeight_nonneg hA_nonneg x u)
            (Matrix.nonneg_of_mem_rowStochastic hAt)))
          (div_nonneg (suffixWeight_nonneg hA_nonneg x' u')
            (Matrix.nonneg_of_mem_rowStochastic hAt)),
    bridge_row_sum hW0R hW_row (hsw0 x), fun u' ↦ ?_, ?_⟩
  · refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
      (bridge_row_sum (W := fun z' z ↦ W z z') hW0L hW_col (hsw0 x') u')
    by_cases hp0 : (A ^ (t₀ + 1)) x (u (Fin.last t₀)) = 0
    · simp [J, p, qd, hp0]
    · by_cases hq0 : (A ^ (t₀ + 1)) x' (u' (Fin.last t₀)) = 0
      · simp [J, p, qd, hp0, hq0]
      · simp only [J, p, qd, hp0, hq0, or_self, ↓reduceIte]; ring
  · let F : ((Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V)) → (V × V) → ℝ := fun a b ↦
      if a.1 (Fin.last t₀) = b.1 ∧ a.2 (Fin.last t₀) = b.2 then
        (if b.1 = b.2 then 0 else J a.1 a.2) else 0
    have hpair (u u' : Fin (t₀ + 1) → V) :
        (if u (Fin.last t₀) = u' (Fin.last t₀) then (0 : ℝ) else J u u') =
          ∑ q : V × V, F (u, u') q := by
      rw [Fintype.sum_prod_type]
      have h1 (z : V) : (∑ z' : V, F (u, u') (z, z')) =
          if u (Fin.last t₀) = z then (if z = u' (Fin.last t₀) then 0 else J u u') else 0 := by
        by_cases hz : u (Fin.last t₀) = z <;> simp [F, hz]
      simp_rw [h1]; simp
    calc (∑ u : Fin (t₀ + 1) → V, ∑ u' : Fin (t₀ + 1) → V,
            if u (Fin.last t₀) = u' (Fin.last t₀) then (0 : ℝ) else J u u')
        = ∑ a : (Fin (t₀ + 1) → V) × (Fin (t₀ + 1) → V), ∑ b : V × V, F a b := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ hpair u u'
      _ = ∑ z : V, ∑ z' : V, if z = z' then (0 : ℝ) else W z z' := by
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
          rw [Fintype.sum_prod_type]; by_cases hzz : z = z'
          · simp [F, hzz]
          · simp only [F, hzz, ↓reduceIte]; exact hcell z z'
      _ = tvDistVec p qd := hW_off
private theorem abs_condSuffixExp_sub_le [DecidableEq V] {A : Matrix V V ℝ}
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1) (t₀ : ℕ) :
    ∀ (q : ℕ) (g : (Fin (q * (t₀ + 1)) → V) → ℝ) (c : Fin (q * (t₀ + 1)) → ℝ),
      (∀ i, 0 ≤ c i) → (∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |g w - g w'| ≤ c i) →
      ∀ x x' : V, |condSuffixExp A x g - condSuffixExp A x' g| ≤
        ∑ r : Fin q, pairwiseMixingDist A (t₀ + 1) ^ r.val *
          ∑ j : Fin (t₀ + 1), c ⟨r.val * (t₀ + 1) + j.val, by nlinarith [r.isLt, j.isLt]⟩ := by
  intro q; induction q with
  | zero =>
    intro g c _ _ x x'
    let w0 : Fin (0 * (t₀ + 1)) → V := fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul _) i)
    have h0 (y : V) : condSuffixExp A y g = g w0 := by
      rw [condSuffixExp, Fintype.sum_eq_single w0
        (fun w hw ↦ (hw (funext fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul _) i))).elim),
        suffixWeight_cast A y (Nat.zero_mul (t₀ + 1)) w0]; simp [suffixWeight]
    simp [h0]
  | succ q ih =>
    intro g c hc_nonneg hbd x x'
    let t := t₀ + 1; let ε := pairwiseMixingDist A t; have hlen : t + q * t = (q + 1) * t := by ring
    let g' : (Fin (t + q * t) → V) → ℝ := fun w ↦ g (fun i ↦ w (Fin.cast hlen.symm i))
    let c' : Fin (t + q * t) → ℝ := fun i ↦ c (Fin.cast hlen i)
    have hbd' := bd_cast hlen hbd
    have hcond_eq (z : V) : condSuffixExp A z g = ∑ u : Fin t → V, suffixWeight A z u *
        condSuffixExp A (u (Fin.last t₀)) (fun v : Fin (q * t) → V ↦ g' (Fin.append u v)) := by
      rw [show condSuffixExp A z g = condSuffixExp A z g' from
          Fintype.sum_equiv (finFunCastEquiv hlen.symm) _ _ fun w ↦ by
            rw [suffixWeight_cast A z hlen.symm w]; rfl,
        condSuffixExp, Fintype.sum_equiv (splitEquiv t (q * t)) (fun w ↦ suffixWeight A z w * g' w)
          (fun p ↦ suffixWeight A z (Fin.append p.1 p.2) * g' (Fin.append p.1 p.2))
          (fun w ↦ by rw [append_splitEquiv w]), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [suffixWeight_append A z t₀ (q * t) u, mul_assoc, ← Finset.mul_sum]; rfl
    obtain ⟨J, hJ_nonneg, hJ_row, hJ_col, hJ_off⟩ := exists_bridge_coupling hA_nonneg hA_row t₀ x x'
    have hJ_total : ∑ u : Fin t → V, ∑ u' : Fin t → V, J u u' = 1 :=
      (Finset.sum_congr rfl fun u _ ↦ hJ_row u).trans (sum_suffixWeight_eq_one hA_row x t)
    let S0 : ℝ := ∑ j : Fin t, c' (Fin.castAdd (q * t) j)
    let Stail : ℝ :=
      ∑ r : Fin q, ε ^ r.val * ∑ j : Fin t, c' (Fin.natAdd t ⟨r.val * t +
          j.val, by nlinarith [r.isLt, j.isLt]⟩)
    have hStail_nonneg : 0 ≤ Stail := Finset.sum_nonneg fun r _ ↦
      mul_nonneg (pow_nonneg (pairwiseMixingDist_nonneg A t) _)
        (Finset.sum_nonneg fun _ _ ↦ hc_nonneg _)
    have hdiff_eq : condSuffixExp A x g - condSuffixExp A x' g =
        ∑ u : Fin t → V, ∑ u' : Fin t → V, J u u' *
          (condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u v)) -
           condSuffixExp A (u' (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v))) := by
      rw [hcond_eq x, hcond_eq x']; simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
      · exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, hJ_row u]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u' _ ↦ by rw [← Finset.sum_mul, hJ_col u']
    have hterm_bound (u u' : Fin t → V) :
        |condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u v)) -
          condSuffixExp A (u' (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v))| ≤
          S0 + (if u (Fin.last t₀) = u' (Fin.last t₀) then (0 : ℝ) else Stail) := by
      rw [show condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u v)) -
            condSuffixExp A (u' (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v)) =
          (condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u v)) -
            condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v))) +
          (condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v)) -
            condSuffixExp A (u' (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v))) by ring]
      refine (abs_add_le _ _).trans
        (add_le_add (condSuffixExp_append_left_sub_le hA_nonneg hA_row hbd' _ u u') ?_)
      by_cases hlast : u (Fin.last t₀) = u' (Fin.last t₀)
      · simp [hlast]
      · simp only [hlast, ↓reduceIte]
        exact ih (fun v ↦ g' (Fin.append u' v)) (fun k ↦ c' (Fin.natAdd t k))
          (fun _ ↦ hc_nonneg _) (bd_append_right hbd' u') (u (Fin.last t₀)) (u' (Fin.last t₀))
    have hmain : |condSuffixExp A x g - condSuffixExp A x' g| ≤ S0 + ε * Stail := by
      rw [hdiff_eq]
      calc |∑ u : Fin t → V, ∑ u' : Fin t → V, J u u' *
              (condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u v)) -
               condSuffixExp A (u' (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v)))|
          ≤ ∑ u : Fin t → V, ∑ u' : Fin t → V,
              J u u' * (S0 + if u (Fin.last t₀) = u' (Fin.last t₀) then (0 : ℝ) else Stail) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u' _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (hJ_nonneg _ _)]
            exact mul_le_mul_of_nonneg_left (hterm_bound u u') (hJ_nonneg u u')
        _ = (∑ u : Fin t → V, ∑ u' : Fin t → V, J u u') * S0 +
            (∑ u : Fin t → V, ∑ u' : Fin t → V,
              if u (Fin.last t₀) = u' (Fin.last t₀) then (0 : ℝ) else J u u') * Stail := by
            simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
            · simp_rw [← Finset.sum_mul]
            · simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦
                Finset.sum_congr rfl fun u' _ ↦ by split_ifs <;> ring
        _ ≤ S0 + ε * Stail := by
            rw [hJ_total, one_mul, hJ_off]; gcongr
            exact tvDistVec_pow_le_pairwiseMixingDist A t x x'
    refine hmain.trans (le_of_eq ?_); rw [Fin.sum_univ_succ]; congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul, zero_mul, zero_add, S0, c']
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Fin.val_succ, pow_succ', mul_assoc]
      change ε * (ε ^ r.val * ∑ j : Fin t, c' (Fin.natAdd t ⟨r.val * t + j.val, _⟩)) =
        ε * (ε ^ r.val * ∑ j : Fin t, c ⟨(r.val + 1) * t + j.val, _⟩)
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c']; congr 1; ext; simp only [Fin.val_cast, Fin.val_natAdd]; ring
end FiniteSums

section SchurAndBlockMGF
private theorem sum_schur_osc_sq_le {m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (C : Fin m → ℝ) :
    ∑ k : Fin m, (C k +
        ∑ j : Fin m, if k.val < j.val then ε ^ (j.val - k.val - 1) * C j else 0) ^ 2 ≤
      ((2 - ε) / (1 - ε)) ^ 2 * ∑ k : Fin m, C k ^ 2 := by
  let K : Fin m → Fin m → ℝ := fun k j ↦
    if k = j then 1 else if k.val < j.val then ε ^ (j.val - k.val - 1) else 0
  have hK_nonneg (k j : Fin m) : 0 ≤ K k j := by
    dsimp only [K]; split_ifs <;> [exact zero_le_one; exact pow_nonneg hε0 _; exact le_rfl]
  have hD_eq (k : Fin m) : C k + ∑ j : Fin m,
      (if k.val < j.val then ε ^ (j.val - k.val - 1) * C j else 0) = ∑ j : Fin m, K k j * C j := by
    rw [show ∑ j : Fin m, K k j * C j = (∑ j : Fin m, if k = j then C j else 0) +
          (∑ j : Fin m, if k.val < j.val then ε ^ (j.val - k.val - 1) * C j else 0) by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [K]; by_cases hkj : k = j <;>
        [simp [hkj]; (simp only [hkj, ↓reduceIte, zero_add]; split_ifs <;> ring)]]; simp
  have hgeom : ∑ r ∈ Finset.range m, ε ^ r ≤ 1 / (1 - ε) := by
    rw [show ∑ r ∈ Finset.range m, ε ^ r = (1 - ε ^ m) / (1 - ε) by
      rw [geom_sum_eq hε1.ne, ← neg_div_neg_eq]; ring_nf,
      div_le_div_iff_of_pos_right (sub_pos.2 hε1)]; linarith [pow_nonneg hε0 m]
  have hR : (1 : ℝ) + 1 / (1 - ε) = (2 - ε) / (1 - ε) := by
    have : (1 - ε) ≠ 0 := (sub_pos.2 hε1).ne'; field_simp; ring
  have hsum_sub (S : Finset (Fin m)) (f : Fin m → ℕ)
      (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) (hbnd : ∀ a ∈ S, f a < m) :
      ∑ a ∈ S, ε ^ (f a) ≤ 1 / (1 - ε) :=
    (Finset.sum_image hinj).symm.le.trans ((Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr; exact Finset.mem_range.2 (hbnd a ha))
      (fun _ _ _ ↦ pow_nonneg hε0 _)).trans hgeom)
  have hrow (k : Fin m) : ∑ j : Fin m, K k j ≤ (2 - ε) / (1 - ε) := by
    rw [← hR, show ∑ j : Fin m, K k j =
        1 + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k.val < j.val), ε ^ (j.val - k.val - 1) by
      rw [Finset.sum_filter, show (1 : ℝ) = ∑ j : Fin m, if k = j then (1 : ℝ) else 0 by
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ k)], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [K]; by_cases hkj : k = j <;> simp [hkj]]
    gcongr; exact hsum_sub _ (fun j ↦ j.val - k.val - 1) (fun j₁ hj₁ j₂ hj₂ _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂; ext; omega)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega)
  have hcol (j : Fin m) : ∑ k : Fin m, K k j ≤ (2 - ε) / (1 - ε) := by
    rw [← hR, show ∑ k : Fin m, K k j =
        1 + ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < j.val), ε ^ (j.val - k.val - 1) by
      rw [Finset.sum_filter, show (1 : ℝ) = ∑ k : Fin m, if k = j then (1 : ℝ) else 0 by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [K]; by_cases hkj : k = j <;> simp [hkj]]
    gcongr; exact hsum_sub _ (fun k ↦ j.val - k.val - 1) (fun k₁ hk₁ k₂ hk₂ _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂; ext; omega)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega)
  simp_rw [hD_eq]
  have hcs (k : Fin m) :
      (∑ j : Fin m, K k j * C j) ^ 2 ≤ ((2 - ε) / (1 - ε)) * ∑ j : Fin m, K k j * C j ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun j ↦ Real.sqrt (K k j)) (fun j ↦ Real.sqrt (K k j) * C j)
    rw [show ∑ j : Fin m, Real.sqrt (K k j) * (Real.sqrt (K k j) * C j) = ∑ j : Fin m, K k j * C j
        from Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hK_nonneg k j)],
      show ∑ j : Fin m, Real.sqrt (K k j) ^ 2 = ∑ j : Fin m, K k j
        from Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hK_nonneg k j),
      show ∑ j : Fin m, (Real.sqrt (K k j) * C j) ^ 2 = ∑ j : Fin m, K k j * C j ^ 2
        from Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hK_nonneg k j)]] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (hrow k)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK_nonneg k j) (sq_nonneg _)))
  calc ∑ k : Fin m, (∑ j : Fin m, K k j * C j) ^ 2
      ≤ ∑ k : Fin m, ((2 - ε) / (1 - ε)) * ∑ j : Fin m, K k j * C j ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hcs k
    _ = ((2 - ε) / (1 - ε)) * ∑ j : Fin m, (∑ k : Fin m, K k j) * C j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ ≤ ((2 - ε) / (1 - ε)) ^ 2 * ∑ j : Fin m, C j ^ 2 := (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _))
        (div_nonneg (by linarith) (sub_pos.2 hε1).le)).trans
        (by rw [← Finset.mul_sum]; ring_nf; rfl)
private theorem sum_weight_mul_exp_sub_le {α : Type*} [Fintype α]
    {w : α → ℝ} (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1)
    {X : α → ℝ} {D : ℝ} (hosc : ∀ a a', |X a - X a'| ≤ D) (lam : ℝ) :
    ∑ a, w a * Real.exp (lam * (X a - ∑ a', w a' * X a')) ≤ Real.exp (D ^ 2 * lam ^ 2 / 8) := by
  let _ : MeasurableSpace α := ⊤
  let p : PMF α := PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nonneg a), hw_sum, ENNReal.ofReal_one])
  let μ : Measure α := p.toMeasure
  have hint (g : α → ℝ) : ∫ a, g a ∂μ = ∑ a, w a * g a := by
    rw [integral_fintype Integrable.of_finite]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Measure.real, show μ = p.toMeasure from rfl,
      PMF.toMeasure_apply_singleton p a MeasurableSpace.measurableSet_top]
    simp [p, ENNReal.toReal_ofReal (hw_nonneg a)]
  have hhoeff := MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le μ
    (measurable_of_countable X).aemeasurable hosc lam
  rw [hint, hint] at hhoeff; refine hhoeff.trans (le_of_eq ?_); congr 1; ring
private noncomputable def blockOsc {q t₀ : ℕ} (ε : ℝ) (c : Fin (q * (t₀ + 1)) → ℝ) (k : Fin q) :
    ℝ := (∑ j : Fin (t₀ + 1), c ⟨k.val * (t₀ + 1) + j.val, by nlinarith [k.isLt, j.isLt]⟩) +
  ∑ r : Fin q, if k.val < r.val then
    ε ^ (r.val - k.val - 1) * ∑ j : Fin (t₀ + 1), c ⟨r.val * (t₀ + 1) +
        j.val, by nlinarith [r.isLt, j.isLt]⟩
  else 0
private theorem abs_first_block_cond_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    {t₀ q : ℕ} {g : (Fin ((q + 1) * (t₀ + 1)) → V) → ℝ} {c : Fin ((q + 1) * (t₀ + 1)) → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hbd : ∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |g w - g w'| ≤ c i)
    (u u' : Fin (t₀ + 1) → V) :
    let hlen : (t₀ + 1) + q * (t₀ + 1) = (q + 1) * (t₀ + 1) := by ring
    let g' : (Fin ((t₀ + 1) + q * (t₀ + 1)) → V) → ℝ :=
      fun w ↦ g (fun i ↦ w (Fin.cast hlen.symm i))
    |condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u v)) -
      condSuffixExp A (u' (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v))| ≤
      blockOsc (pairwiseMixingDist A (t₀ + 1)) c 0 := by
  have hlen : (t₀ + 1) + q * (t₀ + 1) = (q + 1) * (t₀ + 1) := by ring
  let g' : (Fin ((t₀ + 1) + q * (t₀ + 1)) → V) → ℝ :=
    fun w ↦ g (fun i ↦ w (Fin.cast hlen.symm i))
  let c' : Fin ((t₀ + 1) + q * (t₀ + 1)) → ℝ := fun i ↦ c (Fin.cast hlen i)
  have hbd' := bd_cast hlen hbd; dsimp only [blockOsc]
  rw [show condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u v)) -
        condSuffixExp A (u' (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v)) =
      (condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u v)) -
        condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v))) +
      (condSuffixExp A (u (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v)) -
        condSuffixExp A (u' (Fin.last t₀)) (fun v ↦ g' (Fin.append u' v))) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (condSuffixExp_append_left_sub_le hA_nonneg hA_row hbd' _ u u').trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ext; simp
  · refine (abs_condSuffixExp_sub_le hA_nonneg hA_row t₀ q
      (fun v ↦ g' (Fin.append u' v)) (fun k ↦ c' (Fin.natAdd (t₀ + 1) k))
      (fun _ ↦ hc_nonneg _) (bd_append_right hbd' u') (u (Fin.last t₀)) (u' (Fin.last t₀))).trans
      (le_of_eq ?_)
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add,
      Fin.val_succ, Nat.zero_lt_succ, Nat.sub_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c']; congr 1; ext; simp only [Fin.val_cast, Fin.val_natAdd]; ring
private theorem blockOsc_tail_eq {q t₀ : ℕ} (ε : ℝ) (c : Fin ((q + 1) * (t₀ + 1)) → ℝ)
    (hlen : (t₀ + 1) + q * (t₀ + 1) = (q + 1) * (t₀ + 1)) (r : Fin q) :
    blockOsc ε (fun k : Fin (q * (t₀ + 1)) ↦ c (Fin.cast hlen (Fin.natAdd (t₀ + 1) k))) r =
      blockOsc ε c r.succ := by
  have hC (s : Fin q) : (∑ j : Fin (t₀ + 1), c (Fin.cast hlen
      (Fin.natAdd (t₀ + 1) ⟨s.val * (t₀ + 1) + j.val, by nlinarith [s.isLt, j.isLt]⟩))) =
      ∑ j : Fin (t₀ + 1), c ⟨(s.val + 1) * (t₀ + 1) + j.val, by nlinarith [s.isLt, j.isLt]⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by congr 1; ext; simp only [Fin.val_cast, Fin.val_natAdd]; ring
  dsimp only [blockOsc]; congr 1; · exact hC r
  · symm; rw [Fin.sum_univ_succ]
    simp only [Fin.val_succ, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add,
      Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> [rw [hC s]; rfl]
private theorem mgf_one_block_step {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    {t₀ q : ℕ} {W₀ : (Fin ((q + 1) * (t₀ + 1)) → V) → ℝ} {W₁ : (Fin (t₀ + 1) → V) → ℝ}
    (hW₁_nonneg : ∀ u, 0 ≤ W₁ u) (hW₁_sum : ∑ u, W₁ u = 1)
    (hsplit_W : ∀ (hlen : (t₀ + 1) + q * (t₀ + 1) = (q + 1) * (t₀ + 1))
      (u : Fin (t₀ + 1) → V) (v : Fin (q * (t₀ + 1)) → V),
      W₀ (fun i ↦ Fin.append u v (Fin.cast hlen.symm i)) =
        W₁ u * suffixWeight A (u (Fin.last t₀)) v)
    {g : (Fin ((q + 1) * (t₀ + 1)) → V) → ℝ} {c : Fin ((q + 1) * (t₀ + 1)) → ℝ}
    (hc_nonneg : ∀ i, 0 ≤ c i) (hbd : ∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |g w - g w'| ≤ c i)
    (lam : ℝ) (htail : ∀ (hlen : (t₀ + 1) + q * (t₀ + 1) = (q + 1) * (t₀ + 1))
      (u : Fin (t₀ + 1) → V),
      let g' : (Fin ((t₀ + 1) + q * (t₀ + 1)) → V) → ℝ :=
        fun w ↦ g (fun i ↦ w (Fin.cast hlen.symm i))
      ∑ v : Fin (q * (t₀ + 1)) → V, suffixWeight A (u (Fin.last t₀)) v *
        Real.exp (lam * (g' (Fin.append u v) -
          condSuffixExp A (u (Fin.last t₀)) (fun v' ↦ g' (Fin.append u v')))) ≤
        Real.exp ((lam ^ 2 / 8) *
          ∑ r : Fin q, blockOsc (pairwiseMixingDist A (t₀ + 1)) c r.succ ^ 2)) :
    ∑ w : Fin ((q + 1) * (t₀ + 1)) → V, W₀ w * Real.exp (lam * (g w - ∑ w', W₀ w' * g w')) ≤
      Real.exp ((lam ^ 2 / 8) *
        ∑ k : Fin (q + 1), blockOsc (pairwiseMixingDist A (t₀ + 1)) c k ^ 2) := by
  let t := t₀ + 1; let ε := pairwiseMixingDist A t; have hlen : t + q * t = (q + 1) * t := by ring
  let g' : (Fin (t + q * t) → V) → ℝ := fun w ↦ g (fun i ↦ w (Fin.cast hlen.symm i))
  let Φ : (Fin t → V) → ℝ := fun u ↦
    condSuffixExp A (u (Fin.last t₀)) (fun v : Fin (q * t) → V ↦ g' (Fin.append u v))
  have hW_cast (w : Fin (t + q * t) → V) :
      W₀ (fun i ↦ w (Fin.cast hlen.symm i)) = W₁ (splitEquiv t (q * t) w).1 *
        suffixWeight A ((splitEquiv t (q * t) w).1 (Fin.last t₀)) (splitEquiv t (q * t) w).2 := by
    simpa only [append_splitEquiv w] using
      hsplit_W hlen (splitEquiv t (q * t) w).1 (splitEquiv t (q * t) w).2
  have hmean_eq : ∑ w : Fin ((q + 1) * t) → V, W₀ w * g w = ∑ u : Fin t → V, W₁ u * Φ u := by
    rw [Fintype.sum_equiv (finFunCastEquiv hlen.symm)
        (fun w ↦ W₀ w * g w) (fun w ↦ W₀ (fun i ↦ w (Fin.cast hlen.symm i)) * g' w) (fun _ ↦ rfl),
      Fintype.sum_equiv (splitEquiv t (q * t))
        (fun w ↦ W₀ (fun i ↦ w (Fin.cast hlen.symm i)) * g' w)
        (fun p ↦ W₁ p.1 * suffixWeight A (p.1 (Fin.last t₀)) p.2 * g' (Fin.append p.1 p.2))
        (fun w ↦ by rw [hW_cast w, append_splitEquiv w]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
  rw [show ∑ w : Fin ((q + 1) * t) → V, W₀ w * Real.exp (lam * (g w - ∑ w', W₀ w' * g w')) =
        ∑ u : Fin t → V, W₁ u * Real.exp (lam * (Φ u - ∑ u', W₁ u' * Φ u')) *
          (∑ v : Fin (q * t) → V, suffixWeight A (u (Fin.last t₀)) v *
            Real.exp (lam * (g' (Fin.append u v) - Φ u))) by
      rw [Fintype.sum_equiv (finFunCastEquiv hlen.symm)
          (fun w ↦ W₀ w * Real.exp (lam * (g w - ∑ w', W₀ w' * g w')))
          (fun w ↦ W₀ (fun i ↦ w (Fin.cast hlen.symm i)) *
            Real.exp (lam * (g' w - ∑ w', W₀ w' * g w'))) (fun _ ↦ rfl), hmean_eq,
        Fintype.sum_equiv (splitEquiv t (q * t))
          (fun w ↦ W₀ (fun i ↦ w (Fin.cast hlen.symm i)) *
            Real.exp (lam * (g' w - ∑ u', W₁ u' * Φ u')))
          (fun p ↦ W₁ p.1 * suffixWeight A (p.1 (Fin.last t₀)) p.2 *
            Real.exp (lam * (g' (Fin.append p.1 p.2) - ∑ u', W₁ u' * Φ u')))
          (fun w ↦ by rw [hW_cast w, append_splitEquiv w]), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hexp : Real.exp (lam * (g' (Fin.append u v) - ∑ u', W₁ u' * Φ u')) =
          Real.exp (lam * (Φ u - ∑ u', W₁ u' * Φ u')) *
            Real.exp (lam * (g' (Fin.append u v) - Φ u)) := by rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring]
  calc ∑ u : Fin t → V, W₁ u * Real.exp (lam * (Φ u - ∑ u', W₁ u' * Φ u')) *
          (∑ v : Fin (q * t) → V, suffixWeight A (u (Fin.last t₀)) v *
            Real.exp (lam * (g' (Fin.append u v) - Φ u)))
      ≤ (∑ u : Fin t → V, W₁ u * Real.exp (lam * (Φ u - ∑ u', W₁ u' * Φ u'))) *
          Real.exp ((lam ^ 2 / 8) * ∑ r : Fin q, blockOsc ε c r.succ ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (htail hlen u) (mul_nonneg (hW₁_nonneg u) (Real.exp_pos _).le)
    _ ≤ Real.exp ((lam ^ 2 / 8) * ∑ k : Fin (q + 1), blockOsc ε c k ^ 2) :=
        (mul_le_mul_of_nonneg_right (sum_weight_mul_exp_sub_le hW₁_nonneg hW₁_sum
          (abs_first_block_cond_sub_le hA_nonneg hA_row hc_nonneg hbd) lam)
          (Real.exp_pos _).le).trans
          (le_of_eq (by rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring))
private theorem sum_suffixWeight_mul_exp_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1) (t₀ : ℕ) :
    ∀ (q : ℕ) (g : (Fin (q * (t₀ + 1)) → V) → ℝ) (c : Fin (q * (t₀ + 1)) → ℝ),
      (∀ i, 0 ≤ c i) → (∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |g w - g w'| ≤ c i) →
      ∀ (x : V) (lam : ℝ), ∑ w : Fin (q * (t₀ + 1)) → V,
          suffixWeight A x w * Real.exp (lam * (g w - condSuffixExp A x g)) ≤
        Real.exp ((lam ^ 2 / 8) *
          ∑ k : Fin q, blockOsc (pairwiseMixingDist A (t₀ + 1)) c k ^ 2) := by
  intro q; induction q with
  | zero =>
    intro g c _ _ x lam
    let w0 : Fin (0 * (t₀ + 1)) → V := fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul _) i)
    have huniq (w : Fin (0 * (t₀ + 1)) → V) : w = w0 :=
      funext fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul _) i)
    rw [condSuffixExp, Fintype.sum_eq_single w0 (fun w hw ↦ (hw (huniq w)).elim),
      Fintype.sum_eq_single w0 (fun w hw ↦ (hw (huniq w)).elim),
      suffixWeight_cast A x (Nat.zero_mul (t₀ + 1)) w0]; simp [suffixWeight]
  | succ q ih =>
    intro g c hc_nonneg hbd x lam
    refine mgf_one_block_step hA_nonneg hA_row
      (suffixWeight_nonneg hA_nonneg x) (sum_suffixWeight_eq_one hA_row x (t₀ + 1))
      (fun hlen u v ↦ by rw [← suffixWeight_cast A x hlen (Fin.append u v), suffixWeight_append])
      hc_nonneg hbd lam (fun hlen u ↦ ?_)
    refine (ih (fun v ↦ g (fun i ↦ Fin.append u v (Fin.cast hlen.symm i)))
      (fun k ↦ c (Fin.cast hlen (Fin.natAdd (t₀ + 1) k))) (fun _ ↦ hc_nonneg _)
      (bd_append_right (bd_cast hlen hbd) u) (u (Fin.last t₀)) lam).trans (le_of_eq ?_)
    congr 2; exact Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 2) (blockOsc_tail_eq _ c hlen r)
private theorem sum_pathWeight_mul_exp_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → ℝ} {A : Matrix V V ℝ} (hν_nonneg : ∀ v, 0 ≤ ν v) (hν_sum : ∑ v, ν v = 1)
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v, A u v = 1)
    {t₀ m : ℕ} (hdt : pairwiseMixingDist A (t₀ + 1) < 1)
    {f : (Fin (m * (t₀ + 1)) → V) → ℝ} {c : Fin (m * (t₀ + 1)) → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i)
    (hbd : ∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |f w - f w'| ≤ c i) (lam : ℝ) :
    ∑ w : Fin (m * (t₀ + 1)) → V, pathWeight ν A w *
        Real.exp (lam * (f w - ∑ w' : Fin (m * (t₀ + 1)) → V, pathWeight ν A w' * f w')) ≤
      Real.exp ((lam ^ 2 / 8) * (((t₀ + 1 : ℕ) : ℝ) *
        ((2 - pairwiseMixingDist A (t₀ + 1)) / (1 - pairwiseMixingDist A (t₀ + 1))) ^ 2 *
        ∑ i : Fin (m * (t₀ + 1)), c i ^ 2)) := by
  cases m with
  | zero =>
    let w0 : Fin (0 * (t₀ + 1)) → V := fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul _) i)
    have huniq (w : Fin (0 * (t₀ + 1)) → V) : w = w0 :=
      funext fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_mul _) i)
    rw [Fintype.sum_eq_single w0 (fun w hw ↦ (hw (huniq w)).elim),
      Fintype.sum_eq_single w0 (fun w hw ↦ (hw (huniq w)).elim),
      pathWeight_cast ν A (Nat.zero_mul (t₀ + 1)) w0]; simp [pathWeight]
  | succ q =>
    let t := t₀ + 1; let ε := pairwiseMixingDist A t
    let C : Fin (q + 1) → ℝ := fun k ↦
      ∑ j : Fin (t₀ + 1), c ⟨k.val * (t₀ + 1) + j.val, by nlinarith [k.isLt, j.isLt]⟩
    have hmgf_D : ∑ w : Fin ((q + 1) * t) → V,
          pathWeight ν A w * Real.exp (lam * (f w - ∑ w', pathWeight ν A w' * f w')) ≤
        Real.exp ((lam ^ 2 / 8) * ∑ k : Fin (q + 1), blockOsc ε c k ^ 2) := by
      refine mgf_one_block_step hA_nonneg hA_row
        (pathWeight_nonneg hν_nonneg hA_nonneg) (sum_pathWeight_eq_one hν_sum hA_row t)
        (fun hlen u v ↦ by rw [← pathWeight_cast ν A hlen (Fin.append u v), pathWeight_append])
        hc_nonneg hbd lam (fun hlen u ↦ ?_)
      refine (sum_suffixWeight_mul_exp_sub_le hA_nonneg hA_row t₀ q
        (fun v ↦ f (fun i ↦ Fin.append u v (Fin.cast hlen.symm i)))
        (fun k ↦ c (Fin.cast hlen (Fin.natAdd t k))) (fun _ ↦ hc_nonneg _)
        (bd_append_right (bd_cast hlen hbd) u) (u (Fin.last t₀)) lam).trans (le_of_eq ?_)
      congr 2; exact Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ 2) (blockOsc_tail_eq ε c hlen r)
    have hC_sq : ∑ k : Fin (q + 1), C k ^ 2 ≤ (t : ℝ) * ∑ i : Fin ((q + 1) * t), c i ^ 2 := by
      have hblock (k : Fin (q + 1)) : C k ^ 2 ≤ (t : ℝ) * ∑ j : Fin (t₀ + 1),
          c ⟨k.val * (t₀ + 1) + j.val, by nlinarith [k.isLt, j.isLt]⟩ ^ 2 := by
        simpa [C, t] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (t₀ + 1)))
          (fun _ ↦ (1 : ℝ)) (fun j ↦ c ⟨k.val * (t₀ + 1) + j.val, by nlinarith [k.isLt, j.isLt]⟩)
      refine (Finset.sum_le_sum fun k _ ↦ hblock k).trans (le_of_eq ?_)
      rw [← Finset.mul_sum]; congr 1
      rw [← Fintype.sum_prod_type (f := fun p : Fin (q + 1) × Fin (t₀ + 1) ↦
        c ⟨p.1.val * (t₀ + 1) + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩ ^ 2)]
      exact Fintype.sum_equiv finProdFinEquiv _ (fun i ↦ c i ^ 2) fun p ↦ by
        congr 2; ext; simp [finProdFinEquiv]; ring
    have hD_sum_le : ∑ k : Fin (q + 1), blockOsc ε c k ^ 2 ≤
        (t : ℝ) * ((2 - ε) / (1 - ε)) ^ 2 * ∑ i : Fin ((q + 1) * t), c i ^ 2 :=
      (sum_schur_osc_sq_le (pairwiseMixingDist_nonneg A t) hdt C).trans
        ((mul_le_mul_of_nonneg_left hC_sq (sq_nonneg _)).trans (le_of_eq (by dsimp only [ε]; ring)))
    exact hmgf_D.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD_sum_le (by positivity)))
end SchurAndBlockMGF

section MarkovChainBridge
section PathLawSums
variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private theorem integral_markovChainLaw_eq_sum_pathWeight
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v) (n : ℕ) (h : (Fin n → V) → ℝ) :
    ∫ ω, h (fun i : Fin n ↦ ω i) ∂TauCeti.Probability.markovChainLaw ν_meas κ =
      ∑ w : Fin n → V, pathWeight (fun v ↦ (ν_meas {v}).toReal) A w * h w := by
  let P := TauCeti.Probability.markovChainLaw ν_meas κ
  cases n with
  | zero =>
    rw [show (fun ω : ℕ → V ↦ h (fun i : Fin 0 ↦ ω i)) = fun _ ↦ h Fin.elim0 from
      funext fun _ ↦ congrArg h (funext fun i ↦ Fin.elim0 i), integral_const,
      Fintype.sum_eq_single Fin.elim0 (fun w hw ↦ (hw (funext fun i ↦ Fin.elim0 i)).elim)]
    simp [pathWeight, Measure.real]
  | succ m =>
    let proj : (ℕ → V) → (Fin (m + 1) → V) := fun ω i ↦ ω i.val
    have hproj : Measurable proj := by fun_prop
    rw [show (fun ω : ℕ → V ↦ h (fun i : Fin (m + 1) ↦ ω i)) = fun ω ↦ h (proj ω) from rfl,
      (integral_map hproj.aemeasurable (measurable_of_countable h).aestronglyMeasurable).symm,
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [smul_eq_mul]; congr 1
    rw [Measure.real, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_prod]; simp_rw [hκ, pathWeight, suffixWeight_eq_prod A w]
private theorem measureReal_markovChainLaw_eq_sum_pathWeight
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    (n : ℕ) (Q : (Fin n → V) → Prop) [DecidablePred Q] :
    (TauCeti.Probability.markovChainLaw ν_meas κ).real {ω | Q (fun i : Fin n ↦ ω i)} =
      ∑ w : Fin n → V, if Q w then pathWeight (fun v ↦ (ν_meas {v}).toReal) A w else 0 := by
  let P := TauCeti.Probability.markovChainLaw ν_meas κ
  have hset : MeasurableSet {ω : ℕ → V | Q (fun i : Fin n ↦ ω i)} :=
    (MeasurableSet.of_discrete (s := {w : Fin n → V | Q w})).preimage (by fun_prop)
  rw [← integral_indicator_one hset,
    show ∫ ω, ({ω | Q (fun i : Fin n ↦ ω i)} : Set (ℕ → V)).indicator (1 : (ℕ → V) → ℝ) ω ∂P =
        ∫ ω, (if Q (fun i : Fin n ↦ ω i) then (1 : ℝ) else 0) ∂P from
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hQ : Q (fun i : Fin n ↦ ω i) <;> simp [Set.indicator, hQ]),
    integral_markovChainLaw_eq_sum_pathWeight ν_meas κ hκ n (fun w ↦ if Q w then (1 : ℝ) else 0)]
  exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
private theorem probVec_of_measure (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] :
    (∀ v, 0 ≤ (ν_meas {v}).toReal) ∧ (∑ v, (ν_meas {v}).toReal = 1) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [← ENNReal.toReal_sum (fun v _ ↦ measure_ne_top _ _),
    ← measure_biUnion_finset (fun _ _ _ _ hvw ↦ Set.disjoint_singleton.2 hvw)
      (fun v _ ↦ measurableSet_singleton v),
    show (⋃ v ∈ (Finset.univ : Finset V), ({v} : Set V)) = Set.univ by ext v; simp,
    measure_univ, ENNReal.toReal_one]
private theorem rowStochastic_of_toReal_eq (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v) :
    (∀ u v, 0 ≤ A u v) ∧ (∀ u, ∑ v, A u v = 1) :=
  ⟨fun u v ↦ by rw [← hκ u v]; exact ENNReal.toReal_nonneg, fun u ↦ by
    simp_rw [← hκ u]; exact (probVec_of_measure (κ u)).2⟩
end PathLawSums

/-- **Degenerate zero-oscillation case of Markov chain McDiarmid's inequality.**
When `∑ i, c i ^ 2 = 0`, `f` is constant, so for every `0 < u` the deviation probability is `0`. -/
theorem markovChainLaw_measureReal_abs_sub_integral_ge_le_of_sum_sq_eq_zero
    {V : Type*} [MeasurableSpace V] (ν_meas : Measure V) [IsProbabilityMeasure ν_meas]
    (κ : Kernel V V) [IsMarkovKernel κ] {n : ℕ} {f : (Fin n → V) → ℝ} {c : Fin n → ℝ}
    (hbd : ∀ x y : Fin n → V, ∀ i : Fin n, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    (hc_zero : ∑ i : Fin n, c i ^ 2 = 0) {u : ℝ} (hu : 0 < u) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ
    P.real {ω | u ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} = 0 := by
  let P := TauCeti.Probability.markovChainLaw ν_meas κ
  have hc_each (i : Fin n) : c i = 0 := sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ sq_nonneg (c j))).1 hc_zero i (Finset.mem_univ i))
  obtain ⟨v₀⟩ := nonempty_of_isProbabilityMeasure ν_meas
  have hf_eq (ω : ℕ → V) : f (fun i ↦ ω i) = f (fun _ ↦ v₀) := by
    have h := abs_sub_le_sum_of_bounded_diff hbd (fun i ↦ ω i) (fun _ ↦ v₀)
    simp_rw [hc_each, Finset.sum_const_zero] at h; exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have hempty : {ω : ℕ → V | u ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hf_eq]
    simpa [P] using hu
  simp [P, hempty]

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private theorem markovChainLaw_measureReal_sub_integral_ge_le
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    {t : ℕ} (ht : 0 < t) (hdt : pairwiseMixingDist A t < 1)
    {n : ℕ} {f : (Fin n → V) → ℝ} {c : Fin n → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i)
    (hbd : ∀ x y : Fin n → V, ∀ i : Fin n, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {u : ℝ} (hu : 0 ≤ u) (hc_pos : 0 < ∑ i : Fin n, c i ^ 2) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ; let ε := pairwiseMixingDist A t
    P.real {ω | u ≤ f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P} ≤
      Real.exp (- 2 * u ^ 2 / ((t : ℝ) * ((2 - ε) / (1 - ε)) ^ 2 * ∑ i : Fin n, c i ^ 2)) := by
  classical
  obtain ⟨t₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨hA_nonneg, hA_row⟩ := rowStochastic_of_toReal_eq κ hκ
  obtain ⟨hν_nonneg, hν_sum⟩ := probVec_of_measure ν_meas
  let P := TauCeti.Probability.markovChainLaw ν_meas κ; let ν : V → ℝ := fun v ↦ (ν_meas {v}).toReal
  let ε := pairwiseMixingDist A (t₀ + 1); let m : ℕ := n / (t₀ + 1) + 1
  have hnm : n ≤ m * (t₀ + 1) := by
    dsimp only [m]; have := Nat.div_add_mod n (t₀ + 1)
    have := Nat.mod_lt n (Nat.succ_pos t₀); nlinarith
  let fPad : (Fin (m * (t₀ + 1)) → V) → ℝ := fun w ↦ f (fun i ↦ w (Fin.castLE hnm i))
  let cPad : Fin (m * (t₀ + 1)) → ℝ := fun i ↦ if h : i.val < n then c ⟨i.val, h⟩ else 0
  have hcPad_nonneg : ∀ i, 0 ≤ cPad i := fun i ↦ by
    dsimp only [cPad]; split_ifs with h <;> [exact hc_nonneg ⟨i.val, h⟩; exact le_rfl]
  have hbdPad : ∀ w w' i, (∀ j, j ≠ i → w j = w' j) → |fPad w - fPad w'| ≤ cPad i := by
    intro w w' i hdiff; dsimp only [fPad, cPad]
    by_cases hi : i.val < n
    · rw [dite_eq_left hi]; refine hbd _ _ ⟨i.val, hi⟩ fun j hj ↦ hdiff (Fin.castLE hnm j) fun hEq ↦
        hj (by ext; simpa using congrArg Fin.val hEq)
    · rw [dite_eq_right hi, show (fun j : Fin n ↦ w (Fin.castLE hnm j)) =
          (fun j : Fin n ↦ w' (Fin.castLE hnm j)) from funext fun j ↦
        hdiff (Fin.castLE hnm j) fun hEq ↦ hi (by
          have : j.val = i.val := by simpa using congrArg Fin.val hEq
          omega), sub_self, abs_zero]
  have hcPad_sq : ∑ i : Fin (m * (t₀ + 1)), cPad i ^ 2 = ∑ i : Fin n, c i ^ 2 := by
    rw [show ∑ i : Fin (m * (t₀ + 1)), cPad i ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m * (t₀ + 1)) ↦ i.val < n), cPad i ^ 2 by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [cPad]
      split_ifs <;> simp]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hEq ↦ by ext; simpa using congrArg Fin.val hEq)
      (fun j _ ↦ ⟨Fin.castLE hnm j, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩)
      (fun i hi ↦ by simp [cPad, (Finset.mem_filter.1 hi).2])
  let V_eff : ℝ := ((t₀ + 1 : ℕ) : ℝ) * ((2 - ε) / (1 - ε)) ^ 2 * ∑ i : Fin n, c i ^ 2
  have hV_pos : 0 < V_eff := mul_pos (mul_pos (Nat.cast_pos.2 (Nat.succ_pos t₀)) (sq_pos_of_pos
    (div_pos (by linarith [pairwiseMixingDist_nonneg A (t₀ + 1)]) (sub_pos.2 hdt)))) hc_pos
  let lam : ℝ := 4 * u / V_eff
  have hlam_nonneg : 0 ≤ lam := div_nonneg (mul_nonneg (by norm_num) hu) hV_pos.le
  let μ_f : ℝ := ∑ w' : Fin (m * (t₀ + 1)) → V, pathWeight ν A w' * fPad w'
  have hint_eq : ∫ ω', f (fun i ↦ ω' i) ∂P = μ_f :=
    integral_markovChainLaw_eq_sum_pathWeight ν_meas κ hκ (m * (t₀ + 1)) fPad
  have hprob_eq : P.real {ω | u ≤ f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P} =
      ∑ w : Fin (m * (t₀ + 1)) → V, if u ≤ fPad w - μ_f then pathWeight ν A w else 0 := by
    rw [hint_eq]; exact measureReal_markovChainLaw_eq_sum_pathWeight ν_meas κ hκ (m * (t₀ + 1))
      (fun w ↦ u ≤ fPad w - μ_f)
  have hmarkov : (∑ w : Fin (m * (t₀ + 1)) → V, if u ≤ fPad w - μ_f then pathWeight ν A w else 0) *
      Real.exp (lam * u) ≤
        ∑ w : Fin (m * (t₀ + 1)) → V, pathWeight ν A w * Real.exp (lam * (fPad w - μ_f)) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun w _ ↦ ?_; split_ifs with hge
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hge
        hlam_nonneg)) (pathWeight_nonneg hν_nonneg hA_nonneg w)
    · rw [zero_mul]; exact mul_nonneg (pathWeight_nonneg hν_nonneg hA_nonneg w) (Real.exp_pos _).le
  have hmgf : ∑ w : Fin (m * (t₀ + 1)) → V, pathWeight ν A w * Real.exp (lam * (fPad w - μ_f)) ≤
      Real.exp ((lam ^ 2 / 8) * V_eff) := by
    have h := sum_pathWeight_mul_exp_sub_le hν_nonneg hν_sum hA_nonneg hA_row hdt hcPad_nonneg
      hbdPad lam
    rw [hcPad_sq] at h; exact h
  change P.real {ω | u ≤ f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P} ≤
    Real.exp (- 2 * u ^ 2 / V_eff)
  rw [hprob_eq]
  calc (∑ w : Fin (m * (t₀ + 1)) → V, if u ≤ fPad w - μ_f then pathWeight ν A w else 0)
      ≤ (∑ w : Fin (m * (t₀ + 1)) → V, pathWeight ν A w * Real.exp (lam * (fPad w - μ_f))) *
          Real.exp (-(lam * u)) := by
        rw [Real.exp_neg]; exact (le_mul_inv_iff₀ (Real.exp_pos _)).2 hmarkov
    _ ≤ Real.exp (- 2 * u ^ 2 / V_eff) :=
        (mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le).trans (le_of_eq (by
          rw [← Real.exp_add]; congr 1
          dsimp only [lam]; have : V_eff ≠ 0 := hV_pos.ne'; field_simp; ring))

/-- **Paulin's Markov chain McDiarmid inequality (block-coupling form).**
For a homogeneous Markov chain on a finite state space `V` with transition kernel `κ` matching
stochastic matrix `A`, any initial probability measure `ν_meas`, any block length `t > 0` with
`pairwiseMixingDist A t < 1`, and any function `f : (Fin n → V) → ℝ` with coordinate bounded
differences `c : Fin n → ℝ` (`0 < ∑ i, c i ^ 2`), for every `u ≥ 0`, the deviation probability
is bounded by `2 * exp (- 2 * u^2 / (t * ((2 - d̄(t)) / (1 - d̄(t)))^2 * ∑ c_i^2))`. -/
theorem markovChainLaw_measureReal_abs_sub_integral_ge_le_of_pairwiseMixingDist
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    {t : ℕ} (ht : 0 < t) (hdt : pairwiseMixingDist A t < 1)
    {n : ℕ} {f : (Fin n → V) → ℝ} {c : Fin n → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i)
    (hbd : ∀ x y : Fin n → V, ∀ i : Fin n, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {u : ℝ} (hu : 0 ≤ u) (hc_pos : 0 < ∑ i : Fin n, c i ^ 2) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ; let ε := pairwiseMixingDist A t
    P.real {ω | u ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} ≤
      2 * Real.exp (- 2 * u ^ 2 / ((t : ℝ) * ((2 - ε) / (1 - ε)) ^ 2 * ∑ i : Fin n, c i ^ 2)) := by
  let P := TauCeti.Probability.markovChainLaw ν_meas κ
  have hupper := markovChainLaw_measureReal_sub_integral_ge_le ν_meas κ hκ ht hdt hc_nonneg hbd hu
    hc_pos
  have hbd_neg : ∀ x y : Fin n → V, ∀ i : Fin n, (∀ j, j ≠ i → x j = y j) →
      |(-f x) - (-f y)| ≤ c i := fun x y i h ↦ by
    rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]; exact hbd x y i h
  have hlower' : P.real {ω | u ≤ -(f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P)} ≤ Real.exp
      (- 2 * u ^ 2 / ((t : ℝ) * ((2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t)) ^ 2 *
        ∑ i : Fin n, c i ^ 2)) := by
    rw [show {ω : ℕ → V | u ≤ -(f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P)} =
          {ω : ℕ → V | u ≤ -f (fun i ↦ ω i) - ∫ ω', -f (fun i ↦ ω' i) ∂P} by
      ext ω; rw [integral_neg]; simp only [Set.mem_ofPred_eq, sub_neg_eq_add, neg_sub]
      constructor <;> intro h <;> linarith]
    exact markovChainLaw_measureReal_sub_integral_ge_le (f := fun x ↦ -f x) ν_meas κ hκ ht hdt
      hc_nonneg hbd_neg hu hc_pos
  exact TauCeti.measureReal_le_abs_le_add.trans
    ((add_le_add hupper hlower').trans (le_of_eq (by ring)))
private theorem exp_neg_two_sq_div_le {u S a b : ℝ} (ha : 0 < a) (hS : 0 < S) (hab : a ≤ b) :
    2 * Real.exp (- 2 * u ^ 2 / (a * S)) ≤ 2 * Real.exp (- 2 * u ^ 2 / (b * S)) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  rw [show -2 * u ^ 2 / (a * S) = -(2 * u ^ 2 / (a * S)) by ring,
    show -2 * u ^ 2 / (b * S) = -(2 * u ^ 2 / (b * S)) by ring, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha hS)
    (mul_le_mul_of_nonneg_right hab hS.le)

/-- **Paulin's Markov chain McDiarmid inequality with optimal constant `paulinMixingConst A`.**
Whenever `A` admits some `t > 0` with `pairwiseMixingDist A t < 1`, the tail bound holds with
Paulin's infimal mixing constant `paulinMixingConst A`. -/
theorem markovChainLaw_measureReal_abs_sub_integral_ge_le_of_paulinMixingConst
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    (hmix : ∃ t : ℕ, 0 < t ∧ pairwiseMixingDist A t < 1)
    {n : ℕ} {f : (Fin n → V) → ℝ} {c : Fin n → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i)
    (hbd : ∀ x y : Fin n → V, ∀ i : Fin n, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {u : ℝ} (hu : 0 ≤ u) (hc_pos : 0 < ∑ i : Fin n, c i ^ 2) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ
    P.real {ω | u ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} ≤
      2 * Real.exp (- 2 * u ^ 2 / (paulinMixingConst A * ∑ i : Fin n, c i ^ 2)) := by
  let P := TauCeti.Probability.markovChainLaw ν_meas κ
  let S : ℝ := ∑ i : Fin n, c i ^ 2; let τ₀ : ℝ := paulinMixingConst A
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le (by norm_num) (four_le_paulinMixingConst hmix)
  let T : Set ℝ := {τ : ℝ | ∃ t : ℕ, 0 < t ∧ pairwiseMixingDist A t < 1 ∧
    τ = (t : ℝ) * ((2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t)) ^ 2}
  have hT_nonempty : T.Nonempty := by obtain ⟨t, ht, hdt⟩ := hmix; exact ⟨_, t, ht, hdt, rfl⟩
  have hbound_eps (δ : ℝ) (hδ : 0 < δ) :
      P.real {ω | u ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} ≤
        2 * Real.exp (- 2 * u ^ 2 / ((τ₀ + δ) * S)) := by
    obtain ⟨τ, ⟨t, ht, hdt, rfl⟩, hτlt⟩ :=
      exists_lt_of_csInf_lt hT_nonempty (lt_add_of_pos_right τ₀ hδ)
    exact (markovChainLaw_measureReal_abs_sub_integral_ge_le_of_pairwiseMixingDist
      ν_meas κ hκ ht hdt hc_nonneg hbd hu hc_pos).trans
      (exp_neg_two_sq_div_le (mul_pos (Nat.cast_pos.2 ht) (sq_pos_of_pos
        (div_pos (by linarith [pairwiseMixingDist_nonneg A t]) (sub_pos.2 hdt)))) hc_pos hτlt.le)
  have htend_arg : Filter.Tendsto (fun k : ℕ ↦ τ₀ + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds τ₀) := by
    simpa [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcont : ContinuousAt (fun x : ℝ ↦ 2 * Real.exp (- 2 * u ^ 2 / (x * S))) τ₀ :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_id.mul continuousAt_const)
        (mul_pos hτ₀_pos hc_pos).ne'))
  exact ge_of_tendsto (hcont.tendsto.comp htend_arg)
    (Filter.Eventually.of_forall fun k ↦ hbound_eps (1 / ((k : ℝ) + 1)) (by positivity))
/-- **Standard mixing-time specialization of Paulin's Markov chain McDiarmid inequality.**
If `0 < t` and `mixingDist A μ t ≤ 1 / 4`, then `pairwiseMixingDist A t ≤ 1 / 2`, yielding the tail
bound with denominator `9 * t * ∑ i, c i ^ 2`. -/
theorem markovChainLaw_measureReal_abs_sub_integral_ge_le_of_mixingDist_le_quarter
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v)
    {μ : V → ℝ} {t : ℕ} (ht : 0 < t) (hmix : mixingDist A μ t ≤ 1 / 4)
    {n : ℕ} {f : (Fin n → V) → ℝ} {c : Fin n → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i)
    (hbd : ∀ x y : Fin n → V, ∀ i : Fin n, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {u : ℝ} (hu : 0 ≤ u) (hc_pos : 0 < ∑ i : Fin n, c i ^ 2) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ
    P.real {ω | u ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} ≤
      2 * Real.exp (- 2 * u ^ 2 / (9 * (t : ℝ) * ∑ i : Fin n, c i ^ 2)) := by
  have hdbar : pairwiseMixingDist A t ≤ 1 / 2 :=
    (pairwiseMixingDist_le_two_mul_mixingDist A μ t).trans (by linarith)
  have hdt : pairwiseMixingDist A t < 1 := lt_of_le_of_lt hdbar (by norm_num)
  have hd0 := pairwiseMixingDist_nonneg A t; have hden : 0 < 1 - pairwiseMixingDist A t :=
    sub_pos.2 hdt
  have hfrac_le : (2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t) ≤ 3 := by
    rw [div_le_iff₀ hden]; linarith
  have hfrac_pos : 0 < (2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t) :=
    div_pos (by linarith) hden
  have hsq_le : ((2 - pairwiseMixingDist A t) / (1 - pairwiseMixingDist A t)) ^ 2 ≤ 9 := by
    nlinarith
  exact (markovChainLaw_measureReal_abs_sub_integral_ge_le_of_pairwiseMixingDist
    ν_meas κ hκ ht hdt hc_nonneg hbd hu hc_pos).trans
    (exp_neg_two_sq_div_le (mul_pos (Nat.cast_pos.2 ht) (sq_pos_of_pos hfrac_pos)) hc_pos
      (by have : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht; nlinarith))
/-- **Mixing-time specialization with `9 * mixingTime A μ (1 / 4)`.**
When the chain mixes to `1 / 4` in some finite time and `0 < mixingTime A μ (1 / 4)`,
Paulin's McDiarmid inequality holds with constant `9 * mixingTime A μ (1 / 4)`. -/
theorem markovChainLaw_measureReal_abs_sub_integral_ge_le_of_mixingTime
    (ν_meas : Measure V) [IsProbabilityMeasure ν_meas] (κ : Kernel V V) [IsMarkovKernel κ]
    {A : Matrix V V ℝ} (hκ : ∀ u v, (κ u {v}).toReal = A u v) {μ : V → ℝ}
    (hex : ∃ t : ℕ, mixingDist A μ t ≤ 1 / 4) (htpos : 0 < mixingTime A μ (1 / 4))
    {n : ℕ} {f : (Fin n → V) → ℝ} {c : Fin n → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i)
    (hbd : ∀ x y : Fin n → V, ∀ i : Fin n, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {u : ℝ} (hu : 0 ≤ u) (hc_pos : 0 < ∑ i : Fin n, c i ^ 2) :
    let P := TauCeti.Probability.markovChainLaw ν_meas κ
    P.real {ω | u ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} ≤
      2 * Real.exp (- 2 * u ^ 2 / (9 * (mixingTime A μ (1 / 4) : ℝ) * ∑ i : Fin n, c i ^ 2)) :=
  markovChainLaw_measureReal_abs_sub_integral_ge_le_of_mixingDist_le_quarter
    ν_meas κ hκ htpos (mixingDist_mixingTime_le hex) hc_nonneg hbd hu hc_pos
end MarkovChainBridge
end PaulinMcDiarmid
/-! ### 3. Sharpness Counterexample for Unscaled Mixing Time -/
section SharpnessCounterexample
/-- **Sharpness counterexample refuting the literal unscaled `mixingTime A μ (1 / 4)` factor.**
For the reversible two-state chain on `Fin 2` with `A = Matrix.of (fun i j ↦ if i = j then 3 / 4
else 1 / 4)` and uniform stationary distribution `μ = fun _ ↦ 1 / 2`, `mixingTime A μ (1 / 4) = 1`,
yet for `n = 2`, `f y = (if y 0 = 0 then 1 else 0) + (if y 1 = 0 then 1 else 0)`, `c = 1`, `u = 1`,
`∫ ω, f (fun i ↦ ω i) ∂P = 1` and `P.real {ω | 1 ≤ |f (fun i ↦ ω i) - 1|} = 3 / 4 > 2 / exp 1`. -/
theorem exists_counterexample_literal_mixingTime_mcdiarmid :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 2 → ℝ)
      (μ_meas : Measure (Fin 2)) (_ : IsProbabilityMeasure μ_meas)
      (κ : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel κ) (f : (Fin 2 → Fin 2) → ℝ) (c : Fin 2 → ℝ),
      (∀ u v, 0 ≤ A u v) ∧ (∀ u, ∑ v, A u v = 1) ∧ (∀ v, 0 ≤ μ v) ∧ (∑ v, μ v = 1) ∧
      (∀ u v, μ u * A u v = μ v * A v u) ∧ (∀ v, ∑ u, μ u * A u v = μ v) ∧
      (∀ v, (μ_meas {v}).toReal = μ v) ∧ (∀ u v, (κ u {v}).toReal = A u v) ∧
      mixingTime A μ (1 / 4) = 1 ∧ (∀ i, 0 ≤ c i) ∧
      (∀ x y : Fin 2 → Fin 2, ∀ i : Fin 2, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) ∧
      (∫ ω, f (fun i ↦ ω i) ∂TauCeti.Probability.markovChainLaw μ_meas κ = 1) ∧
      ((TauCeti.Probability.markovChainLaw μ_meas κ).real {ω | (1 : ℝ) ≤ |f (fun i ↦ ω i) -
          ∫ ω', f (fun i ↦ ω' i) ∂TauCeti.Probability.markovChainLaw μ_meas κ|} = 3 / 4) ∧
      2 * Real.exp (- 2 * (1 : ℝ) ^ 2 / ((mixingTime A μ (1 / 4) : ℝ) * ∑ i : Fin 2, c i ^ 2)) <
        (TauCeti.Probability.markovChainLaw μ_meas κ).real {ω | (1 : ℝ) ≤ |f (fun i ↦ ω i) -
            ∫ ω', f (fun i ↦ ω' i) ∂TauCeti.Probability.markovChainLaw μ_meas κ|} := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 3 / 4 else 1 / 4
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hA_nonneg : ∀ u v : Fin 2, 0 ≤ A u v := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> norm_num [A]
  have hA_row : ∀ u : Fin 2, ∑ v : Fin 2, A u v = 1 := fun u ↦ by
    fin_cases u <;> norm_num [Fin.sum_univ_two, A]
  have hμ_nonneg : ∀ v : Fin 2, 0 ≤ μ v := fun _ ↦ by norm_num [μ]
  have hμ_sum : ∑ v : Fin 2, μ v = 1 := by norm_num [Fin.sum_univ_two, μ]
  have hrev : ∀ u v : Fin 2, μ u * A u v = μ v * A v u := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> norm_num [A, μ]
  have hstat : ∀ v : Fin 2, ∑ u : Fin 2, μ u * A u v = μ v := fun v ↦ by
    fin_cases v <;> norm_num [Fin.sum_univ_two, A, μ]
  let p_μ : PMF (Fin 2) := PMF.ofFintype (fun v ↦ ENNReal.ofReal (μ v)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hμ_nonneg v), hμ_sum, ENNReal.ofReal_one])
  let μ_meas : Measure (Fin 2) := p_μ.toMeasure
  have hμ_meas : ∀ v : Fin 2, (μ_meas {v}).toReal = μ v := fun v ↦ by
    rw [show μ_meas = p_μ.toMeasure from rfl, PMF.toMeasure_apply_singleton p_μ v (by simp)]
    simp [p_μ, ENNReal.toReal_ofReal (hμ_nonneg v)]
  let M_raw : Matrix (Fin 2) (Fin 2) ℝ≥0 := fun u v ↦ ⟨A u v, hA_nonneg u v⟩
  let κ : Kernel (Fin 2) (Fin 2) := Matrix.rowStochastic.toKernel
    ⟨M_raw, (Matrix.mem_rowStochastic_iff_sum (M := M_raw)).2 ⟨fun _ _ ↦ NNReal.zero_le_coe,
      fun u ↦ NNReal.eq (by rw [NNReal.coe_sum, NNReal.coe_one]; exact hA_row u)⟩⟩
  have hκ : ∀ u v : Fin 2, (κ u {v}).toReal = A u v := fun u v ↦ by
    rw [Matrix.rowStochastic.toKernel_apply_singleton]; rfl
  let P := TauCeti.Probability.markovChainLaw μ_meas κ
  have hd0 : mixingDist A μ 0 = 1 / 2 := le_antisymm ((mixingDist_le_iff (by norm_num)).2 fun x ↦ by
      fin_cases x <;> norm_num [tvDistVec_apply, Fin.sum_univ_two, Matrix.one_apply, μ])
    (by rw [show (1 / 2 : ℝ) = tvDistVec (fun y ↦ (A ^ 0) 0 y) μ by
          norm_num [tvDistVec_apply, Fin.sum_univ_two, Matrix.one_apply, μ]]
        exact tvDistVec_pow_le_mixingDist A μ 0 0)
  have hd1 : mixingDist A μ 1 ≤ 1 / 4 := (mixingDist_le_iff (by norm_num)).2 fun x ↦ by
    fin_cases x <;> norm_num [tvDistVec_apply, Fin.sum_univ_two, A, μ]
  have htmix : mixingTime A μ (1 / 4) = 1 := by
    have hle1 := mixingTime_le hd1; have hne0 : mixingTime A μ (1 / 4) ≠ 0 := fun h0 ↦ by
      have hmem := mixingDist_mixingTime_le ⟨1, hd1⟩; rw [h0, hd0] at hmem; norm_num at hmem
    omega
  let f : (Fin 2 → Fin 2) → ℝ := fun y ↦ (if y 0 = 0 then 1 else 0) + (if y 1 = 0 then 1 else 0)
  let c : Fin 2 → ℝ := fun _ ↦ 1
  have hbd : ∀ x y : Fin 2 → Fin 2, ∀ i : Fin 2, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i := by
    intro x y i hdiff; fin_cases i
    · have h1 := hdiff 1 (by decide); dsimp only [f, c]; rw [h1]; split_ifs <;> norm_num
    · have h0 := hdiff 0 (by decide); dsimp only [f, c]; rw [h0]; split_ifs <;> norm_num
  have hpw_eq (w : Fin 2 → Fin 2) :
      pathWeight (fun v ↦ (μ_meas {v}).toReal) A w = μ (w 0) * A (w 0) (w 1) := by
    simp [pathWeight, suffixWeight, hμ_meas]
  let e2 : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 := (finSuccEquiv 1).trans (Equiv.prodCongr (Equiv.refl _)
    { toFun := fun g ↦ g 0, invFun := fun v _ ↦ v,
      left_inv := fun g ↦ by funext i; rw [Fin.fin_one_eq_zero i], right_inv := fun _ ↦ rfl })
  have hint_f : ∫ ω, f (fun i ↦ ω i) ∂P = 1 := by
    rw [integral_markovChainLaw_eq_sum_pathWeight μ_meas κ hκ 2 f]; simp_rw [hpw_eq]
    rw [Fintype.sum_equiv e2 (fun w ↦ μ (w 0) * A (w 0) (w 1) * f w)
        (fun p ↦ μ p.1 * A p.1 p.2 * f (Fin.cons p.1 (fun _ ↦ p.2))) (fun w ↦ by
          change μ (w 0) * A (w 0) (w 1) * f w = μ (w 0) * A (w 0) (w 1) * f (e2.symm (e2 w))
          rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type]; norm_num [Fin.sum_univ_two, A, μ, f]
  have hprob_f : P.real {ω | (1 : ℝ) ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} = 3 / 4 := by
    rw [hint_f, measureReal_markovChainLaw_eq_sum_pathWeight μ_meas κ hκ 2
      (fun w ↦ (1 : ℝ) ≤ |f w - 1|)]; simp_rw [hpw_eq]
    rw [Fintype.sum_equiv e2 (fun w ↦ if (1 : ℝ) ≤ |f w - 1| then μ (w 0) * A (w 0) (w 1) else 0)
        (fun p ↦ if (1 : ℝ) ≤ |f (Fin.cons p.1 (fun _ ↦ p.2)) - 1| then μ p.1 * A p.1 p.2 else 0)
        (fun w ↦ by
          change (if (1 : ℝ) ≤ |f w - 1| then μ (w 0) * A (w 0) (w 1) else 0) =
            if (1 : ℝ) ≤ |f (e2.symm (e2 w)) - 1| then μ (w 0) * A (w 0) (w 1) else 0
          rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type]; norm_num [Fin.sum_univ_two, A, μ, f]
  have hfail :
      2 * Real.exp (- 2 * (1 : ℝ) ^ 2 / ((mixingTime A μ (1 / 4) : ℝ) * ∑ i : Fin 2, c i ^ 2)) <
        P.real {ω | (1 : ℝ) ≤ |f (fun i ↦ ω i) - ∫ ω', f (fun i ↦ ω' i) ∂P|} := by
    rw [htmix, hprob_f, show ∑ i : Fin 2, c i ^ 2 = 2 by norm_num [Fin.sum_univ_two, c],
      Nat.cast_one, show - 2 * (1 : ℝ) ^ 2 / (1 * 2) = -1 by norm_num, Real.exp_neg,
      show 2 * (Real.exp 1)⁻¹ = 2 / Real.exp 1 from div_eq_mul_inv 2 (Real.exp 1),
      div_lt_iff₀ (Real.exp_pos 1)]
    linarith [show (2.7 : ℝ) < Real.exp 1 from lt_trans (by norm_num) Real.exp_one_gt_d9]
  exact ⟨A, μ, μ_meas, inferInstance, κ, inferInstance, f, c, hA_nonneg, hA_row, hμ_nonneg, hμ_sum,
    hrev, hstat, hμ_meas, hκ, htmix, fun _ ↦ by norm_num [c], hbd, hint_f, hprob_f, hfail⟩
end SharpnessCounterexample
end ProbabilityTheory
