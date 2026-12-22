/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovChain.BottleneckMixing
public import PaperLib.Probability.MarkovChain.DobrushinSubmultiplicativity
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wilson's Monotone Grand Coupling and Parabolic Height Decay for Adjacent Transpositions

This module proves the polynomial $O(n^3 \log n)$ total-variation mixing-time bound for the
$\frac{1}{2}$-lazy adjacent transposition shuffle on `Equiv.Perm (Fin n)` ($n \ge 2$) via an
explicit monotone Markov coupling and parabolic threshold-height potential contraction:

1. **Adjacent sorting move and grand pair coupling** (`sortMove`, `wilsonCouplingMatrix`): at
   each step, choosing $i \in \mathrm{Fin}\,(n - 1)$ and an orientation $u \in \mathrm{Bool}$
   uniformly sorts positions $\{i, i + 1\}$ ascending ($u = \mathrm{true}$) or descending
   ($u = \mathrm{false}$). Its coordinate marginals equal `lazySwapMatrix n`.
2. **Threshold heights and Bruhat order** (`thresholdHeight`, `bruhatLe`): the prefix rank
   counts $H_k(\sigma, m) = |\{a < m : \sigma(a) \le k\}|$ induce a partial order $\preceq$ with
   top element $1$ preserved by `sortMove`, satisfying exact $\min$/$\max$ update laws.
3. **Parabolic height potential contraction** (`parabolicWeight`, `heightPotential`): using weights
   $w_n(m) = m(n - m)$, discrete summation by parts gives exact one-step contraction factor
   $1 - 4 / (n^2(n - 1))$, yielding $t_{\mathrm{mix}}(\frac{1}{4}) \le 4 n^3 \log n$.

## Main declarations

* `PaperLib.Probability.swapAdj`, `PaperLib.Probability.lazySwapMatrix`,
  `PaperLib.Probability.sortMove`, `PaperLib.Probability.thresholdHeight`,
  `PaperLib.Probability.bruhatLe`, `PaperLib.Probability.wilsonCouplingMatrix`
* `PaperLib.Probability.isStochasticMatrix_wilsonCouplingMatrix`,
  `PaperLib.Probability.pow_wilsonCouplingMatrix_fst_marginal`,
  `PaperLib.Probability.pow_wilsonCouplingMatrix_snd_marginal`,
  `PaperLib.Probability.bruhatLe_antisymm`, `PaperLib.Probability.bruhatLe_one`,
  `PaperLib.Probability.bruhatLe_sortMove`,
  `PaperLib.Probability.thresholdHeight_sortMove_true_add_false`
* `PaperLib.Probability.parabolicWeight`, `PaperLib.Probability.heightPotential`,
  `PaperLib.Probability.heightPotential_step_expectation_le`,
  `PaperLib.Probability.heightPotential_pow_expectation_le`,
  `PaperLib.Probability.tvDistVec_lazyAdjTranspositionMatrix_le_quarter`,
  `PaperLib.Probability.mixingTime_lazyAdjTranspositionMatrix_le`

## References

- D. B. Wilson, "Mixing times of Lozenge tiling and card shuffling Markov chains,"
  *Ann. Appl. Probab.* **14** (2004), no. 1, 274–325.
-/

open scoped BigOperators Matrix
open Finset Matrix ProbabilityTheory

namespace PaperLib.Probability

public section

/-! ### 1. Oriented Adjacent Swaps, Marginal Shuffle, and Pair Coupling -/

section CouplingDefinition

/-- Adjacent transposition `(i, i + 1)` on `Fin n`. -/
def swapAdj (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

theorem swapAdj_def (n : ℕ) (i : Fin (n - 1)) :
    swapAdj n i = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  unfold swapAdj; rfl

/-- The $\frac{1}{2}$-lazy adjacent transposition transition matrix on `Equiv.Perm (Fin n)`. -/
noncomputable def lazySwapMatrix (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ :=
  Matrix.of fun σ τ ↦
    (1 / 2 : ℝ) * ((if σ = τ then 1 else 0) +
      (1 / ((n - 1 : ℕ) : ℝ)) *
        ((Finset.univ.filter fun i : Fin (n - 1) ↦ σ * swapAdj n i = τ).card : ℝ))

theorem lazySwapMatrix_def (n : ℕ) :
    lazySwapMatrix n = Matrix.of fun σ τ ↦
      (1 / 2 : ℝ) * ((if σ = τ then 1 else 0) +
        (1 / ((n - 1 : ℕ) : ℝ)) *
          ((Finset.univ.filter fun i : Fin (n - 1) ↦ σ * swapAdj n i = τ).card : ℝ)) := by
  unfold lazySwapMatrix; rfl

/-- Oriented adjacent swap move at position `i`: sorts positions `{i, i + 1}` ascending if
`u = true`, and descending if `u = false`. -/
def sortMove (n : ℕ) (i : Fin (n - 1)) (u : Bool) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  if u then
    (if σ ⟨i.val + 1, by omega⟩ < σ ⟨i.val, by omega⟩ then σ * swapAdj n i else σ)
  else
    (if σ ⟨i.val, by omega⟩ < σ ⟨i.val + 1, by omega⟩ then σ * swapAdj n i else σ)

theorem sortMove_def (n : ℕ) (i : Fin (n - 1)) (u : Bool) (σ : Equiv.Perm (Fin n)) :
    sortMove n i u σ =
      if u then
        (if σ ⟨i.val + 1, by omega⟩ < σ ⟨i.val, by omega⟩ then σ * swapAdj n i else σ)
      else
        (if σ ⟨i.val, by omega⟩ < σ ⟨i.val + 1, by omega⟩ then σ * swapAdj n i else σ) := by
  unfold sortMove; rfl

/-- Monotone pair transition matrix `K_n` on `Equiv.Perm (Fin n) × Equiv.Perm (Fin n)` choosing
`(i, u) ∈ Fin (n - 1) × Bool` uniformly and applying `sortMove n i u` to both coordinates. -/
noncomputable def wilsonCouplingMatrix (n : ℕ) :
    Matrix (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
      (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ℝ :=
  Matrix.of fun p q ↦
    (1 / (2 * ((n - 1 : ℕ) : ℝ))) *
      (((Finset.univ : Finset (Fin (n - 1) × Bool)).filter fun r ↦
        (sortMove n r.1 r.2 p.1, sortMove n r.1 r.2 p.2) = q).card : ℝ)

theorem wilsonCouplingMatrix_def (n : ℕ) :
    wilsonCouplingMatrix n = Matrix.of fun p q ↦
      (1 / (2 * ((n - 1 : ℕ) : ℝ))) *
        (((Finset.univ : Finset (Fin (n - 1) × Bool)).filter fun r ↦
          (sortMove n r.1 r.2 p.1, sortMove n r.1 r.2 p.2) = q).card : ℝ) := by
  unfold wilsonCouplingMatrix; rfl

/-- Threshold height `H_k(σ, m) = #{a < m : σ a ≤ k}`. -/
def thresholdHeight (n : ℕ) (k : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin n ↦ a.val < m ∧ (σ a).val ≤ k).card

theorem thresholdHeight_def (n : ℕ) (k : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    thresholdHeight n k σ m =
      (Finset.univ.filter fun a : Fin n ↦ a.val < m ∧ (σ a).val ≤ k).card := by
  unfold thresholdHeight; rfl

/-- Componentwise threshold height order `σ ⪯ τ`: for all `k < n - 1` and all `m ≤ n`,
`thresholdHeight n k σ m ≤ thresholdHeight n k τ m`. -/
def bruhatLe (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : ℕ, k < n - 1 → ∀ m : ℕ, m ≤ n → thresholdHeight n k σ m ≤ thresholdHeight n k τ m

theorem bruhatLe_def (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    bruhatLe n σ τ =
      ∀ k : ℕ, k < n - 1 → ∀ m : ℕ, m ≤ n →
        thresholdHeight n k σ m ≤ thresholdHeight n k τ m := by
  unfold bruhatLe; rfl

@[simp]
theorem swapAdj_mul_self (n : ℕ) (i : Fin (n - 1)) :
    swapAdj n i * swapAdj n i = 1 := by
  rw [swapAdj_def, Equiv.swap_mul_self]

@[simp]
theorem bruhatLe_refl (n : ℕ) (σ : Equiv.Perm (Fin n)) : bruhatLe n σ σ :=
  fun _ _ _ _ ↦ le_rfl

end CouplingDefinition

/-! ### 2. Stochasticity, Exact Marginals, and Height-Order Preservation -/

section MarginalsAndBruhat

private lemma wilsonCouplingMatrix_apply (n : ℕ)
    (p q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    wilsonCouplingMatrix n p q =
      (1 / (2 * ((n - 1 : ℕ) : ℝ))) *
        ∑ r : Fin (n - 1) × Bool,
          if (sortMove n r.1 r.2 p.1, sortMove n r.1 r.2 p.2) = q then (1 : ℝ) else 0 := by
  rw [wilsonCouplingMatrix_def, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- For `n ≥ 2`, `wilsonCouplingMatrix n` is row-stochastic. -/
theorem isStochasticMatrix_wilsonCouplingMatrix {n : ℕ} (hn : 2 ≤ n) :
    IsStochasticMatrix (wilsonCouplingMatrix n) := by
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · rw [wilsonCouplingMatrix_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  · simp_rw [wilsonCouplingMatrix_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum :
        (∑ r : Fin (n - 1) × Bool, ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          if (sortMove n r.1 r.2 p.1, sortMove n r.1 r.2 p.2) = q then (1 : ℝ) else 0) =
          2 * ((n - 1 : ℕ) : ℝ) := by
      have hconst : ∀ r : Fin (n - 1) × Bool,
          (∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            if (sortMove n r.1 r.2 p.1, sortMove n r.1 r.2 p.2) = q then (1 : ℝ) else 0) = 1 :=
        fun r ↦ by simp
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hpos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      positivity
    rw [hsum, one_div_mul_cancel hpos.ne']

private lemma bool_sortMove_indicator_sum {n : ℕ} (i : Fin (n - 1))
    (σ σ' : Equiv.Perm (Fin n)) :
    (∑ u : Bool, if sortMove n i u σ = σ' then (1 : ℝ) else 0) =
      (if σ = σ' then (1 : ℝ) else 0) + (if σ * swapAdj n i = σ' then (1 : ℝ) else 0) := by
  rw [Fintype.sum_bool]
  have hne : σ ⟨i.val, by omega⟩ ≠ σ ⟨i.val + 1, by omega⟩ :=
    σ.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
  simp only [sortMove_def, ↓reduceIte]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hn : ¬ σ ⟨i.val + 1, by omega⟩ < σ ⟨i.val, by omega⟩ := lt_asymm hlt
    simp [hlt, hn]
  · have hn : ¬ σ ⟨i.val, by omega⟩ < σ ⟨i.val + 1, by omega⟩ := lt_asymm hgt
    simp [hgt, hn, add_comm]

private lemma wilsonCouplingMatrix_fst_marginal {n : ℕ} (hn : 2 ≤ n)
    (σ τ σ' : Equiv.Perm (Fin n)) :
    ∑ τ' : Equiv.Perm (Fin n), wilsonCouplingMatrix n (σ, τ) (σ', τ') = lazySwapMatrix n σ σ' := by
  simp_rw [wilsonCouplingMatrix_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin (n - 1) × Bool,
      (∑ τ' : Equiv.Perm (Fin n),
        if (sortMove n r.1 r.2 σ, sortMove n r.1 r.2 τ) = (σ', τ') then (1 : ℝ) else 0) =
        if sortMove n r.1 r.2 σ = σ' then 1 else 0 := fun r ↦ by
    by_cases h : sortMove n r.1 r.2 σ = σ'
    · simp [h]
    · simp [h]
  simp_rw [hinner, Fintype.sum_prod_type, bool_sortMove_indicator_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [lazySwapMatrix_def, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  field_simp

private lemma wilsonCouplingMatrix_snd_marginal {n : ℕ} (hn : 2 ≤ n)
    (σ τ τ' : Equiv.Perm (Fin n)) :
    ∑ σ' : Equiv.Perm (Fin n), wilsonCouplingMatrix n (σ, τ) (σ', τ') = lazySwapMatrix n τ τ' := by
  simp_rw [wilsonCouplingMatrix_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin (n - 1) × Bool,
      (∑ σ' : Equiv.Perm (Fin n),
        if (sortMove n r.1 r.2 σ, sortMove n r.1 r.2 τ) = (σ', τ') then (1 : ℝ) else 0) =
        if sortMove n r.1 r.2 τ = τ' then 1 else 0 := fun r ↦ by
    by_cases h : sortMove n r.1 r.2 τ = τ'
    · simp [h]
    · simp [h]
  simp_rw [hinner, Fintype.sum_prod_type, bool_sortMove_indicator_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [lazySwapMatrix_def, Matrix.of_apply, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  field_simp

/-- First-coordinate marginal of `wilsonCouplingMatrix n ^ t` at `(σ, τ)` equals row `σ` of
`lazySwapMatrix n ^ t`. -/
theorem pow_wilsonCouplingMatrix_fst_marginal {n : ℕ} (hn : 2 ≤ n) :
    ∀ (t : ℕ) (σ τ σ' : Equiv.Perm (Fin n)),
      ∑ τ' : Equiv.Perm (Fin n), (wilsonCouplingMatrix n ^ t) (σ, τ) (σ', τ') =
        (lazySwapMatrix n ^ t) σ σ'
  | 0, σ, τ, σ' => by
      simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]
      by_cases h : σ = σ'
      · subst h; simp
      · simp [h]
  | t + 1, σ, τ, σ' => by
      rw [pow_succ, pow_succ]
      simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
      calc ∑ τ', ∑ a, ∑ b, (wilsonCouplingMatrix n ^ t) (σ, τ) (a, b) *
              wilsonCouplingMatrix n (a, b) (σ', τ')
          = ∑ a, ∑ b, (wilsonCouplingMatrix n ^ t) (σ, τ) (a, b) *
              ∑ τ', wilsonCouplingMatrix n (a, b) (σ', τ') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ a, (∑ b, (wilsonCouplingMatrix n ^ t) (σ, τ) (a, b)) * lazySwapMatrix n a σ' := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp_rw [wilsonCouplingMatrix_fst_marginal hn a _ σ', ← Finset.sum_mul]
        _ = ∑ a, (lazySwapMatrix n ^ t) σ a * lazySwapMatrix n a σ' := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [pow_wilsonCouplingMatrix_fst_marginal hn t σ τ a]

/-- Second-coordinate marginal of `wilsonCouplingMatrix n ^ t` at `(σ, τ)` equals row `τ` of
`lazySwapMatrix n ^ t`. -/
theorem pow_wilsonCouplingMatrix_snd_marginal {n : ℕ} (hn : 2 ≤ n) :
    ∀ (t : ℕ) (σ τ τ' : Equiv.Perm (Fin n)),
      ∑ σ' : Equiv.Perm (Fin n), (wilsonCouplingMatrix n ^ t) (σ, τ) (σ', τ') =
        (lazySwapMatrix n ^ t) τ τ'
  | 0, σ, τ, τ' => by
      simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]
      by_cases h : τ = τ'
      · subst h; simp
      · simp [h]
  | t + 1, σ, τ, τ' => by
      rw [pow_succ, pow_succ]
      simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
      calc ∑ σ', ∑ a, ∑ b, (wilsonCouplingMatrix n ^ t) (σ, τ) (a, b) *
              wilsonCouplingMatrix n (a, b) (σ', τ')
          = ∑ a, ∑ b, (wilsonCouplingMatrix n ^ t) (σ, τ) (a, b) *
              ∑ σ', wilsonCouplingMatrix n (a, b) (σ', τ') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ b, (∑ a, (wilsonCouplingMatrix n ^ t) (σ, τ) (a, b)) * lazySwapMatrix n b τ' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp_rw [wilsonCouplingMatrix_snd_marginal hn _ b τ', ← Finset.sum_mul]
        _ = ∑ b, (lazySwapMatrix n ^ t) τ b * lazySwapMatrix n b τ' := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [pow_wilsonCouplingMatrix_snd_marginal hn t σ τ b]

@[simp]
theorem thresholdHeight_zero (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    thresholdHeight n k σ 0 = 0 := by
  simp [thresholdHeight_def]

private lemma thresholdHeight_succ (n k : ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    thresholdHeight n k σ (m + 1) =
      thresholdHeight n k σ m +
        if hm : m < n then (if (σ ⟨m, hm⟩).val ≤ k then 1 else 0) else 0 := by
  classical
  rw [thresholdHeight_def, thresholdHeight_def]
  by_cases hm : m < n
  · simp only [hm, ↓reduceDIte]
    let s : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.val < m ∧ (σ a).val ≤ k
    by_cases hval : (σ ⟨m, hm⟩).val ≤ k
    · simp only [hval, ↓reduceIte]
      have hset : (Finset.univ.filter fun a : Fin n ↦ a.val < m + 1 ∧ (σ a).val ≤ k) =
          insert ⟨m, hm⟩ s := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s]
        constructor
        · rintro ⟨ha1, ha2⟩
          by_cases ham : a.val = m
          · left; exact Fin.ext ham
          · right; exact ⟨by omega, ha2⟩
        · rintro (rfl | ⟨ha1, ha2⟩)
          · exact ⟨Nat.lt_succ_self m, hval⟩
          · exact ⟨by omega, ha2⟩
      have hnot : (⟨m, hm⟩ : Fin n) ∉ s := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, s]
        intro h; omega
      rw [hset, Finset.card_insert_of_notMem hnot]
    · simp only [hval, ↓reduceIte, add_zero]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha1, ha2⟩
        refine ⟨?_, ha2⟩
        by_contra hge
        have ham : a.val = m := by omega
        have heq : a = ⟨m, hm⟩ := Fin.ext ham
        exact hval (heq ▸ ha2)
      · rintro ⟨ha1, ha2⟩
        exact ⟨by omega, ha2⟩
  · simp only [hm, ↓reduceDIte, add_zero]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha1, ha2⟩
      have ha_n : a.val < n := a.isLt
      exact ⟨by omega, ha2⟩
    · rintro ⟨ha1, ha2⟩
      exact ⟨by omega, ha2⟩

private lemma thresholdHeight_n_eq_add_one {n k : ℕ} (hk : k < n) (σ : Equiv.Perm (Fin n)) :
    thresholdHeight n k σ n = k + 1 := by
  rw [thresholdHeight_def]
  have hflt : (Finset.univ.filter fun a : Fin n ↦ a.val < n ∧ (σ a).val ≤ k) =
      Finset.univ.filter fun a : Fin n ↦ (σ a).val ≤ k := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right a.isLt]
  rw [hflt]
  have himg : ((Finset.univ.filter fun a : Fin n ↦ (σ a).val ≤ k).image σ) =
      Finset.univ.filter fun b : Fin n ↦ b.val ≤ k := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hb; exact ⟨σ.symm b, by simpa using hb, by simp⟩
  have hcard1 := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ σ.injective] at hcard1
  rw [hcard1]
  have hbij : (Finset.univ.filter fun b : Fin n ↦ b.val ≤ k).card =
      (Finset.range (k + 1)).card := by
    refine Finset.card_nbij' (fun b ↦ b.val) (fun j ↦ if hj : j < n then ⟨j, hj⟩ else ⟨0, by omega⟩)
      ?_ ?_ ?_ ?_
    · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hb ⊢; omega
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at hj ⊢
      have hj_n : j < n := by omega
      simp [hj_n]; omega
    · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter] at hb ⊢
      ext; simp [b.isLt]
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
      have hj_n : j < n := by omega
      simp [hj_n]
  rw [hbij, Finset.card_range]

/-- Antisymmetry of `bruhatLe`: `bruhatLe n σ τ → bruhatLe n τ σ → σ = τ`. -/
theorem bruhatLe_antisymm {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h1 : bruhatLe n σ τ) (h2 : bruhatLe n τ σ) : σ = τ := by
  by_cases hn0 : n = 0
  · subst hn0; exact Subsingleton.elim σ τ
  · by_cases hn1 : n = 1
    · subst hn1; exact Subsingleton.elim σ τ
    · have hn2 : 2 ≤ n := by omega
      have heqH : ∀ k : ℕ, k < n - 1 → ∀ m : ℕ, m ≤ n →
          thresholdHeight n k σ m = thresholdHeight n k τ m := fun k hk m hm ↦
        le_antisymm (h1 k hk m hm) (h2 k hk m hm)
      have hind : ∀ (a : Fin n) (k : ℕ), k < n - 1 → ((σ a).val ≤ k ↔ (τ a).val ≤ k) := by
        intro a k hk
        have hstep1 := heqH k hk (a.val + 1) (by omega)
        have hstep0 := heqH k hk a.val (by omega)
        rw [thresholdHeight_succ, thresholdHeight_succ, hstep0] at hstep1
        simp only [a.isLt, ↓reduceDIte] at hstep1
        by_cases hσ : (σ a).val ≤ k <;> by_cases hτ : (τ a).val ≤ k <;>
          simp only [hσ, hτ, ↓reduceIte] at hstep1
        · exact ⟨fun _ ↦ hτ, fun _ ↦ hσ⟩
        · omega
        · omega
        · exact ⟨fun h ↦ absurd h hσ, fun h ↦ absurd h hτ⟩
      ext a
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk : (σ a).val < n - 1 := by omega
        have := (hind a (σ a).val hk).mp le_rfl
        omega
      · have hk : (τ a).val < n - 1 := by omega
        have := (hind a (τ a).val hk).mpr le_rfl
        omega

/-- Every permutation satisfies `bruhatLe n σ 1` (`1` is the top element). -/
theorem bruhatLe_one {n : ℕ} (σ : Equiv.Perm (Fin n)) : bruhatLe n σ 1 := by
  intro k hk m hm
  rw [thresholdHeight_def, thresholdHeight_def]
  have hsub1 : (Finset.univ.filter fun a : Fin n ↦ a.val < m ∧ (σ a).val ≤ k).card ≤ m := by
    have hle : (Finset.univ.filter fun a : Fin n ↦ a.val < m ∧ (σ a).val ≤ k).card ≤
        (Finset.univ.filter fun a : Fin n ↦ a.val < m).card := by
      refine Finset.card_le_card (Finset.subset_iff.mpr fun a ha ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.1
    refine le_trans hle ?_
    calc (Finset.univ.filter fun a : Fin n ↦ a.val < m).card
        ≤ (Finset.range m).card := by
          refine Finset.card_le_card_of_injOn (fun a ↦ a.val)
            (fun a ha ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
              exact ha.2)
            (fun a₁ _ a₂ _ h ↦ Fin.ext h)
      _ = m := Finset.card_range m
  have hsub2 : (Finset.univ.filter fun a : Fin n ↦ a.val < m ∧ (σ a).val ≤ k).card ≤ k + 1 := by
    have hle : (Finset.univ.filter fun a : Fin n ↦ a.val < m ∧ (σ a).val ≤ k).card ≤
        (Finset.univ.filter fun a : Fin n ↦ (σ a).val ≤ k).card := by
      refine Finset.card_le_card (Finset.subset_iff.mpr fun a ha ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.2
    refine le_trans hle ?_
    calc (Finset.univ.filter fun a : Fin n ↦ (σ a).val ≤ k).card
        ≤ (Finset.range (k + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun a ↦ (σ a).val)
            (fun a ha ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
              omega)
            (fun a₁ _ a₂ _ h ↦ σ.injective (Fin.ext h))
      _ = k + 1 := Finset.card_range (k + 1)
  have heq1 :
      (Finset.univ.filter fun a : Fin n ↦ a.val < m ∧ ((1 : Equiv.Perm (Fin n)) a).val ≤ k).card =
        min m (k + 1) := by
    have hfilt : (Finset.univ.filter fun a : Fin n ↦ a.val < m ∧
        ((1 : Equiv.Perm (Fin n)) a).val ≤ k) =
        Finset.univ.filter fun a : Fin n ↦ a.val < min m (k + 1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff]
      change (a.val < m ∧ a.val ≤ k) ↔ (a.val < m ∧ a.val < k + 1)
      omega
    rw [hfilt]
    conv_rhs => rw [← Finset.card_range (min m (k + 1))]
    refine Finset.card_nbij' (fun a : Fin n ↦ a.val)
      (fun j : ℕ ↦ if hj : j < n then ⟨j, hj⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      rw [Finset.mem_coe, Finset.mem_range]
      exact ha.2
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      have hj_n : j < n := by omega
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hj_n, ↓reduceDIte]
      exact hj
    · intro a _; simp [a.isLt]
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      have hj_n : j < n := by omega
      simp [hj_n]
  rw [heq1]
  exact le_min hsub1 hsub2

private lemma sortMove_apply_of_ne {n : ℕ} (i : Fin (n - 1)) (u : Bool)
    (σ : Equiv.Perm (Fin n)) {x : Fin n} (hx0 : x.val ≠ i.val) (hx1 : x.val ≠ i.val + 1) :
    sortMove n i u σ x = σ x := by
  have hne0 : x ≠ ⟨i.val, by omega⟩ := Fin.ne_of_val_ne hx0
  have hne1 : x ≠ ⟨i.val + 1, by omega⟩ := Fin.ne_of_val_ne hx1
  rw [sortMove_def]
  split_ifs <;> simp [swapAdj_def, Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private lemma sortMove_true_left {n : ℕ} (i : Fin (n - 1)) (σ : Equiv.Perm (Fin n)) :
    sortMove n i true σ ⟨i.val, by omega⟩ =
      min (σ ⟨i.val, by omega⟩) (σ ⟨i.val + 1, by omega⟩) := by
  rw [sortMove_def]
  simp only [↓reduceIte]
  split_ifs with h
  · rw [Equiv.Perm.mul_apply, swapAdj_def, Equiv.swap_apply_left]
    exact (min_eq_right h.le).symm
  · exact (min_eq_left (le_of_not_gt h)).symm

private lemma sortMove_false_left {n : ℕ} (i : Fin (n - 1)) (σ : Equiv.Perm (Fin n)) :
    sortMove n i false σ ⟨i.val, by omega⟩ =
      max (σ ⟨i.val, by omega⟩) (σ ⟨i.val + 1, by omega⟩) := by
  rw [sortMove_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h
  · rw [Equiv.Perm.mul_apply, swapAdj_def, Equiv.swap_apply_left]
    exact (max_eq_right h.le).symm
  · exact (max_eq_left (le_of_not_gt h)).symm

private lemma sortMove_pair_sum_indicator {n : ℕ} (i : Fin (n - 1)) (u : Bool)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (if (sortMove n i u σ ⟨i.val, by omega⟩).val ≤ k then 1 else 0) +
      (if (sortMove n i u σ ⟨i.val + 1, by omega⟩).val ≤ k then 1 else 0) =
      (if (σ ⟨i.val, by omega⟩).val ≤ k then 1 else 0) +
        (if (σ ⟨i.val + 1, by omega⟩).val ≤ k then 1 else 0) := by
  cases u <;> rw [sortMove_def]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : σ ⟨i.val, by omega⟩ < σ ⟨i.val + 1, by omega⟩
    · simp only [h, ↓reduceIte, Equiv.Perm.mul_apply, swapAdj_def,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [add_comm]
    · simp only [h, ↓reduceIte]
  · simp only [↓reduceIte]
    by_cases h : σ ⟨i.val + 1, by omega⟩ < σ ⟨i.val, by omega⟩
    · simp only [h, ↓reduceIte, Equiv.Perm.mul_apply, swapAdj_def,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [add_comm]
    · simp only [h, ↓reduceIte]

private lemma thresholdHeight_sortMove_ne {n : ℕ} (i : Fin (n - 1)) (u : Bool)
    (σ : Equiv.Perm (Fin n)) (k m : ℕ) (hm : m ≠ i.val + 1) :
    thresholdHeight n k (sortMove n i u σ) m = thresholdHeight n k σ m := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have hle : m ≤ i.val := by omega
    rw [thresholdHeight_def, thresholdHeight_def]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ham : a.val < m
    · rw [sortMove_apply_of_ne i u σ (by omega) (by omega)]
    · simp [ham]
  · have hge : i.val + 2 ≤ m := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hge
    subst hd
    clear hgt hm hge
    induction d with
    | zero =>
        rw [zero_add]
        have hL := thresholdHeight_succ n k (sortMove n i u σ) (i.val + 1)
        rw [thresholdHeight_succ n k (sortMove n i u σ) i.val] at hL
        have hR := thresholdHeight_succ n k σ (i.val + 1)
        rw [thresholdHeight_succ n k σ i.val] at hR
        rw [hL, hR]
        have hi0 : thresholdHeight n k (sortMove n i u σ) i.val = thresholdHeight n k σ i.val := by
          rw [thresholdHeight_def, thresholdHeight_def]
          congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hai : a.val < i.val
          · rw [sortMove_apply_of_ne i u σ (by omega) (by omega)]
          · simp [hai]
        have hi_lt : i.val < n := by omega
        have hi1_lt : i.val + 1 < n := by omega
        simp only [hi0, hi_lt, hi1_lt, ↓reduceDIte, add_assoc]
        congr 1
        exact sortMove_pair_sum_indicator i u σ k
    | succ d ih =>
        rw [show d + 1 + (i.val + 2) = (d + (i.val + 2)) + 1 by omega]
        rw [thresholdHeight_succ n k (sortMove n i u σ) (d + (i.val + 2)),
          thresholdHeight_succ n k σ (d + (i.val + 2)), ih]
        congr 1
        by_cases hlt2 : d + (i.val + 2) < n
        · simp only [hlt2, ↓reduceDIte]
          rw [sortMove_apply_of_ne i u σ (by dsimp; omega) (by dsimp; omega)]
        · simp only [hlt2, ↓reduceDIte]

private lemma thresholdHeight_sortMove_true {n : ℕ} (i : Fin (n - 1))
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    thresholdHeight n k (sortMove n i true σ) (i.val + 1) =
      min (thresholdHeight n k σ i.val + 1) (thresholdHeight n k σ (i.val + 2)) := by
  have h1 := thresholdHeight_succ n k (sortMove n i true σ) i.val
  have h0 : thresholdHeight n k (sortMove n i true σ) i.val = thresholdHeight n k σ i.val :=
    thresholdHeight_sortMove_ne i true σ k i.val (by omega)
  rw [h0] at h1
  have h2 := thresholdHeight_succ n k σ (i.val + 1)
  have h3 := thresholdHeight_succ n k σ i.val
  rw [h3] at h2
  have hi_lt : i.val < n := by omega
  have hi1_lt : i.val + 1 < n := by omega
  simp only [hi_lt, hi1_lt, ↓reduceDIte] at h1 h2
  rw [h1, h2, sortMove_true_left]
  simp only [Fin.val_min]
  by_cases hA : (σ ⟨i.val, by omega⟩).val ≤ k <;> by_cases hB : (σ ⟨i.val + 1, by omega⟩).val ≤
      k <;>
    simp [hA, hB, min_le_iff]

private lemma thresholdHeight_sortMove_false {n : ℕ} (i : Fin (n - 1))
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    thresholdHeight n k (sortMove n i false σ) (i.val + 1) =
      max (thresholdHeight n k σ i.val) (thresholdHeight n k σ (i.val + 2) - 1) := by
  have h1 := thresholdHeight_succ n k (sortMove n i false σ) i.val
  have h0 : thresholdHeight n k (sortMove n i false σ) i.val = thresholdHeight n k σ i.val :=
    thresholdHeight_sortMove_ne i false σ k i.val (by omega)
  rw [h0] at h1
  have h2 := thresholdHeight_succ n k σ (i.val + 1)
  have h3 := thresholdHeight_succ n k σ i.val
  rw [h3] at h2
  have hi_lt : i.val < n := by omega
  have hi1_lt : i.val + 1 < n := by omega
  simp only [hi_lt, hi1_lt, ↓reduceDIte] at h1 h2
  rw [h1, h2, sortMove_false_left]
  simp only [Fin.val_max]
  by_cases hA : (σ ⟨i.val, by omega⟩).val ≤ k <;> by_cases hB : (σ ⟨i.val + 1, by omega⟩).val ≤
      k <;>
    simp [hA, hB, max_le_iff]

/-- Exact expectation identity on height at position `i + 1`:
`H_k(Φ_{i, true} σ, i + 1) + H_k(Φ_{i, false} σ, i + 1) = H_k(σ, i) + H_k(σ, i + 2)`. -/
theorem thresholdHeight_sortMove_true_add_false {n : ℕ} (i : Fin (n - 1))
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    thresholdHeight n k (sortMove n i true σ) (i.val + 1) +
      thresholdHeight n k (sortMove n i false σ) (i.val + 1) =
      thresholdHeight n k σ i.val + thresholdHeight n k σ (i.val + 2) := by
  rw [thresholdHeight_sortMove_true, thresholdHeight_sortMove_false]
  have hle : thresholdHeight n k σ i.val ≤ thresholdHeight n k σ (i.val + 2) := by
    rw [thresholdHeight_succ n k σ (i.val + 1), thresholdHeight_succ n k σ i.val]
    omega
  omega

/-- Monotonicity: `sortMove n i u` preserves `bruhatLe n`. -/
theorem bruhatLe_sortMove {n : ℕ} (i : Fin (n - 1)) (u : Bool) {σ τ : Equiv.Perm (Fin n)}
    (hστ : bruhatLe n σ τ) : bruhatLe n (sortMove n i u σ) (sortMove n i u τ) := by
  intro k hk m hm
  by_cases hmi : m = i.val + 1
  · subst hmi
    cases u
    · rw [thresholdHeight_sortMove_false, thresholdHeight_sortMove_false]
      have hi0 := hστ k hk i.val (by omega)
      have hi2 := hστ k hk (i.val + 2) (by omega)
      omega
    · rw [thresholdHeight_sortMove_true, thresholdHeight_sortMove_true]
      have hi0 := hστ k hk i.val (by omega)
      have hi2 := hστ k hk (i.val + 2) (by omega)
      omega
  · rw [thresholdHeight_sortMove_ne i u σ k m hmi, thresholdHeight_sortMove_ne i u τ k m hmi]
    exact hστ k hk m hm

private lemma bruhatLe_of_pow_wilsonCouplingMatrix_pos {n : ℕ} (hn : 2 ≤ n) :
    ∀ (t : ℕ) {p q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)},
      bruhatLe n p.1 p.2 → 0 < (wilsonCouplingMatrix n ^ t) p q → bruhatLe n q.1 q.2
  | 0, p, q, hp, hpos => by
      rw [pow_zero, Matrix.one_apply] at hpos
      split_ifs at hpos with heq
      · subst heq; exact hp
      · linarith
  | t + 1, p, q, hp, hpos => by
      rw [pow_succ, Matrix.mul_apply] at hpos
      have hstoch_t := ((isStochasticMatrix_wilsonCouplingMatrix hn).pow t).nonneg
      have hstoch_1 := (isStochasticMatrix_wilsonCouplingMatrix hn).nonneg
      have hex : ∃ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          0 < (wilsonCouplingMatrix n ^ t) p x * wilsonCouplingMatrix n x q := by
        by_contra hnone
        push Not at hnone
        have hle0 : (∑ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            (wilsonCouplingMatrix n ^ t) p x * wilsonCouplingMatrix n x q) ≤ 0 :=
          Finset.sum_nonpos fun x _ ↦ hnone x
        linarith
      obtain ⟨x, hxpos⟩ := hex
      have h1 : 0 < (wilsonCouplingMatrix n ^ t) p x := by
        by_contra hle
        have heq0 : (wilsonCouplingMatrix n ^ t) p x = 0 :=
          le_antisymm (le_of_not_gt hle) (hstoch_t p x)
        simp [heq0] at hxpos
      have h2 : 0 < wilsonCouplingMatrix n x q := by
        by_contra hle
        have heq0 : wilsonCouplingMatrix n x q = 0 :=
          le_antisymm (le_of_not_gt hle) (hstoch_1 x q)
        simp [heq0] at hxpos
      have hx_le := bruhatLe_of_pow_wilsonCouplingMatrix_pos hn t hp h1
      rw [wilsonCouplingMatrix_apply] at h2
      have hsum_pos : 0 < ∑ r : Fin (n - 1) × Bool,
          if (sortMove n r.1 r.2 x.1, sortMove n r.1 r.2 x.2) = q then (1 : ℝ) else 0 := by
        by_contra hle
        have hmul0 : (1 / (2 * ((n - 1 : ℕ) : ℝ))) *
            (∑ r : Fin (n - 1) × Bool,
              if (sortMove n r.1 r.2 x.1, sortMove n r.1 r.2 x.2) = q then (1 : ℝ) else 0) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hle)
        linarith
      have hex_r : ∃ r : Fin (n - 1) × Bool,
          (sortMove n r.1 r.2 x.1, sortMove n r.1 r.2 x.2) = q := by
        by_contra hnone
        push Not at hnone
        have hs0 : (∑ r : Fin (n - 1) × Bool,
            if (sortMove n r.1 r.2 x.1, sortMove n r.1 r.2 x.2) = q then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [hnone r]
        linarith
      obtain ⟨r, hr⟩ := hex_r
      rw [← hr]
      exact bruhatLe_sortMove r.1 r.2 hx_le

end MarginalsAndBruhat

/-! ### 3. Parabolic Height Discrepancy Potential and Mixing-Time Bound -/

section ParabolicPotential

/-- Parabolic weight `w_n(m) = m * (n - m)` on `m ∈ {0, ..., n}`. -/
def parabolicWeight (n m : ℕ) : ℝ :=
  (m : ℝ) * ((n : ℝ) - (m : ℝ))

theorem parabolicWeight_def (n m : ℕ) :
    parabolicWeight n m = (m : ℝ) * ((n : ℝ) - (m : ℝ)) := by
  unfold parabolicWeight; rfl

/-- Parabolic threshold-height discrepancy potential `Ψ_n(σ, τ)` over pairs `(σ, τ)` in `S_n`. -/
def heightPotential (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin (n - 1), ∑ m ∈ Finset.Icc 1 (n - 1),
    parabolicWeight n m * ((thresholdHeight n k.val τ m : ℝ) - (thresholdHeight n k.val σ m : ℝ))

theorem heightPotential_def (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    heightPotential n σ τ = ∑ k : Fin (n - 1), ∑ m ∈ Finset.Icc 1 (n - 1),
      parabolicWeight n m *
        ((thresholdHeight n k.val τ m : ℝ) - (thresholdHeight n k.val σ m : ℝ)) := by
  unfold heightPotential; rfl

@[simp]
theorem parabolicWeight_zero (n : ℕ) : parabolicWeight n 0 = 0 := by
  simp [parabolicWeight_def]

@[simp]
theorem parabolicWeight_self (n : ℕ) : parabolicWeight n n = 0 := by
  simp [parabolicWeight_def]

@[simp]
theorem heightPotential_self (n : ℕ) (σ : Equiv.Perm (Fin n)) : heightPotential n σ σ = 0 := by
  simp [heightPotential_def]

private lemma parabolicWeight_four_mul_le (n m : ℕ) :
    4 * parabolicWeight n m ≤ (n : ℝ) ^ 2 := by
  rw [parabolicWeight_def]
  have hsq : 0 ≤ ((n : ℝ) - 2 * (m : ℝ)) ^ 2 := sq_nonneg _
  linarith

private lemma parabolicWeight_second_diff (n m : ℕ) :
    parabolicWeight n m + parabolicWeight n (m + 2) - 2 * parabolicWeight n (m + 1) = -2 := by
  simp only [parabolicWeight_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma parabolic_summation_by_parts (W f : ℕ → ℝ) :
    ∀ N : ℕ,
      ∑ j ∈ Finset.range N,
        (W (j + 1) * f j + W (j + 1) * f (j + 2) - W j * f (j + 1) - W (j + 2) * f (j + 1)) =
        (W 1 * f 0 - W 0 * f 1) + (W N * f (N + 1) - W (N + 1) * f N)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ, parabolic_summation_by_parts W f N]
      ring

private lemma parabolic_discrete_laplacian_sum {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ)
    (hf0 : f 0 = 0) (hfn : f n = 0) :
    ∑ j ∈ Finset.range (n - 1),
        parabolicWeight n (j + 1) * (f j + f (j + 2) - 2 * f (j + 1)) =
      -2 * ∑ j ∈ Finset.range (n - 1), f (j + 1) := by
  have hpoint : ∀ j : ℕ,
      parabolicWeight n (j + 1) * (f j + f (j + 2) - 2 * f (j + 1)) =
        (parabolicWeight n (j + 1) * f j + parabolicWeight n (j + 1) * f (j + 2) -
          parabolicWeight n j * f (j + 1) - parabolicWeight n (j + 2) * f (j + 1)) -
          2 * f (j + 1) := fun j ↦ by
    have hs := parabolicWeight_second_diff n j
    linear_combination f (j + 1) * hs
  rw [Finset.sum_congr rfl fun j _ ↦ hpoint j, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [parabolic_summation_by_parts (parabolicWeight n) f (n - 1)]
  have hN1 : n - 1 + 1 = n := by omega
  rw [hf0, parabolicWeight_zero, hN1, hfn, parabolicWeight_self]
  ring

private lemma heightPotential_nonneg {n : ℕ} (hn : 2 ≤ n) {σ τ : Equiv.Perm (Fin n)}
    (hστ : bruhatLe n σ τ) : 0 ≤ heightPotential n σ τ := by
  rw [heightPotential_def]
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m hm ↦ mul_nonneg ?_ ?_
  · rw [Finset.mem_Icc] at hm
    rw [parabolicWeight_def]
    have hm1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm2 : (0 : ℝ) ≤ (n : ℝ) - m := by
      have : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
      linarith
    exact mul_nonneg hm1 hm2
  · rw [Finset.mem_Icc] at hm
    have hle := hστ k.val k.isLt m (by omega)
    exact sub_nonneg.mpr (Nat.cast_le.mpr hle)

private lemma indicator_ne_le_heightPotential {n : ℕ} (hn : 2 ≤ n)
    {σ τ : Equiv.Perm (Fin n)} (hστ : bruhatLe n σ τ) :
    (if σ ≠ τ then (1 : ℝ) else 0) ≤ heightPotential n σ τ := by
  by_cases hne : σ = τ
  · subst hne; simp
  · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    have hnot : ¬ bruhatLe n τ σ := fun hτσ ↦ hne (bruhatLe_antisymm hστ hτσ)
    rw [bruhatLe_def] at hnot
    push Not at hnot
    obtain ⟨k, hk, m, hm, hlt⟩ := hnot
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      simp [thresholdHeight_zero] at hlt
    have hm_lt_n : m ≤ n - 1 := by
      by_contra hmn
      have hm_eq : m = n := by omega
      subst hm_eq
      rw [thresholdHeight_n_eq_add_one (by omega), thresholdHeight_n_eq_add_one (by omega)] at hlt
      omega
    have hm_mem : m ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hm_pos, hm_lt_n⟩
    have hsingle_le :
        parabolicWeight n m *
            ((thresholdHeight n k τ m : ℝ) - (thresholdHeight n k σ m : ℝ)) ≤
          heightPotential n σ τ := by
      rw [heightPotential_def]
      refine le_trans ?_
        (Finset.single_le_sum (f := fun j : Fin (n - 1) ↦ ∑ r ∈ Finset.Icc 1 (n - 1),
          parabolicWeight n r * ((thresholdHeight n j.val τ r : ℝ) -
              (thresholdHeight n j.val σ r : ℝ)))
          (fun j _ ↦ Finset.sum_nonneg fun r hr ↦ by
            rw [Finset.mem_Icc] at hr
            refine mul_nonneg ?_ (sub_nonneg.mpr (Nat.cast_le.mpr (hστ j.val j.isLt r (by omega))))
            rw [parabolicWeight_def]
            have h1 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
            have h2 : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
            exact mul_nonneg h1 (by linarith))
          (Finset.mem_univ (⟨k, hk⟩ : Fin (n - 1))))
      exact Finset.single_le_sum (f := fun r ↦ parabolicWeight n r *
          ((thresholdHeight n k τ r : ℝ) - (thresholdHeight n k σ r : ℝ)))
        (fun r hr ↦ by
          rw [Finset.mem_Icc] at hr
          refine mul_nonneg ?_ (sub_nonneg.mpr (Nat.cast_le.mpr (hστ k hk r (by omega))))
          rw [parabolicWeight_def]
          have h1 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          have h2 : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
          exact mul_nonneg h1 (by linarith)) hm_mem
    have hw1 : (1 : ℝ) ≤ parabolicWeight n m := by
      rw [parabolicWeight_def]
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have h2 : (1 : ℝ) ≤ (n : ℝ) - m := by exact_mod_cast (by omega : 1 ≤ n - m)
      nlinarith
    have hd1 : (1 : ℝ) ≤ (thresholdHeight n k τ m : ℝ) - (thresholdHeight n k σ m : ℝ) := by
      have hnat : thresholdHeight n k σ m + 1 ≤ thresholdHeight n k τ m := hlt
      have hcast : (thresholdHeight n k σ m : ℝ) + 1 ≤ (thresholdHeight n k τ m : ℝ) := by
        exact_mod_cast hnat
      linarith
    exact le_trans (by nlinarith) hsingle_le

private lemma heightPotential_le_pow_five {n : ℕ} (hn : 2 ≤ n)
    {σ τ : Equiv.Perm (Fin n)} (hστ : bruhatLe n σ τ) :
    heightPotential n σ τ ≤ (n : ℝ) ^ 5 := by
  rw [heightPotential_def]
  have hterm : ∀ k : Fin (n - 1), ∀ m ∈ Finset.Icc 1 (n - 1),
      parabolicWeight n m * ((thresholdHeight n k.val τ m : ℝ) -
          (thresholdHeight n k.val σ m : ℝ)) ≤
        (n : ℝ) ^ 3 := by
    intro k m hm
    rw [Finset.mem_Icc] at hm
    have hw : parabolicWeight n m ≤ (n : ℝ) ^ 2 := by
      have h4 := parabolicWeight_four_mul_le n m
      have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      linarith
    have hH_le : thresholdHeight n k.val τ m ≤ n := by
      rw [thresholdHeight_def]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hdiff : (thresholdHeight n k.val τ m : ℝ) - (thresholdHeight n k.val σ m : ℝ) ≤ n := by
      have h1 : (thresholdHeight n k.val τ m : ℝ) ≤ n := by exact_mod_cast hH_le
      have h2 : (0 : ℝ) ≤ thresholdHeight n k.val σ m := Nat.cast_nonneg _
      linarith
    have hdiff_nn : 0 ≤ (thresholdHeight n k.val τ m : ℝ) - (thresholdHeight n k.val σ m : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (hστ k.val k.isLt m (by omega)))
    calc parabolicWeight n m *
            ((thresholdHeight n k.val τ m : ℝ) - (thresholdHeight n k.val σ m : ℝ))
        ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul hw hdiff hdiff_nn (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hinner : ∀ k : Fin (n - 1),
      (∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m *
        ((thresholdHeight n k.val τ m : ℝ) - (thresholdHeight n k.val σ m : ℝ))) ≤ (n : ℝ) ^ 4 := by
    intro k
    calc ∑ m ∈ Finset.Icc 1 (n - 1), _
        ≤ ∑ _m ∈ Finset.Icc 1 (n - 1), (n : ℝ) ^ 3 := Finset.sum_le_sum fun m hm ↦ hterm k m hm
      _ = ((Finset.Icc 1 (n - 1)).card : ℝ) * (n : ℝ) ^ 3 := by simp
      _ ≤ (n : ℝ) * (n : ℝ) ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp
          rw [hc]
          exact_mod_cast (by omega : n - 1 ≤ n)
      _ = (n : ℝ) ^ 4 := by ring
  calc ∑ k : Fin (n - 1), ∑ m ∈ Finset.Icc 1 (n - 1), _
      ≤ ∑ _k : Fin (n - 1), (n : ℝ) ^ 4 := Finset.sum_le_sum fun k _ ↦ hinner k
    _ = ((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 := by simp
    _ ≤ (n : ℝ) * (n : ℝ) ^ 4 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (by omega : n - 1 ≤ n)
    _ = (n : ℝ) ^ 5 := by ring

private lemma step_contraction_factor_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) := by nlinarith
  have hdiv : 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h4
  linarith

private lemma step_contraction_factor_le_exp {n : ℕ} (hn : 2 ≤ n) :
    1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) ≤ Real.exp (-4 / (n : ℝ) ^ 3) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hle : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 ≤ n)
  have hdenom : (n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * n :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hdiv : 4 / (n : ℝ) ^ 3 ≤ 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom
  linarith [Real.add_one_le_exp (-4 / (n : ℝ) ^ 3),
    show -4 / (n : ℝ) ^ 3 = -(4 / (n : ℝ) ^ 3) by ring]

/-- One-step expected potential contraction: for `n ≥ 2` and `σ ⪯ τ`,
`∑ q, K_n (σ, τ) q * Ψ_n q.1 q.2 ≤ (1 - 4 / (n^2 * (n - 1))) * Ψ_n σ τ`. -/
theorem heightPotential_step_expectation_le {n : ℕ} (hn : 2 ≤ n)
    {σ τ : Equiv.Perm (Fin n)} (hστ : bruhatLe n σ τ) :
    ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        wilsonCouplingMatrix n (σ, τ) q * heightPotential n q.1 q.2 ≤
      (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) * heightPotential n σ τ := by
  have hrewrite :
      ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          wilsonCouplingMatrix n (σ, τ) q * heightPotential n q.1 q.2 =
        (1 / (2 * ((n - 1 : ℕ) : ℝ))) * ∑ i : Fin (n - 1),
          (heightPotential n (sortMove n i true σ) (sortMove n i true τ) +
            heightPotential n (sortMove n i false σ) (sortMove n i false τ)) := by
    simp_rw [wilsonCouplingMatrix_apply, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hq_collapse : ∀ r : Fin (n - 1) × Bool,
        (∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (if (sortMove n r.1 r.2 σ, sortMove n r.1 r.2 τ) = q then (1 : ℝ) else 0) *
            heightPotential n q.1 q.2) =
          heightPotential n (sortMove n r.1 r.2 σ) (sortMove n r.1 r.2 τ) := fun r ↦ by
      simp
    simp_rw [hq_collapse, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [hrewrite]
  have hk_sum : ∀ k : Fin (n - 1),
      (∑ i : Fin (n - 1),
        ((∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m *
            ((thresholdHeight n k.val (sortMove n i true τ) m : ℝ) -
              (thresholdHeight n k.val (sortMove n i true σ) m : ℝ))) +
          ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m *
            ((thresholdHeight n k.val (sortMove n i false τ) m : ℝ) -
              (thresholdHeight n k.val (sortMove n i false σ) m : ℝ)))) ≤
        (2 * ((n - 1 : ℕ) : ℝ) - 8 / (n : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m *
            ((thresholdHeight n k.val τ m : ℝ) - (thresholdHeight n k.val σ m : ℝ)) := by
    intro k
    let δ : ℕ → ℝ := fun m ↦ (thresholdHeight n k.val τ m : ℝ) - (thresholdHeight n k.val σ m : ℝ)
    have hδ0 : δ 0 = 0 := by simp [δ, thresholdHeight_zero]
    have hδn : δ n = 0 := by
      simp [δ, thresholdHeight_n_eq_add_one (by omega : k.val < n) τ,
        thresholdHeight_n_eq_add_one (by omega : k.val < n) σ]
    have hi_diff : ∀ i : Fin (n - 1),
        (∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m *
            ((thresholdHeight n k.val (sortMove n i true τ) m : ℝ) -
              (thresholdHeight n k.val (sortMove n i true σ) m : ℝ))) +
          (∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m *
            ((thresholdHeight n k.val (sortMove n i false τ) m : ℝ) -
              (thresholdHeight n k.val (sortMove n i false σ) m : ℝ))) -
          2 * ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m * δ m =
          parabolicWeight n (i.val + 1) * (δ i.val + δ (i.val + 2) - 2 * δ (i.val + 1)) := by
      intro i
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ m ∈ Finset.Icc 1 (n - 1),
          parabolicWeight n m *
              ((thresholdHeight n k.val (sortMove n i true τ) m : ℝ) -
                (thresholdHeight n k.val (sortMove n i true σ) m : ℝ)) +
            parabolicWeight n m *
              ((thresholdHeight n k.val (sortMove n i false τ) m : ℝ) -
                (thresholdHeight n k.val (sortMove n i false σ) m : ℝ)) -
            2 * (parabolicWeight n m * δ m) =
            if m = i.val + 1 then
              parabolicWeight n (i.val + 1) * (δ i.val + δ (i.val + 2) - 2 * δ (i.val + 1))
            else 0 := by
        intro m _
        by_cases hm : m = i.val + 1
        · subst hm
          simp only [↓reduceIte, δ]
          have hT := thresholdHeight_sortMove_true_add_false i τ k.val
          have hS := thresholdHeight_sortMove_true_add_false i σ k.val
          have hTc : (thresholdHeight n k.val (sortMove n i true τ) (i.val + 1) : ℝ) +
              (thresholdHeight n k.val (sortMove n i false τ) (i.val + 1) : ℝ) =
              (thresholdHeight n k.val τ i.val : ℝ) + (thresholdHeight n k.val τ (i.val +
                  2) : ℝ) := by
            exact_mod_cast hT
          have hSc : (thresholdHeight n k.val (sortMove n i true σ) (i.val + 1) : ℝ) +
              (thresholdHeight n k.val (sortMove n i false σ) (i.val + 1) : ℝ) =
              (thresholdHeight n k.val σ i.val : ℝ) + (thresholdHeight n k.val σ (i.val +
                  2) : ℝ) := by
            exact_mod_cast hS
          linear_combination parabolicWeight n (i.val + 1) * (hTc - hSc)
        · simp only [hm, ↓reduceIte, δ,
            thresholdHeight_sortMove_ne i true τ k.val m hm,
            thresholdHeight_sortMove_ne i true σ k.val m hm,
            thresholdHeight_sortMove_ne i false τ k.val m hm,
            thresholdHeight_sortMove_ne i false σ k.val m hm]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : i.val + 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [hmem]
    have hsum_diff :
        (∑ i : Fin (n - 1),
          ((∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m *
              ((thresholdHeight n k.val (sortMove n i true τ) m : ℝ) -
                (thresholdHeight n k.val (sortMove n i true σ) m : ℝ))) +
            ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m *
              ((thresholdHeight n k.val (sortMove n i false τ) m : ℝ) -
                (thresholdHeight n k.val (sortMove n i false σ) m : ℝ)))) -
          2 * ((n - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m * δ m =
          -2 * ∑ m ∈ Finset.Icc 1 (n - 1), δ m := by
      have h2eq :
          2 * ((n - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m * δ m =
            ∑ _i : Fin (n - 1), 2 * ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m * δ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [h2eq, ← Finset.sum_sub_distrib]
      simp_rw [hi_diff]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ parabolicWeight n (j + 1) *
          (δ j + δ (j + 2) - 2 * δ (j + 1))) (n - 1)]
      rw [parabolic_discrete_laplacian_sum hn δ hδ0 hδn]
      congr 1
      refine Finset.sum_nbij' (fun j ↦ j + 1) (fun m ↦ m - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact Finset.mem_range.mpr (by omega)
      · intro j _; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; omega
      · intro j _; rfl
    have hweight_bd :
        (4 / (n : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m * δ m ≤
          ∑ m ∈ Finset.Icc 1 (n - 1), δ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have h4 := parabolicWeight_four_mul_le n m
      have hnn : 0 ≤ δ m := sub_nonneg.mpr (Nat.cast_le.mpr (hστ k.val k.isLt m (by omega)))
      have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      calc 4 / (n : ℝ) ^ 2 * (parabolicWeight n m * δ m)
          = ((4 * parabolicWeight n m) / (n : ℝ) ^ 2) * δ m := by ring
        _ ≤ 1 * δ m := mul_le_mul_of_nonneg_right ((div_le_one hn0).mpr h4) hnn
        _ = δ m := one_mul _
    have hmul2 :
        (8 / (n : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m * δ m ≤
          2 * ∑ m ∈ Finset.Icc 1 (n - 1), δ m := by
      calc (8 / (n : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m * δ m
          = 2 * ((4 / (n : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m * δ m) := by
              ring
        _ ≤ 2 * ∑ m ∈ Finset.Icc 1 (n - 1), δ m := by linarith [hweight_bd]
    change _ ≤ (2 * ((n - 1 : ℕ) : ℝ) - 8 / (n : ℝ) ^ 2) *
      ∑ m ∈ Finset.Icc 1 (n - 1), parabolicWeight n m * δ m
    linarith [hsum_diff, hmul2]
  have hsum_all :
      ∑ i : Fin (n - 1),
          (heightPotential n (sortMove n i true σ) (sortMove n i true τ) +
            heightPotential n (sortMove n i false σ) (sortMove n i false τ)) ≤
        (2 * ((n - 1 : ℕ) : ℝ) - 8 / (n : ℝ) ^ 2) * heightPotential n σ τ := by
    simp only [heightPotential_def]
    calc ∑ i : Fin (n - 1), ((∑ k : Fin (n - 1), _) + ∑ k : Fin (n - 1), _)
        = ∑ k : Fin (n - 1), ∑ i : Fin (n - 1), _ := by
            simp_rw [← Finset.sum_add_distrib]
            exact Finset.sum_comm
      _ ≤ ∑ k : Fin (n - 1), (2 * ((n - 1 : ℕ) : ℝ) - 8 / (n : ℝ) ^ 2) * _ :=
            Finset.sum_le_sum fun k _ ↦ hk_sum k
      _ = (2 * ((n - 1 : ℕ) : ℝ) - 8 / (n : ℝ) ^ 2) * ∑ k : Fin (n - 1), _ :=
            (Finset.mul_sum _ _ _).symm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hpos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    positivity
  have hcoeff :
      (1 / (2 * ((n - 1 : ℕ) : ℝ))) * (2 * ((n - 1 : ℕ) : ℝ) - 8 / (n : ℝ) ^ 2) =
        1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) := by
    field_simp [hn0, hn1]
    ring
  calc (1 / (2 * ((n - 1 : ℕ) : ℝ))) * ∑ i : Fin (n - 1),
          (heightPotential n (sortMove n i true σ) (sortMove n i true τ) +
            heightPotential n (sortMove n i false σ) (sortMove n i false τ))
      ≤ (1 / (2 * ((n - 1 : ℕ) : ℝ))) *
          ((2 * ((n - 1 : ℕ) : ℝ) - 8 / (n : ℝ) ^ 2) * heightPotential n σ τ) :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = ((1 / (2 * ((n - 1 : ℕ) : ℝ))) * (2 * ((n - 1 : ℕ) : ℝ) - 8 / (n : ℝ) ^ 2)) *
          heightPotential n σ τ := by ring
    _ = (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) * heightPotential n σ τ := by
        rw [hcoeff]

/-- Iterated expected potential contraction over `t` steps: for `n ≥ 2`, any `t : ℕ`, and any
`σ : Equiv.Perm (Fin n)`, starting at `(σ, 1)` gives expected potential at most
`(1 - 4 / (n^2 * (n - 1))) ^ t * n ^ 5`. -/
theorem heightPotential_pow_expectation_le {n : ℕ} (hn : 2 ≤ n) (t : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (wilsonCouplingMatrix n ^ t) (σ, 1) q * heightPotential n q.1 q.2 ≤
      (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) ^ t * (n : ℝ) ^ 5 := by
  have hgen : ∀ (s : ℕ) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)),
      bruhatLe n p.1 p.2 →
      ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (wilsonCouplingMatrix n ^ s) p q * heightPotential n q.1 q.2 ≤
        (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) ^ s * heightPotential n p.1 p.2 := by
    intro s
    induction s with
    | zero =>
        intro p _
        simp [pow_zero, Matrix.one_apply]
    | succ s ih =>
        intro p hp
        rw [pow_succ, pow_succ]
        simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hstep : ∀ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            (∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
              (wilsonCouplingMatrix n ^ s) p x * wilsonCouplingMatrix n x q *
                heightPotential n q.1 q.2) ≤
              (wilsonCouplingMatrix n ^ s) p x *
                ((1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) * heightPotential n x.1 x.2) := by
          intro x
          have hnn : 0 ≤ (wilsonCouplingMatrix n ^ s) p x :=
            ((isStochasticMatrix_wilsonCouplingMatrix hn).pow s).nonneg p x
          rcases eq_or_lt_of_le hnn with heq | hpos
          · simp [← heq]
          · have hx_le := bruhatLe_of_pow_wilsonCouplingMatrix_pos hn s hp hpos
            have hc := heightPotential_step_expectation_le hn hx_le
            calc ∑ q, (wilsonCouplingMatrix n ^ s) p x * wilsonCouplingMatrix n x q *
                    heightPotential n q.1 q.2
                = (wilsonCouplingMatrix n ^ s) p x *
                    ∑ q, wilsonCouplingMatrix n x q * heightPotential n q.1 q.2 := by
                  simp_rw [mul_assoc, ← Finset.mul_sum]
              _ ≤ (wilsonCouplingMatrix n ^ s) p x *
                    ((1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) *
                      heightPotential n x.1 x.2) :=
                  mul_le_mul_of_nonneg_left hc hnn
        calc ∑ x, ∑ q, (wilsonCouplingMatrix n ^ s) p x * wilsonCouplingMatrix n x q *
                  heightPotential n q.1 q.2
            ≤ ∑ x, (wilsonCouplingMatrix n ^ s) p x *
                  ((1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) *
                    heightPotential n x.1 x.2) := Finset.sum_le_sum fun x _ ↦ hstep x
          _ = (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) *
                ∑ x, (wilsonCouplingMatrix n ^ s) p x * heightPotential n x.1 x.2 := by
              simp_rw [mul_left_comm ((wilsonCouplingMatrix n ^ s) p _), ← Finset.mul_sum]
          _ ≤ (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) *
                ((1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) ^ s * heightPotential n p.1 p.2) :=
              mul_le_mul_of_nonneg_left (ih p hp) (step_contraction_factor_nonneg hn)
          _ = (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) ^ s *
                (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) * heightPotential n p.1 p.2 := by
              ring
  refine le_trans (hgen t (σ, 1) (bruhatLe_one σ)) ?_
  refine mul_le_mul_of_nonneg_left (heightPotential_le_pow_five hn (bruhatLe_one σ))
    (pow_nonneg (step_contraction_factor_nonneg hn) t)

/-- At `t₀ = ⌈3 * n^3 * log n⌉`, every pair of rows `σ, τ` of `lazySwapMatrix n ^ t₀` has
total-variation distance at most `1 / 4`. -/
theorem tvDistVec_lazyAdjTranspositionMatrix_le_quarter {n : ℕ} (hn : 2 ≤ n)
    (σ τ : Equiv.Perm (Fin n)) :
    tvDistVec ((lazySwapMatrix n ^ Nat.ceil (3 * (n : ℝ) ^ 3 * Real.log n)) σ)
        ((lazySwapMatrix n ^ Nat.ceil (3 * (n : ℝ) ^ 3 * Real.log n)) τ) ≤ 1 / 4 := by
  set t₀ : ℕ := Nat.ceil (3 * (n : ℝ) ^ 3 * Real.log n)
  have hsingle : ∀ ρ : Equiv.Perm (Fin n),
      tvDistVec ((lazySwapMatrix n ^ t₀) ρ) ((lazySwapMatrix n ^ t₀) 1) ≤ 1 / 8 := by
    intro ρ
    let W : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ :=
      fun q ↦ (wilsonCouplingMatrix n ^ t₀) (ρ, 1) q
    have hW_nn : ∀ q, 0 ≤ W q := fun q ↦
      ((isStochasticMatrix_wilsonCouplingMatrix hn).pow t₀).nonneg (ρ, 1) q
    have hm1 : ∀ x : Equiv.Perm (Fin n), ∑ y : Equiv.Perm (Fin n), W (x, y) =
        (lazySwapMatrix n ^ t₀) ρ x := fun x ↦
      pow_wilsonCouplingMatrix_fst_marginal hn t₀ ρ 1 x
    have hm2 : ∀ y : Equiv.Perm (Fin n), ∑ x : Equiv.Perm (Fin n), W (x, y) =
        (lazySwapMatrix n ^ t₀) 1 y := fun y ↦
      pow_wilsonCouplingMatrix_snd_marginal hn t₀ ρ 1 y
    have htv := tvDistVec_le_prob_ne_of_coupling hW_nn hm1 hm2
    have hprob_le : (∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        if q.1 ≠ q.2 then W q else 0) ≤
        ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), W q * heightPotential n q.1 q.2 := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rcases eq_or_lt_of_le (hW_nn q) with heq | hpos
      · simp [← heq]
      · have hq_le := bruhatLe_of_pow_wilsonCouplingMatrix_pos hn t₀ (bruhatLe_one ρ) hpos
        have hind := indicator_ne_le_heightPotential hn hq_le
        calc (if q.1 ≠ q.2 then W q else 0)
            = W q * (if q.1 ≠ q.2 then (1 : ℝ) else 0) := by split_ifs <;> ring
          _ ≤ W q * heightPotential n q.1 q.2 := mul_le_mul_of_nonneg_left hind (hW_nn q)
    have hexp_bd : (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) ^ t₀ * (n : ℝ) ^ 5 ≤ 1 / 8 := by
      have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog : 0 < Real.log n := Real.log_pos (by linarith)
      have ht₀_ge : 3 * (n : ℝ) ^ 3 * Real.log n ≤ t₀ := Nat.le_ceil _
      have hlam_pow : (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) ^ t₀ ≤
          Real.exp (-4 * (t₀ : ℝ) / (n : ℝ) ^ 3) := by
        calc (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) ^ t₀
            ≤ (Real.exp (-4 / (n : ℝ) ^ 3)) ^ t₀ :=
              pow_le_pow_left₀ (step_contraction_factor_nonneg hn)
                (step_contraction_factor_le_exp hn) t₀
          _ = Real.exp ((t₀ : ℝ) * (-4 / (n : ℝ) ^ 3)) := (Real.exp_natCast_mul t₀ _).symm
          _ = Real.exp (-4 * (t₀ : ℝ) / (n : ℝ) ^ 3) := by congr 1; ring
      have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
      have hexp_arg : -4 * (t₀ : ℝ) / (n : ℝ) ^ 3 ≤ -(12 : ℝ) * Real.log n := by
        rw [div_le_iff₀ hn3]
        nlinarith
      have hpow_neg12 : Real.exp (-(12 : ℝ) * Real.log n) = ((n : ℝ) ^ 12)⁻¹ := by
        rw [show -(12 : ℝ) * Real.log n = ((12 : ℕ) : ℝ) * (-Real.log n) by norm_num,
          Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by positivity), inv_pow]
      have hn7 : (2 : ℝ) ^ 7 ≤ (n : ℝ) ^ 7 := by gcongr
      calc (1 - 4 / ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ))) ^ t₀ * (n : ℝ) ^ 5
          ≤ Real.exp (-4 * (t₀ : ℝ) / (n : ℝ) ^ 3) * (n : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right hlam_pow (by positivity)
        _ ≤ Real.exp (-(12 : ℝ) * Real.log n) * (n : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg) (by positivity)
        _ = ((n : ℝ) ^ 7)⁻¹ := by rw [hpow_neg12]; field_simp
        _ ≤ ((2 : ℝ) ^ 7)⁻¹ := inv_anti₀ (by norm_num) hn7
        _ ≤ 1 / 8 := by norm_num
    exact le_trans htv (le_trans hprob_le
      (le_trans (heightPotential_pow_expectation_le hn t₀ ρ) hexp_bd))
  have htri := tvDistVec_triangle ((lazySwapMatrix n ^ t₀) σ) ((lazySwapMatrix n ^ t₀) 1)
    ((lazySwapMatrix n ^ t₀) τ)
  have h1 := hsingle σ
  have h2 := hsingle τ
  rw [tvDistVec_comm] at h2
  linarith

/-- Polynomial mixing bound for any chain equal to `lazySwapMatrix n` (`n ≥ 2`) with stationary
probability distribution `π`: `P.mixingTime π (1 / 4) ≤ 4 * n ^ 3 * Real.log n`. -/
theorem mixingTime_lazyAdjTranspositionMatrix_le {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ} (hP : P = lazySwapMatrix n)
    {π : Equiv.Perm (Fin n) → ℝ} (hπ_prob : IsProbDist π)
    (hstat : IsStationaryMeasure P π) :
    (P.mixingTime π (1 / 4) : ℝ) ≤ 4 * (n : ℝ) ^ 3 * Real.log n := by
  set t₀ : ℕ := Nat.ceil (3 * (n : ℝ) ^ 3 * Real.log n)
  have hbar : barTvDist P t₀ ≤ 1 / 4 := by
    refine barTvDist_le_of_forall (by norm_num) fun σ τ ↦ ?_
    rw [hP]
    exact tvDistVec_lazyAdjTranspositionMatrix_le_quarter hn σ τ
  have hmax : P.maxTvDist π t₀ ≤ 1 / 4 :=
    le_trans (maxTvDist_le_barTvDist hstat hπ_prob t₀) hbar
  have hmix : P.mixingTime π (1 / 4) ≤ t₀ :=
    Matrix.mixingTime_le_of_le hmax
  have hceil : (t₀ : ℝ) < 3 * (n : ℝ) ^ 3 * Real.log n + 1 := by
    refine Nat.ceil_lt_add_one (by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
      positivity)
  have hmix_real : (P.mixingTime π (1 / 4) : ℝ) ≤ (t₀ : ℝ) := by
    exact_mod_cast hmix
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcube : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (n : ℝ) ^ 3 := by gcongr
  have hlogn : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hn_real)
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ 3 * Real.log n := by nlinarith
  linarith

end ParabolicPotential

end

end PaperLib.Probability
