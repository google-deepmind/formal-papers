/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Geometry.Neuromanifold.Basic

import Mathlib.Tactic.FinCases

/-!
# GroupSort Activations, Row Matrix Norms, and $1$-Lipschitz Networks

Foundational definitions, operator-norm identities, and global $1$-Lipschitz regularity for
blockwise descending GroupSort neural networks $\mathrm{GS}_k$:

1. **GroupSort activation (`groupSort`)**: splits `x : Fin n → ℝ` into `n / k` blocks of length
   `k` when `0 < k` and `k ∣ n`, sorts each block in non-increasing order using `Tuple.sortDesc`,
   and acts as the identity otherwise. Includes pairwise `max`/`min` formulas for `k = 2`,
   the $3$-element example for `k = 3`, $\ell_\infty$ and Euclidean
   $\ell_2$ norm preservation (`norm_groupSort`, `norm_toLp_groupSort`), global $\ell_\infty$
   $1$-Lipschitz continuity for all `k, n` (`lipschitzWith_groupSort`), and Euclidean $\ell_2$
   $1$-Lipschitz continuity for `k = 2` (`lipschitzWith_groupSort_two_euclidean`).
2. **Matrix row norms and affine bounds**: reuses canonical `Matrix.maxRowL1Norm` (induced
   $\ell_\infty$-to-$\ell_\infty$ norm, from `PaperLib.Analysis.Matrix.OperatorNormSchur`) and
   `Matrix.maxRowEuclideanNorm` (induced $\ell_2$-to-$\ell_\infty$ norm, from
   `PaperLib.Analysis.Matrix.HadamardProduct`), proving the Euclidean-to-$\ell_\infty$
   matrix-vector bound (`norm_mulVec_le_maxRowEuclideanNorm`), affine Lipschitz bounds
   (`lipschitzWith_affine_l1`, `lipschitzWith_affine_l2_l1`), and sphere `sSup` characterizations
   when `0 < n` (`maxRowL1Norm_eq_sSup_sphere`, `maxRowEuclideanNorm_eq_sSup_sphere`).
3. **GroupSort architectures and $\mathrm{GS}_k$ (`GroupSortNet`, `GSBounded`, `GS`)**:
   inductive network trees (`GroupSortNet.affine`, `GroupSortNet.layer`), evaluation in
   $\ell_\infty$ and Euclidean coordinates (`GroupSortNet.eval`, `GroupSortNet.evalEuclidean`),
   depth and hidden neuron count (`GroupSortNet.depth`, `GroupSortNet.size`), norm constraints
   (`GroupSortNet.IsInnerNormBounded`, `GroupSortNet.IsNormBounded`), negation closure
   (`GS_closed_neg`), global $1$-Lipschitzness (`lipschitzWith_evalEuclidean_of_isNormBounded`,
   `lipschitzWith_of_mem_GS`), neuromanifold bridge (`realizedFunctions_gsNet_eq_GS`), and
   non-vacuity and sharpness witnesses (`abs_mem_GS_two_one`, `norm_mem_GS_two_one`,
   `two_mul_coord_not_mem_GS`, `not_lipschitzWith_one_unbounded_inner_layer`).

## Main declarations

* `GroupSortNetwork.block`, `GroupSortNetwork.groupSort`, `GroupSortNetwork.groupSort_def`,
  `GroupSortNetwork.groupSort_of_zero`, `GroupSortNetwork.groupSort_of_not_dvd`,
  `GroupSortNetwork.groupSort_antitone_block`, `GroupSortNetwork.groupSort_two_even`,
  `GroupSortNetwork.groupSort_two_odd`, `GroupSortNetwork.groupSort_two_fin2_zero`,
  `GroupSortNetwork.groupSort_two_fin2_one`, `GroupSortNetwork.groupSort_three_triple_example`,
  `GroupSortNetwork.groupSortPerm`,
  `GroupSortNetwork.norm_groupSort`, `GroupSortNetwork.norm_toLp_groupSort`,
  `GroupSortNetwork.lipschitzWith_groupSort`,
  `GroupSortNetwork.lipschitzWith_groupSort_two_euclidean`.
* `GroupSortNetwork.norm_mulVec_le_maxRowEuclideanNorm`,
  `GroupSortNetwork.lipschitzWith_affine_l1`, `GroupSortNetwork.lipschitzWith_affine_l2_l1`,
  `GroupSortNetwork.exists_sphere_norm_mulVec_eq_maxRowL1Norm`,
  `GroupSortNetwork.maxRowL1Norm_eq_sSup_sphere`,
  `GroupSortNetwork.exists_sphere_norm_mulVec_eq_maxRowEuclideanNorm`,
  `GroupSortNetwork.maxRowEuclideanNorm_eq_sSup_sphere`.
* `GroupSortNetwork.GroupSortNet`, `GroupSortNetwork.GroupSortNet.eval`,
  `GroupSortNetwork.GroupSortNet.evalEuclidean`, `GroupSortNetwork.GroupSortNet.depth`,
  `GroupSortNetwork.GroupSortNet.size`, `GroupSortNetwork.GroupSortNet.negOutput`,
  `GroupSortNetwork.GroupSortNet.IsInnerNormBounded`,
  `GroupSortNetwork.GroupSortNet.IsNormBounded`, `GroupSortNetwork.GSBounded`,
  `GroupSortNetwork.GS`, `GroupSortNetwork.GS_closed_neg`,
  `GroupSortNetwork.lipschitzWith_evalEuclidean_of_isNormBounded`,
  `GroupSortNetwork.lipschitzWith_of_mem_GS`, `GroupSortNetwork.GSNet`,
  `GroupSortNetwork.realizedFunctions_gsNet_eq_GS`, `GroupSortNetwork.abs_mem_GS_two_one`,
  `GroupSortNetwork.norm_mem_GS_two_one`, `GroupSortNetwork.two_mul_coord_not_mem_GS`,
  `GroupSortNetwork.not_lipschitzWith_one_unbounded_first_layer`,
  `GroupSortNetwork.not_lipschitzWith_one_unbounded_inner_layer`.

## References

* Benjamin Bobbia, Matthias Picard, *Active Learning for Regression based on Wasserstein
  distance and GroupSort Neural Networks*, arXiv:2403.15108 (2024) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open scoped Matrix NNReal RealInnerProductSpace

namespace GroupSortNetwork

/-! ### 1. The Blockwise Descending GroupSort Activation -/

section GroupSortActivation

private lemma block_index_lt {k n : ℕ} (hdvd : k ∣ n) (b : Fin (n / k)) (r : Fin k) :
    b.val * k + r.val < n := by
  calc
    b.val * k + r.val < b.val * k + k := Nat.add_lt_add_left r.isLt _
    _ = (b.val + 1) * k := (Nat.succ_mul b.val k).symm
    _ ≤ (n / k) * k := Nat.mul_le_mul_right k b.isLt
    _ = n := Nat.div_mul_cancel hdvd

private lemma div_lt_div_of_dvd {k n : ℕ} (hdvd : k ∣ n) (i : Fin n) : i.val / k < n / k := by
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
  exact i.isLt

/-- Extract the `b`-th contiguous block of length `k` from `x : Fin n → ℝ` when `k ∣ n`. -/
def block (k : ℕ) {n : ℕ} (hdvd : k ∣ n) (x : Fin n → ℝ) (b : Fin (n / k)) : Fin k → ℝ :=
  fun r ↦ x ⟨b.val * k + r.val, by
    calc
      b.val * k + r.val < b.val * k + k := Nat.add_lt_add_left r.isLt _
      _ = (b.val + 1) * k := (Nat.succ_mul b.val k).symm
      _ ≤ (n / k) * k := Nat.mul_le_mul_right k b.isLt
      _ = n := Nat.div_mul_cancel hdvd⟩

/-- Definitional equation for `GroupSortNetwork.block`. -/
theorem block_def (k : ℕ) {n : ℕ} (hdvd : k ∣ n) (x : Fin n → ℝ) (b : Fin (n / k)) :
    block k hdvd x b = fun r ↦ x ⟨b.val * k + r.val, by
      calc
        b.val * k + r.val < b.val * k + k := Nat.add_lt_add_left r.isLt _
        _ = (b.val + 1) * k := (Nat.succ_mul b.val k).symm
        _ ≤ (n / k) * k := Nat.mul_le_mul_right k b.isLt
        _ = n := Nat.div_mul_cancel hdvd⟩ := by rfl

@[simp] theorem block_apply (k : ℕ) {n : ℕ} (hdvd : k ∣ n) (x : Fin n → ℝ)
    (b : Fin (n / k)) (r : Fin k) :
    block k hdvd x b r = x ⟨b.val * k + r.val, by
      calc
        b.val * k + r.val < b.val * k + k := Nat.add_lt_add_left r.isLt _
        _ = (b.val + 1) * k := (Nat.succ_mul b.val k).symm
        _ ≤ (n / k) * k := Nat.mul_le_mul_right k b.isLt
        _ = n := Nat.div_mul_cancel hdvd⟩ := by rfl

/-- Blockwise descending GroupSort activation of grouping size `k` on `Fin n → ℝ`. When `0 < k`
and `k ∣ n`, each contiguous block of length `k` is sorted in non-increasing order using
`Tuple.sortDesc`; when `k = 0` or `¬ k ∣ n`, it acts as the identity. -/
def groupSort (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  if h : 0 < k ∧ k ∣ n then
    fun i ↦
      let b : Fin (n / k) := ⟨i.val / k, by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm, Nat.div_mul_cancel h.2]
        exact i.isLt⟩
      let r : Fin k := ⟨i.val % k, Nat.mod_lt i.val h.1⟩
      block k h.2 x b (Tuple.sortDesc (block k h.2 x b) r)
  else
    x

/-- Definitional expansion of `GroupSortNetwork.groupSort`. -/
theorem groupSort_def (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    groupSort k x =
      if h : 0 < k ∧ k ∣ n then
        fun i ↦
          let b : Fin (n / k) := ⟨i.val / k, by
            apply Nat.div_lt_of_lt_mul
            rw [Nat.mul_comm, Nat.div_mul_cancel h.2]
            exact i.isLt⟩
          let r : Fin k := ⟨i.val % k, Nat.mod_lt i.val h.1⟩
          block k h.2 x b (Tuple.sortDesc (block k h.2 x b) r)
      else
        x := by rfl

@[simp] theorem groupSort_of_zero {n : ℕ} (x : Fin n → ℝ) : groupSort 0 x = x := by
  rw [groupSort_def, dite_eq_right]
  intro h
  exact absurd h.1 (Nat.lt_irrefl 0)

@[simp] theorem groupSort_of_not_dvd {k n : ℕ} (h : ¬ k ∣ n) (x : Fin n → ℝ) :
    groupSort k x = x := by
  rw [groupSort_def, dite_eq_right]
  intro hk
  exact absurd hk.2 h

@[simp] theorem groupSort_one {n : ℕ} (x : Fin n → ℝ) : groupSort 1 x = x := by
  rw [groupSort_def, dite_eq_left ⟨Nat.zero_lt_one, one_dvd n⟩]
  funext i
  have hr : (⟨i.val % 1, Nat.mod_lt i.val Nat.zero_lt_one⟩ : Fin 1) = 0 := Subsingleton.elim _ _
  have hs : Tuple.sortDesc (block 1 (one_dvd n) x ⟨i.val / 1, div_lt_div_of_dvd (one_dvd n) i⟩)
      0 = 0 := Subsingleton.elim _ _
  dsimp only
  rw [hr, hs, block_apply]
  congr 1
  ext
  simp

/-- On each block of length `k`, `groupSort k` equals blockwise `Tuple.sortDesc`. -/
theorem groupSort_block_eq {k n : ℕ} (hk : 0 < k) (hdvd : k ∣ n) (x : Fin n → ℝ)
    (b : Fin (n / k)) :
    block k hdvd (groupSort k x) b =
      block k hdvd x b ∘ Tuple.sortDesc (block k hdvd x b) := by
  funext r
  rw [block_apply, groupSort_def, dite_eq_left ⟨hk, hdvd⟩]
  dsimp only
  have hb :
      (⟨(b.val * k + r.val) / k, div_lt_div_of_dvd hdvd ⟨b.val * k +
        r.val, block_index_lt hdvd b r⟩⟩ :
        Fin (n / k)) = b := by
    ext
    dsimp only
    rw [Nat.add_div_of_dvd_right (dvd_mul_left k b.val), Nat.mul_div_cancel _ hk,
      Nat.div_eq_of_lt r.isLt, add_zero]
  have hr : (⟨(b.val * k + r.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = r := by
    ext
    dsimp only
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  simp only [hb, hr, Function.comp_apply]

/-- Inside each block of length `k`, `groupSort k x` is non-increasing. -/
theorem groupSort_antitone_block {k n : ℕ} (hk : 0 < k) (hdvd : k ∣ n) (x : Fin n → ℝ)
    (b : Fin (n / k)) :
    Antitone (block k hdvd (groupSort k x) b) := by
  rw [groupSort_block_eq hk hdvd x b]
  exact Tuple.antitone_sortDesc _

private lemma sortDesc_fin2_eq {u : Fin 2 → ℝ} :
    u ∘ Tuple.sortDesc u = ![max (u 0) (u 1), min (u 0) (u 1)] := by
  by_cases h : u 0 ≤ u 1
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hσ : Antitone (u ∘ σ) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · simpa [σ] using h
      · exact absurd hij (by decide)
      · exact le_rfl
    rw [Tuple.unique_antitone (Tuple.antitone_sortDesc u) hσ]
    funext i
    fin_cases i <;> simp [σ, max_eq_right h, min_eq_left h]
  · have h' : u 1 ≤ u 0 := le_of_not_ge h
    have hσ : Antitone (u ∘ Equiv.refl (Fin 2)) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · simpa using h'
      · exact absurd hij (by decide)
      · exact le_rfl
    rw [Tuple.unique_antitone (Tuple.antitone_sortDesc u) hσ]
    funext i
    fin_cases i <;> simp [max_eq_left h', min_eq_right h']

/-- Pairwise maximum formula for even coordinates of `groupSort 2`. -/
@[simp] theorem groupSort_two_even {m : ℕ} (x : Fin (2 * m) → ℝ) (b : ℕ) (hb : b < m) :
    groupSort 2 x ⟨2 * b, by omega⟩ =
      max (x ⟨2 * b, by omega⟩) (x ⟨2 * b + 1, by omega⟩) := by
  have hk : (0 : ℕ) < 2 := by decide
  have hdvd : 2 ∣ 2 * m := dvd_mul_right 2 m
  have hb_lt : b < (2 * m) / 2 := by
    rw [Nat.mul_div_right m hk]
    exact hb
  let bf : Fin ((2 * m) / 2) := ⟨b, hb_lt⟩
  have hev : (⟨2 * b, by omega⟩ : Fin (2 * m)) =
      ⟨bf.val * 2 + (0 : Fin 2).val, block_index_lt hdvd bf 0⟩ := by
    ext
    simp [bf, Nat.mul_comm]
  have hblk := congrFun (groupSort_block_eq hk hdvd x bf) 0
  dsimp only [Function.comp_apply] at hblk
  rw [block_apply, ← hev] at hblk
  rw [hblk]
  have hs := congrFun (sortDesc_fin2_eq (u := block 2 hdvd x bf)) 0
  dsimp only [Function.comp_apply] at hs
  rw [hs]
  simp [bf, block_apply, Nat.mul_comm]

/-- Pairwise minimum formula for odd coordinates of `groupSort 2`. -/
@[simp] theorem groupSort_two_odd {m : ℕ} (x : Fin (2 * m) → ℝ) (b : ℕ) (hb : b < m) :
    groupSort 2 x ⟨2 * b + 1, by omega⟩ =
      min (x ⟨2 * b, by omega⟩) (x ⟨2 * b + 1, by omega⟩) := by
  have hk : (0 : ℕ) < 2 := by decide
  have hdvd : 2 ∣ 2 * m := dvd_mul_right 2 m
  have hb_lt : b < (2 * m) / 2 := by
    rw [Nat.mul_div_right m hk]
    exact hb
  let bf : Fin ((2 * m) / 2) := ⟨b, hb_lt⟩
  have hodd : (⟨2 * b + 1, by omega⟩ : Fin (2 * m)) =
      ⟨bf.val * 2 + (1 : Fin 2).val, block_index_lt hdvd bf 1⟩ := by
    ext
    simp [bf, Nat.mul_comm]
  have hblk := congrFun (groupSort_block_eq hk hdvd x bf) 1
  dsimp only [Function.comp_apply] at hblk
  rw [block_apply, ← hodd] at hblk
  rw [hblk]
  have hs := congrFun (sortDesc_fin2_eq (u := block 2 hdvd x bf)) 1
  dsimp only [Function.comp_apply] at hs
  rw [hs]
  simp [bf, block_apply, Nat.mul_comm]

@[simp] theorem groupSort_two_fin2_zero (x : Fin 2 → ℝ) :
    groupSort 2 x 0 = max (x 0) (x 1) := by
  simpa using groupSort_two_even (m := 1) x 0 Nat.zero_lt_one

@[simp] theorem groupSort_two_fin2_one (x : Fin 2 → ℝ) :
    groupSort 2 x 1 = min (x 0) (x 1) := by
  simpa using groupSort_two_odd (m := 1) x 0 Nat.zero_lt_one

@[simp] theorem groupSort_two_pair (a b : ℝ) :
    groupSort 2 ![a, b] = ![max a b, min a b] := by
  funext i
  fin_cases i <;> simp

private lemma block_sortDesc_eq_of_antitone {k : ℕ} (y : Fin k → ℝ) (σ : Equiv.Perm (Fin k))
    (hσ : Antitone (y ∘ σ)) :
    y ∘ Tuple.sortDesc y = y ∘ σ :=
  Tuple.unique_antitone (Tuple.antitone_sortDesc y) hσ

private lemma groupSort_eval_idx_of_perm {k n : ℕ} (hk : 0 < k) (hdvd : k ∣ n)
    (x : Fin n → ℝ) (b : Fin (n / k)) (σ : Equiv.Perm (Fin k))
    (hσ : Antitone (block k hdvd x b ∘ σ)) (r : Fin k) (i : Fin n)
    (hi : i = ⟨b.val * k + r.val, block_index_lt hdvd b r⟩) {val : ℝ}
    (hval : block k hdvd x b (σ r) = val) :
    groupSort k x i = val := by
  subst hi
  have h1 := congrFun (groupSort_block_eq hk hdvd x b) r
  have h2 := congrFun (block_sortDesc_eq_of_antitone (block k hdvd x b) σ hσ) r
  dsimp only [Function.comp_apply] at h1 h2
  rw [block_apply] at h1
  rw [h1, h2]
  exact hval

/-- Concrete evaluation of `groupSort 3` on the $3$-element vector `(9, 6, 10)`. -/
theorem groupSort_three_triple_example :
    groupSort 3 ![9, 6, 10] = ![10, 9, 6] := by
  let x : Fin 3 → ℝ := ![9, 6, 10]
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hk : (0 : ℕ) < 3 := by decide
  have hdvd : 3 ∣ 3 := dvd_refl 3
  have hbx : block 3 hdvd x 0 = ![9, 6, 10] := by funext j; fin_cases j <;> rfl
  have hσ : Antitone (block 3 hdvd x 0 ∘ σ) := by
    rw [hbx]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢ <;> norm_num at hij ⊢
  funext i
  fin_cases i
  · exact groupSort_eval_idx_of_perm hk hdvd x 0 σ hσ 0 0 rfl (by rw [hbx]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 0 σ hσ 1 1 rfl (by rw [hbx]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 0 σ hσ 2 2 rfl (by rw [hbx]; rfl)

/-- The coordinate permutation on `Fin n` induced by `groupSort k x`. -/
def groupSortPerm (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  if h : 0 < k ∧ k ∣ n then
    let e : Fin (n / k) × Fin k ≃ Fin n :=
      { toFun := fun p ↦ ⟨p.1.val * k + p.2.val, by
          calc
            p.1.val * k + p.2.val < p.1.val * k + k := Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.val + 1) * k := (Nat.succ_mul p.1.val k).symm
            _ ≤ (n / k) * k := Nat.mul_le_mul_right k p.1.isLt
            _ = n := Nat.div_mul_cancel h.2⟩
        invFun := fun i ↦
          (⟨i.val / k, by
              apply Nat.div_lt_of_lt_mul
              rw [Nat.mul_comm, Nat.div_mul_cancel h.2]
              exact i.isLt⟩,
           ⟨i.val % k, Nat.mod_lt i.val h.1⟩)
        left_inv := fun p ↦ by
          ext
          · dsimp only
            rw [Nat.add_div_of_dvd_right (dvd_mul_left k p.1.val), Nat.mul_div_cancel _ h.1,
              Nat.div_eq_of_lt p.2.isLt, add_zero]
          · dsimp only
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
        right_inv := fun i ↦ by
          ext
          exact Nat.div_add_mod' i.val k }
    let τ : Equiv.Perm (Fin (n / k) × Fin k) :=
      { toFun := fun p ↦ (p.1, Tuple.sortDesc (block k h.2 x p.1) p.2)
        invFun := fun p ↦ (p.1, (Tuple.sortDesc (block k h.2 x p.1)).symm p.2)
        left_inv := fun p ↦ by simp
        right_inv := fun p ↦ by simp }
    (e.symm.trans τ).trans e
  else
    Equiv.refl (Fin n)

/-- `groupSort k x` acts on `x` by permuting its coordinates via `groupSortPerm k x`. -/
theorem groupSort_eq_comp_perm (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    groupSort k x = x ∘ groupSortPerm k x := by
  by_cases h : 0 < k ∧ k ∣ n
  · funext i
    rw [groupSort_def, dite_eq_left h, groupSortPerm, dite_eq_left h]
    rfl
  · rw [groupSort_def, dite_eq_right h, groupSortPerm, dite_eq_right h]
    rfl

@[simp] theorem nnnorm_groupSort (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    ‖groupSort k x‖₊ = ‖x‖₊ := by
  rw [groupSort_eq_comp_perm]
  exact NNReal.eq <| (groupSortPerm k x).surjective.pi_norm_comp x

/-- `groupSort k` preserves the $\ell_\infty$ sup norm on `Fin n → ℝ`. -/
@[simp] theorem norm_groupSort (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    ‖groupSort k x‖ = ‖x‖ :=
  congrArg NNReal.toReal (nnnorm_groupSort k x)

/-- `groupSort k` preserves the Euclidean $\ell_2$ norm on `EuclideanSpace ℝ (Fin n)`. -/
@[simp] theorem norm_toLp_groupSort (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (groupSort k x)‖ = ‖WithLp.toLp 2 x‖ := by
  rw [groupSort_eq_comp_perm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (groupSortPerm k x) fun i ↦ ‖x i‖ ^ 2

@[simp] theorem nnnorm_toLp_groupSort (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (groupSort k x)‖₊ = ‖WithLp.toLp 2 x‖₊ :=
  NNReal.eq (norm_toLp_groupSort k x)

private lemma sortDesc_apply_le_add_norm_sub {k : ℕ} (u v : Fin k → ℝ) (r : Fin k) :
    (v ∘ Tuple.sortDesc v) r ≤ (u ∘ Tuple.sortDesc u) r + ‖u - v‖ := by
  classical
  have hv_card :
      r.val < (Finset.univ.filter fun j : Fin k ↦
        (v ∘ Tuple.sortDesc v) r ≤ (v ∘ Tuple.sortDesc v) j).card :=
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc v)).mpr le_rfl
  have hv_eq :
      (Finset.univ.filter fun j : Fin k ↦
          (v ∘ Tuple.sortDesc v) r ≤ (v ∘ Tuple.sortDesc v) j).card =
        (Finset.univ.filter fun j : Fin k ↦ (v ∘ Tuple.sortDesc v) r ≤ v j).card := by
    refine Finset.card_bij (fun j _ ↦ Tuple.sortDesc v j) ?_ ?_ ?_
    · intro j hj
      simpa using hj
    · intro j₁ _ j₂ _ hj
      exact (Tuple.sortDesc v).injective hj
    · intro j hj
      refine ⟨(Tuple.sortDesc v).symm j, ?_, by simp⟩
      simpa using hj
  have hsub :
      (Finset.univ.filter fun j : Fin k ↦ (v ∘ Tuple.sortDesc v) r ≤ v j).card ≤
        (Finset.univ.filter fun j : Fin k ↦ (v ∘ Tuple.sortDesc v) r - ‖u - v‖ ≤ u j).card := by
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hnorm : v j - u j ≤ ‖u - v‖ := by
      have hle := norm_le_pi_norm (u - v) j
      rw [Pi.sub_apply, Real.norm_eq_abs] at hle
      linarith [neg_abs_le (u j - v j)]
    linarith
  have hu_eq :
      (Finset.univ.filter fun j : Fin k ↦ (v ∘ Tuple.sortDesc v) r - ‖u - v‖ ≤ u j).card =
        (Finset.univ.filter fun j : Fin k ↦
          (v ∘ Tuple.sortDesc v) r - ‖u - v‖ ≤ (u ∘ Tuple.sortDesc u) j).card := by
    refine Finset.card_bij (fun j _ ↦ (Tuple.sortDesc u).symm j) ?_ ?_ ?_
    · intro j hj
      simpa using hj
    · intro j₁ _ j₂ _ hj
      exact (Tuple.sortDesc u).symm.injective hj
    · intro j hj
      refine ⟨Tuple.sortDesc u j, ?_, by simp⟩
      simpa using hj
  have hu_card :
      r.val < (Finset.univ.filter fun j : Fin k ↦
        (v ∘ Tuple.sortDesc v) r - ‖u - v‖ ≤ (u ∘ Tuple.sortDesc u) j).card := by
    linarith [hv_card, hv_eq, hsub, hu_eq]
  have hres :=
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc u)).mp hu_card
  linarith

/-- For every `k, n : ℕ`, `groupSort k` is `1`-Lipschitz in the `Fin n → ℝ` sup norm. -/
theorem lipschitzWith_groupSort (k n : ℕ) : LipschitzWith 1 (groupSort k (n := n)) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  by_cases h : 0 < k ∧ k ∣ n
  · rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun i ↦ ?_
    let b : Fin (n / k) := ⟨i.val / k, div_lt_div_of_dvd h.2 i⟩
    let r : Fin k := ⟨i.val % k, Nat.mod_lt i.val h.1⟩
    have hi : i = ⟨b.val * k + r.val, block_index_lt h.2 b r⟩ := by
      ext
      exact (Nat.div_add_mod' i.val k).symm
    let u := block k h.2 x b
    let v := block k h.2 y b
    have huv : ‖u - v‖ ≤ ‖x - y‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun j ↦ ?_
      exact norm_le_pi_norm (x - y) ⟨b.val * k + j.val, block_index_lt h.2 b j⟩
    have hvu : ‖v - u‖ ≤ ‖x - y‖ := by
      rwa [norm_sub_rev]
    have h1 : (v ∘ Tuple.sortDesc v) r ≤ (u ∘ Tuple.sortDesc u) r + ‖x - y‖ :=
      (sortDesc_apply_le_add_norm_sub u v r).trans (by linarith)
    have h2 : (u ∘ Tuple.sortDesc u) r ≤ (v ∘ Tuple.sortDesc v) r + ‖x - y‖ :=
      (sortDesc_apply_le_add_norm_sub v u r).trans (by linarith)
    have hgx : groupSort k x i = (u ∘ Tuple.sortDesc u) r := by
      rw [hi]
      exact congrFun (groupSort_block_eq h.1 h.2 x b) r
    have hgy : groupSort k y i = (v ∘ Tuple.sortDesc v) r := by
      rw [hi]
      exact congrFun (groupSort_block_eq h.1 h.2 y b) r
    rw [Pi.sub_apply, Real.norm_eq_abs, hgx, hgy]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hx : groupSort k x = x := by rw [groupSort_def, dite_eq_right h]
    have hy : groupSort k y = y := by rw [groupSort_def, dite_eq_right h]
    rw [hx, hy]

/-- Pointwise $\ell_\infty$ $1$-Lipschitz bound for `groupSort k`. -/
theorem norm_groupSort_sub_le (k : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    ‖groupSort k x - groupSort k y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_groupSort k n).dist_le_mul x y

private lemma sq_sub_max_add_sq_sub_min_le (u₀ u₁ v₀ v₁ : ℝ) :
    (max u₀ u₁ - max v₀ v₁) ^ 2 + (min u₀ u₁ - min v₀ v₁) ^ 2 ≤
      (u₀ - v₀) ^ 2 + (u₁ - v₁) ^ 2 := by
  rcases le_total u₀ u₁ with hu | hu <;> rcases le_total v₀ v₁ with hv | hv
  · simp [max_eq_right hu, min_eq_left hu, max_eq_right hv, min_eq_left hv]
    linarith
  · simp only [max_eq_right hu, min_eq_left hu, max_eq_left hv, min_eq_right hv]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  · simp only [max_eq_left hu, min_eq_right hu, max_eq_right hv, min_eq_left hv]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  · simp [max_eq_left hu, min_eq_right hu, max_eq_left hv, min_eq_right hv]

private lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ i, f i = ∑ b : Fin m, (f ⟨2 * b.val, by omega⟩ + f ⟨2 * b.val + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))
  have he : ∀ b : Fin m, e (b, 0) = ⟨2 * b.val, by omega⟩ ∧
    e (b, 1) = ⟨2 * b.val + 1, by omega⟩ := by
    intro b
    constructor <;> ext <;> simp [e, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fin.sum_univ_two, (he b).1, (he b).2]

/-- For `k = 2`, `groupSort 2` is `1`-Lipschitz in the Euclidean $\ell_2$ norm on
`EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_groupSort_two_euclidean (n : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (groupSort 2 x.ofLp)) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  by_cases hdvd : 2 ∣ n
  · obtain ⟨m, hm⟩ := hdvd
    subst hm
    rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply]
    rw [sum_fin_two_mul, sum_fin_two_mul]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    simp only [groupSort_two_even x.ofLp b.val b.isLt, groupSort_two_even y.ofLp b.val b.isLt,
      groupSort_two_odd x.ofLp b.val b.isLt, groupSort_two_odd y.ofLp b.val b.isLt]
    exact sq_sub_max_add_sq_sub_min_le _ _ _ _
  · simp [groupSort_of_not_dvd hdvd]

/-- Pointwise Euclidean $\ell_2$ $1$-Lipschitz bound for `groupSort 2`. -/
theorem norm_toLp_groupSort_two_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (groupSort 2 x.ofLp) - WithLp.toLp 2 (groupSort 2 y.ofLp)‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_groupSort_two_euclidean n).dist_le_mul x y

end GroupSortActivation

/-! ### 2. Matrix Row Norms and Affine Lipschitz Bounds -/

section MatrixRowNorms

/-- Matrix-vector multiplication bound from Euclidean $\ell_2$ to $\ell_\infty$:
`‖A *ᵥ x.ofLp‖ ≤ A.maxRowEuclideanNorm * ‖x‖`. -/
theorem norm_mulVec_le_maxRowEuclideanNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A *ᵥ x.ofLp‖ ≤ A.maxRowEuclideanNorm * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg A.maxRowEuclideanNorm_nonneg (norm_nonneg x))).mpr
    fun i ↦ ?_
  have hinner : (A *ᵥ x.ofLp) i = ⟪WithLp.toLp 2 (A i), x⟫ := by
    rw [Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hrow : ‖WithLp.toLp 2 (A i)‖ ≤ A.maxRowEuclideanNorm := by
    rw [EuclideanSpace.norm_eq]
    exact Matrix.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm A i
  rw [hinner, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (WithLp.toLp 2 (A i)) x).trans
    (mul_le_mul_of_nonneg_right hrow (norm_nonneg x))

/-- An affine map `x ↦ A *ᵥ x + b` is `(Matrix.maxRowL1Norm A)`-Lipschitz in the sup norm. -/
theorem lipschitzWith_affine_l1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    LipschitzWith ⟨Matrix.maxRowL1Norm A, Matrix.maxRowL1Norm_nonneg A⟩
      (fun x : Fin n → ℝ ↦ A *ᵥ x + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
  exact Matrix.norm_mulVec_le_maxRowL1Norm_mul A (x - y)

/-- An affine map `x ↦ A *ᵥ x.ofLp + b` is `(A.maxRowEuclideanNorm)`-Lipschitz from Euclidean
$\ell_2$ to the sup norm on `Fin m → ℝ`. -/
theorem lipschitzWith_affine_l2_l1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    LipschitzWith ⟨A.maxRowEuclideanNorm, A.maxRowEuclideanNorm_nonneg⟩
      (fun x : EuclideanSpace ℝ (Fin n) ↦ A *ᵥ x.ofLp + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
  exact norm_mulVec_le_maxRowEuclideanNorm A (x - y)

/-- When `0 < n`, `Matrix.maxRowL1Norm A` is attained on the unit $\ell_\infty$ sphere. -/
theorem exists_sphere_norm_mulVec_eq_maxRowL1Norm {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ x ∈ Metric.sphere (0 : Fin n → ℝ) 1, ‖A *ᵥ x‖ = Matrix.maxRowL1Norm A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · simp
    · simp [Subsingleton.elim (A *ᵥ fun _ ↦ 1) 0, Matrix.maxRowL1Norm_of_isEmpty]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    obtain ⟨i₀, -, hi₀⟩ :=
      (Finset.univ : Finset (Fin m)).exists_max_image (fun i ↦ Matrix.rowL1Norm A i)
        Finset.univ_nonempty
    let x : Fin n → ℝ := fun j ↦ if 0 ≤ A i₀ j then 1 else -1
    have hx_sphere : x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
        dsimp only [x]
        split_ifs <;> norm_num
      · exact (norm_le_pi_norm x ⟨0, hn⟩).trans_eq' (by dsimp only [x]; split_ifs <;> norm_num)
    refine ⟨x, hx_sphere, le_antisymm ?_ ?_⟩
    · calc
        ‖A *ᵥ x‖ ≤ Matrix.maxRowL1Norm A * ‖x‖ := Matrix.norm_mulVec_le_maxRowL1Norm_mul A x
        _ = Matrix.maxRowL1Norm A := by rw [mem_sphere_zero_iff_norm.mp hx_sphere, mul_one]
    · have hrow_eq : Matrix.maxRowL1Norm A = Matrix.rowL1Norm A i₀ :=
        le_antisymm ((Matrix.maxRowL1Norm_le_iff A).2
          ⟨Matrix.rowL1Norm_nonneg A i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩)
          (Matrix.rowL1Norm_le_maxRowL1Norm A i₀)
      have hrow : Matrix.maxRowL1Norm A = ∑ j, |A i₀ j| := by
        rw [hrow_eq, Matrix.rowL1Norm_def]
        simp [Real.norm_eq_abs]
      rw [hrow]
      calc
        ∑ j, |A i₀ j| = ∑ j, A i₀ j * x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [x]
          split_ifs with hj
          · rw [mul_one, abs_of_nonneg hj]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hj)]
        _ ≤ |∑ j, A i₀ j * x j| := le_abs_self _
        _ = ‖(A *ᵥ x) i₀‖ := rfl
        _ ≤ ‖A *ᵥ x‖ := norm_le_pi_norm (A *ᵥ x) i₀

/-- Operator-norm characterization of `Matrix.maxRowL1Norm A` on the unit $\ell_\infty$ sphere
when `0 < n`. -/
theorem maxRowL1Norm_eq_sSup_sphere {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.maxRowL1Norm A = sSup ((fun x : Fin n → ℝ ↦ ‖A *ᵥ x‖) '' Metric.sphere 0 1) := by
  obtain ⟨x₀, hx₀, hval⟩ := exists_sphere_norm_mulVec_eq_maxRowL1Norm hn A
  refine le_antisymm ?_ ?_
  · refine hval ▸ le_csSup ?_ ⟨x₀, hx₀, rfl⟩
    refine ⟨Matrix.maxRowL1Norm A, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc
      ‖A *ᵥ x‖ ≤ Matrix.maxRowL1Norm A * ‖x‖ := Matrix.norm_mulVec_le_maxRowL1Norm_mul A x
      _ = Matrix.maxRowL1Norm A := by rw [mem_sphere_zero_iff_norm.mp hx, mul_one]
  · refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    calc
      ‖A *ᵥ x‖ ≤ Matrix.maxRowL1Norm A * ‖x‖ := Matrix.norm_mulVec_le_maxRowL1Norm_mul A x
      _ = Matrix.maxRowL1Norm A := by rw [mem_sphere_zero_iff_norm.mp hx, mul_one]

/-- When `0 < n`, `A.maxRowEuclideanNorm` is attained on the unit Euclidean sphere. -/
theorem exists_sphere_norm_mulVec_eq_maxRowEuclideanNorm {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖A *ᵥ x.ofLp‖ = A.maxRowEuclideanNorm := by
  rcases eq_or_ne m 0 with rfl | hm
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    refine ⟨e₀, ?_, ?_⟩
    · simp [e₀]
    · simp [Subsingleton.elim (A *ᵥ e₀.ofLp) 0, Matrix.maxRowEuclideanNorm_of_isEmpty]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    obtain ⟨i₀, -, hi₀⟩ :=
      (Finset.univ : Finset (Fin m)).exists_mem_eq_sup Finset.univ_nonempty
        (fun i ↦ ‖WithLp.toLp 2 (A i)‖₊)
    let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A i₀)
    by_cases hr : r = 0
    · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have hnorm0 : A.maxRowEuclideanNorm = 0 := by
        rw [Matrix.maxRowEuclideanNorm_def, hi₀]
        simp [r] at hr
        simp [hr]
      refine ⟨e₀, by simp [e₀], le_antisymm ?_ ?_⟩
      · calc
          ‖A *ᵥ e₀.ofLp‖ ≤ A.maxRowEuclideanNorm * ‖e₀‖ :=
            norm_mulVec_le_maxRowEuclideanNorm A e₀
          _ = A.maxRowEuclideanNorm := by simp [e₀]
      · simp [hnorm0]
    · let x : EuclideanSpace ℝ (Fin n) := (‖r‖)⁻¹ • r
      have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
      have hx_sphere : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hr_pos.ne']
      refine ⟨x, hx_sphere, le_antisymm ?_ ?_⟩
      · calc
          ‖A *ᵥ x.ofLp‖ ≤ A.maxRowEuclideanNorm * ‖x‖ :=
            norm_mulVec_le_maxRowEuclideanNorm A x
          _ = A.maxRowEuclideanNorm := by rw [mem_sphere_zero_iff_norm.mp hx_sphere, mul_one]
      · have hrow : A.maxRowEuclideanNorm = ‖r‖ := by
          rw [Matrix.maxRowEuclideanNorm_def, hi₀]
          rfl
        rw [hrow]
        have hdot : (A *ᵥ x.ofLp) i₀ = ‖r‖ := by
          have hinner : (A *ᵥ x.ofLp) i₀ = ⟪r, x⟫ := by
            rw [Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct]
            simp [r, dotProduct, mul_comm]
          rw [hinner]
          change ⟪r, (‖r‖)⁻¹ • r⟫ = ‖r‖
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
            mul_div_cancel_left₀ _ hr_pos.ne']
        calc
          ‖r‖ = |(A *ᵥ x.ofLp) i₀| := by rw [hdot, abs_of_pos hr_pos]
          _ = ‖(A *ᵥ x.ofLp) i₀‖ := rfl
          _ ≤ ‖A *ᵥ x.ofLp‖ := norm_le_pi_norm (A *ᵥ x.ofLp) i₀

/-- Operator-norm characterization of `A.maxRowEuclideanNorm` on the unit Euclidean sphere when
`0 < n`. -/
theorem maxRowEuclideanNorm_eq_sSup_sphere {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.maxRowEuclideanNorm =
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖A *ᵥ x.ofLp‖) '' Metric.sphere 0 1) := by
  obtain ⟨x₀, hx₀, hval⟩ := exists_sphere_norm_mulVec_eq_maxRowEuclideanNorm hn A
  refine le_antisymm ?_ ?_
  · refine hval ▸ le_csSup ?_ ⟨x₀, hx₀, rfl⟩
    refine ⟨A.maxRowEuclideanNorm, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc
      ‖A *ᵥ x.ofLp‖ ≤ A.maxRowEuclideanNorm * ‖x‖ := norm_mulVec_le_maxRowEuclideanNorm A x
      _ = A.maxRowEuclideanNorm := by rw [mem_sphere_zero_iff_norm.mp hx, mul_one]
  · refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    calc
      ‖A *ᵥ x.ofLp‖ ≤ A.maxRowEuclideanNorm * ‖x‖ := norm_mulVec_le_maxRowEuclideanNorm A x
      _ = A.maxRowEuclideanNorm := by rw [mem_sphere_zero_iff_norm.mp hx, mul_one]

end MatrixRowNorms

/-! ### 3. GroupSort Network Architectures and the Class $\mathrm{GS}_k$ -/

section Architecture

/-- Feedforward GroupSort neural network of grouping size `k` mapping `Fin d → ℝ` to
`Fin out → ℝ`. -/
inductive GroupSortNet (k : ℕ) : ℕ → ℕ → Type
  /-- A terminal affine layer `x ↦ W *ᵥ x + b` of depth `1` and hidden size `0`. -/
  | affine {d out : ℕ} (W : Matrix (Fin out) (Fin d) ℝ) (b : Fin out → ℝ) :
      GroupSortNet k d out
  /-- A hidden affine-GroupSort block `x ↦ groupSort k (W *ᵥ x + b)` of width `k * m`
  composed with `rest`. -/
  | layer {d m out : ℕ} (W : Matrix (Fin (k * m)) (Fin d) ℝ) (b : Fin (k * m) → ℝ)
      (rest : GroupSortNet k (k * m) out) : GroupSortNet k d out

namespace GroupSortNet

/-- Evaluate a `GroupSortNet` on coordinate vectors `Fin d → ℝ`. -/
def eval {k d out : ℕ} : GroupSortNet k d out → (Fin d → ℝ) → (Fin out → ℝ)
  | .affine W b, x => W *ᵥ x + b
  | .layer W b rest, x => rest.eval (groupSort k (W *ᵥ x + b))

@[simp] theorem eval_affine {k d out : ℕ} (W : Matrix (Fin out) (Fin d) ℝ) (b : Fin out → ℝ)
    (x : Fin d → ℝ) :
    (affine W b : GroupSortNet k d out).eval x = W *ᵥ x + b := by rfl

@[simp] theorem eval_layer {k d m out : ℕ} (W : Matrix (Fin (k * m)) (Fin d) ℝ)
    (b : Fin (k * m) → ℝ) (rest : GroupSortNet k (k * m) out) (x : Fin d → ℝ) :
    (layer W b rest).eval x = rest.eval (groupSort k (W *ᵥ x + b)) := by rfl

/-- Evaluate a scalar-output `GroupSortNet k d 1` on `EuclideanSpace ℝ (Fin d)`. -/
def evalEuclidean {k d : ℕ} (net : GroupSortNet k d 1) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  net.eval x.ofLp 0

/-- Definitional equation for `GroupSortNet.evalEuclidean`. -/
theorem evalEuclidean_def {k d : ℕ} (net : GroupSortNet k d 1) :
    net.evalEuclidean = fun x ↦ net.eval x.ofLp 0 := by rfl

@[simp] theorem evalEuclidean_apply {k d : ℕ} (net : GroupSortNet k d 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.evalEuclidean x = net.eval x.ofLp 0 := by rfl

/-- Number of affine layers in a `GroupSortNet`. -/
def depth {k d out : ℕ} : GroupSortNet k d out → ℕ
  | .affine _ _ => 1
  | .layer _ _ rest => 1 + rest.depth

@[simp] theorem depth_affine {k d out : ℕ} (W : Matrix (Fin out) (Fin d) ℝ) (b : Fin out → ℝ) :
    (affine W b : GroupSortNet k d out).depth = 1 := by rfl

@[simp] theorem depth_layer {k d m out : ℕ} (W : Matrix (Fin (k * m)) (Fin d) ℝ)
    (b : Fin (k * m) → ℝ) (rest : GroupSortNet k (k * m) out) :
    (layer W b rest).depth = 1 + rest.depth := by rfl

@[simp] theorem one_le_depth {k d out : ℕ} (net : GroupSortNet k d out) : 1 ≤ net.depth := by
  cases net <;> simp

/-- Total number of hidden neurons across all hidden GroupSort layers of a `GroupSortNet`. -/
def size {k d out : ℕ} : GroupSortNet k d out → ℕ
  | .affine _ _ => 0
  | .layer (m := m) _ _ rest => k * m + rest.size

@[simp] theorem size_affine {k d out : ℕ} (W : Matrix (Fin out) (Fin d) ℝ) (b : Fin out → ℝ) :
    (affine W b : GroupSortNet k d out).size = 0 := by rfl

@[simp] theorem size_layer {k d m out : ℕ} (W : Matrix (Fin (k * m)) (Fin d) ℝ)
    (b : Fin (k * m) → ℝ) (rest : GroupSortNet k (k * m) out) :
    (layer W b rest).size = k * m + rest.size := by rfl

/-- Negate the final affine layer of a `GroupSortNet`, negating its output while preserving
its depth, hidden size, and norm bounds. -/
def negOutput {k d out : ℕ} : GroupSortNet k d out → GroupSortNet k d out
  | .affine W b => .affine (-W) (-b)
  | .layer W b rest => .layer W b rest.negOutput

@[simp] theorem eval_negOutput {k d out : ℕ} (net : GroupSortNet k d out) (x : Fin d → ℝ) :
    net.negOutput.eval x = -net.eval x := by
  induction net with
  | affine W b =>
    simp [negOutput, Matrix.neg_mulVec]
    abel
  | layer W b rest ih =>
    simp [negOutput, ih]

/-- Negating the final affine layer negates the Euclidean evaluation of a `GroupSortNet`. -/
theorem evalEuclidean_negOutput {k d : ℕ} (net : GroupSortNet k d 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.negOutput.evalEuclidean x = -net.evalEuclidean x := by
  simp [evalEuclidean]

@[simp] theorem depth_negOutput {k d out : ℕ} (net : GroupSortNet k d out) :
    net.negOutput.depth = net.depth := by
  induction net with
  | affine W b => rfl
  | layer W b rest ih => simp [negOutput, ih]

@[simp] theorem size_negOutput {k d out : ℕ} (net : GroupSortNet k d out) :
    net.negOutput.size = net.size := by
  induction net with
  | affine W b => rfl
  | layer W b rest ih => simp [negOutput, ih]

/-- Norm-boundedness condition for subsequent layers: every weight matrix has
`Matrix.maxRowL1Norm ≤ 1` and every bias vector has sup norm `‖b‖ ≤ K`. -/
def IsInnerNormBounded {k d out : ℕ} (K : ℝ) : GroupSortNet k d out → Prop
  | .affine W b => Matrix.maxRowL1Norm W ≤ 1 ∧ ‖b‖ ≤ K
  | .layer W b rest => Matrix.maxRowL1Norm W ≤ 1 ∧ ‖b‖ ≤ K ∧ rest.IsInnerNormBounded K

@[simp] theorem isInnerNormBounded_affine {k d out : ℕ} (K : ℝ)
    (W : Matrix (Fin out) (Fin d) ℝ) (b : Fin out → ℝ) :
    (affine W b : GroupSortNet k d out).IsInnerNormBounded K ↔
      Matrix.maxRowL1Norm W ≤ 1 ∧ ‖b‖ ≤ K := Iff.rfl

@[simp] theorem isInnerNormBounded_layer {k d m out : ℕ} (K : ℝ)
    (W : Matrix (Fin (k * m)) (Fin d) ℝ) (b : Fin (k * m) → ℝ)
    (rest : GroupSortNet k (k * m) out) :
    (layer W b rest).IsInnerNormBounded K ↔
      Matrix.maxRowL1Norm W ≤ 1 ∧ ‖b‖ ≤ K ∧ rest.IsInnerNormBounded K := Iff.rfl

/-- Negating the final affine layer preserves `IsInnerNormBounded`. -/
theorem isInnerNormBounded_negOutput {k d out : ℕ} {K : ℝ} {net : GroupSortNet k d out}
    (h : net.IsInnerNormBounded K) :
    net.negOutput.IsInnerNormBounded K := by
  induction net with
  | affine W b =>
    simpa [negOutput, Matrix.maxRowL1Norm_neg] using h
  | layer W b rest ih =>
    rcases h with ⟨hW, hb, hrest⟩
    exact ⟨hW, hb, ih hrest⟩

/-- Monotonicity of `IsInnerNormBounded` in the bias bound `K`. -/
theorem isInnerNormBounded_mono {k d out : ℕ} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    {net : GroupSortNet k d out} (h : net.IsInnerNormBounded K₁) :
    net.IsInnerNormBounded K₂ := by
  induction net with
  | affine W b => exact ⟨h.1, h.2.trans hK⟩
  | layer W b rest ih => exact ⟨h.1, h.2.1.trans hK, ih h.2.2⟩

/-- Norm-boundedness condition for a `GroupSortNet`: the first weight matrix satisfies
`W.maxRowEuclideanNorm ≤ 1` and `‖b‖ ≤ K`, and any remaining layers satisfy
`IsInnerNormBounded K`. -/
def IsNormBounded {k d out : ℕ} (K : ℝ) : GroupSortNet k d out → Prop
  | .affine W b => W.maxRowEuclideanNorm ≤ 1 ∧ ‖b‖ ≤ K
  | .layer W b rest => W.maxRowEuclideanNorm ≤ 1 ∧ ‖b‖ ≤ K ∧ rest.IsInnerNormBounded K

@[simp] theorem isNormBounded_affine {k d out : ℕ} (K : ℝ)
    (W : Matrix (Fin out) (Fin d) ℝ) (b : Fin out → ℝ) :
    (affine W b : GroupSortNet k d out).IsNormBounded K ↔
      W.maxRowEuclideanNorm ≤ 1 ∧ ‖b‖ ≤ K := Iff.rfl

@[simp] theorem isNormBounded_layer {k d m out : ℕ} (K : ℝ)
    (W : Matrix (Fin (k * m)) (Fin d) ℝ) (b : Fin (k * m) → ℝ)
    (rest : GroupSortNet k (k * m) out) :
    (layer W b rest).IsNormBounded K ↔
      W.maxRowEuclideanNorm ≤ 1 ∧ ‖b‖ ≤ K ∧ rest.IsInnerNormBounded K := Iff.rfl

/-- Negating the final affine layer preserves `IsNormBounded`. -/
theorem isNormBounded_negOutput {k d out : ℕ} {K : ℝ} {net : GroupSortNet k d out}
    (h : net.IsNormBounded K) :
    net.negOutput.IsNormBounded K := by
  cases net with
  | affine W b =>
    rcases h with ⟨hW, hb⟩
    refine ⟨?_, by simpa using hb⟩
    rw [Matrix.maxRowEuclideanNorm_le_iff _ zero_le_one]
    intro i
    simpa [norm_neg] using (Matrix.maxRowEuclideanNorm_le_iff W zero_le_one).mp hW i
  | layer W b rest =>
    rcases h with ⟨hW, hb, hrest⟩
    exact ⟨hW, hb, isInnerNormBounded_negOutput hrest⟩

/-- Monotonicity of `IsNormBounded` in the bias bound `K`. -/
theorem isNormBounded_mono {k d out : ℕ} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    {net : GroupSortNet k d out} (h : net.IsNormBounded K₁) :
    net.IsNormBounded K₂ := by
  cases net with
  | affine W b => exact ⟨h.1, h.2.trans hK⟩
  | layer W b rest => exact ⟨h.1, h.2.1.trans hK, isInnerNormBounded_mono hK h.2.2⟩

end GroupSortNet

/-- The class $\mathrm{GS}_k(d, K)$ of scalar-output GroupSort networks of grouping size `k` on
`EuclideanSpace ℝ (Fin d)` satisfying `IsNormBounded K`. -/
def GSBounded (k d : ℕ) (K : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { f | ∃ net : GroupSortNet k d 1, net.IsNormBounded K ∧ net.evalEuclidean = f }

/-- Definitional expansion of `GroupSortNetwork.GSBounded`. -/
theorem GSBounded_def (k d : ℕ) (K : ℝ) :
    GSBounded k d K =
      { f | ∃ net : GroupSortNet k d 1, net.IsNormBounded K ∧ net.evalEuclidean = f } := by
  rfl

@[simp, grind =] theorem mem_GSBounded_iff {k d : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ GSBounded k d K ↔
      ∃ net : GroupSortNet k d 1, net.IsNormBounded K ∧ net.evalEuclidean = f := Iff.rfl

/-- The class $\mathrm{GS}_k(d) = \bigcup_{K > 0} \mathrm{GS}_k(d, K)$ of scalar-output
norm-bounded GroupSort network functions on `EuclideanSpace ℝ (Fin d)`. -/
def GS (k d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { f | ∃ K : ℝ, 0 < K ∧ ∃ net : GroupSortNet k d 1, net.IsNormBounded K ∧
    net.evalEuclidean = f }

/-- Definitional expansion of `GroupSortNetwork.GS`. -/
theorem GS_def (k d : ℕ) :
    GS k d =
      { f | ∃ K : ℝ, 0 < K ∧ ∃ net : GroupSortNet k d 1, net.IsNormBounded K ∧
        net.evalEuclidean = f } := by rfl

@[simp, grind =] theorem mem_GS_iff {k d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ GS k d ↔
      ∃ K : ℝ, 0 < K ∧ ∃ net : GroupSortNet k d 1, net.IsNormBounded K ∧
        net.evalEuclidean = f := Iff.rfl

/-- `GS k d` equals the union over `K > 0` of `GSBounded k d K`. -/
theorem GS_eq_biUnion_GSBounded (k d : ℕ) :
    GS k d = ⋃ K > (0 : ℝ), GSBounded k d K := by
  ext f
  simp

/-- `GS k d` is closed under negation. -/
theorem GS_closed_neg {k d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ GS k d) :
    -f ∈ GS k d := by
  rcases mem_GS_iff.mp hf with ⟨K, hK, net, hnet, rfl⟩
  refine mem_GS_iff.mpr ⟨K, hK, net.negOutput, net.isNormBounded_negOutput hnet, ?_⟩
  funext x
  simp

/-- Any `GroupSortNet` satisfying `IsInnerNormBounded K` is `1`-Lipschitz in the sup norm. -/
theorem lipschitzWith_eval_of_isInnerNormBounded {k d out : ℕ} {K : ℝ}
    {net : GroupSortNet k d out} (h : net.IsInnerNormBounded K) :
    LipschitzWith 1 net.eval := by
  induction net with
  | affine W b =>
    change LipschitzWith 1 (fun x ↦ W *ᵥ x + b)
    exact (lipschitzWith_affine_l1 W b).weaken (NNReal.coe_le_coe.mp h.1)
  | @layer _ m _ W b rest ih =>
    rcases h with ⟨hW, _, hrest⟩
    have haff : LipschitzWith 1 (fun x ↦ W *ᵥ x + b) :=
      (lipschitzWith_affine_l1 W b).weaken (NNReal.coe_le_coe.mp hW)
    have hgs : LipschitzWith 1 (groupSort k (n := k * m)) := lipschitzWith_groupSort k (k * m)
    change LipschitzWith 1 (fun x ↦ rest.eval (groupSort k (W *ᵥ x + b)))
    simpa only [mul_one, Function.comp_def] using (ih hrest).comp (hgs.comp haff)

/-- Any `GroupSortNet` satisfying `IsNormBounded K` is `1`-Lipschitz from
`EuclideanSpace ℝ (Fin d)` to `Fin out → ℝ`. -/
theorem lipschitzWith_eval_of_isNormBounded {k d out : ℕ} {K : ℝ}
    {net : GroupSortNet k d out} (h : net.IsNormBounded K) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ net.eval x.ofLp) := by
  cases net with
  | affine W b =>
    change LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ W *ᵥ x.ofLp + b)
    exact (lipschitzWith_affine_l2_l1 W b).weaken (NNReal.coe_le_coe.mp h.1)
  | @layer _ m _ W b rest =>
    rcases h with ⟨hW, _, hrest⟩
    have haff : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ W *ᵥ x.ofLp + b) :=
      (lipschitzWith_affine_l2_l1 W b).weaken (NNReal.coe_le_coe.mp hW)
    have hgs : LipschitzWith 1 (groupSort k (n := k * m)) := lipschitzWith_groupSort k (k * m)
    have hrest_lip : LipschitzWith 1 rest.eval := lipschitzWith_eval_of_isInnerNormBounded hrest
    change LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
      rest.eval (groupSort k (W *ᵥ x.ofLp + b)))
    simpa only [mul_one, Function.comp_def] using hrest_lip.comp (hgs.comp haff)

/-- Every scalar-output `GroupSortNet` satisfying `IsNormBounded K` defines a `1`-Lipschitz
function on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_evalEuclidean_of_isNormBounded {k d : ℕ} {K : ℝ}
    {net : GroupSortNet k d 1} (h : net.IsNormBounded K) :
    LipschitzWith 1 net.evalEuclidean := by
  have hproj : LipschitzWith 1 (fun v : Fin 1 → ℝ ↦ v 0) :=
    LipschitzWith.mk_one fun u v ↦ norm_le_pi_norm (u - v) 0
  simpa [Function.comp_def, GroupSortNet.evalEuclidean_def] using
    hproj.comp (lipschitzWith_eval_of_isNormBounded h)

/-- Every function in `GS k d` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_of_mem_GS {k d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ GS k d) :
    LipschitzWith 1 f := by
  rcases mem_GS_iff.mp hf with ⟨_, _, net, hnet, rfl⟩
  exact lipschitzWith_evalEuclidean_of_isNormBounded hnet

/-- Parameter type of norm-bounded scalar-output `GroupSortNet` architectures realizing `GS k d`. -/
abbrev GSNet (k d : ℕ) : Type :=
  { net : GroupSortNet k d 1 // ∃ K : ℝ, 0 < K ∧ net.IsNormBounded K }

/-- The neuromanifold of realized functions of `GSNet k d` coincides with `GS k d`. -/
theorem realizedFunctions_gsNet_eq_GS (k d : ℕ) :
    TauCeti.Neuromanifold.realizedFunctions (fun p : GSNet k d ↦ p.val.evalEuclidean) = GS k d := by
  ext f
  simp only [TauCeti.Neuromanifold.mem_realizedFunctions, mem_GS_iff, Subtype.exists]
  constructor
  · rintro ⟨net, ⟨K, hK, hnet⟩, hf⟩
    exact ⟨K, hK, net, hnet, hf⟩
  · rintro ⟨K, hK, net, hnet, hf⟩
    exact ⟨net, ⟨K, hK, hnet⟩, hf⟩

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- The zero function belongs to `GS k d` for every `k, d : ℕ`. -/
theorem zero_mem_GS (k d : ℕ) : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ GS k d := by
  refine mem_GS_iff.mpr ⟨1, zero_lt_one, GroupSortNet.affine 0 0, ?_, ?_⟩
  · simp [Matrix.maxRowEuclideanNorm_zero]
  · funext x
    simp

/-- Non-vacuity witness: `x ↦ |x 0|` lies in `GS 2 1`. -/
theorem abs_mem_GS_two_one : (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) ∈ GS 2 1 := by
  let W₁ : Matrix (Fin (2 * 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.val = 0 then 1 else -1
  let W₂ : Matrix (Fin 1) (Fin (2 * 1)) ℝ := Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0
  let net : GroupSortNet 2 1 1 := .layer W₁ 0 (.affine W₂ 0)
  refine mem_GS_iff.mpr ⟨1, zero_lt_one, net, ?_, ?_⟩
  · refine ⟨?_, by simp, ?_, by simp⟩
    · rw [Matrix.maxRowEuclideanNorm_le_iff _ zero_le_one]
      intro i
      fin_cases i <;> simp [W₁]
    · rw [Matrix.maxRowL1Norm_le_iff]
      refine ⟨zero_le_one, fun i ↦ ?_⟩
      fin_cases i
      simp [W₂, Matrix.rowL1Norm_def, Fin.sum_univ_two]
  · funext x
    have h0 : (W₁ *ᵥ x.ofLp) ⟨0, by decide⟩ = x 0 := by
      simp [W₁, Matrix.mulVec, dotProduct]
    have h1 : (W₁ *ᵥ x.ofLp) ⟨1, by decide⟩ = -(x 0) := by
      simp [W₁, Matrix.mulVec, dotProduct]
    have hs : groupSort 2 (W₁ *ᵥ x.ofLp) 0 = |x 0| := by
      rw [show (0 : Fin (2 * 1)) = ⟨2 * 0, by decide⟩ from rfl,
        groupSort_two_even _ 0 Nat.zero_lt_one, h0, h1, abs_eq_max_neg]
    have hev : net.evalEuclidean x = (W₂ *ᵥ groupSort 2 (W₁ *ᵥ x.ofLp)) 0 := by
      simp [net]
    rw [hev, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [W₂, hs]

/-- Non-vacuity witness: the Euclidean norm `x ↦ ‖x‖` on `EuclideanSpace ℝ (Fin 1)` lies in
`GS 2 1`. -/
theorem norm_mem_GS_two_one : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖) ∈ GS 2 1 := by
  have hnorm : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖) = fun x ↦ |x 0| := by
    funext x
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hnorm]
  exact abs_mem_GS_two_one

/-- Sharpness witness: dropping the norm bound allows `x ↦ 2 * x 0`, which is not `1`-Lipschitz
and lies outside `GS k 1`. -/
theorem not_lipschitzWith_one_unbounded_first_layer (k : ℕ) :
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let net : GroupSortNet k 1 1 := .affine W 0
    ¬ net.IsNormBounded 1 ∧ ¬ LipschitzWith 1 net.evalEuclidean := by
  intro W net
  have hlip : ¬ LipschitzWith 1 net.evalEuclidean := by
    intro h
    have hd := h.dist_le_mul (EuclideanSpace.single 0 1) 0
    have hval : dist (net.evalEuclidean (EuclideanSpace.single 0 1)) (net.evalEuclidean 0) = 2 := by
      simp [net, W]
    have hx : dist (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
      simp [dist_zero_right]
    rw [hval, hx, NNReal.coe_one, one_mul] at hd
    norm_num at hd
  exact ⟨fun hnb ↦ hlip (lipschitzWith_evalEuclidean_of_isNormBounded hnb), hlip⟩

/-- Membership sharpness: `x ↦ 2 * x 0` does not belong to `GS k 1` for any `k : ℕ`. -/
theorem two_mul_coord_not_mem_GS (k : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 * x 0) ∉ GS k 1 := by
  intro hmem
  have hlip := (lipschitzWith_of_mem_GS hmem).dist_le_mul (EuclideanSpace.single 0 1) 0
  have hx : dist (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
    simp [dist_zero_right]
  rw [hx, NNReal.coe_one, one_mul] at hlip
  simp only [Real.dist_eq, PiLp.single_apply, ↓reduceIte, PiLp.zero_apply, mul_zero,
    sub_zero] at hlip
  norm_num at hlip

/-- Sharpness witness for the inner $\ell_\infty$ norm constraint: a depth-$2$ network whose
first weight matrix satisfies `W₁.maxRowEuclideanNorm = 1` but whose second weight matrix has
`Matrix.maxRowL1Norm W₂ = 2 > 1` fails to be `1`-Lipschitz. -/
theorem not_lipschitzWith_one_unbounded_inner_layer :
    let W₁ : Matrix (Fin (2 * 1)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let W₂ : Matrix (Fin 1) (Fin (2 * 1)) ℝ := Matrix.of fun _ _ ↦ 1
    let net : GroupSortNet 2 1 1 := .layer W₁ 0 (.affine W₂ 0)
    W₁.maxRowEuclideanNorm = 1 ∧ 1 < Matrix.maxRowL1Norm W₂ ∧
      ¬ LipschitzWith 1 net.evalEuclidean := by
  intro W₁ W₂ net
  have hw1 : W₁.maxRowEuclideanNorm = 1 := by
    apply le_antisymm
    · rw [Matrix.maxRowEuclideanNorm_le_iff _ zero_le_one]
      intro i
      simp [W₁]
    · have h0 := Matrix.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm W₁ 0
      simpa [W₁] using h0
  have hw2 : 1 < Matrix.maxRowL1Norm W₂ := by
    have h0 := Matrix.rowL1Norm_le_maxRowL1Norm W₂ 0
    rw [Matrix.rowL1Norm_def, Fin.sum_univ_two] at h0
    simp only [W₂, Matrix.of_apply, Real.norm_eq_abs, abs_one] at h0
    linarith
  have hlip : ¬ LipschitzWith 1 net.evalEuclidean := by
    intro h
    have hd := h.dist_le_mul (EuclideanSpace.single 0 1) 0
    have hev1 : net.evalEuclidean (EuclideanSpace.single 0 1) = 2 := by
      have hW1 : ∀ i, (W₁ *ᵥ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp + 0) i = 1 := by
        intro i
        simp [W₁]
      have h0 : groupSort 2 (W₁ *ᵥ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp + 0)
          ⟨0, by decide⟩ = 1 := by
        rw [groupSort_two_even _ 0 Nat.zero_lt_one, hW1, hW1, max_self]
      have h1 : groupSort 2 (W₁ *ᵥ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp + 0)
          ⟨1, by decide⟩ = 1 := by
        rw [groupSort_two_odd _ 0 Nat.zero_lt_one, hW1, hW1, min_self]
      change (W₂ *ᵥ groupSort 2 (W₁ *ᵥ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp + 0) + 0)
        0 = 2
      rw [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [W₂, Matrix.of_apply, one_mul]
      rw [show (0 : Fin (2 * 1)) = ⟨0, by decide⟩ from rfl,
        show (1 : Fin (2 * 1)) = ⟨1, by decide⟩ from rfl, h0, h1]
      norm_num
    have hev0 : net.evalEuclidean 0 = 0 := by
      have hW0 : ∀ i, (W₁ *ᵥ (0 : EuclideanSpace ℝ (Fin 1)).ofLp + 0) i = 0 := by
        intro i
        simp [W₁]
      have h0 : groupSort 2 (W₁ *ᵥ (0 : EuclideanSpace ℝ (Fin 1)).ofLp + 0)
          ⟨0, by decide⟩ = 0 := by
        rw [groupSort_two_even _ 0 Nat.zero_lt_one, hW0, hW0, max_self]
      have h1 : groupSort 2 (W₁ *ᵥ (0 : EuclideanSpace ℝ (Fin 1)).ofLp + 0)
          ⟨1, by decide⟩ = 0 := by
        rw [groupSort_two_odd _ 0 Nat.zero_lt_one, hW0, hW0, min_self]
      change (W₂ *ᵥ groupSort 2 (W₁ *ᵥ (0 : EuclideanSpace ℝ (Fin 1)).ofLp + 0) + 0) 0 = 0
      rw [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [W₂, Matrix.of_apply, one_mul]
      rw [show (0 : Fin (2 * 1)) = ⟨0, by decide⟩ from rfl,
        show (1 : Fin (2 * 1)) = ⟨1, by decide⟩ from rfl, h0, h1]
      norm_num
    have hx : dist (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
      simp [dist_zero_right]
    rw [hev1, hev0, Real.dist_eq, sub_zero, abs_of_pos zero_lt_two, hx, NNReal.coe_one, one_mul]
      at hd
    norm_num at hd
  exact ⟨hw1, hw2, hlip⟩

end Architecture

end GroupSortNetwork

end
