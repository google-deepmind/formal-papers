/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SumOfTranslates.Comparison
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Instances.EReal

/-!
# General Sum of Translates Perturbation Theorems

This module proves the multi-node perturbation theorems on the lifted cyclic simplex
$\overline{\Sigma}_n$ and the torus cyclic simplex $\overline{L} \subseteq \mathbb{T}^n$,
preserving arc maxima monotonicity and strictness under strict concavity of the kernel.

## Main declarations

* `SumOfTranslates.exists_perturbation_lifted`: general perturbation theorem on
  `liftedCyclicSimplex n`.
* `SumOfTranslates.exists_perturbation_torus`: general perturbation theorem on
  `closedTorusSimplex n`.

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace SumOfTranslates

/-! ### Auxiliary lifted-simplex and Fin helpers -/

private theorem fin2_ne_succ : ∀ m : Fin 2, m ≠ m + 1 := by decide

private theorem liftedArcEnd_lt {n : ℕ} [NeZero n] (x : Fin n → ℝ) {k : Fin n}
    (hk : k.val + 1 < n) : liftedArcEnd x k = x ⟨k.val + 1, hk⟩ := by
  change (if h : k.val + 1 < n then x ⟨k.val + 1, h⟩ else x 0 + 1) = _; simp [hk]

private theorem liftedArcEnd_last {n : ℕ} [NeZero n] (x : Fin n → ℝ) {k : Fin n}
    (hk : ¬ k.val + 1 < n) : liftedArcEnd x k = x 0 + 1 := by
  change (if h : k.val + 1 < n then x ⟨k.val + 1, h⟩ else x 0 + 1) = _; simp [hk]

private theorem liftedArcEnd_zero {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] (x : Fin n → ℝ) :
    liftedArcEnd x 0 = x 1 := by
  have h0_lt : (0 : Fin n).val + 1 < n := by simp; omega
  rw [liftedArcEnd_lt x h0_lt, show (⟨(0 : Fin n).val + 1, h0_lt⟩ : Fin n) = 1 from by
    ext; simp only [Fin.val_zero, zero_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]]

private theorem liftedArcEnd_one {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] (x : Fin n → ℝ) :
    liftedArcEnd x 1 = x ⟨2, by omega⟩ := by
  have h1n : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have h1_lt : (1 : Fin n).val + 1 < n := by rw [h1n]; omega
  rw [liftedArcEnd_lt x h1_lt, show (⟨(1 : Fin n).val + 1, h1_lt⟩ : Fin n) = ⟨2, by omega⟩ from
    by ext; simp only [h1n]]

private theorem liftedArcEnd_eq_add_one {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : Fin n) :
    liftedArcEnd x k = if k.val + 1 < n then x (k + 1) else x (k + 1) + 1 := by
  by_cases hk : k.val + 1 < n
  · have hn1 : 1 < n := by omega
    have hk1 : k + 1 = ⟨k.val + 1, hk⟩ := by
      ext; rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hk]
    rw [liftedArcEnd_lt x hk, hk1]; simp [hk]
  · have hn : k.val + 1 = n := by have := k.isLt; omega
    have hk1 : k + 1 = 0 := by
      rcases eq_or_ne n 1 with rfl | hn1
      · exact Subsingleton.elim _ _
      · have hlt1 : 1 < n := by have := NeZero.pos n; omega
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hlt1, hn]
    rw [liftedArcEnd_last x hk, hk1]; simp [hk]

private theorem periodic_sub_liftedArcEnd {n : ℕ} [NeZero n] {K : ℝ → EReal}
    (hK : Function.Periodic K 1) (x : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    K (t - liftedArcEnd x k) = K (t - x (k + 1)) := by
  rw [liftedArcEnd_eq_add_one]; split_ifs
  · rfl
  · simpa [sub_add_eq_sub_sub, sub_add_cancel] using (hK (t - x (k + 1) - 1)).symm

private theorem monotone_of_forall_lt {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ k : Fin n, (hk : k.val + 1 < n) → x k ≤ x ⟨k.val + 1, hk⟩) : Monotone x := by
  have hstep : ∀ d : ℕ, ∀ i j : Fin n, j.val - i.val = d → i ≤ j → x i ≤ x j := by
    intro d; induction d with
    | zero => intro i j hd hij; rw [(Fin.ext (by have := Fin.le_def.mp hij; omega) : i = j)]
    | succ d ih =>
      intro i j hd hij; have hlt : i.val + 1 < n := by have := j.isLt; omega
      exact (hx i hlt).trans
        (ih ⟨i.val + 1, hlt⟩ j (by dsimp; omega) (Fin.le_def.mpr (by dsimp; omega)))
  intro i j hij; exact hstep (j.val - i.val) i j rfl hij

private theorem mem_liftedCyclicSimplex_iff_forall {n : ℕ} [NeZero n] {x : Fin n → ℝ} :
    x ∈ liftedCyclicSimplex n ↔ ∀ k : Fin n, x k ≤ liftedArcEnd x k := by
  refine ⟨fun hx k ↦ le_liftedArcEnd_of_mem hx k, fun hx ↦ ?_⟩
  rw [mem_liftedCyclicSimplex_iff]
  refine ⟨monotone_of_forall_lt fun k hk ↦ by simpa [liftedArcEnd_lt x hk] using hx k, fun hn ↦ ?_⟩
  have hlast : ¬ (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).val + 1 < n := by simp; omega
  simpa [liftedArcEnd_last x hlast] using hx ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

private theorem torusPureSumTranslates_coe {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, Function.Periodic (K j) 1) (x : Fin n → ℝ) (r : ℝ) :
    torusPureSumTranslates K (fun j ↦ (x j : UnitAddCircle)) (r : UnitAddCircle) =
      pureSumTranslates K x r := by
  simp only [torusPureSumTranslates_apply, pureSumTranslates_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← QuotientAddGroup.mk_sub]; exact torusFun_coe_of_periodic (hK j) (r - x j)

private theorem mem_torusDiag_iff {n : ℕ} {y : Fin n → UnitAddCircle} :
    y ∈ torusDiag n ↔ ∀ i j, y i = y j := Iff.rfl

private theorem torusArc_of_mem_diag {n : ℕ} [NeZero n] {y : Fin n → UnitAddCircle}
    (hn : n ≠ 1) (hy : y ∈ torusDiag n) (k : Fin n) :
    torusArc y k = if k.val + 1 = n then univ else {y k} := by
  classical
  change (if n = 1 then univ else if y ∈ torusDiag n then
    if k.val + 1 = n then univ else {y k} else torusClosedArc (y k) (y (k + 1))) = _
  simp [hn, hy]

private theorem liftedArcEnd_sub_eq_one_imp {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ liftedCyclicSimplex n) {k : Fin n}
    (hk1 : liftedArcEnd x k - x k = 1) :
    (∀ m : Fin n, (x m : UnitAddCircle) = (x 0 : UnitAddCircle)) ∧
      x (k + 1) = liftedArcEnd x (k + 1) := by
  have h1n : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hlast : x last ≤ x 0 + 1 := hx.2 (NeZero.pos n)
  by_cases hk : k.val + 1 < n
  · have hk1_val : (k + 1 : Fin n) = ⟨k.val + 1, hk⟩ := by
      ext; rw [Fin.val_add, h1n, Nat.mod_eq_of_lt hk]
    have hk1_last : x ⟨k.val + 1, hk⟩ ≤ x last := hx.1 (Fin.le_def.mpr (by dsimp [last]; omega))
    rw [liftedArcEnd_lt x hk] at hk1
    have h0k : x 0 ≤ x k := hx.1 (Fin.zero_le k)
    refine ⟨fun m ↦ ?_, ?_⟩
    · rcases le_or_gt m.val k.val with hmk | hmk
      · have h0m := hx.1 (Fin.zero_le m); have hmk' := hx.1 (Fin.le_def.mpr hmk)
        rw [show x m = x 0 by linarith]
      · have hk1m := hx.1 (Fin.le_def.mpr (by dsimp; omega) : (⟨k.val + 1, hk⟩ : Fin n) ≤ m)
        have hmlast := hx.1 (Fin.le_def.mpr (by have := m.isLt; dsimp [last]; omega) : m ≤ last)
        rw [show x m = x 0 + 1 by linarith, QuotientAddGroup.mk_add,
          show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period (1 : ℝ), add_zero]
    · rw [hk1_val]
      by_cases hk2 : k.val + 1 + 1 < n
      · rw [liftedArcEnd_lt x (by dsimp; exact hk2)]
        have hle1 := hx.1 (Fin.le_def.mpr (by simp) :
          (⟨k.val + 1, hk⟩ : Fin n) ≤ ⟨(⟨k.val + 1, hk⟩ : Fin n).val + 1, by dsimp; exact hk2⟩)
        have hle2 := hx.1 (Fin.le_def.mpr (by dsimp [last]; omega) :
          (⟨(⟨k.val + 1, hk⟩ : Fin n).val + 1, by dsimp; exact hk2⟩ : Fin n) ≤ last)
        linarith
      · rw [liftedArcEnd_last x (by dsimp; exact hk2)]; linarith
  · have h0_last : (k + 1 : Fin n) = 0 := by
      ext; rw [Fin.val_add, Fin.val_zero, h1n, show k.val + 1 = n by have := k.isLt; omega]; simp
    have hklast : k = last := Fin.ext (by dsimp [last]; have := k.isLt; omega)
    rw [liftedArcEnd_last x hk, hklast] at hk1
    refine ⟨fun m ↦ ?_, ?_⟩
    · have h0m := hx.1 (Fin.zero_le m)
      have hmlast := hx.1 (Fin.le_def.mpr (by have := m.isLt; dsimp [last]; omega) : m ≤ last)
      rw [show x m = x 0 by linarith]
    · have h0_lt : (0 : Fin n).val + 1 < n := by simp; omega
      have h0eq : (⟨(0 : Fin n).val + 1, h0_lt⟩ : Fin n) = 1 := by
        ext; simp only [Fin.val_zero, zero_add, h1n]
      have h01 := hx.1 (Fin.zero_le (1 : Fin n))
      have h1_last := hx.1 (Fin.le_def.mpr (by rw [h1n]; dsimp [last]; omega) : (1 : Fin n) ≤ last)
      rw [h0_last, liftedArcEnd_lt x h0_lt, h0eq]; linarith

private def PerturbPureSpec {n : ℕ} [NeZero n] (ν : Fin n → ℝ) (K : ℝ → EReal)
    (w : Fin n → ℝ) (I Jset : Finset (Fin n)) (ε : ℝ) : Prop :=
  ∃ w' ∈ liftedCyclicSimplex n,
    (∀ l, |w' l - w l| < ε) ∧ (w' ≠ w) ∧
    (∀ l, ¬ ((l - 1 ∈ I ∧ l ∈ I) ∨ (l - 1 ∈ Jset ∧ l ∈ Jset)) → w' l ≠ w l) ∧
    (∀ l, ¬ (l - 1 ∈ Jset ∧ l ∈ Jset ∧ l + 1 ∈ Jset ∧ w l = liftedArcEnd w l) →
      w' l < liftedArcEnd w' l) ∧
    (∀ i ∈ I, liftedArc w' i ⊆ liftedArc w i) ∧
    (∀ j ∈ Jset, liftedArc w j ⊆ liftedArc w' j) ∧
    (∀ i ∈ I, ∀ t ∈ liftedArc w' i,
      ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - w' l) ≤
        ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - w l)) ∧
    (∀ j ∈ Jset, ∀ t ∈ liftedArc w j,
      ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - w l) ≤
        ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - w' l)) ∧
    (IsStrictConcaveKernel K →
      (∀ i ∈ I, ∀ t ∈ liftedArc w' i,
        ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - w' l) <
          ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - w l)) ∧
      (∀ j ∈ Jset, ∀ t ∈ liftedArc w j,
        ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - w l) <
          ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - w' l)))

/-! ### Case 0: alternating partition perturbation -/

private theorem case_zero_shift_mem {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : u ∈ liftedCyclicSimplex n) {a b : Fin n} (hne : a ≠ b)
    {t : ℝ} (ht : t ∈ liftedArc u b) :
    (if a < b then t - u a else t + 1 - u a) ∈
      Icc (0 : ℝ) 0 ∪ Icc (liftedArcEnd u a - u a) 1 := by
  rw [liftedArc_def] at ht
  have hlast_le : u ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ u 0 + 1 := hu.2 (NeZero.pos n)
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte]
    have hab_v := Fin.lt_def.mp hab; have ha1_lt : a.val + 1 < n := by have := b.isLt; omega
    have hle_ub : liftedArcEnd u b ≤ u 0 + 1 := by
      by_cases hb1 : b.val + 1 < n
      · rw [liftedArcEnd_lt u hb1]
        exact (hu.1 (Fin.le_def.mpr (by dsimp; omega) :
          ⟨b.val + 1, hb1⟩ ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)).trans hlast_le
      · rw [liftedArcEnd_last u hb1]
    refine Or.inr ⟨?_, by linarith [ht.2, hu.1 (Fin.zero_le a), hle_ub]⟩
    rw [liftedArcEnd_lt u ha1_lt]
    linarith [hu.1 (Fin.le_def.mpr (by dsimp; omega) : (⟨a.val + 1, ha1_lt⟩ : Fin n) ≤ b), ht.1]
  · simp only [hab, ↓reduceIte]
    have hba := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hab) hne.symm)
    have hb1_lt : b.val + 1 < n := by have := a.isLt; omega
    have hle_ua : liftedArcEnd u a ≤ u 0 + 1 := by
      by_cases ha1 : a.val + 1 < n
      · rw [liftedArcEnd_lt u ha1]
        exact (hu.1 (Fin.le_def.mpr (by dsimp; omega) :
          ⟨a.val + 1, ha1⟩ ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)).trans hlast_le
      · rw [liftedArcEnd_last u ha1]
    refine Or.inr ⟨by linarith [hu.1 (Fin.zero_le b), ht.1, hle_ua], ?_⟩
    rw [liftedArcEnd_lt u hb1_lt] at ht
    linarith [hu.1 (Fin.le_def.mpr (by dsimp; omega) : (⟨b.val + 1, hb1_lt⟩ : Fin n) ≤ a), ht.2]

private theorem case_zero_pair_aux {n : ℕ} [NeZero n] {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : IsPeriodicKernel K) {u v : Fin n → ℝ}
    (hu : u ∈ liftedCyclicSimplex n) (hv : v ∈ liftedCyclicSimplex n)
    {a b : Fin n} (hne : a ≠ b) (huv1 : u a < v a) (huv2 : liftedArcEnd v a < liftedArcEnd u a)
    (hbal : ν a * (v a - u a) = ν (a + 1) * (liftedArcEnd u a - liftedArcEnd v a))
    {t : ℝ} (ht : t ∈ liftedArc u b) :
    ((ν a : EReal) * K (t - u a) + (ν (a + 1) : EReal) * K (t - u (a + 1)) ≤
      (ν a : EReal) * K (t - v a) + (ν (a + 1) : EReal) * K (t - v (a + 1))) ∧
    (IsStrictConcaveKernel K →
      (ν a : EReal) * K (t - u a) + (ν (a + 1) : EReal) * K (t - u (a + 1)) <
        (ν a : EReal) * K (t - v a) + (ν (a + 1) : EReal) * K (t - v (a + 1))) := by
  have hK_eq : ∀ y : ℝ, K ((if a < b then t - u a else t + 1 - u a) - (y - u a)) =
      K (t - y) := fun y ↦ by
    rw [show (if a < b then t - u a else t + 1 - u a) - (y - u a) =
      (if a < b then t - y else (t - y) + 1) by split_ifs <;> ring]
    split_ifs; exacts [rfl, hK.2 (t - y)]
  have h0 : K ((if a < b then t - u a else t + 1 - u a) - 0) = K (t - u a) := by
    simpa [sub_self] using hK_eq (u a)
  have hsh := case_zero_shift_mem hu hne ht
  constructor
  · have hwid := widening_add_le_of_le hK le_rfl (sub_pos.mpr huv1)
      (sub_le_sub_right (le_liftedArcEnd_of_mem hv a) (u a)) (sub_lt_sub_right huv2 (u a))
      (liftedArcEnd_sub_le_one_of_mem hu a) (hν a) (hν (a + 1)) (by linarith) hsh
    rwa [h0, hK_eq (v a), hK_eq (liftedArcEnd u a), hK_eq (liftedArcEnd v a),
      periodic_sub_liftedArcEnd hK.2 u a t, periodic_sub_liftedArcEnd hK.2 v a t] at hwid
  · intro hKs
    have hwid := widening_add_lt_of_le hK hKs le_rfl (sub_pos.mpr huv1)
      (sub_le_sub_right (le_liftedArcEnd_of_mem hv a) (u a)) (sub_lt_sub_right huv2 (u a))
      (liftedArcEnd_sub_le_one_of_mem hu a) (hν a) (hν (a + 1)) (by linarith) hsh
    rwa [h0, hK_eq (v a), hK_eq (liftedArcEnd u a), hK_eq (liftedArcEnd v a),
      periodic_sub_liftedArcEnd hK.2 u a t, periodic_sub_liftedArcEnd hK.2 v a t] at hwid

private theorem perturbation_case_zero {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {w : Fin n → ℝ} (hw : w ∈ liftedCyclicSimplex n)
    {I Jset : Finset (Fin n)} (hI : I.Nonempty) (hJset : Jset.Nonempty)
    (hd : Disjoint I Jset) (hu : I ∪ Jset = Finset.univ)
    (hnondeg : ∀ i ∈ I, w i < liftedArcEnd w i)
    (hcase0 : ∀ l : Fin n, ¬ (l ∈ I ∧ l + 1 ∈ I) ∧ ¬ (l ∈ Jset ∧ l + 1 ∈ Jset))
    {ε : ℝ} (hε : 0 < ε) : PerturbPureSpec ν K w I Jset ε := by
  have hmem_iff : ∀ l : Fin n, l ∈ I ↔ l ∉ Jset := fun l ↦
    ⟨fun hl hJ ↦ Finset.disjoint_left.mp hd hl hJ,
      fun hJ ↦ (Finset.mem_union.mp (hu ▸ Finset.mem_univ l)).resolve_right hJ⟩
  have hIJ : ∀ l : Fin n, l ∈ I ↔ l + 1 ∈ Jset := fun l ↦ by
    have := hcase0 l; have := hmem_iff l; have := hmem_iff (l + 1); tauto
  have hJI : ∀ l : Fin n, l ∈ Jset ↔ l + 1 ∈ I := fun l ↦ by
    have := hcase0 l; have := hmem_iff l; have := hmem_iff (l + 1); tauto
  set δ := I.inf' hI (fun i ↦ liftedArcEnd w i - w i)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hI).mpr fun i hi ↦ sub_pos.mpr (hnondeg i hi)
  set ν_min := Finset.univ.inf' Finset.univ_nonempty ν
  have hν_min : 0 < ν_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hν j
  set η := min ε (δ / 2); have hη : 0 < η := lt_min hε (half_pos hδ)
  set h := (η * ν_min) / 2; have hh : 0 < h := by positivity
  let w' : Fin n → ℝ := fun l ↦ if l ∈ I then w l + h / ν l else w l - h / ν l
  have hstep_lt : ∀ l, h / ν l < η := fun l ↦ by
    have hdiv := div_le_div_of_nonneg_left hh.le hν_min (Finset.inf'_le ν (Finset.mem_univ l))
    have hhm : h / ν_min = η / 2 := by dsimp [h]; have := hν_min.ne'; field_simp
    linarith
  have hstep_pos : ∀ l, 0 < h / ν l := fun l ↦ div_pos hh (hν l)
  have hI_end : ∀ i ∈ I, liftedArcEnd w' i = liftedArcEnd w i - h / ν (i + 1) := fun i hi ↦ by
    have hi1 : i + 1 ∉ I := fun hmem ↦ Finset.disjoint_left.mp hd hmem ((hIJ i).mp hi)
    rw [liftedArcEnd_eq_add_one w' i, liftedArcEnd_eq_add_one w i]
    by_cases hlt : i.val + 1 < n <;> simp [hlt, w', hi1, sub_eq_add_neg, add_assoc, add_comm]
  have hJ_end : ∀ j ∈ Jset, liftedArcEnd w' j = liftedArcEnd w j + h / ν (j + 1) := fun j hj ↦ by
    have hj1 : j + 1 ∈ I := (hJI j).mp hj
    rw [liftedArcEnd_eq_add_one w' j, liftedArcEnd_eq_add_one w j]
    by_cases hlt : j.val + 1 < n <;> simp [hlt, w', hj1, add_assoc, add_comm]
  have hstrict_arc : ∀ l : Fin n, w' l < liftedArcEnd w' l := fun l ↦ by
    by_cases hl : l ∈ I
    · have hlen : δ ≤ liftedArcEnd w l - w l := Finset.inf'_le _ hl
      have h1 : h / ν l < δ / 2 := (hstep_lt l).trans_le (min_le_right _ _)
      have h2 : h / ν (l + 1) < δ / 2 := (hstep_lt (l + 1)).trans_le (min_le_right _ _)
      simp only [w', hl, ↓reduceIte, hI_end l hl]; linarith
    · have hlJ : l ∈ Jset := by have := hmem_iff l; tauto
      simp only [w', hl, ↓reduceIte, hJ_end l hlJ]
      linarith [le_liftedArcEnd_of_mem hw l, hstep_pos l, hstep_pos (l + 1)]
  have hw' : w' ∈ liftedCyclicSimplex n :=
    mem_liftedCyclicSimplex_iff_forall.mpr fun l ↦ (hstrict_arc l).le
  have hne_all : ∀ l : Fin n, w' l ≠ w l := fun l ↦ by
    by_cases hl : l ∈ I <;> simp only [w', hl, ↓reduceIte] <;> linarith [hstep_pos l]
  have hfilter : Finset.univ.filter (fun m ↦ w' m ≠ w m) = Finset.univ :=
    Finset.filter_eq_self.mpr fun l _ ↦ hne_all l
  have hsum_pair : ∀ (A B : Finset (Fin n)), Disjoint A B → A ∪ B = Finset.univ →
      (∀ l : Fin n, l ∈ A ↔ l + 1 ∈ B) → ∀ g : Fin n → EReal,
      (∑ l : Fin n, g l) = ∑ a ∈ A, (g a + g (a + 1)) := fun A B hAB hU hnext g ↦ by
    have h1 : ∑ a ∈ A, g (a + 1) = ∑ b ∈ B, g b :=
      Finset.sum_bij (fun a _ ↦ a + 1) (fun a ha ↦ (hnext a).mp ha)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun b hb ↦ ⟨b - 1, (hnext (b - 1)).mpr (by simpa using hb), by abel⟩) (fun _ _ ↦ rfl)
    rw [Finset.sum_add_distrib, h1, ← Finset.sum_union hAB, hU]
  have hsum_I := hsum_pair I Jset hd hu hIJ
  have hsum_J := hsum_pair Jset I hd.symm (Finset.union_comm I Jset ▸ hu) hJI
  have hI_cond : ∀ i ∈ I, w i < w' i ∧ liftedArcEnd w' i < liftedArcEnd w i ∧
      ν i * (w' i - w i) = ν (i + 1) * (liftedArcEnd w i - liftedArcEnd w' i) := fun i hi ↦ by
    have hn1 := (hν i).ne'; have hn2' := (hν (i + 1)).ne'
    refine ⟨by simp only [w', hi, ↓reduceIte]; linarith [hstep_pos i],
      by rw [hI_end i hi]; linarith [hstep_pos (i + 1)], ?_⟩
    rw [show w' i - w i = h / ν i by simp [w', hi],
      show liftedArcEnd w i - liftedArcEnd w' i = h / ν (i + 1) by rw [hI_end i hi]; ring]
    field_simp
  have hJ_cond : ∀ j ∈ Jset, w' j < w j ∧ liftedArcEnd w j < liftedArcEnd w' j ∧
      ν j * (w j - w' j) = ν (j + 1) * (liftedArcEnd w' j - liftedArcEnd w j) := fun j hj ↦ by
    have hj_nI : j ∉ I := fun hmem ↦ Finset.disjoint_left.mp hd hmem hj
    have hn1 := (hν j).ne'; have hn2' := (hν (j + 1)).ne'
    refine ⟨by simp only [w', hj_nI, ↓reduceIte]; linarith [hstep_pos j],
      by rw [hJ_end j hj]; linarith [hstep_pos (j + 1)], ?_⟩
    rw [show w j - w' j = h / ν j by simp only [w', hj_nI, ↓reduceIte]; ring,
      show liftedArcEnd w' j - liftedArcEnd w j = h / ν (j + 1) by rw [hJ_end j hj]; ring]
    field_simp
  refine ⟨w', hw', ?_, fun heq ↦ hne_all 0 (congrFun heq 0), fun l _ ↦ hne_all l,
    fun l _ ↦ hstrict_arc l, fun i hi ↦ Icc_subset_Icc (hI_cond i hi).1.le (hI_cond i hi).2.1.le,
    fun j hj ↦ Icc_subset_Icc (hJ_cond j hj).1.le (hJ_cond j hj).2.1.le, ?_, ?_, ?_⟩
  · intro l; by_cases hl : l ∈ I
    · simp only [w', hl, ↓reduceIte, add_sub_cancel_left, abs_of_pos (hstep_pos l)]
      exact (hstep_lt l).trans_le (min_le_left _ _)
    · simp only [w', hl, ↓reduceIte, sub_sub_cancel_left, abs_neg, abs_of_pos (hstep_pos l)]
      exact (hstep_lt l).trans_le (min_le_left _ _)
  · intro i hi t ht
    rw [hfilter, hsum_J (fun l ↦ (ν l : EReal) * K (t - w' l)),
      hsum_J (fun l ↦ (ν l : EReal) * K (t - w l))]
    exact Finset.sum_le_sum fun j hj ↦ (case_zero_pair_aux hν hK hw' hw
      (fun heq ↦ Finset.disjoint_left.mp hd hi (by subst heq; exact hj))
      (hJ_cond j hj).1 (hJ_cond j hj).2.1 (hJ_cond j hj).2.2 ht).1
  · intro j hj t ht
    rw [hfilter, hsum_I (fun l ↦ (ν l : EReal) * K (t - w l)),
      hsum_I (fun l ↦ (ν l : EReal) * K (t - w' l))]
    exact Finset.sum_le_sum fun i hi ↦ (case_zero_pair_aux hν hK hw hw'
      (fun heq ↦ Finset.disjoint_left.mp hd hi (by subst heq; exact hj))
      (hI_cond i hi).1 (hI_cond i hi).2.1 (hI_cond i hi).2.2 ht).1
  · intro hKs; refine ⟨fun i hi t ht ↦ ?_, fun j hj t ht ↦ ?_⟩
    · rw [hfilter, hsum_J (fun l ↦ (ν l : EReal) * K (t - w' l)),
        hsum_J (fun l ↦ (ν l : EReal) * K (t - w l))]
      exact ereal_sum_lt_sum_of_nonempty hJset fun j hj ↦ (case_zero_pair_aux hν hK hw' hw
        (fun heq ↦ Finset.disjoint_left.mp hd hi (by subst heq; exact hj))
        (hJ_cond j hj).1 (hJ_cond j hj).2.1 (hJ_cond j hj).2.2 ht).2 hKs
    · rw [hfilter, hsum_I (fun l ↦ (ν l : EReal) * K (t - w l)),
        hsum_I (fun l ↦ (ν l : EReal) * K (t - w' l))]
      exact ereal_sum_lt_sum_of_nonempty hI fun i hi ↦ (case_zero_pair_aux hν hK hw hw'
        (fun heq ↦ Finset.disjoint_left.mp hd hi (by subst heq; exact hj))
        (hI_cond i hi).1 (hI_cond i hi).2.1 (hI_cond i hi).2.2 ht).2 hKs

/-! ### Cyclic rotation and node-dropping reduction -/

private def rotLift {n : ℕ} (s : Fin n) (x : Fin n → ℝ) (l : Fin n) : ℝ :=
  if l.val + s.val < n then x (l + s) else x (l + s) + 1

private def unrotLift {n : ℕ} (s : Fin n) (x' : Fin n → ℝ) (m : Fin n) : ℝ :=
  if m.val < s.val then x' (m - s) - 1 else x' (m - s)

private theorem rotLift_unrotLift {n : ℕ} [NeZero n] (s : Fin n) (x' : Fin n → ℝ) :
    rotLift s (unrotLift s x') = x' := by
  ext l; simp only [rotLift, unrotLift]; split_ifs with h1 h2 h2
  · exfalso; have hn : (l + s).val = l.val + s.val := by simp [Fin.val_add, Nat.mod_eq_of_lt h1]
    omega
  · simp [add_sub_cancel_right]
  · simp [add_sub_cancel_right]
  · exfalso; have hsum := Nat.le_of_not_lt h1
    have hlt2n : l.val + s.val < 2 * n := by have := l.isLt; have := s.isLt; omega
    have hn : (l + s).val = l.val + s.val - n := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod hsum, Nat.mod_eq_of_lt (by omega)]
    have := l.isLt; omega

private theorem unrotLift_rotLift {n : ℕ} [NeZero n] (s : Fin n) (x : Fin n → ℝ) :
    unrotLift s (rotLift s x) = x := by
  have hinj : Function.Injective (rotLift s) := fun x₁ x₂ h ↦ by
    ext m; have hm := congrFun h (m - s); simp only [rotLift, sub_add_cancel] at hm
    split_ifs at hm <;> linarith
  exact hinj (rotLift_unrotLift s (rotLift s x))

private theorem liftedArcEnd_rotLift {n : ℕ} [NeZero n] (s : Fin n) (x : Fin n → ℝ) (l : Fin n) :
    liftedArcEnd (rotLift s x) l =
      if l.val + s.val < n then liftedArcEnd x (l + s) else liftedArcEnd x (l + s) + 1 := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hl0 := Subsingleton.elim l 0; have hs0 := Subsingleton.elim s 0
    subst hl0; subst hs0; simp [liftedArcEnd_last, rotLift]
  have hn_pos := NeZero.pos n
  have h1_val : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  by_cases hl1 : l.val + 1 < n
  · have hls_lt : (l + 1 : Fin n).val = l.val + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hl1]
    rw [liftedArcEnd_eq_add_one]; simp only [hl1, ↓reduceIte, rotLift, hls_lt]
    by_cases hsum1 : l.val + s.val < n
    · have hls_val : (l + s).val = l.val + s.val := by simp [Fin.val_add, Nat.mod_eq_of_lt hsum1]
      simp only [hsum1, ↓reduceIte, liftedArcEnd_eq_add_one]
      rw [show l + 1 + s = l + s + 1 by abel]
      by_cases hsum2 : l.val + 1 + s.val < n
      · simp [hsum2, show (l + s).val + 1 < n by omega]
      · simp [hsum2, show ¬ ((l + s).val + 1 < n) by omega]
    · have hsum2 : ¬ (l.val + 1 + s.val < n) := by omega
      have hlt2n : l.val + s.val < 2 * n := by have := l.isLt; have := s.isLt; omega
      have hls_val : (l + s).val = l.val + s.val - n := by
        rw [Fin.val_add, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hsum1), Nat.mod_eq_of_lt (by omega)]
      rw [show l + 1 + s = l + s + 1 by abel]
      simp [hsum1, hsum2, liftedArcEnd_eq_add_one,
        show (l + s).val + 1 < n by have := s.isLt; omega]
  · have hln : l.val + 1 = n := by have := l.isLt; omega
    rw [liftedArcEnd_last _ hl1]
    by_cases hs0 : s.val = 0
    · have hsz : s = 0 := Fin.ext hs0; subst hsz
      simp [l.isLt, liftedArcEnd_last _ (by simpa using hl1), rotLift, NeZero.ne n]
    · have hsum1 : ¬ (l.val + s.val < n) := by omega
      have hlt2n : l.val + s.val < 2 * n := by have := l.isLt; have := s.isLt; omega
      have hls_val : (l + s).val = l.val + s.val - n := by
        rw [Fin.val_add, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hsum1), Nat.mod_eq_of_lt (by omega)]
      have hls1 : l + s + 1 = s := by
        ext; rw [Fin.val_add, hls_val, h1_val, show l.val + s.val - n + 1 = s.val by omega,
          Nat.mod_eq_of_lt s.isLt]
      simp [hsum1, rotLift, s.isLt, liftedArcEnd_eq_add_one,
        show (l + s).val + 1 < n by omega, hls1]

private theorem mem_liftedCyclicSimplex_rotLift {n : ℕ} [NeZero n] (s : Fin n) {x : Fin n → ℝ}
    (hx : x ∈ liftedCyclicSimplex n) : rotLift s x ∈ liftedCyclicSimplex n := by
  rw [mem_liftedCyclicSimplex_iff_forall]; intro l
  rw [rotLift, liftedArcEnd_rotLift]; split_ifs <;> linarith [le_liftedArcEnd_of_mem hx (l + s)]

private theorem mem_liftedCyclicSimplex_unrotLift {n : ℕ} [NeZero n] (s : Fin n) {x' : Fin n → ℝ}
    (hx' : x' ∈ liftedCyclicSimplex n) : unrotLift s x' ∈ liftedCyclicSimplex n := by
  rw [mem_liftedCyclicSimplex_iff_forall]; intro m
  have hle := le_liftedArcEnd_of_mem hx' (m - s)
  have h1 := liftedArcEnd_rotLift s (unrotLift s x') (m - s)
  have h2 : rotLift s (unrotLift s x') (m - s) = x' (m - s) := by rw [rotLift_unrotLift]
  rw [rotLift_unrotLift, sub_add_cancel] at h1; rw [rotLift, sub_add_cancel] at h2
  split_ifs at h1 h2 <;> linarith

private theorem mem_liftedArc_rotLift {n : ℕ} [NeZero n] (s : Fin n) (x : Fin n → ℝ) (l : Fin n)
    (t : ℝ) : t ∈ liftedArc (rotLift s x) l ↔
      (if l.val + s.val < n then t else t - 1) ∈ liftedArc x (l + s) := by
  simp only [liftedArc_def, mem_Icc, rotLift, liftedArcEnd_rotLift]
  split_ifs <;> exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private def dropOne {n : ℕ} [NeZero n] (m : Fin (n - 1)) : Fin n :=
  if m.val = 0 then 0 else ⟨m.val + 1, by omega⟩

private def toDrop {n : ℕ} (hn3 : 3 ≤ n) (l : Fin n) : Fin (n - 1) :=
  if l.val = 0 then ⟨0, by omega⟩ else ⟨l.val - 1, by omega⟩

private theorem dropOne_injective {n : ℕ} [NeZero n] : Function.Injective (dropOne (n := n)) := by
  intro a b h; simp only [dropOne] at h
  split_ifs at h with ha hb hb
  · exact Fin.ext (by omega)
  · exfalso; have hval := congrArg Fin.val h; simp at hval
  · exfalso; have hval := congrArg Fin.val h; simp at hval
  · have hval := congrArg Fin.val h; simp at hval; exact Fin.ext (by omega)

private theorem toDrop_dropOne {n : ℕ} (hn3 : 3 ≤ n) [NeZero n]
    (m : Fin (n - 1)) : toDrop hn3 (dropOne m) = m := by
  dsimp only [dropOne, toDrop]
  by_cases hm : m.val = 0
  · simp only [hm, ↓reduceIte, Fin.val_zero]; exact Fin.ext hm.symm
  · have hnz : (⟨m.val + 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp; omega
    simp only [hm, ↓reduceIte, hnz, Fin.val_mk, Nat.add_sub_cancel]

private theorem dropOne_toDrop {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] [NeZero (n - 1)] {l : Fin n}
    (hl1 : l ≠ 1) : dropOne (toDrop hn3 l) = l := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  dsimp only [toDrop, dropOne]
  by_cases h0 : l.val = 0
  · simp [h0, Fin.ext_iff]
  · have hne1 : l.val ≠ 1 := fun h ↦ hl1 (Fin.ext (by rw [h, h1]))
    have hnz : (⟨l.val - 1, by omega⟩ : Fin (n - 1)).val ≠ 0 := by dsimp; omega
    simp only [h0, ↓reduceIte, hnz]; exact Fin.ext (by simp; omega)

private theorem dropOne_ne_one {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] (m : Fin (n - 1)) :
    dropOne m ≠ (1 : Fin n) := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  intro heq; have hv := congrArg Fin.val heq; rw [h1] at hv
  simp only [dropOne] at hv; split_ifs at hv with hm
  · simp at hv
  · change m.val + 1 = 1 at hv; omega

private theorem dropOne_zero {n : ℕ} [NeZero n] [NeZero (n - 1)] :
    dropOne (0 : Fin (n - 1)) = (0 : Fin n) := by simp [dropOne]

private theorem dropOne_one {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] [NeZero (n - 1)] :
    dropOne (1 : Fin (n - 1)) = ⟨2, by omega⟩ := by
  have h1m : (1 : Fin (n - 1)).val = 1 := by rw [Fin.val_one' (n - 1), Nat.mod_eq_of_lt (by omega)]
  ext; simp only [dropOne, h1m, one_ne_zero, ↓reduceIte, Fin.val_mk]

private theorem liftedArcEnd_dropOne_of_ne_zero {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] [NeZero (n - 1)]
    (x : Fin n → ℝ) {m : Fin (n - 1)} (hm0 : m ≠ 0) :
    liftedArcEnd (fun k ↦ x (dropOne k)) m = liftedArcEnd x (dropOne m) := by
  have hm_pos : 0 < m.val := Nat.pos_of_ne_zero (fun h ↦ hm0 (Fin.ext h))
  have hd_val : (dropOne m).val = m.val + 1 := by simp [dropOne, hm_pos.ne']
  by_cases hm1 : m.val + 1 < n - 1
  · rw [liftedArcEnd_lt _ hm1, liftedArcEnd_lt x (by omega : (dropOne m).val + 1 < n)]
    congr 1; ext
    have hnz : (⟨m.val + 1, hm1⟩ : Fin (n - 1)).val ≠ 0 := by simp
    simp only [dropOne, hnz, ↓reduceIte, hm_pos.ne', Fin.val_mk]
  · rw [liftedArcEnd_last _ hm1, liftedArcEnd_last x (by omega), dropOne_zero]

private theorem liftedArcEnd_dropOne_zero {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] [NeZero (n - 1)]
    (x : Fin n → ℝ) : liftedArcEnd (fun k ↦ x (dropOne k)) 0 = x ⟨2, by omega⟩ := by
  have h0_lt : (0 : Fin (n - 1)).val + 1 < n - 1 := by simp; omega
  rw [liftedArcEnd_lt _ h0_lt]
  have h1eq : (⟨(0 : Fin (n - 1)).val + 1, h0_lt⟩ : Fin (n - 1)) = 1 := by
    ext; simp only [Fin.val_zero, zero_add, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
  rw [h1eq, dropOne_one hn3]

private theorem dropOne_pred_eq {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] [NeZero (n - 1)]
    {m : Fin (n - 1)} (hm1 : m ≠ 1) : dropOne (m - 1) = dropOne m - 1 := by
  have h1n : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have h1m : (1 : Fin (n - 1)).val = 1 := by rw [Fin.val_one' (n - 1), Nat.mod_eq_of_lt (by omega)]
  by_cases hm0 : m = 0
  · subst hm0
    have hpm : (0 : Fin (n - 1)) - 1 = ⟨n - 2, by omega⟩ := (eq_sub_of_add_eq (Fin.ext (by
      rw [Fin.val_add, h1m, Fin.val_mk, show n - 2 + 1 = n - 1 by omega,
        Nat.mod_self, Fin.val_zero]))).symm
    have hpn : (0 : Fin n) - 1 = ⟨n - 1, by omega⟩ := (eq_sub_of_add_eq (Fin.ext (by
      rw [Fin.val_add, h1n, Fin.val_mk, show n - 1 + 1 = n by omega,
        Nat.mod_self, Fin.val_zero]))).symm
    rw [hpm, dropOne_zero, hpn]
    ext; simp [dropOne, show n - 2 ≠ 0 by omega, show n - 2 + 1 = n - 1 by omega]
  · have hm_pos : 0 < m.val := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
    have hm_gt1 : 1 < m.val := by have : m.val ≠ 1 := fun h ↦ hm1 (Fin.ext (by rw [h, h1m])); omega
    have hpm : m - 1 = ⟨m.val - 1, by omega⟩ := (eq_sub_of_add_eq (Fin.ext (by
      rw [Fin.val_add, h1m, Fin.val_mk, Nat.sub_add_cancel hm_pos, Nat.mod_eq_of_lt m.isLt]))).symm
    have hdn : (dropOne m).val = m.val + 1 := by simp [dropOne, hm_pos.ne']
    have hpn : dropOne m - 1 = ⟨m.val, by omega⟩ := (eq_sub_of_add_eq (Fin.ext (by
      rw [Fin.val_add, h1n]; simp [hdn, Nat.mod_eq_of_lt (by omega : m.val + 1 < n)]))).symm
    rw [hpm, hpn]; ext; simp [dropOne, show m.val - 1 ≠ 0 by omega,
      Nat.sub_add_cancel hm_pos]

private theorem dropOne_succ_eq {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] [NeZero (n - 1)]
    {m : Fin (n - 1)} (hm0 : m ≠ 0) : dropOne (m + 1) = dropOne m + 1 := by
  have hm_pos : 0 < m.val := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
  have h1n : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have h1m : (1 : Fin (n - 1)).val = 1 := by rw [Fin.val_one' (n - 1), Nat.mod_eq_of_lt (by omega)]
  have hdn : (dropOne m).val = m.val + 1 := by simp [dropOne, hm_pos.ne']
  by_cases hm_last : m.val + 1 < n - 1
  · have hm' : m + 1 = ⟨m.val + 1, hm_last⟩ := by
      ext; rw [Fin.val_add, h1m, Nat.mod_eq_of_lt hm_last]
    have hn' : dropOne m + 1 = ⟨m.val + 2, by omega⟩ := by
      ext; rw [Fin.val_add, hdn, h1n, Nat.mod_eq_of_lt (by omega)]
    rw [hm', hn']; ext; simp [dropOne, hm_pos.ne']
  · have hm_eq : m.val = n - 2 := by have := m.isLt; omega
    have hm' : m + 1 = 0 := by
      ext; rw [Fin.val_add, h1m, hm_eq]; simp [show n - 2 + 1 = n - 1 by omega]
    have hn' : dropOne m + 1 = 0 := by
      ext; rw [Fin.val_add, hdn, h1n, hm_eq]; simp [show n - 2 + 1 + 1 = n by omega]
    rw [hm', hn', dropOne_zero]

private theorem liftedArcEnd_dropOne_toDrop {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] [NeZero (n - 1)]
    {x : Fin n → ℝ} {xt : Fin (n - 1) → ℝ} (hx : ∀ m, x (dropOne m) = xt m)
    {l : Fin n} (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    liftedArcEnd x l = liftedArcEnd xt (toDrop hn3 l) := by
  have hmd0 : toDrop hn3 l ≠ 0 := fun h0 ↦ hl0 (by rw [← dropOne_toDrop hn3 hl1, h0, dropOne_zero])
  calc liftedArcEnd x l = liftedArcEnd x (dropOne (toDrop hn3 l)) := by rw [dropOne_toDrop hn3 hl1]
    _ = liftedArcEnd (fun k ↦ x (dropOne k)) (toDrop hn3 l) :=
        (liftedArcEnd_dropOne_of_ne_zero hn3 x hmd0).symm
    _ = liftedArcEnd xt (toDrop hn3 l) := by congr 1; ext k; exact hx k

private theorem mem_liftedArc_dropOne_of_mem {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] [NeZero (n - 1)]
    {x : Fin n → ℝ} {xt : Fin (n - 1) → ℝ} (hx : ∀ m, x (dropOne m) = xt m)
    (hx01 : x 0 ≤ x 1) (hx12 : x 1 ≤ x ⟨2, by omega⟩)
    {P : Fin n → Prop} {Pt : Fin (n - 1) → Prop} (hPt : ∀ m, Pt m ↔ P (dropOne m))
    (hsame : (P 0 ∧ P 1) ∨ (¬ P 0 ∧ ¬ P 1)) :
    ∀ l, P l → ∀ t ∈ liftedArc x l, ∃ m, Pt m ∧ t ∈ liftedArc xt m := by
  have hxt0 : liftedArc xt 0 = Icc (x 0) (x ⟨2, by omega⟩) := by
    rw [liftedArc_def, ← hx 0, dropOne_zero]
    congr 1; exact (by congr 1; ext k; exact (hx k).symm : liftedArcEnd xt 0 = _).trans
      (liftedArcEnd_dropOne_zero hn3 x)
  intro l hl t ht
  by_cases hl0 : l = 0
  · subst hl0; rcases hsame with ⟨h0, _⟩ | ⟨hn0, _⟩
    · rw [liftedArc_def, liftedArcEnd_zero hn3 x] at ht
      exact ⟨0, (hPt 0).mpr (by rw [@dropOne_zero n]; exact h0),
        by rw [hxt0]; exact ⟨ht.1, ht.2.trans hx12⟩⟩
    · exact absurd hl hn0
  · by_cases hl1 : l = 1
    · subst hl1; rcases hsame with ⟨h0, _⟩ | ⟨_, hn1⟩
      · rw [liftedArc_def, liftedArcEnd_one hn3 x] at ht
        exact ⟨0, (hPt 0).mpr (by rw [@dropOne_zero n]; exact h0),
          by rw [hxt0]; exact ⟨hx01.trans ht.1, ht.2⟩⟩
      · exact absurd hl hn1
    · refine ⟨toDrop hn3 l, (hPt _).mpr (by rw [dropOne_toDrop hn3 hl1]; exact hl), ?_⟩
      rw [liftedArc_def, ← hx (toDrop hn3 l), dropOne_toDrop hn3 hl1,
        ← liftedArcEnd_dropOne_toDrop hn3 hx hl0 hl1]; exact ht

private theorem liftedArc_subset_dropOne {n : ℕ} (hn3 : 3 ≤ n) [NeZero n] [NeZero (n - 1)]
    {u v : Fin n → ℝ} {ut vt : Fin (n - 1) → ℝ}
    (hu : ∀ m, u (dropOne m) = ut m) (hv : ∀ m, v (dropOne m) = vt m)
    (hu01 : u 0 ≤ u 1) (hu12 : u 1 ≤ u ⟨2, by omega⟩) (h1eq : u 1 = v 1)
    {P : Fin n → Prop} {Pt : Fin (n - 1) → Prop} (hPt : ∀ m, Pt m ↔ P (dropOne m))
    (hsame : (P 0 ∧ P 1) ∨ (¬ P 0 ∧ ¬ P 1))
    (hsub_t : ∀ m, Pt m → liftedArc ut m ⊆ liftedArc vt m) :
    ∀ l, P l → liftedArc u l ⊆ liftedArc v l := by
  have hut0 : liftedArc ut 0 = Icc (u 0) (u ⟨2, by omega⟩) := by
    rw [liftedArc_def, ← hu 0, dropOne_zero]
    congr 1; exact (by congr 1; ext k; exact (hu k).symm : liftedArcEnd ut 0 = _).trans
      (liftedArcEnd_dropOne_zero hn3 u)
  have hvt0 : liftedArc vt 0 = Icc (v 0) (v ⟨2, by omega⟩) := by
    rw [liftedArc_def, ← hv 0, dropOne_zero]
    congr 1; exact (by congr 1; ext k; exact (hv k).symm : liftedArcEnd vt 0 = _).trans
      (liftedArcEnd_dropOne_zero hn3 v)
  intro l hl
  by_cases hl0 : l = 0
  · subst hl0; rcases hsame with ⟨h0, _⟩ | ⟨hn0, _⟩
    · have harc0 := hsub_t 0 ((hPt 0).mpr (by rw [@dropOne_zero n]; exact h0))
      rw [hut0, hvt0] at harc0
      have hs := Icc_subset_Icc_iff (hu01.trans hu12) |>.mp harc0
      rw [liftedArc_def, liftedArc_def, liftedArcEnd_zero hn3 u, liftedArcEnd_zero hn3 v, h1eq]
      exact Icc_subset_Icc hs.1 le_rfl
    · exact absurd hl hn0
  · by_cases hl1 : l = 1
    · subst hl1; rcases hsame with ⟨h0, _⟩ | ⟨_, hn1⟩
      · have harc0 := hsub_t 0 ((hPt 0).mpr (by rw [@dropOne_zero n]; exact h0))
        rw [hut0, hvt0] at harc0
        have hs := Icc_subset_Icc_iff (hu01.trans hu12) |>.mp harc0
        rw [liftedArc_def, liftedArc_def, liftedArcEnd_one hn3 u, liftedArcEnd_one hn3 v, h1eq]
        exact Icc_subset_Icc le_rfl hs.2
      · exact absurd hl hn1
    · have hsub := hsub_t (toDrop hn3 l) ((hPt _).mpr (by rw [dropOne_toDrop hn3 hl1]; exact hl))
      rw [liftedArc_def, liftedArc_def, ← hu (toDrop hn3 l), ← hv (toDrop hn3 l),
        dropOne_toDrop hn3 hl1, ← liftedArcEnd_dropOne_toDrop hn3 hu hl0 hl1,
        ← liftedArcEnd_dropOne_toDrop hn3 hv hl0 hl1] at hsub
      exact hsub

private theorem perturbation_drop_one {n : ℕ} (hn3 : 3 ≤ n) [NeZero n]
    (ih_pred : ∀ [NeZero (n - 1)] (ν : Fin (n - 1) → ℝ), (∀ j, 0 < ν j) →
      ∀ (K : ℝ → EReal), IsPeriodicKernel K →
      ∀ w ∈ liftedCyclicSimplex (n - 1), ∀ (I Jset : Finset (Fin (n - 1))),
        I.Nonempty → Jset.Nonempty → Disjoint I Jset → I ∪ Jset = Finset.univ →
        (∀ i ∈ I, w i < liftedArcEnd w i) → ∀ ε, 0 < ε → PerturbPureSpec ν K w I Jset ε)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {w : Fin n → ℝ} (hw : w ∈ liftedCyclicSimplex n)
    {I Jset : Finset (Fin n)} (hI : I.Nonempty) (hJset : Jset.Nonempty)
    (hd : Disjoint I Jset) (hu : I ∪ Jset = Finset.univ)
    (hnondeg : ∀ i ∈ I, w i < liftedArcEnd w i)
    (hsame : ((0 : Fin n) ∈ I ∧ (1 : Fin n) ∈ I) ∨ ((0 : Fin n) ∈ Jset ∧ (1 : Fin n) ∈ Jset))
    {ε : ℝ} (hε : 0 < ε) : PerturbPureSpec ν K w I Jset ε := by
  have hnz : NeZero (n - 1) := ⟨by omega⟩
  let νt : Fin (n - 1) → ℝ := fun m ↦ ν (dropOne m)
  let wt : Fin (n - 1) → ℝ := fun m ↦ w (dropOne m)
  let It : Finset (Fin (n - 1)) := Finset.univ.filter (fun m ↦ dropOne m ∈ I)
  let Jt : Finset (Fin (n - 1)) := Finset.univ.filter (fun m ↦ dropOne m ∈ Jset)
  have hIt_mem : ∀ m, m ∈ It ↔ dropOne m ∈ I := fun m ↦ by simp [It]
  have hJt_mem : ∀ m, m ∈ Jt ↔ dropOne m ∈ Jset := fun m ↦ by simp [Jt]
  have hdt : Disjoint It Jt := Finset.disjoint_left.mpr fun m hmI hmJ ↦
    Finset.disjoint_left.mp hd ((hIt_mem m).mp hmI) ((hJt_mem m).mp hmJ)
  have hut : It ∪ Jt = Finset.univ := by
    ext m; simp only [Finset.mem_union, hIt_mem, hJt_mem, Finset.mem_univ, iff_true]
    exact Finset.mem_union.mp (hu ▸ Finset.mem_univ (dropOne m))
  have hIt_ne : It.Nonempty := by
    rcases hsame with ⟨h0, _⟩ | ⟨_, h1⟩
    · exact ⟨0, (hIt_mem 0).mpr (dropOne_zero (n := n).symm ▸ h0)⟩
    · obtain ⟨i, hi⟩ := hI
      exact ⟨toDrop hn3 i, (hIt_mem _).mpr (by
        rw [dropOne_toDrop hn3 (fun heq ↦ Finset.disjoint_left.mp hd (heq ▸ hi) h1)]; exact hi)⟩
  have hJt_ne : Jt.Nonempty := by
    rcases hsame with ⟨_, h1⟩ | ⟨h0, _⟩
    · obtain ⟨j, hj⟩ := hJset
      exact ⟨toDrop hn3 j, (hJt_mem _).mpr (by
        rw [dropOne_toDrop hn3 (fun heq ↦ Finset.disjoint_left.mp hd h1 (heq ▸ hj))]; exact hj)⟩
    · exact ⟨0, (hJt_mem 0).mpr (dropOne_zero (n := n).symm ▸ h0)⟩
  have hwt_mem : wt ∈ liftedCyclicSimplex (n - 1) := by
    rw [mem_liftedCyclicSimplex_iff_forall]; intro m
    by_cases hm0 : m = 0
    · subst hm0; rw [liftedArcEnd_dropOne_zero hn3 w]; dsimp [wt]; rw [dropOne_zero]
      exact hw.1 (Fin.le_def.mpr (by rw [Fin.val_zero]; omega))
    · rw [liftedArcEnd_dropOne_of_ne_zero hn3 w hm0]; exact le_liftedArcEnd_of_mem hw (dropOne m)
  have h1n : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  let w2 := w ⟨2, by omega⟩
  have hw01_le : w 0 ≤ w 1 := hw.1 (Fin.le_def.mpr (by rw [Fin.val_zero, h1n]; omega))
  have hw12_le : w 1 ≤ w2 := hw.1 (Fin.le_def.mpr (by rw [h1n]; simp))
  have hend_0w : liftedArcEnd w 0 = w 1 := liftedArcEnd_zero hn3 w
  have hend_1w : liftedArcEnd w 1 = w2 := liftedArcEnd_one hn3 w
  have hnondeg_t : ∀ m ∈ It, wt m < liftedArcEnd wt m := fun m hm ↦ by
    have hmI : dropOne m ∈ I := (hIt_mem m).mp hm
    by_cases hm0 : m = 0
    · subst hm0; rw [dropOne_zero] at hmI
      have h1I : (1 : Fin n) ∈ I := by
        rcases hsame with ⟨_, h1⟩ | ⟨h0, _⟩
        · exact h1
        · exact absurd hmI (Finset.disjoint_left.mp hd · h0)
      dsimp [wt]; rw [dropOne_zero, liftedArcEnd_dropOne_zero hn3 w]
      have h02 : w 0 < w2 := (hend_0w ▸ hnondeg 0 hmI).trans (hend_1w ▸ hnondeg 1 h1I)
      exact h02
    · rw [liftedArcEnd_dropOne_of_ne_zero hn3 w hm0]; exact hnondeg (dropOne m) hmI
  let εt := if w 0 < w 1 ∧ w 1 < w2 then min ε (min (w 1 - w 0) (w2 - w 1)) else ε
  have hεt : 0 < εt := by
    dsimp [εt]; split_ifs with hlt
    · exact lt_min hε (lt_min (sub_pos.mpr hlt.1) (sub_pos.mpr hlt.2))
    · exact hε
  obtain ⟨wt', hwt'_mem, hwt'_dist, hwt'_ne, hwt'_ess, hwt'_deg, hwt'_arcI, hwt'_arcJ,
    hwt'_leI, hwt'_leJ, hwt'_strict⟩ :=
    ih_pred νt (fun m ↦ hν (dropOne m)) K hK wt hwt_mem It Jt hIt_ne hJt_ne hdt hut
      hnondeg_t εt hεt
  let w' : Fin n → ℝ := fun l ↦ if l = 1 then w 1 else wt' (toDrop hn3 l)
  have hw'_1 : w' 1 = w 1 := by simp [w']
  have hw'_drop : ∀ m : Fin (n - 1), w' (dropOne m) = wt' m := fun m ↦ by
    simp only [w', dropOne_ne_one hn3 m, ↓reduceIte, toDrop_dropOne]
  have hw'_0 : w' 0 = wt' 0 := by simpa [dropOne_zero] using hw'_drop 0
  have hw'_2 : w' ⟨2, by omega⟩ = wt' 1 := by simpa [dropOne_one hn3] using hw'_drop 1
  have hcase2_J : ¬ (w 0 < w 1 ∧ w 1 < w2) → (0 : Fin n) ∈ Jset ∧ (1 : Fin n) ∈ Jset := by
    intro hnot
    rcases eq_or_lt_of_le hw01_le with h01 | h01
    · have h0nI : (0 : Fin n) ∉ I := fun h0I ↦ by linarith [hend_0w ▸ hnondeg 0 h0I]
      rcases hsame with ⟨h0, _⟩ | hJ <;> [exact absurd h0 h0nI; exact hJ]
    · have h12 : w 1 = w2 := eq_of_le_of_not_lt hw12_le fun h12 ↦ hnot ⟨h01, h12⟩
      have h1nI : (1 : Fin n) ∉ I := fun h1I ↦ by linarith [hend_1w ▸ hnondeg 1 h1I]
      rcases hsame with ⟨_, h1⟩ | hJ <;> [exact absurd h1 h1nI; exact hJ]
  have hwt'_end0 : liftedArcEnd wt' 0 = w' ⟨2, by omega⟩ := by
    have h := liftedArcEnd_dropOne_zero hn3 w'
    rwa [show (fun k ↦ w' (dropOne k)) = wt' from funext hw'_drop] at h
  have hwt_end0 : liftedArcEnd wt 0 = w2 := liftedArcEnd_dropOne_zero hn3 w
  have hw'01_lt : w 0 < w 1 ∧ w 1 < w2 → w' 0 < w 1 ∧ w 1 < w' ⟨2, by omega⟩ := fun hlt ↦ by
    have hεt_eq : εt = min ε (min (w 1 - w 0) (w2 - w 1)) := by simp [εt, hlt]
    have hd0 := (hwt'_dist 0).trans_le (hεt_eq ▸ (min_le_right _ _).trans (min_le_left _ _))
    have hd1 := (hwt'_dist 1).trans_le (hεt_eq ▸ (min_le_right _ _).trans (min_le_right _ _))
    have hwt0 : wt 0 = w 0 := by simp [wt, dropOne_zero]
    have hwt1 : wt 1 = w2 := by simp [wt, dropOne_one hn3, w2]
    rw [hwt0] at hd0; rw [hwt1] at hd1; rw [hw'_0, hw'_2]
    exact ⟨by linarith [(abs_lt.mp hd0).2], by linarith [(abs_lt.mp hd1).1]⟩
  have hw'012 : w' 0 ≤ w 1 ∧ w 1 ≤ w' ⟨2, by omega⟩ := by
    by_cases hlt : w 0 < w 1 ∧ w 1 < w2
    · exact ⟨(hw'01_lt hlt).1.le, (hw'01_lt hlt).2.le⟩
    · have harc0 := hwt'_arcJ 0 ((hJt_mem 0).mpr (by rw [dropOne_zero]; exact (hcase2_J hlt).1))
      have hmem' := harc0 (show w 1 ∈ liftedArc wt 0 from by
        rw [liftedArc_def, hwt_end0, show wt 0 = w 0 by simp [wt, dropOne_zero]]
        exact ⟨hw01_le, hw12_le⟩)
      rw [liftedArc_def, hwt'_end0, ← hw'_0] at hmem'; exact hmem'
  have hend_0 : liftedArcEnd w' 0 = w 1 := hw'_1 ▸ liftedArcEnd_zero hn3 w'
  have hend_1 : liftedArcEnd w' 1 = w' ⟨2, by omega⟩ := liftedArcEnd_one hn3 w'
  have hw'_mem : w' ∈ liftedCyclicSimplex n := by
    rw [mem_liftedCyclicSimplex_iff_forall]; intro l
    by_cases hl0 : l = 0
    · subst hl0; rw [hend_0]; exact hw'012.1
    · by_cases hl1 : l = 1
      · subst hl1; rw [hw'_1, hend_1]; exact hw'012.2
      · rw [show w' l = wt' (toDrop hn3 l) by simp [w', hl1],
          liftedArcEnd_dropOne_toDrop hn3 hw'_drop hl0 hl1]
        exact le_liftedArcEnd_of_mem hwt'_mem (toDrop hn3 l)
  have hmoved : Finset.univ.filter (fun l ↦ w' l ≠ w l) =
      (Finset.univ.filter (fun m ↦ wt' m ≠ wt m)).map ⟨dropOne, dropOne_injective⟩ := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hne ↦ by
      have hl1 : l ≠ 1 := fun heq ↦ hne (by subst heq; exact hw'_1)
      have hwtl : wt (toDrop hn3 l) = w l := by dsimp only [wt]; rw [dropOne_toDrop hn3 hl1]
      have hw'l : w' l = wt' (toDrop hn3 l) := by simp [w', hl1]
      refine ⟨toDrop hn3 l, ?_, dropOne_toDrop hn3 hl1⟩
      rw [hwtl, ← hw'l]; exact hne,
      fun ⟨m, hm, hmeq⟩ ↦ hmeq ▸ (by rwa [hw'_drop])⟩
  have hsum_moved : ∀ (x_w : Fin n → ℝ) (x_t : Fin (n - 1) → ℝ),
      (∀ m, x_w (dropOne m) = x_t m) → ∀ t : ℝ,
      ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - x_w l) =
        ∑ m ∈ Finset.univ.filter (fun m ↦ wt' m ≠ wt m), (νt m : EReal) * K (t - x_t m) := by
    intro x_w x_t hxw t; rw [hmoved, Finset.sum_map]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [νt, hxw m]
  have hpred2 : (⟨2, by omega⟩ : Fin n) - 1 = 1 := (eq_sub_of_add_eq (Fin.ext (by
    rw [Fin.val_add, h1n]; simp [Nat.mod_eq_of_lt (by omega : 2 < n)]))).symm
  have hsame_I : ((0 : Fin n) ∈ I ∧ (1 : Fin n) ∈ I) ∨ ((0 : Fin n) ∉ I ∧ (1 : Fin n) ∉ I) := by
    rcases hsame with h | ⟨h0, h1⟩
    · exact Or.inl h
    · exact Or.inr ⟨fun h ↦ Finset.disjoint_left.mp hd h h0,
        fun h ↦ Finset.disjoint_left.mp hd h h1⟩
  have hsame_J : ((0 : Fin n) ∈ Jset ∧ (1 : Fin n) ∈ Jset) ∨
      ((0 : Fin n) ∉ Jset ∧ (1 : Fin n) ∉ Jset) := by
    rcases hsame with ⟨h0, h1⟩ | h
    · exact Or.inr ⟨fun h ↦ Finset.disjoint_left.mp hd h0 h,
        fun h ↦ Finset.disjoint_left.mp hd h1 h⟩
    · exact Or.inl h
  have hdrop_rel : ∀ (R : EReal → EReal → Prop) (u_w v_w : Fin n → ℝ) (u_t v_t : Fin (n - 1) → ℝ),
      (∀ m, u_w (dropOne m) = u_t m) → (∀ m, v_w (dropOne m) = v_t m) →
      u_w 0 ≤ u_w 1 → u_w 1 ≤ u_w ⟨2, by omega⟩ →
      ∀ (P : Fin n → Prop) (Pt : Fin (n - 1) → Prop), (∀ m, Pt m ↔ P (dropOne m)) →
      ((P 0 ∧ P 1) ∨ (¬ P 0 ∧ ¬ P 1)) →
      (∀ m, Pt m → ∀ t ∈ liftedArc u_t m, R
        (∑ l ∈ Finset.univ.filter (fun k ↦ wt' k ≠ wt k), (νt l : EReal) * K (t - u_t l))
        (∑ l ∈ Finset.univ.filter (fun k ↦ wt' k ≠ wt k), (νt l : EReal) * K (t - v_t l))) →
      ∀ l, P l → ∀ t ∈ liftedArc u_w l, R
        (∑ l ∈ Finset.univ.filter (fun k ↦ w' k ≠ w k), (ν l : EReal) * K (t - u_w l))
        (∑ l ∈ Finset.univ.filter (fun k ↦ w' k ≠ w k), (ν l : EReal) * K (t - v_w l)) := by
    intro R u_w v_w u_t v_t hu_t hv_t h01 h12 P Pt hPt hsm hrel l hl t ht
    obtain ⟨m, hm, ht'⟩ := mem_liftedArc_dropOne_of_mem hn3 hu_t h01 h12 hPt hsm l hl t ht
    rw [hsum_moved u_w u_t hu_t t, hsum_moved v_w v_t hv_t t]; exact hrel m hm t ht'
  refine ⟨w', hw'_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; by_cases hl1 : l = 1
    · subst hl1; simpa [hw'_1] using hε
    · rw [show w' l - w l = wt' (toDrop hn3 l) - wt (toDrop hn3 l) by
        simp [w', hl1, wt, dropOne_toDrop hn3 hl1]]
      refine (hwt'_dist (toDrop hn3 l)).trans_le ?_
      dsimp [εt]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  · intro heq; apply hwt'_ne; ext m; have h1 := congrFun heq (dropOne m); rwa [hw'_drop] at h1
  · intro l hl hweq; apply hl
    by_cases hl1 : l = 1
    · subst hl1; simpa [sub_self] using hsame
    · have heqt : wt' (toDrop hn3 l) = wt (toDrop hn3 l) := by
        have h1 : w' l = wt' (toDrop hn3 l) := by simp [w', hl1]
        have h2 : w l = wt (toDrop hn3 l) := by simp [wt, dropOne_toDrop hn3 hl1]
        linarith
      have h_ess := mt (hwt'_ess (toDrop hn3 l)) (not_not.mpr heqt); push Not at h_ess
      by_cases hl2 : l = ⟨2, by omega⟩
      · subst hl2
        have htd : toDrop hn3 ⟨2, by omega⟩ = 1 := by
          ext; simp [toDrop, Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
        rw [htd] at h_ess
        have h1m0 : (1 : Fin (n - 1)) - 1 = 0 := sub_self 1
        rw [h1m0] at h_ess
        rcases h_ess with ⟨h0t, h1t⟩ | ⟨h0t, h1t⟩
        · have h0I : (0 : Fin n) ∈ I := by simpa [dropOne_zero] using (hIt_mem 0).mp h0t
          have h1I : (1 : Fin n) ∈ I := by
            rcases hsame with ⟨_, h1⟩ | ⟨h0, _⟩
            · exact h1
            · exact absurd h0I (Finset.disjoint_left.mp hd · h0)
          exact Or.inl ⟨hpred2.symm ▸ h1I, by simpa [dropOne_one hn3] using (hIt_mem 1).mp h1t⟩
        · have h0J : (0 : Fin n) ∈ Jset := by simpa [dropOne_zero] using (hJt_mem 0).mp h0t
          have h1J : (1 : Fin n) ∈ Jset := by
            rcases hsame with ⟨h0, _⟩ | ⟨_, h1⟩
            · exact absurd h0 (Finset.disjoint_left.mp hd · h0J)
            · exact h1
          exact Or.inr ⟨hpred2.symm ▸ h1J, by simpa [dropOne_one hn3] using (hJt_mem 1).mp h1t⟩
      · have hm1 : toDrop hn3 l ≠ 1 := fun h1 ↦
          hl2 (by rw [← dropOne_toDrop hn3 hl1, h1, dropOne_one hn3])
        have hpd : dropOne (toDrop hn3 l - 1) = l - 1 := by
          rw [dropOne_pred_eq hn3 hm1, dropOne_toDrop hn3 hl1]
        rcases h_ess with ⟨hp, hc⟩ | ⟨hp, hc⟩
        · exact Or.inl ⟨hpd ▸ (hIt_mem _).mp hp, dropOne_toDrop hn3 hl1 ▸ (hIt_mem _).mp hc⟩
        · exact Or.inr ⟨hpd ▸ (hJt_mem _).mp hp, dropOne_toDrop hn3 hl1 ▸ (hJt_mem _).mp hc⟩
  · intro l hl; refine lt_of_le_of_ne (le_liftedArcEnd_of_mem hw'_mem l) fun heq ↦ hl ?_
    have harc0_sub : ¬ (w 0 < w 1 ∧ w 1 < w2) → wt' 0 ≤ w 0 ∧ w2 ≤ wt' 1 := fun hnot ↦ by
      have harc0 := hwt'_arcJ 0 ((hJt_mem 0).mpr (by rw [@dropOne_zero n]; exact (hcase2_J hnot).1))
      rw [liftedArc_def, liftedArc_def, hwt_end0, hwt'_end0, hw'_2,
        show wt 0 = w 0 by simp [wt, dropOne_zero]] at harc0
      exact (Icc_subset_Icc_iff (hw01_le.trans hw12_le)).mp harc0
    by_cases hl0 : l = 0
    · subst hl0
      have hnot : ¬ (w 0 < w 1 ∧ w 1 < w2) := fun hlt ↦ by
        rw [hend_0] at heq; exact (hw'01_lt hlt).1.ne heq
      have h01J := hcase2_J hnot; rw [hw'_0, hend_0] at heq
      have hsub := (harc0_sub hnot).1
      have hwt_eq : wt' 0 = wt 0 := by
        rw [show wt 0 = w 0 by simp [wt, dropOne_zero]]; linarith
      have h_ess := mt (hwt'_ess 0) (not_not.mpr hwt_eq); push Not at h_ess
      rcases h_ess with ⟨_, h0I⟩ | ⟨hm1, _⟩
      · exact absurd ((hIt_mem 0).mp h0I)
          (by rw [dropOne_zero]; exact fun h ↦ Finset.disjoint_left.mp hd h h01J.1)
      · have hne01 : (0 : Fin (n - 1)) ≠ 1 := by
          intro h; have := congrArg Fin.val h
          rw [Fin.val_zero, Fin.val_one' (n - 1), Nat.mod_eq_of_lt (by omega : 1 < n - 1)] at this
          omega
        have hpd : dropOne ((0 : Fin (n - 1)) - 1) = (0 : Fin n) - 1 := by
          rw [dropOne_pred_eq hn3 hne01, dropOne_zero]
        exact ⟨hpd ▸ (hJt_mem _).mp hm1, h01J.1, by simpa only [zero_add] using h01J.2,
          hend_0w ▸ (by linarith)⟩
    · by_cases hl1 : l = 1
      · subst hl1
        have hnot : ¬ (w 0 < w 1 ∧ w 1 < w2) := fun hlt ↦ by
          rw [hw'_1, hend_1] at heq; exact (hw'01_lt hlt).2.ne heq
        have h01J := hcase2_J hnot; rw [hw'_1, hend_1, hw'_2] at heq
        have hsub := (harc0_sub hnot).2
        have hwt_eq : wt' 1 = wt 1 := by
          rw [show wt 1 = w2 by simp [wt, dropOne_one hn3, w2]]; linarith
        have h_ess := mt (hwt'_ess 1) (not_not.mpr hwt_eq); push Not at h_ess
        rcases h_ess with ⟨h0I, _⟩ | ⟨_, h1J⟩
        · exact absurd ((hIt_mem 0).mp (by simpa using h0I))
            (by rw [dropOne_zero]; exact fun h ↦ Finset.disjoint_left.mp hd h h01J.1)
        · have h1p : (1 : Fin n) + 1 = ⟨2, by omega⟩ := by
            ext; rw [Fin.val_add, h1n]; simp [Nat.mod_eq_of_lt (by omega : 2 < n)]
          exact ⟨(by simp : (1 : Fin n) - 1 = 0) ▸ h01J.1, h01J.2,
            h1p ▸ (by simpa [dropOne_one hn3] using (hJt_mem 1).mp h1J),
            hend_1w ▸ (by linarith)⟩
      · have hmd0 : toDrop hn3 l ≠ 0 := fun h0 ↦
          hl0 (by rw [← dropOne_toDrop hn3 hl1, h0, dropOne_zero])
        have heq_t : wt' (toDrop hn3 l) = liftedArcEnd wt' (toDrop hn3 l) := by
          rwa [show wt' (toDrop hn3 l) = w' l by simp [w', hl1],
            ← liftedArcEnd_dropOne_toDrop hn3 hw'_drop hl0 hl1]
        have h_deg := mt (hwt'_deg (toDrop hn3 l)) heq_t.not_lt; push Not at h_deg
        rcases h_deg with ⟨hm_p, hm_c, hm_s, hwt_eq⟩
        have hw_c : dropOne (toDrop hn3 l) = l := dropOne_toDrop hn3 hl1
        have h_w_eq : w l = liftedArcEnd w l := by
          rwa [show w l = wt (toDrop hn3 l) by simp [wt, hw_c],
            liftedArcEnd_dropOne_toDrop hn3 (fun _ ↦ rfl) hl0 hl1]
        have hsJ : l + 1 ∈ Jset := by
          have hs := dropOne_succ_eq hn3 hmd0; rw [hw_c] at hs; exact hs ▸ (hJt_mem _).mp hm_s
        have hpJ : l - 1 ∈ Jset := by
          by_cases hm1 : toDrop hn3 l = 1
          · have h2eq : l = ⟨2, by omega⟩ := by rw [← hw_c, hm1, dropOne_one hn3]
            have h0J : (0 : Fin n) ∈ Jset := by
              simpa [dropOne_zero] using (hJt_mem 0).mp (by simpa [hm1] using hm_p)
            have h1J : (1 : Fin n) ∈ Jset := by
              rcases hsame with ⟨h0, _⟩ | ⟨_, h1⟩
              · exact absurd h0 (Finset.disjoint_left.mp hd · h0J)
              · exact h1
            rw [h2eq, hpred2]; exact h1J
          · have hp := dropOne_pred_eq hn3 hm1; rw [hw_c] at hp; exact hp ▸ (hJt_mem _).mp hm_p
        exact ⟨hpJ, hw_c ▸ (hJt_mem _).mp hm_c, hsJ, h_w_eq⟩
  · exact liftedArc_subset_dropOne hn3 hw'_drop (fun _ ↦ rfl) (hw'_1 ▸ hw'012.1)
      (hw'_1 ▸ hw'012.2) hw'_1 hIt_mem hsame_I hwt'_arcI
  · exact liftedArc_subset_dropOne hn3 (fun _ ↦ rfl) hw'_drop hw01_le
      hw12_le hw'_1.symm hJt_mem hsame_J hwt'_arcJ
  · exact hdrop_rel (· ≤ ·) w' w wt' wt hw'_drop (fun _ ↦ rfl) (hw'_1 ▸ hw'012.1)
      (hw'_1 ▸ hw'012.2) (· ∈ I) (· ∈ It) hIt_mem hsame_I hwt'_leI
  · exact hdrop_rel (· ≤ ·) w w' wt wt' (fun _ ↦ rfl) hw'_drop hw01_le hw12_le
      (· ∈ Jset) (· ∈ Jt) hJt_mem hsame_J hwt'_leJ
  · intro hKs; obtain ⟨hsI, hsJ⟩ := hwt'_strict hKs
    exact ⟨hdrop_rel (· < ·) w' w wt' wt hw'_drop (fun _ ↦ rfl) (hw'_1 ▸ hw'012.1)
        (hw'_1 ▸ hw'012.2) (· ∈ I) (· ∈ It) hIt_mem hsame_I hsI,
      hdrop_rel (· < ·) w w' wt wt' (fun _ ↦ rfl) hw'_drop hw01_le hw12_le
        (· ∈ Jset) (· ∈ Jt) hJt_mem hsame_J hsJ⟩

private theorem exists_perturbation_pure :
    ∀ n : ℕ, [NeZero n] →
      ∀ (ν : Fin n → ℝ), (∀ j, 0 < ν j) → ∀ (K : ℝ → EReal), IsPeriodicKernel K →
      ∀ w ∈ liftedCyclicSimplex n, ∀ (I Jset : Finset (Fin n)),
        I.Nonempty → Jset.Nonempty → Disjoint I Jset → I ∪ Jset = Finset.univ →
        (∀ i ∈ I, w i < liftedArcEnd w i) → ∀ ε, 0 < ε → PerturbPureSpec ν K w I Jset ε := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hne ν hν K hK w hw I Jset hI hJset hd hu hnondeg ε hε
    rcases Nat.lt_trichotomy n 2 with hn_lt | rfl | hn_gt
    · exfalso; have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1; obtain ⟨i, hi⟩ := hI; obtain ⟨j, hj⟩ := hJset
      exact Finset.disjoint_left.mp hd hi (Subsingleton.elim i j ▸ hj)
    · have hcase0 : ∀ l : Fin 2, ¬ (l ∈ I ∧ l + 1 ∈ I) ∧ ¬ (l ∈ Jset ∧ l + 1 ∈ Jset) := by
        intro l; have hne1 := fin2_ne_succ l
        have htot : I.card + Jset.card = 2 := by
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_fin]
        have hpair_le : ∀ (S : Finset (Fin 2)), l ∈ S → l + 1 ∈ S → 2 ≤ S.card := fun S h1 h2 ↦ by
          have hsub : ({l, l + 1} : Finset (Fin 2)) ⊆ S := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          simpa [Finset.card_pair hne1] using Finset.card_le_card hsub
        exact ⟨fun ⟨h1, h2⟩ ↦ hJset.ne_empty (Finset.card_eq_zero.mp (by
            have := hpair_le I h1 h2; omega)),
          fun ⟨h1, h2⟩ ↦ hI.ne_empty (Finset.card_eq_zero.mp (by
            have := hpair_le Jset h1 h2; omega))⟩
      exact perturbation_case_zero hν hK hw hI hJset hd hu hnondeg hcase0 hε
    · by_cases hcase0 : ∀ l : Fin n, ¬ (l ∈ I ∧ l + 1 ∈ I) ∧ ¬ (l ∈ Jset ∧ l + 1 ∈ Jset)
      · exact perturbation_case_zero hν hK hw hI hJset hd hu hnondeg hcase0 hε
      · obtain ⟨s, hs_same⟩ : ∃ s : Fin n, (s ∈ I ∧ s + 1 ∈ I) ∨ (s ∈ Jset ∧ s + 1 ∈ Jset) := by
          by_contra! hall
          exact hcase0 fun l ↦ ⟨fun h ↦ (hall l).1 h.1 h.2, fun h ↦ (hall l).2 h.1 h.2⟩
        let νr : Fin n → ℝ := fun l ↦ ν (l + s); let wr : Fin n → ℝ := rotLift s w
        let Ir : Finset (Fin n) := Finset.univ.filter (fun l ↦ l + s ∈ I)
        let Jr : Finset (Fin n) := Finset.univ.filter (fun l ↦ l + s ∈ Jset)
        have hIr_mem : ∀ l, l ∈ Ir ↔ l + s ∈ I := fun l ↦ by simp [Ir]
        have hJr_mem : ∀ l, l ∈ Jr ↔ l + s ∈ Jset := fun l ↦ by simp [Jr]
        have hdr : Disjoint Ir Jr := Finset.disjoint_left.mpr fun l hlI hlJ ↦
          Finset.disjoint_left.mp hd ((hIr_mem l).mp hlI) ((hJr_mem l).mp hlJ)
        have hur : Ir ∪ Jr = Finset.univ := by
          ext l; simp only [Finset.mem_union, hIr_mem, hJr_mem, Finset.mem_univ, iff_true]
          exact Finset.mem_union.mp (hu ▸ Finset.mem_univ (l + s))
        obtain ⟨i₀, hi₀⟩ := hI; obtain ⟨j₀, hj₀⟩ := hJset
        have hIr_ne : Ir.Nonempty := ⟨i₀ - s, (hIr_mem _).mpr (by simp [hi₀])⟩
        have hJr_ne : Jr.Nonempty := ⟨j₀ - s, (hJr_mem _).mpr (by simp [hj₀])⟩
        have hnondeg_r : ∀ l ∈ Ir, wr l < liftedArcEnd wr l := fun l hl ↦ by
          dsimp [wr]; rw [rotLift, liftedArcEnd_rotLift]
          split_ifs <;> linarith [hnondeg (l + s) ((hIr_mem l).mp hl)]
        have hsame_r : ((0 : Fin n) ∈ Ir ∧ (1 : Fin n) ∈ Ir) ∨
            ((0 : Fin n) ∈ Jr ∧ (1 : Fin n) ∈ Jr) := by
          rcases hs_same with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
          · exact Or.inl ⟨(hIr_mem 0).mpr (by simpa using hs1),
              (hIr_mem 1).mpr (by simpa [add_comm] using hs2)⟩
          · exact Or.inr ⟨(hJr_mem 0).mpr (by simpa using hs1),
              (hJr_mem 1).mpr (by simpa [add_comm] using hs2)⟩
        obtain ⟨wr', hwr'_mem, hwr'_dist, hwr'_ne, hwr'_ess, hwr'_deg, hwr'_arcI, hwr'_arcJ,
          hwr'_leI, hwr'_leJ, hwr'_strict⟩ :=
          perturbation_drop_one hn_gt (fun [NeZero (n - 1)] ↦ ih (n - 1) (by omega))
            (fun l ↦ hν (l + s)) hK (mem_liftedCyclicSimplex_rotLift s hw)
            hIr_ne hJr_ne hdr hur hnondeg_r hsame_r hε
        let w' : Fin n → ℝ := unrotLift s wr'
        have hw'_rot : rotLift s w' = wr' := rotLift_unrotLift s wr'
        have hdiff_eq : ∀ m : Fin n, w' m - w m = wr' (m - s) - wr (m - s) := fun m ↦ by
          have h1 : w' m = unrotLift s wr' m := rfl
          have h2 : w m = unrotLift s wr m := (unrotLift_rotLift s w).symm ▸ rfl
          rw [h1, h2]; simp only [unrotLift]; split_ifs <;> ring
        have hend_diff : ∀ (x_w x_r : Fin n → ℝ), rotLift s x_w = x_r → ∀ m : Fin n,
            liftedArcEnd x_w m - x_w m = liftedArcEnd x_r (m - s) - x_r (m - s) := by
          intro x_w x_r hxr m; subst hxr; rw [rotLift, liftedArcEnd_rotLift, sub_add_cancel]
          split_ifs <;> ring
        have hmoved_rot : ∀ (x_w x_r : Fin n → ℝ), rotLift s x_w = x_r → ∀ t : ℝ,
            ∑ l ∈ Finset.univ.filter (fun m ↦ w' m ≠ w m), (ν l : EReal) * K (t - x_w l) =
              ∑ l ∈ Finset.univ.filter (fun l ↦ wr' l ≠ wr l), (νr l : EReal) * K (t - x_r l) := by
          intro x_w x_r hxr t; subst hxr
          refine Finset.sum_bij (fun m _ ↦ m - s)
            (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
                           intro heq; apply hm; have := hdiff_eq m; linarith)
            (fun _ _ _ _ h ↦ by simpa using congrArg (· + s) h)
            (fun l hl ↦ ⟨l + s, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              intro heq; apply hl; have := hdiff_eq (l + s); simp at this; linarith, by abel⟩)
            (fun m _ ↦ by
              dsimp [νr]; rw [sub_add_cancel, rotLift]; split_ifs
              · rw [sub_add_cancel]
              · rw [sub_add_cancel]; congr 1
                simpa [sub_add_eq_sub_sub, sub_add_cancel] using hK.2 (t - x_w m - 1))
        have hrot_arc_in : ∀ (x_w x_r : Fin n → ℝ), rotLift s x_w = x_r → ∀ m t,
            t ∈ liftedArc x_w m →
            (if (m - s).val + s.val < n then t else t + 1) ∈ liftedArc x_r (m - s) := by
          intro x_w x_r hxr m t ht; subst hxr
          have h1 := (mem_liftedArc_rotLift s x_w (m - s)
            (if (m - s).val + s.val < n then t else t + 1)).mpr
          rw [sub_add_cancel] at h1; apply h1; split_ifs <;> simpa [sub_add_cancel] using ht
        have hrot_sum_per : ∀ (x : Fin n → ℝ) (t : ℝ),
            (∑ l ∈ Finset.univ.filter (fun l ↦ wr' l ≠ wr l), (νr l : EReal) * K (t + 1 - x l)) =
            ∑ l ∈ Finset.univ.filter (fun l ↦ wr' l ≠ wr l),
              (νr l : EReal) * K (t - x l) := fun x t ↦
          Finset.sum_congr rfl fun l _ ↦ by congr 1; simpa [add_sub_right_comm] using hK.2 (t - x l)
        have htrans : ∀ (R : EReal → EReal → Prop),
            (∀ a b c d, a = c → b = d → R a b → R c d) →
            ∀ (u_w u_r v_w v_r : Fin n → ℝ), rotLift s u_w = u_r → rotLift s v_w = v_r →
            ∀ (Q Qr : Fin n → Prop), (∀ m, Q m → Qr (m - s)) →
            (∀ l, Qr l → ∀ t ∈ liftedArc u_r l, R
              (∑ a ∈ Finset.univ.filter (fun a ↦ wr' a ≠ wr a), (νr a : EReal) * K (t - u_r a))
              (∑ a ∈ Finset.univ.filter (fun a ↦ wr' a ≠ wr a), (νr a : EReal) * K (t - v_r a))) →
            ∀ m, Q m → ∀ t ∈ liftedArc u_w m, R
              (∑ a ∈ Finset.univ.filter (fun a ↦ w' a ≠ w a), (ν a : EReal) * K (t - u_w a))
              (∑ a ∈ Finset.univ.filter (fun a ↦ w' a ≠ w a), (ν a : EReal) * K (t - v_w a)) := by
          intro R hcong u_w u_r v_w v_r hu_r hv_r Q Qr hQQ hrel m hm t ht
          rw [hmoved_rot u_w u_r hu_r t, hmoved_rot v_w v_r hv_r t]
          have h1 := hrel (m - s) (hQQ m hm) _ (hrot_arc_in u_w u_r hu_r m t ht)
          by_cases hc : (m - s).val + s.val < n
          · simpa [hc] using h1
          · simp only [hc, ↓reduceIte] at h1
            exact hcong _ _ _ _ (hrot_sum_per u_r t) (hrot_sum_per v_r t) h1
        have harc_rot : ∀ (u_w u_r v_w v_r : Fin n → ℝ), rotLift s u_w = u_r →
            rotLift s v_w = v_r → ∀ (Q Qr : Fin n → Prop), (∀ m, Q m → Qr (m - s)) →
            (∀ l, Qr l → liftedArc u_r l ⊆ liftedArc v_r l) →
            ∀ m, Q m → liftedArc u_w m ⊆ liftedArc v_w m := by
          intro u_w u_r v_w v_r hu_r hv_r Q Qr hQQ hsub m hm t ht
          have h2 := (mem_liftedArc_rotLift s v_w (m - s)
            (if (m - s).val + s.val < n then t else t + 1)).mp
            (hv_r ▸ hsub (m - s) (hQQ m hm) (hrot_arc_in u_w u_r hu_r m t ht))
          rw [sub_add_cancel] at h2; split_ifs at h2 <;> simpa using h2
        refine ⟨w', mem_liftedCyclicSimplex_unrotLift s hwr'_mem,
          fun m ↦ by rw [hdiff_eq m]; exact hwr'_dist (m - s), ?_, ?_, ?_,
          harc_rot w' wr' w wr hw'_rot rfl (· ∈ I) (· ∈ Ir)
            (fun m hm ↦ (hIr_mem _).mpr (by simpa using hm)) hwr'_arcI,
          harc_rot w wr w' wr' rfl hw'_rot (· ∈ Jset) (· ∈ Jr)
            (fun m hm ↦ (hJr_mem _).mpr (by simpa using hm)) hwr'_arcJ,
          htrans (· ≤ ·) (fun _ _ _ _ h1 h2 h ↦ h1 ▸ h2 ▸ h) w' wr' w wr hw'_rot rfl
            (· ∈ I) (· ∈ Ir) (fun m hm ↦ (hIr_mem _).mpr (by simpa using hm)) hwr'_leI,
          htrans (· ≤ ·) (fun _ _ _ _ h1 h2 h ↦ h1 ▸ h2 ▸ h) w wr w' wr' rfl hw'_rot
            (· ∈ Jset) (· ∈ Jr) (fun m hm ↦ (hJr_mem _).mpr (by simpa using hm)) hwr'_leJ,
          fun hKs ↦ let ⟨hsI, hsJ⟩ := hwr'_strict hKs
            ⟨htrans (· < ·) (fun _ _ _ _ h1 h2 h ↦ h1 ▸ h2 ▸ h) w' wr' w wr hw'_rot rfl
                (· ∈ I) (· ∈ Ir) (fun m hm ↦ (hIr_mem _).mpr (by simpa using hm)) hsI,
              htrans (· < ·) (fun _ _ _ _ h1 h2 h ↦ h1 ▸ h2 ▸ h) w wr w' wr' rfl hw'_rot
                (· ∈ Jset) (· ∈ Jr) (fun m hm ↦ (hJr_mem _).mpr (by simpa using hm)) hsJ⟩⟩
        · intro heq; apply hwr'_ne; ext l
          have h1 := hdiff_eq (l + s); have h2 : w' (l + s) = w (l + s) := congrFun heq (l + s)
          simp only [add_sub_cancel_right] at h1; linarith
        · intro m hm hweq; apply hm
          have hne_r : wr' (m - s) = wr (m - s) := by have := hdiff_eq m; linarith
          have h_ess := not_not.mp (mt (hwr'_ess (m - s)) (not_not.mpr hne_r))
          rcases h_ess with ⟨hp, hc⟩ | ⟨hp, hc⟩
          · exact Or.inl ⟨by have hp' := (hIr_mem _).mp hp
                             rwa [show m - s - 1 + s = m - 1 by abel] at hp',
              by simpa using (hIr_mem (m - s)).mp hc⟩
          · exact Or.inr ⟨by have hp' := (hJr_mem _).mp hp
                             rwa [show m - s - 1 + s = m - 1 by abel] at hp',
              by simpa using (hJr_mem (m - s)).mp hc⟩
        · intro m hm
          refine (by linarith [hwr'_deg (m - s) (by
            rintro ⟨hp, hc, hs, hwe⟩; apply hm
            refine ⟨by have hp' := (hJr_mem _).mp hp
                       rwa [show m - s - 1 + s = m - 1 by abel] at hp',
              by simpa using (hJr_mem _).mp hc,
              by have hs' := (hJr_mem _).mp hs
                 rwa [show m - s + 1 + s = m + 1 by abel] at hs',
              by linarith [hend_diff w wr rfl m]⟩), hend_diff w' wr' hw'_rot m])

/-! ### Public perturbation theorems -/

/-- **General maximum perturbation theorem on the lifted cyclic simplex**: given weights
`ν j > 0`, a $1$-periodic kernel `K`, a $1$-periodic $n$-field `J`, a lifted node configuration
`w ∈ liftedCyclicSimplex n`, a nontrivial partition `I ∪ Jset = univ` with `w i < liftedArcEnd w i`
for all `i ∈ I`, and `ε > 0`, there exists `w' ∈ liftedCyclicSimplex n` within `ε` of `w`
whose projection to `UnitAddCircle` differs from that of `w`, satisfying the non-equality and
non-degeneracy conditions of the partition, arc inclusions, pure and weighted sum inequalities,
and arc-maximum inequalities (with strict inequalities when `K` is strictly concave and the
relevant value or maximum is `≠ ⊥`). -/
theorem exists_perturbation_lifted {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J)
    {w : Fin n → ℝ} (hw : w ∈ liftedCyclicSimplex n)
    {I Jset : Finset (Fin n)} (hI : I.Nonempty) (hJset : Jset.Nonempty)
    (hd : Disjoint I Jset) (hu : I ∪ Jset = Finset.univ)
    (hnondeg : ∀ i ∈ I, w i < liftedArcEnd w i) {ε : ℝ} (hε : 0 < ε) :
    ∃ w' ∈ liftedCyclicSimplex n,
      (∀ l, |w' l - w l| < ε) ∧
      ((fun l ↦ (w' l : UnitAddCircle)) ≠ (fun l ↦ (w l : UnitAddCircle))) ∧
      (∀ l, ¬ ((l - 1 ∈ I ∧ l ∈ I) ∨ (l - 1 ∈ Jset ∧ l ∈ Jset)) → w' l ≠ w l) ∧
      (∀ l, ¬ (l - 1 ∈ Jset ∧ l ∈ Jset ∧ l + 1 ∈ Jset ∧ w l = liftedArcEnd w l) →
        w' l < liftedArcEnd w' l) ∧
      (∀ i ∈ I, liftedArc w' i ⊆ liftedArc w i) ∧
      (∀ j ∈ Jset, liftedArc w j ⊆ liftedArc w' j) ∧
      (∀ i ∈ I, ∀ t ∈ liftedArc w' i,
        pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) w' t ≤
          pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) w t) ∧
      (∀ j ∈ Jset, ∀ t ∈ liftedArc w j,
        pureSumTranslates (fun k s ↦ (ν k : EReal) * K s) w t ≤
          pureSumTranslates (fun k s ↦ (ν k : EReal) * K s) w' t) ∧
      (∀ i ∈ I, ∀ t ∈ liftedArc w' i,
        sumTranslates (fun j s ↦ (ν j : EReal) * K s) J w' t ≤
          sumTranslates (fun j s ↦ (ν j : EReal) * K s) J w t) ∧
      (∀ j ∈ Jset, ∀ t ∈ liftedArc w j,
        sumTranslates (fun k s ↦ (ν k : EReal) * K s) J w t ≤
          sumTranslates (fun k s ↦ (ν k : EReal) * K s) J w' t) ∧
      (∀ i ∈ I, liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J w' i ≤
        liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J w i) ∧
      (∀ j ∈ Jset, liftedArcMax (fun k s ↦ (ν k : EReal) * K s) J w j ≤
        liftedArcMax (fun k s ↦ (ν k : EReal) * K s) J w' j) ∧
      (IsStrictConcaveKernel K →
        (∀ i ∈ I, ∀ t ∈ liftedArc w' i,
          pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) w t ≠ ⊥ →
            pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) w' t <
              pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) w t) ∧
        (∀ j ∈ Jset, ∀ t ∈ liftedArc w j,
          pureSumTranslates (fun k s ↦ (ν k : EReal) * K s) w' t ≠ ⊥ →
            pureSumTranslates (fun k s ↦ (ν k : EReal) * K s) w t <
              pureSumTranslates (fun k s ↦ (ν k : EReal) * K s) w' t) ∧
        (∀ i ∈ I, ∀ t ∈ liftedArc w' i,
          sumTranslates (fun j s ↦ (ν j : EReal) * K s) J w t ≠ ⊥ →
            sumTranslates (fun j s ↦ (ν j : EReal) * K s) J w' t <
              sumTranslates (fun j s ↦ (ν j : EReal) * K s) J w t) ∧
        (∀ j ∈ Jset, ∀ t ∈ liftedArc w j,
          sumTranslates (fun k s ↦ (ν k : EReal) * K s) J w' t ≠ ⊥ →
            sumTranslates (fun k s ↦ (ν k : EReal) * K s) J w t <
              sumTranslates (fun k s ↦ (ν k : EReal) * K s) J w' t) ∧
        (∀ i ∈ I, liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J w i ≠ ⊥ →
          liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J w' i <
            liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J w i) ∧
        (∀ j ∈ Jset, liftedArcMax (fun k s ↦ (ν k : EReal) * K s) J w j ≠ ⊥ →
          liftedArcMax (fun k s ↦ (ν k : EReal) * K s) J w j <
            liftedArcMax (fun k s ↦ (ν k : EReal) * K s) J w' j)) := by
  obtain ⟨w', hw', hdist, hne, hess, hdeg, harcI, harcJ, hleI, hleJ, hstrict⟩ :=
    exists_perturbation_pure n ν hν K hK w hw I Jset hI hJset hd hu hnondeg (min ε (1 / 2))
      (lt_min hε (by norm_num))
  let moved := Finset.univ.filter (fun m ↦ w' m ≠ w m)
  let fixed := Finset.univ.filter (fun m ↦ ¬ (w' m ≠ w m))
  have hsplit : ∀ x t, pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) x t =
      (∑ l ∈ moved, (ν l : EReal) * K (t - x l)) + ∑ l ∈ fixed, (ν l : EReal) * K (t - x l) :=
    fun x t ↦ (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ w' m ≠ w m) _).symm
  have hfixed_eq : ∀ t, (∑ l ∈ fixed, (ν l : EReal) * K (t - w' l)) =
      ∑ l ∈ fixed, (ν l : EReal) * K (t - w l) := fun t ↦
    Finset.sum_congr rfl fun l hl ↦ by rw [not_not.mp (Finset.mem_filter.mp hl).2]
  have hpure_leI : ∀ i ∈ I, ∀ t ∈ liftedArc w' i,
      pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) w' t ≤
        pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) w t := fun i hi t ht ↦ by
    rw [hsplit w' t, hsplit w t, hfixed_eq t]; exact add_le_add (hleI i hi t ht) le_rfl
  have hpure_leJ : ∀ j ∈ Jset, ∀ t ∈ liftedArc w j,
      pureSumTranslates (fun k s ↦ (ν k : EReal) * K s) w t ≤
        pureSumTranslates (fun k s ↦ (ν k : EReal) * K s) w' t := fun j hj t ht ↦ by
    rw [hsplit w t, hsplit w' t, hfixed_eq t]; exact add_le_add (hleJ j hj t ht) le_rfl
  have hsum_leI : ∀ i ∈ I, ∀ t ∈ liftedArc w' i,
      sumTranslates (fun j s ↦ (ν j : EReal) * K s) J w' t ≤
        sumTranslates (fun j s ↦ (ν j : EReal) * K s) J w t := fun i hi t ht ↦
    add_le_add le_rfl (hpure_leI i hi t ht)
  have hsum_leJ : ∀ j ∈ Jset, ∀ t ∈ liftedArc w j,
      sumTranslates (fun k s ↦ (ν k : EReal) * K s) J w t ≤
        sumTranslates (fun k s ↦ (ν k : EReal) * K s) J w' t := fun j hj t ht ↦
    add_le_add le_rfl (hpure_leJ j hj t ht)
  refine ⟨w', hw', fun l ↦ (hdist l).trans_le (min_le_left _ _), ?_, hess, hdeg, harcI, harcJ,
    hpure_leI, hpure_leJ, hsum_leI, hsum_leJ,
    fun i hi ↦ by rw [liftedArcMax_def, liftedArcMax_def]; exact iSup₂_le fun t ht ↦
      (hsum_leI i hi t ht).trans (le_iSup₂ (f := fun s _ ↦
        sumTranslates (fun j r ↦ (ν j : EReal) * K r) J w s) t (harcI i hi ht)),
    fun j hj ↦ by rw [liftedArcMax_def, liftedArcMax_def]; exact iSup₂_le fun t ht ↦
      (hsum_leJ j hj t ht).trans (le_iSup₂ (f := fun s _ ↦
        sumTranslates (fun k r ↦ (ν k : EReal) * K r) J w' s) t (harcJ j hj ht)), ?_⟩
  · intro hcoe; apply hne; ext l
    have h2 : ((w' l - w l : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, congrFun hcoe l, sub_self]
    have hle : |w' l - w l| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one]; linarith [(hdist l).trans_le (min_le_right _ _)]
    have hnorm := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hle
    rw [h2, norm_zero] at hnorm; linarith [abs_eq_zero.mp hnorm.symm]
  · intro hKs; obtain ⟨hsI, hsJ⟩ := hstrict hKs
    have hpure_lt : ∀ {x y : Fin n → ℝ} (t : ℝ),
        (∑ l ∈ moved, (ν l : EReal) * K (t - x l)) < ∑ l ∈ moved, (ν l : EReal) * K (t - y l) →
        (x = w' ∧ y = w ∨ x = w ∧ y = w') →
        pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t ≠ ⊥ →
        pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) x t <
          pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t := fun t hlt hxy hnb ↦ by
      rw [hsplit _ t]; rw [hsplit _ t] at hnb ⊢
      have hfx : (∑ l ∈ fixed, (ν l : EReal) * K (t - _)) =
          ∑ l ∈ fixed, (ν l : EReal) * K (t - _) :=
        hxy.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hfixed_eq t)
          (fun ⟨_, _⟩ ↦ by subst_vars; exact (hfixed_eq t).symm)
      rw [hfx, ← EReal.coe_toReal (sum_ne_top_coe_mul_K hK hν fixed _ t)
        (EReal.add_ne_bot_iff.mp hnb).2]
      exact EReal.add_lt_add_right_coe hlt _
    have hsum_lt : ∀ {x y : Fin n → ℝ} (t : ℝ),
        (pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t ≠ ⊥ →
          pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) x t <
            pureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t) →
        sumTranslates (fun j s ↦ (ν j : EReal) * K s) J y t ≠ ⊥ →
        sumTranslates (fun j s ↦ (ν j : EReal) * K s) J x t <
          sumTranslates (fun j s ↦ (ν j : EReal) * K s) J y t := fun t hp hnb ↦ by
      simp only [sumTranslates_apply] at hnb ⊢
      rw [← EReal.coe_toReal (hJ.ne_top t) (EReal.add_ne_bot_iff.mp hnb).1]
      exact EReal.add_lt_add_left_coe (hp (EReal.add_ne_bot_iff.mp hnb).2) _
    let h_fix : ℝ → EReal := fun t ↦ J t + ∑ l ∈ fixed, (ν l : EReal) * K (t - w l)
    obtain ⟨BJ, hBJ⟩ := hJ.2.1; obtain ⟨BK, hBK⟩ := hK.bddAbove
    set M := BJ + ∑ l ∈ fixed, ν l * max BK 0
    have hM : ∀ t, h_fix t ≤ (M : EReal) := fun t ↦ by
      have hK_le : ∑ l ∈ fixed, (ν l : EReal) * K (t - w l) ≤
          ((∑ l ∈ fixed, ν l * max BK 0 : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]; refine Finset.sum_le_sum fun l _ ↦ ?_
        rcases eq_or_ne (K (t - w l)) ⊥ with hb | hnb
        · rw [hb, EReal.coe_mul_bot_of_pos (hν l)]; exact bot_le
        · rw [← EReal.coe_toReal (hK.ne_top _) hnb, ← EReal.coe_mul, EReal.coe_le_coe_iff]
          exact mul_le_mul_of_nonneg_left ((EReal.coe_le_coe_iff.mp ((EReal.coe_toReal
            (hK.ne_top _) hnb).symm ▸ hBK _)).trans (le_max_left _ _)) (hν l).le
      exact (add_le_add (hBJ t) hK_le).trans (EReal.coe_add _ _).ge
    have hF_split : ∀ x t, (x = w' ∨ x = w) → sumTranslates (fun j s ↦ (ν j : EReal) * K s) J x t =
        (∑ l ∈ moved, (ν l : EReal) * K (t - x l)) + h_fix t := fun x t hx ↦ by
      rw [sumTranslates_apply, hsplit x t]
      rcases hx with rfl | rfl
      · rw [hfixed_eq t]; dsimp only [h_fix]; simp only [add_left_comm (J t)]
      · dsimp only [h_fix]; simp only [add_left_comm (J t)]
    have harcMax_lt : ∀ {u v : Fin n → ℝ}, (u = w' ∧ v = w) ∨ (u = w ∧ v = w') →
        ∀ {S : Finset (Fin n)}, (∀ k ∈ S, liftedArc u k ⊆ liftedArc v k) →
        (∀ k ∈ S, ∀ t ∈ liftedArc u k,
          ∑ l ∈ moved, (ν l : EReal) * K (t - u l) < ∑ l ∈ moved, (ν l : EReal) * K (t - v l)) →
        ∀ k ∈ S, (∃ t ∈ liftedArc u k, h_fix t ≠ ⊥) →
          liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J u k <
            liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J v k := by
      intro u v huv S hsub hlt k hk hex
      rw [liftedArcMax_def, liftedArcMax_def,
        iSup_congr fun t ↦ iSup_congr fun _ ↦ hF_split u t (huv.elim (Or.inl ·.1) (Or.inr ·.1)),
        iSup_congr fun t ↦ iSup_congr fun _ ↦ hF_split v t (huv.elim (Or.inr ·.2) (Or.inl ·.2))]
      exact iSup_add_lt_iSup_add_of_continuousOn (hsub k hk)
        (nonempty_Icc.mpr (le_liftedArcEnd_of_mem (huv.elim (·.1 ▸ hw') (·.1 ▸ hw)) k))
        isCompact_Icc (continuous_pureSum_subset hK hν moved u).continuousOn
        (continuous_pureSum_subset hK hν moved v).continuousOn
        (fun t _ ↦ sum_ne_top_coe_mul_K hK hν moved u t)
        (fun t _ ↦ ⟨univ, Filter.univ_mem, M, fun s _ ↦ hM s⟩) (hlt k hk) hex
    refine ⟨fun i hi t ht ↦ hpure_lt t (hsI i hi t ht) (Or.inl ⟨rfl, rfl⟩),
      fun j hj t ht ↦ hpure_lt t (hsJ j hj t ht) (Or.inr ⟨rfl, rfl⟩),
      fun i hi t ht ↦ hsum_lt t (hpure_lt t (hsI i hi t ht) (Or.inl ⟨rfl, rfl⟩)),
      fun j hj t ht ↦ hsum_lt t (hpure_lt t (hsJ j hj t ht) (Or.inr ⟨rfl, rfl⟩)), ?_, ?_⟩
    · intro i hi hm_nbot
      by_cases hex : ∃ t ∈ liftedArc w' i, h_fix t ≠ ⊥
      · exact harcMax_lt (Or.inl ⟨rfl, rfl⟩) harcI hsI i hi hex
      · push Not at hex
        have hbot' : liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J w' i = ⊥ := by
          rw [liftedArcMax_def]; refine le_bot_iff.mp (iSup₂_le fun t ht ↦ ?_)
          rw [hF_split w' t (Or.inl rfl), hex t ht, EReal.add_bot]
        exact hbot' ▸ bot_lt_iff_ne_bot.mpr hm_nbot
    · intro j hj hm_nbot
      have hex : ∃ t ∈ liftedArc w j, h_fix t ≠ ⊥ := by
        by_contra! hbot_all; apply hm_nbot; rw [liftedArcMax_def]
        refine le_bot_iff.mp (iSup₂_le fun t ht ↦ ?_)
        rw [hF_split w t (Or.inr rfl), hbot_all t ht, EReal.add_bot]
      exact harcMax_lt (Or.inr ⟨rfl, rfl⟩) harcJ hsJ j hj hex

/-- **General maximum perturbation theorem on the torus cyclic simplex**: given weights
`ν j > 0`, a $1$-periodic kernel `K`, a $1$-periodic $n$-field `J`, a torus configuration
`y ∈ closedTorusSimplex n`, a nontrivial partition `I ∪ Jset = univ` such that every arc
`torusArc y i` (`i ∈ I`) is nontrivial, and `ε > 0`, there exists `y' ∈ closedTorusSimplex n`
within `ε` of `y` with `y' ≠ y`, satisfying the coordinate non-equality and non-degeneracy
conditions of the partition, torus arc inclusions, torus pure and weighted sum inequalities, and
torus arc-maximum inequalities (with strict inequalities when `K` is strictly concave and the
relevant value or maximum is `≠ ⊥`). -/
theorem exists_perturbation_torus {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J)
    {y : Fin n → UnitAddCircle} (hy : y ∈ closedTorusSimplex n)
    {I Jset : Finset (Fin n)} (hI : I.Nonempty) (hJset : Jset.Nonempty)
    (hd : Disjoint I Jset) (hu : I ∪ Jset = Finset.univ)
    (hnondeg : ∀ i ∈ I, (torusArc y i).Nontrivial) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' ∈ closedTorusSimplex n,
      (∀ l, dist (y' l) (y l) < ε) ∧ y' ≠ y ∧
      (∀ l, ¬ ((l - 1 ∈ I ∧ l ∈ I) ∨ (l - 1 ∈ Jset ∧ l ∈ Jset)) → y' l ≠ y l) ∧
      (∀ l, ¬ (l - 1 ∈ Jset ∧ l ∈ Jset ∧ l + 1 ∈ Jset ∧ y l = y (l + 1)) →
        y' l ≠ y' (l + 1)) ∧
      (∀ i ∈ I, torusArc y' i ⊆ torusArc y i) ∧
      (∀ j ∈ Jset, torusArc y j ⊆ torusArc y' j) ∧
      (∀ i ∈ I, ∀ t ∈ torusArc y' i,
        torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y' t ≤
          torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t) ∧
      (∀ j ∈ Jset, ∀ t ∈ torusArc y j,
        torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y t ≤
          torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y' t) ∧
      (∀ i ∈ I, ∀ t ∈ torusArc y' i,
        torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y' t ≤
          torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y t) ∧
      (∀ j ∈ Jset, ∀ t ∈ torusArc y j,
        torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y t ≤
          torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y' t) ∧
      (∀ i ∈ I, torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y' i ≤
        torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y i) ∧
      (∀ j ∈ Jset, torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y j ≤
        torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y' j) ∧
      (IsStrictConcaveKernel K →
        (∀ i ∈ I, ∀ t ∈ torusArc y' i,
          torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t ≠ ⊥ →
            torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y' t <
              torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s) y t) ∧
        (∀ j ∈ Jset, ∀ t ∈ torusArc y j,
          torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y' t ≠ ⊥ →
            torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y t <
              torusPureSumTranslates (fun k s ↦ (ν k : EReal) * K s) y' t) ∧
        (∀ i ∈ I, ∀ t ∈ torusArc y' i,
          torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y t ≠ ⊥ →
            torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y' t <
              torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J y t) ∧
        (∀ j ∈ Jset, ∀ t ∈ torusArc y j,
          torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y' t ≠ ⊥ →
            torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y t <
              torusSumTranslates (fun k s ↦ (ν k : EReal) * K s) J y' t) ∧
        (∀ i ∈ I, torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y i ≠ ⊥ →
          torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y' i <
            torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y i) ∧
        (∀ j ∈ Jset, torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y j ≠ ⊥ →
          torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y j <
            torusArcMax (fun k s ↦ (ν k : EReal) * K s) J y' j)) := by
  have hn2 : 2 ≤ n := by
    by_contra! hlt; have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1; obtain ⟨i, hi⟩ := hI; obtain ⟨j, hj⟩ := hJset
    exact Finset.disjoint_left.mp hd hi (Subsingleton.elim i j ▸ hj)
  have hn_ne1 : n ≠ 1 := by omega
  have hperK : ∀ j, Function.Periodic (fun s ↦ (ν j : EReal) * K s) 1 := fun j s ↦ by simp [hK.2 s]
  have hsub_lt_one : ∀ {x : Fin n → ℝ}, x ∈ liftedCyclicSimplex n →
      (fun l ↦ (x l : UnitAddCircle)) ∉ torusDiag n → ∀ k : Fin n, liftedArcEnd x k - x k < 1 :=
    fun hx hx_diag k ↦ lt_of_le_of_ne (liftedArcEnd_sub_le_one_of_mem hx k) fun heq ↦
      hx_diag fun i j ↦ by
        have hc := (liftedArcEnd_sub_eq_one_imp hn2 hx heq).1
        dsimp only; rw [hc i, hc j]
  obtain ⟨w, hw, hwy, hw_nondeg, himg_w, hmax_w⟩ :
      ∃ w ∈ liftedCyclicSimplex n, (∀ l, (w l : UnitAddCircle) = y l) ∧
        (∀ i ∈ I, w i < liftedArcEnd w i) ∧
        (∀ k, ((↑) : ℝ → UnitAddCircle) '' liftedArc w k = torusArc y k) ∧
        (∀ k, torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y k =
          liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J w k) := by
    by_cases hdiag : y ∈ torusDiag n
    · let w : Fin n → ℝ := fun _ ↦ torusLift0 (y 0)
      have hw : w ∈ liftedCyclicSimplex n := by
        rw [mem_liftedCyclicSimplex_iff]; exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by dsimp [w]; linarith⟩
      have hwy : ∀ l, (w l : UnitAddCircle) = y l := fun l ↦ by
        dsimp [w]; rw [coe_torusLift0, (mem_torusDiag_iff.mp hdiag) 0 l]
      have hI_last : ∀ i ∈ I, i.val + 1 = n := fun i hi ↦ by
        by_contra hne
        have harc : torusArc y i = {y i} := by rw [torusArc_of_mem_diag hn_ne1 hdiag i]; simp [hne]
        obtain ⟨a, ha, b, hb, hab⟩ := hnondeg i hi
        rw [harc] at ha hb; exact hab (ha.trans hb.symm)
      have hw_nondeg : ∀ i ∈ I, w i < liftedArcEnd w i := fun i hi ↦ by
        rw [liftedArcEnd_last w (by have := hI_last i hi; omega)]; dsimp [w]; linarith
      have himg : ∀ k, ((↑) : ℝ → UnitAddCircle) '' liftedArc w k = torusArc y k := fun k ↦ by
        rw [torusArc_of_mem_diag hn_ne1 hdiag k]
        by_cases hkn : k.val + 1 = n
        · simp only [hkn, ↓reduceIte]
          rw [liftedArc_def, liftedArcEnd_last w (by omega), eq_univ_iff_forall]
          intro t; have hr := (AddCircle.equivIco (1 : ℝ) (w 0) t).coe_prop
          exact ⟨(AddCircle.equivIco (1 : ℝ) (w 0) t : ℝ), ⟨hr.1, hr.2.le⟩, AddCircle.coe_equivIco⟩
        · simp only [hkn, ↓reduceIte]
          rw [liftedArc_def, liftedArcEnd_lt w (by have := k.isLt; omega)]; dsimp [w]
          rw [Icc_self, image_singleton, coe_torusLift0, (mem_torusDiag_iff.mp hdiag) 0 k]
      refine ⟨w, hw, hwy, hw_nondeg, himg, fun k ↦ ?_⟩
      rw [liftedArcMax_def, torusArcMax_def, ← himg k, iSup_image]
      exact iSup_congr fun r ↦ iSup_congr fun _ ↦ (by
        have hcoe := torusSumTranslates_coe hperK hJ.1 w r
        rwa [show (fun j ↦ (w j : UnitAddCircle)) = y from funext hwy] at hcoe)
    · obtain ⟨w, hw, hwy⟩ := (mem_closedTorusSimplex_iff).mp hy
      have hfun : (fun j ↦ (w j : UnitAddCircle)) = y := funext hwy
      have himg : ∀ k, ((↑) : ℝ → UnitAddCircle) '' liftedArc w k = torusArc y k := fun k ↦ by
        rw [torusArc_of_not_mem_diag hn_ne1 hdiag k,
          image_liftedArc_eq_torusClosedArc hw k (hsub_lt_one hw (hfun.symm ▸ hdiag) k),
          coe_liftedArcEnd w k, hwy k, hwy (k + 1)]
      refine ⟨w, hw, hwy, fun i hi ↦ lt_of_le_of_ne (le_liftedArcEnd_of_mem hw i) fun heq ↦ by
          obtain ⟨a, ha, b, hb, hab⟩ := hnondeg i hi
          rw [← himg i, liftedArc_def, heq, Icc_self, image_singleton] at ha hb
          exact hab (ha.trans hb.symm),
        himg, fun k ↦ by
          have hmax := liftedArcMax_eq_torusArcMax hperK hJ.1 hw (Or.inr (hfun.symm ▸ hdiag)) k
          rw [show (fun j ↦ (w j : UnitAddCircle)) = y from hfun] at hmax; exact hmax.symm⟩
  obtain ⟨w', hw', hdist, hcoe_ne, hess, hdeg, harcI, harcJ, hpure_leI, hpure_leJ, hsum_leI,
    hsum_leJ, hmax_leI, hmax_leJ, hstrict⟩ :=
    exists_perturbation_lifted hν hK hJ hw hI hJset hd hu hw_nondeg
      (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))
  let y' : Fin n → UnitAddCircle := fun l ↦ (w' l : UnitAddCircle)
  have hnot_diag_y' : y' ∉ torusDiag n := by
    obtain ⟨i₀, hi₀⟩ := hI
    have hlt_i0 : w' i₀ < liftedArcEnd w' i₀ :=
      hdeg i₀ (by rintro ⟨_, hiJ, _⟩; exact Finset.disjoint_left.mp hd hi₀ hiJ)
    have hlt_i1 : w' (i₀ + 1) < liftedArcEnd w' (i₀ + 1) :=
      hdeg (i₀ + 1) (by rintro ⟨hpJ, _⟩; exact Finset.disjoint_left.mp hd hi₀ (by simpa using hpJ))
    have hlen_lt : liftedArcEnd w' i₀ - w' i₀ < 1 :=
      lt_of_le_of_ne (liftedArcEnd_sub_le_one_of_mem hw' i₀) fun heq ↦
        hlt_i1.ne (liftedArcEnd_sub_eq_one_imp hn2 hw' heq).2
    intro hdy
    have h0 : ((liftedArcEnd w' i₀ - w' i₀ : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, coe_liftedArcEnd w' i₀]
      change y' (i₀ + 1) - y' i₀ = 0; rw [hdy i₀ (i₀ + 1), sub_self]
    rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨(sub_pos.mpr hlt_i0).le, hlen_lt⟩] at h0
    linarith [sub_pos.mpr hlt_i0]
  have himg_w' : ∀ k, ((↑) : ℝ → UnitAddCircle) '' liftedArc w' k = torusArc y' k := fun k ↦ by
    rw [torusArc_of_not_mem_diag hn_ne1 hnot_diag_y' k,
      image_liftedArc_eq_torusClosedArc hw' k (hsub_lt_one hw' hnot_diag_y' k), coe_liftedArcEnd]
  have hmax_w' : ∀ k, torusArcMax (fun j s ↦ (ν j : EReal) * K s) J y' k =
      liftedArcMax (fun j s ↦ (ν j : EReal) * K s) J w' k := fun k ↦
    (liftedArcMax_eq_torusArcMax hperK hJ.1 hw' (Or.inr hnot_diag_y') k).symm
  have hdist_coe : ∀ l, dist (y' l) (y l) = |w' l - w l| := fun l ↦ by
    rw [← hwy l, dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_one]; linarith [(hdist l).trans_le (min_le_right _ _)])
  have hcoe_eq_iff : ∀ l, y' l = y l ↔ w' l = w l := fun l ↦
    ⟨fun h ↦ sub_eq_zero.mp (abs_eq_zero.mp (by rw [← hdist_coe l, h, dist_self])),
      fun h ↦ by dsimp [y']; rw [h, hwy l]⟩
  have hfun_w : (fun j ↦ (w j : UnitAddCircle)) = y := funext hwy
  have hfun_w' : (fun j ↦ (w' j : UnitAddCircle)) = y' := rfl
  have harc_gen : ∀ (f_t : (Fin n → UnitAddCircle) → UnitAddCircle → EReal)
      (f_l : (Fin n → ℝ) → ℝ → EReal),
      (∀ (x : Fin n → ℝ) (r : ℝ), f_t (fun l ↦ (x l : UnitAddCircle)) (r : UnitAddCircle) =
        f_l x r) →
      ∀ (u v : Fin n → ℝ) (yu yv : Fin n → UnitAddCircle),
      (fun l ↦ (u l : UnitAddCircle)) = yu → (fun l ↦ (v l : UnitAddCircle)) = yv →
      (∀ k, ((↑) : ℝ → UnitAddCircle) '' liftedArc u k = torusArc yu k) →
      ∀ (R : EReal → EReal → Prop) (S : Finset (Fin n)),
      (∀ k ∈ S, ∀ r ∈ liftedArc u k, R (f_l u r) (f_l v r)) →
      ∀ k ∈ S, ∀ t ∈ torusArc yu k, R (f_t yu t) (f_t yv t) := fun f_t f_l hcoe u v yu yv
        hu_f hv_f himg R S hR k hk t ht ↦ by
    rw [← himg k] at ht; obtain ⟨r, hr, rfl⟩ := ht
    rw [← hu_f, hcoe u r, ← hv_f, hcoe v r]; exact hR k hk r hr
  have harc_tr := harc_gen (torusPureSumTranslates (fun j s ↦ (ν j : EReal) * K s))
    (pureSumTranslates (fun j s ↦ (ν j : EReal) * K s)) (torusPureSumTranslates_coe hperK)
  have harc_sum_tr := harc_gen (torusSumTranslates (fun j s ↦ (ν j : EReal) * K s) J)
    (sumTranslates (fun j s ↦ (ν j : EReal) * K s) J) (torusSumTranslates_coe hperK hJ.1)
  refine ⟨y', ⟨w', hw', fun _ ↦ rfl⟩,
    fun l ↦ (hdist_coe l).symm ▸ (hdist l).trans_le (min_le_left _ _),
    fun heq ↦ hcoe_ne (funext fun l ↦ (hwy l).symm ▸ (congrFun heq l).symm ▸ rfl),
    fun l hl hyeq ↦ hess l hl ((hcoe_eq_iff l).mp hyeq), ?_,
    fun i hi ↦ himg_w' i ▸ himg_w i ▸ Set.image_mono (harcI i hi),
    fun j hj ↦ himg_w j ▸ himg_w' j ▸ Set.image_mono (harcJ j hj),
    harc_tr w' w y' y hfun_w' hfun_w himg_w' (· ≤ ·) I hpure_leI,
    harc_tr w w' y y' hfun_w hfun_w' himg_w (· ≤ ·) Jset hpure_leJ,
    harc_sum_tr w' w y' y hfun_w' hfun_w himg_w' (· ≤ ·) I hsum_leI,
    harc_sum_tr w w' y y' hfun_w hfun_w' himg_w (· ≤ ·) Jset hsum_leJ,
    fun i hi ↦ hmax_w' i ▸ hmax_w i ▸ hmax_leI i hi,
    fun j hj ↦ hmax_w j ▸ hmax_w' j ▸ hmax_leJ j hj, ?_⟩
  · intro l hl
    have hlt_w' : w' l < liftedArcEnd w' l := hdeg l fun ⟨hp, hc, hs, hw_eq⟩ ↦ hl
      ⟨hp, hc, hs, by rw [← hwy l, ← hwy (l + 1), ← coe_liftedArcEnd w l, hw_eq]⟩
    have hlen_lt := hsub_lt_one hw' hnot_diag_y' l
    intro heq
    have h0 : ((liftedArcEnd w' l - w' l : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, coe_liftedArcEnd]; exact sub_eq_zero.mpr heq.symm
    rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨(sub_pos.mpr hlt_w').le, hlen_lt⟩] at h0
    linarith [sub_pos.mpr hlt_w']
  · intro hKs; obtain ⟨hs_pI, hs_pJ, hs_sI, hs_sJ, hs_mI, hs_mJ⟩ := hstrict hKs
    exact ⟨harc_tr w' w y' y hfun_w' hfun_w himg_w' (fun a b ↦ b ≠ ⊥ → a < b) I hs_pI,
      harc_tr w w' y y' hfun_w hfun_w' himg_w (fun a b ↦ b ≠ ⊥ → a < b) Jset hs_pJ,
      harc_sum_tr w' w y' y hfun_w' hfun_w himg_w' (fun a b ↦ b ≠ ⊥ → a < b) I hs_sI,
      harc_sum_tr w w' y y' hfun_w hfun_w' himg_w (fun a b ↦ b ≠ ⊥ → a < b) Jset hs_sJ,
      fun i hi hnb ↦ by rw [hmax_w i] at hnb ⊢; rw [hmax_w' i]; exact hs_mI i hi hnb,
      fun j hj hnb ↦ by rw [hmax_w j] at hnb ⊢; rw [hmax_w' j]; exact hs_mJ j hj hnb⟩

end SumOfTranslates
