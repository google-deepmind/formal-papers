/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem

import PaperLib.RepresentationTheory.NicholsAlgebra.ClassicalChambers
import PaperLib.RepresentationTheory.NicholsAlgebra.FiniteChamberArithmetic
import Mathlib.Tactic

/-!
# Rank-2 `SL(2, ℤ)` Cyclic Contraction and Local Chamber Bounds

This module proves that every connected arithmetic rank-2 generalized Dynkin diagram `D` over a
field `K` reaches (via a Weyl-groupoid reflection word and optional vertex swap) a connected
arithmetic chamber `D'` whose local Cartan integers satisfy one of three tight configurations:

1. `(m₀, m₁) = (1, 1)` (Type `A₂`);
2. `(m₀, m₁) = (1, 2)` with either `m₁(s₀(D')) ≤ 5` or `m₀(s₁(D')) ≤ 3`;
3. `(m₀, m₁) = (1, 3)` with `m₀(s₁(D')) = 1` and `m₁(s₀(D')) ≤ 5`.

## Main results

* `PaperLib.NicholsAlgebra.reflMatrix_reflMatrix_of_adm`: single-vertex reflection involutivity
  assuming only row admissibility.
* `PaperLib.NicholsAlgebra.exists_local_chamber_violation`: every connected arithmetic rank-2
  diagram reaches one of the three local Cartan configurations above.

## References

* I. Heckenberger, *Rank 2 Nichols algebras with finite arithmetic root system*,
  Algebr. Represent. Theory **11** (2008), 115–132, Section 3.
* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Pure `SL(2, ℤ)` cyclic contraction and cone lemma -/

section SL2Contraction

private def matS (x : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := ![![x, -1], ![1, 0]]

private def matSinv (x : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![-1, x]]

private def matU : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, 1]]

private def matUinv : Matrix (Fin 2) (Fin 2) ℤ := ![![1, -1], ![0, 1]]

private def matV : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![-1, 1]]

private def matVinv : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![1, 1]]

private lemma matUinv_mul_matU : matUinv * matU = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma matU_mul_matUinv : matU * matUinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma matVinv_mul_matV : matVinv * matV = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma matV_mul_matVinv : matV * matVinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma matS_mul_matSinv (x : ℤ) : matS x * matSinv x = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [matS, matSinv])

private lemma matUinv_mul_matS (x : ℤ) : matUinv * matS x = matS (x - 1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [matUinv, matS, sub_eq_add_neg])

private lemma matS_mul_matVinv (x : ℤ) : matS x * matVinv = matS (x - 1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [matVinv, matS, sub_eq_add_neg])

private lemma matV_mul_matS_one_mul_matU : matV * matS 1 * matU = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma fin_one_add_one {n : ℕ} [NeZero n] : (1 : Fin n) + 1 = 2 := by
  ext; simp [Fin.val_add]

private lemma fin_add_one_add_one {n : ℕ} [NeZero n] (i : Fin n) : i + 1 + 1 = i + 2 := by
  rw [add_assoc, fin_one_add_one]

private lemma fin_sub_one_add_two {n : ℕ} [NeZero n] (i : Fin n) : i - 1 + 2 = i + 1 := by
  rw [← fin_one_add_one, ← add_assoc, sub_add_cancel]

private lemma fin_sub_one_sub_one {n : ℕ} [NeZero n] (i : Fin n) : i - 1 - 1 = i - 2 := by
  rw [sub_sub, fin_one_add_one]

private lemma fin_add_two_sub_one {n : ℕ} [NeZero n] (i : Fin n) : i + 2 - 1 = i + 1 := by
  rw [← fin_one_add_one, ← add_assoc, add_sub_cancel_right]

private def prodPrefix {n : ℕ} [NeZero n] (M : Fin n → Matrix (Fin 2) (Fin 2) ℤ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => M (Fin.ofNat n k) * prodPrefix M k

private def prodList : List ℤ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | x :: xs => prodList xs * matS x

private lemma prodList_append (xs ys : List ℤ) :
    prodList (xs ++ ys) = prodList ys * prodList xs := by
  induction xs with
  | nil => simp [prodList]
  | cons x xs ih => simp [prodList, ih, Matrix.mul_assoc]

private lemma prodList_ne_one_of_ge_two {L : List ℤ} (hne : L ≠ [])
    (hge : ∀ x ∈ L, 2 ≤ x) : prodList L ≠ 1 := by
  have hstep : ∀ (xs : List ℤ) (v : Fin 2 → ℤ),
      (∀ x ∈ xs, 2 ≤ x) → v 1 < v 0 → 0 ≤ v 1 →
      (prodList xs *ᵥ v) 1 < (prodList xs *ᵥ v) 0 ∧
        0 ≤ (prodList xs *ᵥ v) 1 ∧
        v 0 ≤ (prodList xs *ᵥ v) 0 ∧
        (xs ≠ [] → v 0 < (prodList xs *ᵥ v) 0) := by
    intro xs
    induction xs with
    | nil =>
      intro v _ hxy hy
      exact ⟨by simpa [prodList] using hxy, by simpa [prodList] using hy,
        by simp [prodList], fun h ↦ absurd rfl h⟩
    | cons x xs ih =>
      intro v hxs hxy hy
      have hx : 2 ≤ x := hxs x (by simp)
      have hxs' : ∀ y ∈ xs, 2 ≤ y := fun y hy ↦ hxs y (by simp [hy])
      have hv1 : (matS x *ᵥ v) 0 = x * v 0 - v 1 := by
        simp [matS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hv2 : (matS x *ᵥ v) 1 = v 0 := by
        simp [matS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hxy' : (matS x *ᵥ v) 1 < (matS x *ᵥ v) 0 := by rw [hv1, hv2]; nlinarith
      have hy' : 0 ≤ (matS x *ᵥ v) 1 := by rw [hv2]; omega
      have hinc : v 0 < (matS x *ᵥ v) 0 := by rw [hv1]; nlinarith
      obtain ⟨h1, h2, h3, _⟩ := ih (matS x *ᵥ v) hxs' hxy' hy'
      simp only [prodList, ← Matrix.mulVec_mulVec]
      exact ⟨h1, h2, le_trans (le_of_lt hinc) h3, fun _ ↦ lt_of_lt_of_le hinc h3⟩
  intro heq
  have h := (hstep L ![1, 0] hge (by decide) (by decide)).2.2.2 hne
  rw [heq, Matrix.one_mulVec] at h
  exact lt_irrefl _ h

private noncomputable def contractVal {n : ℕ} [NeZero n] (f : Fin n → ℤ) (i : Fin n) :
    ℤ := by
  classical
  exact f i - (if f (i - 1) = 1 then 1 else 0) - (if f (i + 1) = 1 then 1 else 0)

private noncomputable def contractIdx {n : ℕ} (f : Fin n → ℤ) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun i ↦ decide (f i ≠ 1)

private noncomputable def contractList {n : ℕ} [NeZero n] (f : Fin n → ℤ) : List ℤ :=
  (contractIdx f).map (contractVal f)

private lemma fin_ofNat_succ {n : ℕ} [NeZero n] (k : ℕ) :
    Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  apply Fin.ext
  change (k + 1) % n = ((k % n) + (1 % n)) % n
  rw [Nat.add_mod]

private lemma fin_ofNat_self {n : ℕ} [NeZero n] : Fin.ofNat n n = 0 := by
  apply Fin.ext
  change n % n = 0
  exact Nat.mod_self n

private lemma prodList_contractList_eq_one {n : ℕ} [NeZero n] (f : Fin n → ℤ)
    (hno11 : ∀ i : Fin n, f i = 1 → f (i + 1) ≠ 1)
    (hprod : prodPrefix (fun i ↦ matS (f i)) n = 1) :
    prodList (contractList f) = 1 := by
  classical
  let T : Fin n → Matrix (Fin 2) (Fin 2) ℤ := fun i ↦
    if f i = 1 then matU else if f (i - 1) = 1 then matVinv else 1
  let Tinv : Fin n → Matrix (Fin 2) (Fin 2) ℤ := fun i ↦
    if f i = 1 then matUinv else if f (i - 1) = 1 then matV else 1
  let A : Fin n → Matrix (Fin 2) (Fin 2) ℤ := fun i ↦
    if f i = 1 then 1 else matS (contractVal f i)
  have hT_inv : ∀ i : Fin n, Tinv i * T i = 1 := by
    intro i; dsimp only [T, Tinv]
    split_ifs <;> simp [matUinv_mul_matU, matV_mul_matVinv]
  have hT_inv' : ∀ i : Fin n, T i * Tinv i = 1 := by
    intro i; dsimp only [T, Tinv]
    split_ifs <;> simp [matU_mul_matUinv, matVinv_mul_matV]
  have hstep : ∀ i : Fin n, Tinv (i + 1) * matS (f i) * T i = A i := by
    intro i
    have hsub : (i + 1 : Fin n) - 1 = i := add_sub_cancel_right i 1
    by_cases hi : f i = 1
    · have hi1 : f (i + 1) ≠ 1 := hno11 i hi
      simp only [T, Tinv, A, hi, hi1, hsub, ↓reduceIte]
      exact matV_mul_matS_one_mul_matU
    · simp only [T, Tinv, A, hi, hsub, ↓reduceIte, contractVal]
      by_cases hnext : f (i + 1) = 1 <;> by_cases hprev : f (i - 1) = 1 <;>
        simp [hnext, hprev, matUinv_mul_matS, matS_mul_matVinv]
  have htelesc : ∀ k : ℕ,
      Tinv (Fin.ofNat n k) * prodPrefix (fun i ↦ matS (f i)) k * T 0 = prodPrefix A k := by
    intro k
    induction k with
    | zero => simpa [prodPrefix] using hT_inv 0
    | succ k ih =>
      simp only [prodPrefix]
      rw [fin_ofNat_succ]
      calc
        Tinv (Fin.ofNat n k + 1) *
            (matS (f (Fin.ofNat n k)) * prodPrefix (fun i ↦ matS (f i)) k) * T 0
          = (Tinv (Fin.ofNat n k + 1) * matS (f (Fin.ofNat n k)) * T (Fin.ofNat n k)) *
              (Tinv (Fin.ofNat n k) * prodPrefix (fun i ↦ matS (f i)) k * T 0) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (T (Fin.ofNat n k)) (Tinv (Fin.ofNat n k)), hT_inv',
              Matrix.one_mul]
        _ = A (Fin.ofNat n k) * prodPrefix A k := by rw [hstep, ih]
  have hAprod : prodPrefix A n = 1 := by
    have h := htelesc n
    rw [fin_ofNat_self, hprod, Matrix.mul_one, hT_inv 0] at h
    exact h.symm
  have hmatch : ∀ k : ℕ, k ≤ n →
      prodList ((((List.finRange n).take k).filter fun i ↦ decide (f i ≠ 1)).map
        (contractVal f)) = prodPrefix A k := by
    intro k
    induction k with
    | zero => intro _; simp [prodList, prodPrefix]
    | succ k ih =>
      intro hk
      have hlt : k < n := by omega
      have htake : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hlt)]
        simp
      rw [htake, List.filter_append, List.map_append, prodList_append, ih (by omega)]
      have hfin : Fin.ofNat n k = ⟨k, hlt⟩ := by
        apply Fin.ext; change k % n = k; exact Nat.mod_eq_of_lt hlt
      rw [prodPrefix, hfin]
      by_cases h1 : f ⟨k, hlt⟩ = 1
      · simp [A, h1, prodList]
      · simp [A, h1, prodList]
  have htake_all : (List.finRange n).take n = List.finRange n := by
    simp [List.take_of_length_le]
  rw [← hAprod, ← hmatch n le_rfl, htake_all]
  rfl

private lemma prodList_eq_prodPrefix_of_length {L : List ℤ} [NeZero L.length] :
    prodList L = prodPrefix (fun i : Fin L.length ↦ matS (L[i.val])) L.length := by
  have haux : ∀ k : ℕ, k ≤ L.length →
      prodList (L.take k) = prodPrefix (fun i : Fin L.length ↦ matS (L[i.val])) k := by
    intro k
    induction k with
    | zero => intro _; simp [prodList, prodPrefix]
    | succ k ih =>
      intro hk
      have hlt : k < L.length := by omega
      rw [List.take_succ_eq_append_getElem hlt, prodList_append, ih (by omega), prodPrefix]
      have hfin : (Fin.ofNat L.length k).val = k := Nat.mod_eq_of_lt hlt
      simp only [prodList, Matrix.one_mul, hfin]
  simpa using haux L.length le_rfl

private lemma finRange_filter_next {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : Fin n → Bool)
    [NeZero ((List.finRange n).filter P).length]
    (r : Fin ((List.finRange n).filter P).length)
    (hm : 2 ≤ ((List.finRange n).filter P).length) :
    let idx := (List.finRange n).filter P
    let i : Fin n := idx[r.val]
    let j : Fin n := idx[(r + 1 : Fin idx.length).val]
    (P (i + 1) = true → j = i + 1) ∧
    (P (i + 1) = false → P (i + 2) = true → j = i + 2) := by
  intro idx i j
  have hm_idx : 2 ≤ idx.length := hm
  have hr_lt : r.val < idx.length := r.isLt
  have h1_idx : (1 : Fin idx.length).val = 1 := by
    change 1 % idx.length = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hpw : idx.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter P
  have hsorted : ∀ a b : ℕ, (ha : a < idx.length) → (hb : b < idx.length) →
      a < b → idx[a] < idx[b] := fun a b ha hb hab ↦
    List.pairwise_iff_getElem.mp hpw a b ha hb hab
  have hmem : ∀ x : Fin n, x ∈ idx ↔ P x = true := by
    intro x; simp [idx, List.mem_filter]
  have hget_mem : ∀ k : ℕ, (hk : k < idx.length) → P (idx[k]) = true :=
    fun k hk ↦ (hmem _).mp (List.getElem_mem hk)
  have hstep_val : ∀ (a : Fin n), a ≠ i → P a = true →
      (∀ x : Fin n, (i.val < a.val ∧ i.val < x.val ∧ x.val < a.val) ∨
        (a.val < i.val ∧ (i.val < x.val ∨ x.val < a.val)) → P x = false) →
      j = a := by
    intro a hne ha hbetween
    obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ((hmem a).mpr ha)
    by_cases hlt : i.val < a.val
    · have hrk : r.val < k := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hkr
        · exact lt_irrefl _ (hka ▸ hlt)
        · exact not_lt_of_gt (hsorted k r.val hk r.isLt hkr) (hka ▸ hlt)
      have hr1 : r.val + 1 = k := by
        by_contra hne1
        have hr1_lt : r.val + 1 < k := by omega
        have hlt1 : i.val < (idx[r.val + 1]'(by omega)).val :=
          hsorted r.val (r.val + 1) r.isLt (by omega) (by omega)
        have hlt2 : (idx[r.val + 1]'(by omega)).val < a.val := by
          have := hsorted (r.val + 1) k (by omega) hk hr1_lt
          rwa [hka] at this
        have hfalse := hbetween (idx[r.val + 1]'(by omega)) (Or.inl ⟨hlt, hlt1, hlt2⟩)
        exact Bool.false_ne_true (hfalse.symm.trans (hget_mem (r.val + 1) (by omega)))
      have hr1_lt_m : r.val + 1 < idx.length := by omega
      have hj_eq : (r + 1 : Fin idx.length).val = r.val + 1 := by
        rw [Fin.val_add, h1_idx, Nat.mod_eq_of_lt hr1_lt_m]
      simp only [j, hj_eq, hr1, hka]
    · have hgt : a.val < i.val := by have := Fin.val_ne_of_ne hne; omega
      have hrlast : r.val + 1 = idx.length := by
        by_contra hne_last
        have hr1_lt : r.val + 1 < idx.length := by omega
        have hgt_i : i.val < (idx[r.val + 1]'hr1_lt).val :=
            hsorted r.val (r.val + 1) r.isLt hr1_lt (by omega)
        have hfalse := hbetween (idx[r.val + 1]'hr1_lt) (Or.inr ⟨hgt, Or.inl hgt_i⟩)
        exact Bool.false_ne_true (hfalse.symm.trans (hget_mem (r.val + 1) hr1_lt))
      have hk0 : k = 0 := by
        by_contra hkpos
        have hlt_a : (idx[0]'(by omega)).val < a.val := by
          have := hsorted 0 k (by omega) hk (by omega)
          rwa [hka] at this
        have hfalse := hbetween (idx[0]'(by omega)) (Or.inr ⟨hgt, Or.inr hlt_a⟩)
        exact Bool.false_ne_true (hfalse.symm.trans (hget_mem 0 (by omega)))
      have hj_eq : (r + 1 : Fin idx.length).val = 0 := by
        rw [Fin.val_add, h1_idx, hrlast, Nat.mod_self]
      simp only [j, hj_eq, ← hk0, hka]
  have h1val : (i + 1 : Fin n).val = (i.val + 1) % n := by
    rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h2val : (i + 2 : Fin n).val = (i.val + 2) % n := by
    have h2 : (2 : Fin n).val = 2 % n := rfl
    rw [Fin.val_add, h2, Nat.add_mod_mod]
  have hne1 : i + 1 ≠ i := by
    intro heq
    have h0 : (1 : Fin n) = 0 := by simpa using congrArg (· - i) heq
    have hv := congrArg Fin.val h0
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
  have hne2 : i + 2 ≠ i := by
    intro heq
    have h0 : (2 : Fin n) = 0 := by simpa using congrArg (· - i) heq
    have hv := congrArg Fin.val h0
    simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
  constructor
  · intro hP1
    refine hstep_val (i + 1) hne1 hP1 fun x hx ↦ ?_
    rw [h1val] at hx
    have hi2 : i.val < n := i.isLt
    rcases (by omega : i.val + 1 < n ∨ i.val + 1 = n) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hx
      rcases hx with ⟨_, h1, h2⟩ | ⟨h1, _⟩ <;> omega
    · rw [heq, Nat.mod_self] at hx
      rcases hx with ⟨h1, _, _⟩ | ⟨_, h2 | h2⟩ <;> omega
  · intro hP1 hP2
    refine hstep_val (i + 2) hne2 hP2 fun x hx ↦ ?_
    have hx1 : x = i + 1 := by
      apply Fin.ext
      rw [h1val]; rw [h2val] at hx
      have hi2 : i.val < n := i.isLt
      have hx2 : x.val < n := x.isLt
      rcases (by omega : i.val + 2 < n ∨ i.val + 2 = n ∨ i.val + 1 = n) with h | h | h
      · rw [Nat.mod_eq_of_lt h] at hx
        rw [Nat.mod_eq_of_lt (by omega)]
        rcases hx with ⟨_, h1, h2⟩ | ⟨h1, _⟩ <;> omega
      · rw [h, Nat.mod_self] at hx
        rw [Nat.mod_eq_of_lt (by omega)]
        rcases hx with ⟨h1, _, _⟩ | ⟨_, h2 | h2⟩ <;> omega
      · have hmod : (i.val + 2) % n = 1 := by
          have : i.val + 2 = n + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hx
        rw [show i.val + 1 = n by omega, Nat.mod_self]
        rcases hx with ⟨h1, _, _⟩ | ⟨_, h2 | h2⟩ <;> omega
    rw [hx1]; exact hP1

private lemma sl2_two_round_contraction {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f : Fin n → ℤ)
    (hprod : prodPrefix (fun i ↦ matS (f i)) n = 1)
    (hge1 : ∀ i : Fin n, 1 ≤ f i)
    (h1 : ∀ i : Fin n, f i = 1 → f (i + 1) ≠ 1)
    (h2a : ∀ i : Fin n, f i = 1 → f (i + 1) = 2 → 6 ≤ f (i - 1) ∧ 4 ≤ f (i + 2))
    (h2b : ∀ i : Fin n, f i = 2 → f (i + 1) = 1 → 4 ≤ f (i - 1) ∧ 6 ≤ f (i + 2))
    (h3 : ∀ i : Fin n, f (i - 1) = 1 → f i = 3 → f (i + 1) = 1 →
      6 ≤ f (i - 2) ∧ 6 ≤ f (i + 2)) : False := by
  classical
  have hprod1 : prodList (contractList f) = 1 :=
    prodList_contractList_eq_one f h1 hprod
  let idx := contractIdx f
  let m := idx.length
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hle1 : m ≤ 1 := by omega
    by_cases hm0 : m = 0
    · have h0 : f 0 = 1 := by
        by_contra hne
        have hmem : (0 : Fin n) ∈ idx := by simp [idx, contractIdx, hne]
        have := List.length_pos_of_mem hmem; omega
      have h01 : f (0 + 1) = 1 := by
        by_contra hne
        have hmem : (0 + 1 : Fin n) ∈ idx := by
          simp only [idx, contractIdx, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          exact hne
        have := List.length_pos_of_mem hmem; omega
      exact h1 0 h0 h01
    · have hm1 : m = 1 := by omega
      let i0 : Fin n := idx[0]'(by omega)
      have hall : ∀ x : Fin n, f x ≠ 1 → x = i0 := by
        intro x hx
        have hmem : x ∈ idx := by simp [idx, contractIdx, hx]
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
        have hk0 : k = 0 := by omega
        subst hk0; rfl
      have hne1 : i0 + 1 ≠ i0 := by
        intro heq
        have : (1 : Fin n) = 0 := by simpa using congrArg (· - i0) heq
        have : (1 : Fin n).val = (0 : Fin n).val := congrArg Fin.val this
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at this
      have hne2 : i0 + 2 ≠ i0 := by
        intro heq
        have : (2 : Fin n) = 0 := by simpa using congrArg (· - i0) heq
        have : (2 : Fin n).val = (0 : Fin n).val := congrArg Fin.val this
        simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at this
      have hf1 : f (i0 + 1) = 1 := by_contra fun h ↦ hne1 (hall _ h)
      have hf2 : f (i0 + 2) = 1 := by_contra fun h ↦ hne2 (hall _ h)
      exact h1 (i0 + 1) hf1 (by rwa [fin_add_one_add_one])
  have _ : NeZero m := ⟨by omega⟩
  let f1 : Fin m → ℤ := fun r ↦ contractVal f (idx[r.val])
  have hf1_eq : ∀ r : Fin m, (contractList f)[r.val]'(by simp [contractList, idx, m]) = f1 r := by
    intro r; simp [contractList, f1, idx]
  have hf1_prod : prodPrefix (fun r : Fin m ↦ matS (f1 r)) m = 1 := by
    have hlen : (contractList f).length = m := by simp [contractList, m, idx]
    have _ : NeZero (contractList f).length := ⟨by omega⟩
    have h := prodList_eq_prodPrefix_of_length (L := contractList f)
    rw [hprod1] at h
    have heq : prodPrefix (fun r : Fin m ↦ matS (f1 r)) m =
        prodPrefix (fun i : Fin (contractList f).length ↦ matS ((contractList f)[i.val]))
          (contractList f).length := by
      have haux : ∀ k : ℕ, k ≤ m →
          prodPrefix (fun r : Fin m ↦ matS (f1 r)) k =
            prodPrefix (fun i : Fin (contractList f).length ↦
              matS ((contractList f)[i.val])) k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          rw [prodPrefix, prodPrefix, ih (by omega)]
          have hk1 : (Fin.ofNat m k).val = k := Nat.mod_eq_of_lt (by omega)
          have hk2 : (Fin.ofNat (contractList f).length k).val = k := Nat.mod_eq_of_lt (by omega)
          congr 2
          have hfin_eq : Fin.ofNat m k = ⟨k, by omega⟩ := Fin.ext hk1
          rw [hfin_eq, ← hf1_eq ⟨k, by omega⟩]
          simp only [hk2]
      exact (haux m le_rfl).trans (congrArg (prodPrefix _) hlen.symm)
    rw [heq, ← h]
  have hidx_ne1 : ∀ r : Fin m, f (idx[r.val]) ≠ 1 := by
    intro r
    have hmem : idx[r.val] ∈ idx := List.getElem_mem r.isLt
    simp only [idx, contractIdx, List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2
  have hstep_next : ∀ r : Fin m,
      idx[(r + 1 : Fin m).val] = idx[r.val] + 1 ∨
        (idx[(r + 1 : Fin m).val] = idx[r.val] + 2 ∧ f (idx[r.val] + 1) = 1) := by
    intro r
    have _ : NeZero ((List.finRange n).filter (fun i ↦ decide (f i ≠ 1))).length :=
      ‹NeZero m›
    have hnext := finRange_filter_next hn (fun i ↦ decide (f i ≠ 1)) r hm_ge2
    by_cases h : f (idx[r.val] + 1) = 1
    · right
      have h2 : f (idx[r.val] + 2) ≠ 1 := by
        have := h1 (idx[r.val] + 1) h
        rwa [fin_add_one_add_one] at this
      have h1b : decide (f (idx[r.val] + 1) ≠ 1) = false := decide_eq_false (not_not.mpr h)
      have h2b' : decide (f (idx[r.val] + 2) ≠ 1) = true := decide_eq_true h2
      exact ⟨hnext.2 h1b h2b', h⟩
    · left
      exact hnext.1 (decide_eq_true h)
  have hf1_ge1 : ∀ r : Fin m, 1 ≤ f1 r := by
    intro r
    have hne := hidx_ne1 r
    have hge2 : 2 ≤ f (idx[r.val]) := by have := hge1 (idx[r.val]); omega
    dsimp only [f1, contractVal]
    by_cases h2 : f (idx[r.val]) = 2
    · by_cases hp : f (idx[r.val] - 1) = 1
      · have hnext4 : 4 ≤ f (idx[r.val] + 1) := by
          have := (h2a (idx[r.val] - 1) hp (by simpa using h2)).2
          rwa [fin_sub_one_add_two] at this
        have hne_next : f (idx[r.val] + 1) ≠ 1 := by omega
        simp [h2, hp, hne_next]
      · split_ifs <;> omega
    · split_ifs <;> omega
  have h_one_left : ∀ r : Fin m, f1 r = 1 →
      let j := idx[(r + 1 : Fin m).val]
      (f (j - 1) ≠ 1 ∧ 4 ≤ f j) ∨ (f (j - 1) = 1 ∧ 6 ≤ f j) := by
    intro r hr1
    set i := idx[r.val]
    set j := idx[(r + 1 : Fin m).val]
    have hne : f i ≠ 1 := hidx_ne1 r
    have hge2 : 2 ≤ f i := by have := hge1 i; omega
    dsimp only [f1, contractVal] at hr1
    rcases hstep_next r with hj | ⟨hj, hi1⟩
    · change j = i + 1 at hj
      left
      have hjne : f (i + 1) ≠ 1 := hj ▸ hidx_ne1 (r + 1)
      have hjm : j - 1 = i := by rw [hj, add_sub_cancel_right]
      have hfi2 : f i = 2 ∧ f (i - 1) = 1 := by
        change ((f i - if f (i - 1) = 1 then 1 else 0) -
          if f (i + 1) = 1 then 1 else 0) = 1 at hr1
        by_cases hp : f (i - 1) = 1 <;> simp [hp, hjne] at hr1 <;> omega
      have h4 := (h2a (i - 1) hfi2.2 (by simpa using hfi2.1)).2
      rw [fin_sub_one_add_two, ← hj] at h4
      exact ⟨by rw [hjm]; exact hne, h4⟩
    · change j = i + 2 at hj
      change f (i + 1) = 1 at hi1
      right
      have hjm : j - 1 = i + 1 := by rw [hj, fin_add_two_sub_one]
      refine ⟨by rw [hjm]; exact hi1, ?_⟩
      by_cases hfi2 : f i = 2
      · have h6 := (h2b i hfi2 hi1).2
        rwa [← hj] at h6
      · have hfi3 : f i = 3 ∧ f (i - 1) = 1 := by
          change ((f i - if f (i - 1) = 1 then 1 else 0) -
            if f (i + 1) = 1 then 1 else 0) = 1 at hr1
          by_cases hp : f (i - 1) = 1 <;> simp [hp, hi1] at hr1 <;> omega
        have h6 := (h3 i hfi3.2 hfi3.1 hi1).2
        rwa [← hj] at h6
  have h_one_right : ∀ r : Fin m, f1 (r + 1) = 1 →
      let i := idx[r.val]
      (f (i + 1) ≠ 1 ∧ 4 ≤ f i) ∨ (f (i + 1) = 1 ∧ 6 ≤ f i) := by
    intro r hr1
    set i := idx[r.val]
    set j := idx[(r + 1 : Fin m).val]
    have hne : f j ≠ 1 := hidx_ne1 (r + 1)
    have hge2 : 2 ≤ f j := by have := hge1 j; omega
    dsimp only [f1, contractVal] at hr1
    rcases hstep_next r with hj | ⟨hj, hi1⟩
    · change j = i + 1 at hj
      left
      have hine : f (j - 1) ≠ 1 := by rw [hj, add_sub_cancel_right]; exact hidx_ne1 r
      have hfj2 : f j = 2 ∧ f (j + 1) = 1 := by
        change ((f j - if f (j - 1) = 1 then 1 else 0) -
          if f (j + 1) = 1 then 1 else 0) = 1 at hr1
        by_cases hn' : f (j + 1) = 1 <;> simp [hine, hn'] at hr1 <;> omega
      have h4 := (h2b j hfj2.1 hfj2.2).1
      rw [hj, add_sub_cancel_right] at h4
      exact ⟨by rw [← hj]; exact hne, h4⟩
    · change j = i + 2 at hj
      change f (i + 1) = 1 at hi1
      right
      have hjm : j - 1 = i + 1 := by rw [hj, fin_add_two_sub_one]
      have hjm1 : f (j - 1) = 1 := by rw [hjm]; exact hi1
      refine ⟨hi1, ?_⟩
      by_cases hfj2 : f j = 2
      · have h6 := (h2a (i + 1) hi1 (by rw [fin_add_one_add_one, ← hj]; exact hfj2)).1
        rwa [add_sub_cancel_right] at h6
      · have hfj3 : f j = 3 ∧ f (j + 1) = 1 := by
          change ((f j - if f (j - 1) = 1 then 1 else 0) -
            if f (j + 1) = 1 then 1 else 0) = 1 at hr1
          by_cases hn' : f (j + 1) = 1 <;> simp [hjm1, hn'] at hr1 <;> omega
        have h6 := (h3 j hjm1 hfj3.1 hfj3.2).1
        rwa [hj, add_sub_cancel_right] at h6
  have hf1_no11 : ∀ r : Fin m, f1 r = 1 → f1 (r + 1) ≠ 1 := by
    intro r hr1 hr2
    have hge4 : 4 ≤ f (idx[(r + 1 : Fin m).val]) := by
      rcases h_one_left r hr1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    dsimp only [f1, contractVal] at hr2
    split_ifs at hr2 <;> omega
  have hprod2 : prodList (contractList f1) = 1 :=
    prodList_contractList_eq_one f1 hf1_no11 hf1_prod
  have hne2 : contractList f1 ≠ [] := by
    intro hemp
    have hall1 : ∀ r : Fin m, f1 r = 1 := by
      intro r
      by_contra hne
      have hmem : r ∈ contractIdx f1 := by simp [contractIdx, hne]
      have hmem2 : contractVal f1 r ∈ contractList f1 := List.mem_map_of_mem hmem
      rw [hemp] at hmem2
      simp at hmem2
    exact hf1_no11 0 (hall1 0) (hall1 (0 + 1))
  have hge2 : ∀ x ∈ contractList f1, 2 ≤ x := by
    intro x hx
    simp only [contractList, contractIdx, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hx
    rcases hx with ⟨r, hrne, rfl⟩
    have hf1_ge2 : 2 ≤ f1 r := by have := hf1_ge1 r; omega
    dsimp only [contractVal]
    by_cases hp : f1 (r - 1) = 1 <;> by_cases hn' : f1 (r + 1) = 1
    · simp only [hp, hn', ↓reduceIte]
      have hL := h_one_left (r - 1) hp
      have hR := h_one_right r hn'
      simp only [sub_add_cancel] at hL
      dsimp only [f1, contractVal]
      rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hR with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp [h1, h3] <;> omega
    · simp only [hp, hn', ↓reduceIte]
      have hL := h_one_left (r - 1) hp
      simp only [sub_add_cancel] at hL
      dsimp only [f1, contractVal]
      rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1] <;> split_ifs <;> omega
    · simp only [hp, hn', ↓reduceIte]
      have hR := h_one_right r hn'
      dsimp only [f1, contractVal]
      rcases hR with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [h3] <;> split_ifs <;> omega
    · simp only [hp, hn', ↓reduceIte]
      omega
  exact prodList_ne_one_of_ge_two hne2 hge2 hprod2

end SL2Contraction

/-! ### 2. Reflection involutivity and alternating periodicity on `Fin 2` -/

section AlternatingPeriodicity

variable {K : Type*} [Field K]

/-- Single-vertex Heckenberger reflection `reflMatrix` is an involution whenever row `i` is
admissible. -/
theorem reflMatrix_reflMatrix_of_adm {I : Type*} (q : Matrix I I Kˣ) (i : I)
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    reflMatrix (reflMatrix q i) i = q := by
  have hrow : braidedCartanInt (valMatrix (reflMatrix q i)) i =
      braidedCartanInt (valMatrix q) i := by
    funext j
    by_cases hji : j = i
    · subst hji; rw [braidedCartanInt_self, braidedCartanInt_self]
    · rw [braidedCartanInt_of_ne _ (Ne.symm hji), braidedCartanInt_of_ne _ (Ne.symm hji),
        rootStringLen_reflMatrix q i j (hadm j)]
  change reflectBraiding i (braidedCartanInt (valMatrix (reflMatrix q i)) i) (reflMatrix q i) = q
  rw [hrow]
  exact reflectBraiding_reflectBraiding (braidedCartanInt_self (valMatrix q) i) q

private def fin2Bichar (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    LatticeBicharacter (Fin 2 → ℤ) Kˣ where
  toFun u v :=
    q 0 0 ^ (u 0 * v 0) * q 0 1 ^ (u 0 * v 1) * q 1 0 ^ (u 1 * v 0) * q 1 1 ^ (u 1 * v 1)
  map_add_left' u₁ u₂ v := by
    simp only [Pi.add_apply, add_mul, zpow_add]
    exact Units.ext (by simp only [Units.val_mul]; ring)
  map_add_right' u v₁ v₂ := by
    simp only [Pi.add_apply, mul_add, zpow_add]
    exact Units.ext (by simp only [Units.val_mul]; ring)

private def stdBasis2 : Fin 2 → (Fin 2 → ℤ) := fun i j ↦ if i = j then 1 else 0

private lemma bicharMatrix_fin2Bichar_stdBasis2 (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    bicharMatrix (fin2Bichar q) stdBasis2 = q :=
  Matrix.ext fun i j ↦ by
    change fin2Bichar q (stdBasis2 i) (stdBasis2 j) = q i j
    fin_cases i <;> fin_cases j <;> simp [fin2Bichar, stdBasis2]

private lemma linearCombination_stdBasis2 (v : Fin 2 →₀ ℤ) :
    Finsupp.linearCombination ℤ stdBasis2 v = fun a ↦ v a := by
  ext a
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  fin_cases a <;> simp [stdBasis2]

private noncomputable def reflectBasisWord2 (χ : LatticeBicharacter (Fin 2 → ℤ) Kˣ) :
    (Fin 2 → (Fin 2 → ℤ)) → List (Fin 2) → (Fin 2 → (Fin 2 → ℤ))
  | B, [] => B
  | B, i :: w => reflectBasisWord2 χ (reflectBasis χ B i) w

private lemma reflectBasisWord2_append (χ : LatticeBicharacter (Fin 2 → ℤ) Kˣ)
    (B : Fin 2 → (Fin 2 → ℤ)) (w₁ w₂ : List (Fin 2)) :
    reflectBasisWord2 χ B (w₁ ++ w₂) =
      reflectBasisWord2 χ (reflectBasisWord2 χ B w₁) w₂ := by
  induction w₁ generalizing B with
  | nil => rfl
  | cons i w₁ ih => exact ih _

private lemma reflectBasis_eq (χ : LatticeBicharacter (Fin 2 → ℤ) Kˣ)
    (B : Fin 2 → (Fin 2 → ℤ)) (i j : Fin 2) :
    reflectBasis χ B i j = B j - braidedCartanInt (valMatrix (bicharMatrix χ B)) i j • B i := rfl

private lemma evalBasis2_reflectVec (χ : LatticeBicharacter (Fin 2 → ℤ) Kˣ)
    (B : Fin 2 → (Fin 2 → ℤ)) (i : Fin 2) (v : Fin 2 →₀ ℤ) :
    Finsupp.linearCombination ℤ B
        (reflectVec i (braidedCartanMatrix (valMatrix (bicharMatrix χ B)) i) v) =
      Finsupp.linearCombination ℤ (reflectBasis χ B i) v := by
  simp only [reflectVec, map_sub, map_smul, Finsupp.linearCombination_single, one_smul]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, reflectBasis_eq]
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_sub, mul_smul]
  rfl

private lemma evalBasis2_reflectVecWord (χ : LatticeBicharacter (Fin 2 → ℤ) Kˣ)
    (B : Fin 2 → (Fin 2 → ℤ)) (w : List (Fin 2)) (v : Fin 2 →₀ ℤ) :
    Finsupp.linearCombination ℤ B (reflectVecWord (bicharMatrix χ B) w v) =
      Finsupp.linearCombination ℤ (reflectBasisWord2 χ B w) v := by
  induction w generalizing B v with
  | nil => rfl
  | cons i w ih =>
    simp only [reflectVecWord_cons, reflectBasisWord2]
    rw [evalBasis2_reflectVec, reflMatrix_bicharMatrix]
    exact ih _ _

private lemma reflMatrixWord_bicharMatrix2 (χ : LatticeBicharacter (Fin 2 → ℤ) Kˣ)
    (B : Fin 2 → (Fin 2 → ℤ)) (w : List (Fin 2)) :
    reflMatrixWord (bicharMatrix χ B) w = bicharMatrix χ (reflectBasisWord2 χ B w) := by
  induction w generalizing B with
  | nil => rfl
  | cons i w ih =>
    simp only [reflMatrixWord_cons, reflectBasisWord2, reflMatrix_bicharMatrix]
    exact ih _

private def altIdx (k : ℕ) : Fin 2 := if k % 2 = 0 then 0 else 1

private def altOther (k : ℕ) : Fin 2 := if k % 2 = 0 then 1 else 0

private lemma altIdx_ne_altOther (k : ℕ) : altIdx k ≠ altOther k := by
  dsimp only [altIdx, altOther]; split_ifs <;> decide

private lemma altOther_eq_altIdx_succ (k : ℕ) : altOther k = altIdx (k + 1) := by
  dsimp only [altIdx, altOther]
  have : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  split_ifs <;> omega

private def altWord : ℕ → List (Fin 2)
  | 0 => []
  | k + 1 => altWord k ++ [altIdx k]

private noncomputable def altBasis (q : Matrix (Fin 2) (Fin 2) Kˣ) :
    ℕ → Fin 2 → (Fin 2 → ℤ)
  | 0 => stdBasis2
  | k + 1 => reflectBasis (fin2Bichar q) (altBasis q k) (altIdx k)

private noncomputable def altMat (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) Kˣ :=
  bicharMatrix (fin2Bichar q) (altBasis q k)

private noncomputable def altCartan (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ) : ℕ :=
  rootStringLen (valMatrix (altMat q k)) (altIdx k) (altOther k)

private lemma altBasis_eq_reflectBasisWord2 (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ) :
    altBasis q k = reflectBasisWord2 (fin2Bichar q) stdBasis2 (altWord k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [altWord, reflectBasisWord2_append, ← ih]
    rfl

private lemma altMat_eq_reflMatrixWord (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ) :
    altMat q k = reflMatrixWord q (altWord k) := by
  rw [altMat, altBasis_eq_reflectBasisWord2, ← reflMatrixWord_bicharMatrix2,
    bicharMatrix_fin2Bichar_stdBasis2]

private lemma altMat_succ (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ) :
    altMat q (k + 1) = reflMatrix (altMat q k) (altIdx k) := by
  rw [altMat, altBasis, ← reflMatrix_bicharMatrix]; rfl

private lemma altBasis_mem_image_weylRealRoots (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ)
    (j : Fin 2) :
    altBasis q k j ∈ (fun v : Fin 2 →₀ ℤ ↦ (fun a ↦ v a)) '' weylRealRoots q := by
  refine ⟨reflectVecWord q (altWord k) (Finsupp.single j 1),
    mem_weylRealRoots_iff.mpr ⟨altWord k, j, rfl⟩, ?_⟩
  change (fun a ↦ reflectVecWord q (altWord k) (Finsupp.single j 1) a) = altBasis q k j
  conv_lhs =>
    rw [← linearCombination_stdBasis2, ← bicharMatrix_fin2Bichar_stdBasis2 q,
      evalBasis2_reflectVecWord]
  rw [← altBasis_eq_reflectBasisWord2, Finsupp.linearCombination_single, one_smul]

private lemma edge_ne_one_reflMatrix_fin2 {q : Matrix (Fin 2) (Fin 2) Kˣ} {i j : Fin 2}
    (hij : i ≠ j) (hadm : IsAdmissibleAt (valMatrix q) i j)
    (hdiag : q i i ≠ 1) (hedge : mutualBraiding q i j ≠ 1) :
    1 ≤ rootStringLen (valMatrix q) i j ∧ mutualBraiding (reflMatrix q i) i j ≠ 1 := by
  set m := rootStringLen (valMatrix q) i j
  have hdiagK : (valMatrix q) i i ≠ 1 := fun h ↦ hdiag (Units.ext (by simpa using h))
  have hedgeK : mutualBraiding (valMatrix q) i j ≠ 1 := fun h ↦
    hedge (Units.ext (by simpa [mutualBraiding_valMatrix] using h))
  have hserre : ∀ s, serreFactor (valMatrix q) i j s = 0 ↔
      (valMatrix q i i) ^ (s + 1) = 1 ∨
        (valMatrix q i i) ^ s * mutualBraiding (valMatrix q) i j = 1 :=
    fun s ↦ serreFactor_eq_zero_iff_pow_or_mul hdiagK s
  have hm_ge1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hz : serreFactor (valMatrix q) i j m = 0 := serreFactor_rootStringLen_eq_zero hij hadm
    rw [hm0, hserre 0] at hz
    rcases hz with h1 | h2
    · exact hdiagK (by simpa using h1)
    · exact hedgeK (by simpa using h2)
  refine ⟨hm_ge1, ?_⟩
  have hmut : mutualBraiding (reflMatrix q i) i j =
      q i i ^ (2 * braidedCartanInt (valMatrix q) i j) * (mutualBraiding q i j)⁻¹ :=
    mutualBraiding_reflectBraiding_self_left (braidedCartanInt_self (valMatrix q) i) q j
  rw [braidedCartanInt_of_ne _ hij] at hmut
  intro h1
  rw [hmut] at h1
  have hval : (valMatrix q i i) ^ (2 * m) * mutualBraiding (valMatrix q) i j = 1 := by
    have hc := congrArg Units.val h1
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
      Units.val_one] at hc
    have hexp : (2 : ℤ) * -(m : ℤ) = -((2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, ← mul_inv, inv_eq_one] at hc
    simpa [valMatrix_apply, mutualBraiding_valMatrix] using hc
  have hm0 := (hserre m).mp (serreFactor_rootStringLen_eq_zero hij hadm)
  have hmin : ∀ s < m, (valMatrix q i i) ^ (s + 1) ≠ 1 ∧
      (valMatrix q i i) ^ s * mutualBraiding (valMatrix q) i j ≠ 1 := by
    intro s hs
    have hne := serreFactor_ne_zero_of_lt_rootStringLen hs
    exact ⟨fun h ↦ hne ((hserre s).mpr (Or.inl h)), fun h ↦ hne ((hserre s).mpr (Or.inr h))⟩
  rcases hm0 with hpow | hmul
  · have hstep : (valMatrix q i i) ^ (m - 1) * mutualBraiding (valMatrix q) i j = 1 := by
      have hsplit : (valMatrix q i i) ^ (2 * m) =
          (valMatrix q i i) ^ (m + 1) * (valMatrix q i i) ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit, hpow, one_mul] at hval
      exact hval
    exact (hmin (m - 1) (by omega)).2 hstep
  · have hstep : (valMatrix q i i) ^ m = 1 := by
      have hsplit : (valMatrix q i i) ^ (2 * m) =
          (valMatrix q i i) ^ m * (valMatrix q i i) ^ m := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit, mul_assoc, hmul, mul_one] at hval
      exact hval
    exact (hmin (m - 1) (by omega)).1 (by rwa [show m - 1 + 1 = m by omega])

private noncomputable def altVec (q : Matrix (Fin 2) (Fin 2) Kˣ) : ℕ → (Fin 2 → ℤ)
  | 0 => -stdBasis2 1
  | 1 => stdBasis2 0
  | k + 2 => (altCartan q k : ℤ) • altVec q (k + 1) - altVec q k

private lemma altBasis_eq_altVec (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ) :
    if k % 2 = 0 then altBasis q k 0 = altVec q (k + 1) ∧ altBasis q k 1 = -altVec q k
    else altBasis q k 0 = -altVec q k ∧ altBasis q k 1 = altVec q (k + 1) := by
  induction k with
  | zero => simp [altBasis, altVec]
  | succ k ih =>
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk, ↓reduceIte] at ih
      simp only [hk1, ↓reduceIte]
      have hidx : altIdx k = 0 := by simp [altIdx, hk]
      have hoth : altOther k = 1 := by simp [altOther, hk]
      have hc00 : braidedCartanInt (valMatrix (altMat q k)) 0 0 = 2 :=
        braidedCartanInt_self _ 0
      have hc01 : braidedCartanInt (valMatrix (altMat q k)) 0 1 = -(altCartan q k : ℤ) := by
        rw [braidedCartanInt_of_ne _ (by decide), altCartan, hidx, hoth]
      constructor
      · simp only [altBasis, hidx, reflectBasis_eq]
        change altBasis q k 0 - braidedCartanInt (valMatrix (altMat q k)) 0 0 • altBasis q k 0 =
          -altVec q (k + 1)
        rw [hc00, ih.1]; ext a; simp [Pi.sub_apply]; ring
      · simp only [altBasis, hidx, reflectBasis_eq]
        change altBasis q k 1 - braidedCartanInt (valMatrix (altMat q k)) 0 1 • altBasis q k 0 =
          altVec q (k + 2)
        rw [hc01, ih.1, ih.2, altVec]; ext a; simp [Pi.sub_apply]; ring
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, ↓reduceIte] at ih
      simp only [hk1, ↓reduceIte]
      have hidx : altIdx k = 1 := by simp [altIdx, hk]
      have hoth : altOther k = 0 := by simp [altOther, hk]
      have hc11 : braidedCartanInt (valMatrix (altMat q k)) 1 1 = 2 :=
        braidedCartanInt_self _ 1
      have hc10 : braidedCartanInt (valMatrix (altMat q k)) 1 0 = -(altCartan q k : ℤ) := by
        rw [braidedCartanInt_of_ne _ (by decide), altCartan, hidx, hoth]
      constructor
      · simp only [altBasis, hidx, reflectBasis_eq]
        change altBasis q k 0 - braidedCartanInt (valMatrix (altMat q k)) 1 0 • altBasis q k 1 =
          altVec q (k + 2)
        rw [hc10, ih.1, ih.2, altVec]; ext a; simp [Pi.sub_apply]; ring
      · simp only [altBasis, hidx, reflectBasis_eq]
        change altBasis q k 1 - braidedCartanInt (valMatrix (altMat q k)) 1 1 • altBasis q k 1 =
          -altVec q (k + 1)
        rw [hc11, ih.2]; ext a; simp [Pi.sub_apply]; ring

private noncomputable def altRowMat (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![altVec q (k + 1), altVec q k]

private lemma altRowMat_succ (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ) :
    altRowMat q (k + 1) = matS (altCartan q k : ℤ) * altRowMat q k := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · simp [altRowMat, matS, altVec]; ring
  · simp [altRowMat, matS]

private lemma altRowMat_has_right_inv (q : Matrix (Fin 2) (Fin 2) Kˣ) (k : ℕ) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℤ, altRowMat q k * N = 1 := by
  induction k with
  | zero =>
    refine ⟨altRowMat q 0, ?_⟩
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [altRowMat, altVec, stdBasis2]
  | succ k ih =>
    rcases ih with ⟨N, hN⟩
    refine ⟨N * matSinv (altCartan q k : ℤ), ?_⟩
    rw [altRowMat_succ, Matrix.mul_assoc, ← Matrix.mul_assoc (altRowMat q k) N, hN,
      Matrix.one_mul, matS_mul_matSinv]

private lemma exists_periodic_alt_cycle {q : Matrix (Fin 2) (Fin 2) Kˣ}
    (hq : IsArithmeticBraiding q) (hedge0 : mutualBraiding q 0 1 ≠ 1) :
    ∃ (j P : ℕ), 3 ≤ P ∧ P % 2 = 0 ∧
      (∀ t, altBasis q (j + P + t) = altBasis q (j + t)) ∧
      (∀ t, 1 ≤ altCartan q t) ∧
      (∀ t, mutualBraiding (altMat q t) 0 1 ≠ 1) ∧
      (∀ (_ : NeZero P),
        prodPrefix (fun r : Fin P ↦ matS (altCartan q (j + r.val) : ℤ)) P = 1) := by
  obtain ⟨hq_adm, hq_diag, hq_fin⟩ := isArithmeticBraiding_iff.mp hq
  have hconn : ∀ k, mutualBraiding (altMat q k) 0 1 ≠ 1 := by
    intro k
    induction k with
    | zero => simpa [altMat, altBasis, bicharMatrix_fin2Bichar_stdBasis2] using hedge0
    | succ k ih =>
      rw [altMat_succ]
      have hadm := hq_adm (altWord k) (altIdx k) (altOther k)
      have hdiag := hq_diag (altWord k) (altIdx k)
      rw [← altMat_eq_reflMatrixWord] at hadm hdiag
      have hmut : mutualBraiding (altMat q k) (altIdx k) (altOther k) ≠ 1 := by
        dsimp only [altIdx, altOther]
        split_ifs
        · exact ih
        · rw [mutualBraiding_symm]; exact ih
      have hne := (edge_ne_one_reflMatrix_fin2 (altIdx_ne_altOther k) hadm hdiag hmut).2
      dsimp only [altIdx, altOther] at hne ⊢
      split_ifs at hne ⊢
      · exact hne
      · rwa [mutualBraiding_symm] at hne
  have hge1 : ∀ k, 1 ≤ altCartan q k := by
    intro k
    have hadm := hq_adm (altWord k) (altIdx k) (altOther k)
    have hdiag := hq_diag (altWord k) (altIdx k)
    rw [← altMat_eq_reflMatrixWord] at hadm hdiag
    have hmut : mutualBraiding (altMat q k) (altIdx k) (altOther k) ≠ 1 := by
      dsimp only [altIdx, altOther]
      split_ifs
      · exact hconn k
      · rw [mutualBraiding_symm]; exact hconn k
    exact (edge_ne_one_reflMatrix_fin2 (altIdx_ne_altOther k) hadm hdiag hmut).1
  let R : Set (Fin 2 → ℤ) := (fun v : Fin 2 →₀ ℤ ↦ (fun a ↦ v a)) '' weylRealRoots q
  have hRfin : R.Finite := hq_fin.image _
  let S : Set ((Fin 2 → (Fin 2 → ℤ)) × Fin 2) :=
    (Set.pi Set.univ fun _ : Fin 2 ↦ R) ×ˢ Set.univ
  have hSfin : S.Finite := (Set.Finite.pi fun _ ↦ hRfin).prod Set.finite_univ
  have hmemS : ∀ k : ℕ, (altBasis q k, Fin.ofNat 2 k) ∈ S := fun k ↦
    ⟨fun j _ ↦ altBasis_mem_image_weylRealRoots q k j, Set.mem_univ _⟩
  let φ : ℕ → S := fun k ↦ ⟨(altBasis q k, Fin.ofNat 2 k), hmemS k⟩
  have _ : Finite S := hSfin.to_subtype
  obtain ⟨a, b, hab_ne, hφeq⟩ := Finite.exists_ne_map_eq_of_infinite φ
  have heq_ab : altBasis q a = altBasis q b ∧ a % 2 = b % 2 := by
    have hpair := congrArg Subtype.val hφeq
    simp only [φ, Prod.mk.injEq] at hpair
    exact ⟨hpair.1, congrArg Fin.val hpair.2⟩
  wlog hlt : a < b generalizing a b
  · exact this b a (Ne.symm hab_ne) hφeq.symm ⟨heq_ab.1.symm, heq_ab.2.symm⟩ (by omega)
  let j := a
  let P := b - a
  have hPpos : 0 < P := by omega
  have hPeven : P % 2 = 0 := by omega
  have hjb : j + P = b := by omega
  have hper_basis : ∀ t, altBasis q (j + P + t) = altBasis q (j + t) := by
    intro t
    induction t with
    | zero => simpa [hjb] using heq_ab.1.symm
    | succ t ih =>
      have hidx : altIdx (j + P + t) = altIdx (j + t) := by
        dsimp only [altIdx]
        have : (j + P + t) % 2 = (j + t) % 2 := by omega
        simp [this]
      change reflectBasis (fin2Bichar q) (altBasis q (j + P + t)) (altIdx (j + P + t)) =
        reflectBasis (fin2Bichar q) (altBasis q (j + t)) (altIdx (j + t))
      rw [ih, hidx]
  have hvec_eq : altVec q (j + P) = altVec q j ∧ altVec q (j + P + 1) = altVec q (j + 1) := by
    have h1 := altBasis_eq_altVec q j
    have h2 := altBasis_eq_altVec q (j + P)
    have hmod : (j + P) % 2 = j % 2 := by omega
    rw [hmod] at h2
    have hb0 : altBasis q (j + P) = altBasis q j := hper_basis 0
    by_cases hj : j % 2 = 0
    · simp only [hj, ↓reduceIte] at h1 h2
      have hv1 : altVec q (j + P + 1) = altVec q (j + 1) := by
        rw [← h2.1, hb0, h1.1]
      have hv0 : -altVec q (j + P) = -altVec q j := by
        rw [← h2.2, hb0, h1.2]
      exact ⟨neg_injective hv0, hv1⟩
    · simp only [hj, ↓reduceIte] at h1 h2
      have hv0 : -altVec q (j + P) = -altVec q j := by
        rw [← h2.1, hb0, h1.1]
      have hv1 : altVec q (j + P + 1) = altVec q (j + 1) := by
        rw [← h2.2, hb0, h1.2]
      exact ⟨neg_injective hv0, hv1⟩
  have hmat_eq : altRowMat q (j + P) = altRowMat q j := by
    ext i c
    fin_cases i
    · simpa [altRowMat] using congrFun hvec_eq.2 c
    · simpa [altRowMat] using congrFun hvec_eq.1 c
  have hprod_eq : ∀ (_ : NeZero P),
      prodPrefix (fun r : Fin P ↦ matS (altCartan q (j + r.val) : ℤ)) P = 1 := by
    intro _
    have hrec : ∀ t : ℕ, t ≤ P →
        altRowMat q (j + t) =
          prodPrefix (fun r : Fin P ↦ matS (altCartan q (j + r.val) : ℤ)) t * altRowMat q j := by
      intro t
      induction t with
      | zero => intro _; simp [prodPrefix]
      | succ t ih =>
        intro ht
        rw [show j + (t + 1) = (j + t) + 1 by omega, altRowMat_succ, ih (by omega),
          ← Matrix.mul_assoc, prodPrefix]
        have hfin : (Fin.ofNat P t).val = t := Nat.mod_eq_of_lt (by omega)
        rw [hfin]
    have hP := hrec P le_rfl
    rw [hmat_eq] at hP
    obtain ⟨N, hN⟩ := altRowMat_has_right_inv q j
    have := congrArg (· * N) hP.symm
    simpa [Matrix.mul_assoc, hN] using this
  have hPge3 : 3 ≤ P := by
    by_contra hlt3
    have hP2 : P = 2 := by omega
    have h2 : altRowMat q (j + 2) = altRowMat q j := by rw [hP2] at hmat_eq; exact hmat_eq
    rw [show j + 2 = (j + 1) + 1 by omega, altRowMat_succ, altRowMat_succ,
      ← Matrix.mul_assoc] at h2
    obtain ⟨N, hN⟩ := altRowMat_has_right_inv q j
    have hprod2 : matS (altCartan q (j + 1) : ℤ) * matS (altCartan q j : ℤ) = 1 := by
      have := congrArg (· * N) h2
      simpa [Matrix.mul_assoc, hN] using this
    have h11 := congrFun (congrFun hprod2 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h11
    simp [matS] at h11
  exact ⟨j, P, hPge3, hPeven, hper_basis, hge1, hconn, hprod_eq⟩

private lemma rootStringLen_submatrix_fin2 (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (σ : Fin 2 ≃ Fin 2) (i j : Fin 2) :
    rootStringLen (valMatrix (q.submatrix σ σ)) i j =
      rootStringLen (valMatrix q) (σ i) (σ j) := by
  by_cases hij : i = j
  · subst hij; rw [rootStringLen_self, rootStringLen_self]
  · have hσ : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
    have hsf : ∀ m : ℕ, serreFactor (valMatrix (q.submatrix σ σ)) i j m =
        serreFactor (valMatrix q) (σ i) (σ j) m := by
      intro m; simp [serreFactor_def, mutualBraiding_def, valMatrix_apply]
    simp only [rootStringLen]
    by_cases hex : ∃ m, serreFactor (valMatrix q) (σ i) (σ j) m = 0
    · have hex' : ∃ m, serreFactor (valMatrix (q.submatrix σ σ)) i j m = 0 := by
        simpa [hsf] using hex
      rw [dite_eq_left ⟨hij, hex'⟩, dite_eq_left ⟨hσ, hex⟩]
      classical
      exact le_antisymm
        (Nat.find_min' _ (by rw [hsf]; exact Nat.find_spec hex))
        (Nat.find_min' _ (by rw [← hsf]; exact Nat.find_spec hex'))
    · have hex' : ¬ ∃ m, serreFactor (valMatrix (q.submatrix σ σ)) i j m = 0 := by
        simpa [hsf] using hex
      rw [dite_eq_right (fun h ↦ hex' h.2), dite_eq_right (fun h ↦ hex h.2)]

private lemma reflMatrix_submatrix_fin2 (q : Matrix (Fin 2) (Fin 2) Kˣ)
    (σ : Fin 2 ≃ Fin 2) (i : Fin 2) :
    reflMatrix (q.submatrix σ σ) i = (reflMatrix q (σ i)).submatrix σ σ := by
  ext a b
  have hc : ∀ x y : Fin 2,
      braidedCartanInt (valMatrix (q.submatrix σ σ)) x y =
        braidedCartanInt (valMatrix q) (σ x) (σ y) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rw [braidedCartanInt_self, braidedCartanInt_self]
    · rw [braidedCartanInt_of_ne _ hxy, braidedCartanInt_of_ne _ (fun h ↦ hxy (σ.injective h)),
        rootStringLen_submatrix_fin2]
  simp [reflMatrix, reflectBraiding_apply, hc]

private lemma isTwistEquiv_valMatrix_local {q₁ q₂ : Matrix (Fin 2) (Fin 2) Kˣ}
    (h : IsTwistEquiv q₁ q₂) : IsTwistEquiv (valMatrix q₁) (valMatrix q₂) := by
  rw [isTwistEquiv_iff] at h ⊢
  refine ⟨fun i ↦ congrArg Units.val (h.1 i), fun i j ↦ ?_⟩
  rw [mutualBraiding_valMatrix, mutualBraiding_valMatrix, h.2 i j]

private lemma rootStringLen_eq_of_isTwistEquiv {q₁ q₂ : Matrix (Fin 2) (Fin 2) Kˣ}
    (h : IsTwistEquiv q₁ q₂) (i j : Fin 2) :
    rootStringLen (valMatrix q₁) i j = rootStringLen (valMatrix q₂) i j := by
  by_cases hij : i = j
  · subst hij; rw [rootStringLen_self, rootStringLen_self]
  · have hc := (isTwistEquiv_valMatrix_local h).braidedCartanInt_eq i j
    rw [braidedCartanInt_of_ne _ hij, braidedCartanInt_of_ne _ hij] at hc
    omega

/-- Every connected arithmetic rank-2 generalized Dynkin diagram `D` reaches (via a reflection word
and optional vertex swap) a connected arithmetic diagram `D'` satisfying one of three tight local
Cartan configurations: `(1, 1)`, `(1, 2)` with a small neighbor, or `(1, 3)` with adjacent `1`
and a small neighbor. -/
theorem exists_local_chamber_violation (D : GeneralizedDynkinDiagram (Fin 2) Kˣ)
    (hconn : D.IsConnected) (harith : D.IsArithmetic) :
    ∃ (w : List (Fin 2)) (D' : GeneralizedDynkinDiagram (Fin 2) Kˣ),
      D'.IsIso (ofBraiding (reflMatrixWord D.toUpperBraiding w)) ∧
      D'.IsConnected ∧ D'.IsArithmetic ∧
      let q' := D'.toUpperBraiding
      let m0 := rootStringLen (valMatrix q') 0 1
      let m1 := rootStringLen (valMatrix q') 1 0
      (m0 = 1 ∧ m1 = 1) ∨
      (m0 = 1 ∧ m1 = 2 ∧
        (rootStringLen (valMatrix (reflMatrix q' 0)) 1 0 ≤ 5 ∨
          rootStringLen (valMatrix (reflMatrix q' 1)) 0 1 ≤ 3)) ∨
      (m0 = 1 ∧ m1 = 3 ∧
        rootStringLen (valMatrix (reflMatrix q' 1)) 0 1 = 1 ∧
        rootStringLen (valMatrix (reflMatrix q' 0)) 1 0 ≤ 5) := by
  set q₀ := D.toUpperBraiding
  have hq₀ : IsArithmeticBraiding q₀ := (isArithmetic_iff_toUpperBraiding D).mp harith
  have hedge0 : mutualBraiding q₀ 0 1 ≠ 1 := by
    rw [mutualBraiding_toUpperBraiding_of_ne D (by decide)]
    exact (isConnected_fin2_iff D).mp hconn
  obtain ⟨j, P, hPge3, hPeven, hper_basis, hge1, hconn_alt, hprod_eq⟩ :=
    exists_periodic_alt_cycle hq₀ hedge0
  have _ : NeZero P := ⟨by omega⟩
  have hper_cartan : ∀ t, altCartan q₀ (j + t % P) = altCartan q₀ (j + t) := by
    intro t
    have hmul : ∀ d : ℕ, altBasis q₀ (j + d * P + t % P) = altBasis q₀ (j + t % P) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : j + (d + 1) * P + t % P = j + P + (d * P + t % P) := by ring
        rw [hstep, hper_basis, ← add_assoc, ih]
    have hdiv := hmul (t / P)
    have hdecomp : j + (t / P) * P + t % P = j + t := by
      have := Nat.div_add_mod t P
      linarith
    rw [hdecomp] at hdiv
    have hpar : (j + t % P) % 2 = (j + t) % 2 := by
      have h1 : (t / P) * P % 2 = 0 := by rw [Nat.mul_mod, hPeven]; simp
      omega
    have hidx : altIdx (j + t % P) = altIdx (j + t) := by
      dsimp only [altIdx]; simp [hpar]
    have hoth : altOther (j + t % P) = altOther (j + t) := by
      dsimp only [altOther]; simp [hpar]
    simp only [altCartan, altMat, hdiv, hidx, hoth]
  let f : Fin P → ℤ := fun r ↦ (altCartan q₀ (j + r.val) : ℤ)
  have hf_val : ∀ r : Fin P, f r = (altCartan q₀ (j + P + r.val) : ℤ) := fun r ↦ by
    dsimp only [f]
    have h1 := hper_cartan (P + r.val)
    have h2 := hper_cartan r.val
    have hm : (P + r.val) % P = r.val % P := Nat.add_mod_left P r.val
    rw [hm, h2] at h1
    rw [add_assoc, ← h1]
  have h_extract : ∀ (k : ℕ) (hk : 1 ≤ k) (swap : Bool),
      let M := altMat q₀ (k + 1)
      let a := if swap then altIdx (k + 1) else altIdx k
      let b := if swap then altIdx k else altIdx (k + 1)
      ∃ (w : List (Fin 2)) (D' : GeneralizedDynkinDiagram (Fin 2) Kˣ),
        D'.IsIso (ofBraiding (reflMatrixWord q₀ w)) ∧
        D'.IsConnected ∧ D'.IsArithmetic ∧
        rootStringLen (valMatrix D'.toUpperBraiding) 0 1 =
          (if swap then altCartan q₀ (k + 1) else altCartan q₀ k) ∧
        rootStringLen (valMatrix D'.toUpperBraiding) 1 0 =
          (if swap then altCartan q₀ k else altCartan q₀ (k + 1)) ∧
        rootStringLen (valMatrix (reflMatrix D'.toUpperBraiding 0)) 1 0 =
          (if swap then altCartan q₀ (k + 2) else altCartan q₀ (k - 1)) ∧
        rootStringLen (valMatrix (reflMatrix D'.toUpperBraiding 1)) 0 1 =
          (if swap then altCartan q₀ (k - 1) else altCartan q₀ (k + 2)) := by
    intro k hk swap
    let M := altMat q₀ (k + 1)
    let σ : Fin 2 ≃ Fin 2 :=
      if (if swap then altIdx (k + 1) else altIdx k) = 0 then Equiv.refl (Fin 2)
      else Equiv.swap 0 1
    have hσ0 : σ 0 = (if swap then altIdx (k + 1) else altIdx k) := by
      dsimp only [σ, altIdx]
      cases swap <;> by_cases h : k % 2 = 0 <;>
        simp [h, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega]
    have hσ1 : σ 1 = (if swap then altIdx k else altIdx (k + 1)) := by
      dsimp only [σ, altIdx]
      cases swap <;> by_cases h : k % 2 = 0 <;>
        simp [h, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega]
    let M' := M.submatrix σ σ
    let D' := ofBraiding M'
    have hiso : D'.IsIso (ofBraiding (reflMatrixWord q₀ (altWord (k + 1)))) := by
      rw [← altMat_eq_reflMatrixWord]
      refine isIso_iff.mpr
        ⟨{ equiv := σ, vertexLabel_eq := fun i ↦ by simp [D', M', M],
           edgeLabel_eq := fun i₁ i₂ ↦ ?_ }⟩
      by_cases h : i₁ = i₂
      · subst h; simp
      · have hσne : σ i₁ ≠ σ i₂ := fun heq ↦ h (σ.injective heq)
        simp [D', M', M, h, hσne, mutualBraiding_def]
    have harith' : D'.IsArithmetic :=
      hiso.isArithmetic_iff.mpr ((isArithmetic_ofBraiding_iff _).mpr (hq₀.reflMatrixWord _))
    have hconn' : D'.IsConnected := by
      rw [hiso.isConnected_iff, ← altMat_eq_reflMatrixWord, isConnected_fin2_iff,
        ofBraiding_edgeLabel_of_ne _ (by decide)]
      exact hconn_alt (k + 1)
    have htw : IsTwistEquiv D'.toUpperBraiding M' :=
      ofBraiding_eq_iff_isTwistEquiv.mp (ofBraiding_toUpperBraiding D')
    have hM_adm_k : ∀ x : Fin 2, IsAdmissibleAt (valMatrix (altMat q₀ k)) (altIdx k) x := by
      intro x
      have h := (isArithmeticBraiding_iff.mp hq₀).1 (altWord k) (altIdx k) x
      rwa [← altMat_eq_reflMatrixWord] at h
    have hM_refl_a : reflMatrix M (altIdx k) = altMat q₀ k := by
      dsimp only [M]; rw [altMat_succ]
      exact reflMatrix_reflMatrix_of_adm _ _ hM_adm_k
    have hM_refl_b : reflMatrix M (altIdx (k + 1)) = altMat q₀ (k + 2) := by
      dsimp only [M]; rw [← altMat_succ]
    have hlen_ab : rootStringLen (valMatrix M) (altIdx k) (altIdx (k + 1)) = altCartan q₀ k := by
      dsimp only [M]; rw [altMat_succ, ← altOther_eq_altIdx_succ]
      exact rootStringLen_reflMatrix _ _ _ (hM_adm_k _)
    have hlen_ba : rootStringLen (valMatrix M) (altIdx (k + 1)) (altIdx k) =
        altCartan q₀ (k + 1) := by
      have hoth : altOther (k + 1) = altIdx k := by
        dsimp only [altOther, altIdx]
        have : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
        split_ifs <;> omega
      rw [← hoth]; rfl
    have hlen_back : rootStringLen (valMatrix (reflMatrix M (altIdx k))) (altIdx (k + 1))
        (altIdx k) = altCartan q₀ (k - 1) := by
      rw [hM_refl_a]
      have hk1 : k = (k - 1) + 1 := by omega
      have hidx_eq : altIdx (k - 1) = altIdx (k + 1) := by
        dsimp only [altIdx]
        have : (k - 1) % 2 = (k + 1) % 2 := by omega
        simp [this]
      have hoth_eq : altOther (k - 1) = altIdx k := by
        rw [altOther_eq_altIdx_succ, ← hk1]
      have hadm_prev : IsAdmissibleAt (valMatrix (altMat q₀ (k - 1))) (altIdx (k - 1))
          (altOther (k - 1)) := by
        have h := (isArithmeticBraiding_iff.mp hq₀).1 (altWord (k - 1)) (altIdx (k - 1))
          (altOther (k - 1))
        rwa [← altMat_eq_reflMatrixWord] at h
      have hmat_k : altMat q₀ k = reflMatrix (altMat q₀ (k - 1)) (altIdx (k - 1)) := by
        conv_lhs => rw [hk1]
        exact altMat_succ q₀ (k - 1)
      rw [hmat_k, ← hidx_eq, ← hoth_eq]
      exact rootStringLen_reflMatrix _ _ _ hadm_prev
    have hlen_fwd : rootStringLen (valMatrix (reflMatrix M (altIdx (k + 1)))) (altIdx k)
        (altIdx (k + 1)) = altCartan q₀ (k + 2) := by
      rw [hM_refl_b]
      have hidx2 : altIdx (k + 2) = altIdx k := by
        dsimp only [altIdx]; simp
      have hoth2 : altOther (k + 2) = altIdx (k + 1) := by
        dsimp only [altOther, altIdx]
        have : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
        have : (k + 2) % 2 = k % 2 := by omega
        split_ifs <;> omega
      rw [← hidx2, ← hoth2]; rfl
    refine ⟨altWord (k + 1), D', hiso, hconn', harith', ?_, ?_, ?_, ?_⟩
    · rw [rootStringLen_eq_of_isTwistEquiv htw, rootStringLen_submatrix_fin2, hσ0, hσ1]
      cases swap <;> [exact hlen_ab; exact hlen_ba]
    · rw [rootStringLen_eq_of_isTwistEquiv htw, rootStringLen_submatrix_fin2, hσ0, hσ1]
      cases swap <;> [exact hlen_ba; exact hlen_ab]
    · rw [rootStringLen_eq_of_isTwistEquiv (htw.reflMatrix 0), reflMatrix_submatrix_fin2,
        rootStringLen_submatrix_fin2, hσ0, hσ1]
      cases swap <;> [exact hlen_back; exact hlen_fwd]
    · rw [rootStringLen_eq_of_isTwistEquiv (htw.reflMatrix 1), reflMatrix_submatrix_fin2,
        rootStringLen_submatrix_fin2, hσ0, hσ1]
      cases swap <;> [exact hlen_fwd; exact hlen_back]
  by_contra hno
  have h1 : ∀ r : Fin P, f r = 1 → f (r + 1) ≠ 1 := by
    intro r hr0 hr1
    have hfin1 : (r + 1 : Fin P).val = (r.val + 1) % P := by
      rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < P)]
    have hk : 1 ≤ j + P + r.val := by omega
    obtain ⟨w, D', hiso, hconn', harith', hm0, hm1, _, _⟩ := h_extract (j + P + r.val) hk false
    simp only [Bool.false_eq_true, ↓reduceIte] at hm0 hm1
    apply hno
    refine ⟨w, D', hiso, hconn', harith', Or.inl ⟨?_, ?_⟩⟩
    · have := hf_val r; omega
    · have hnext : altCartan q₀ (j + P + r.val + 1) = altCartan q₀ (j + (r + 1 : Fin P).val) := by
        rw [hfin1, hper_cartan, show j + P + r.val + 1 = j + (P + (r.val + 1)) by omega,
          ← hper_cartan, Nat.add_mod_left, hper_cartan]
      dsimp only [f] at hr1
      omega
  have h2a : ∀ r : Fin P, f r = 1 → f (r + 1) = 2 → 6 ≤ f (r - 1) ∧ 4 ≤ f (r + 2) := by
    intro r hr0 hr1
    have hfin1 : (r + 1 : Fin P).val = (r.val + 1) % P := by
      rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < P)]
    have hfin2 : (r + 2 : Fin P).val = (r.val + 2) % P := by
      have h2 : (2 : Fin P).val = 2 % P := rfl
      rw [Fin.val_add, h2, Nat.add_mod_mod]
    have hfinm1 : (r - 1 : Fin P).val = (P + r.val - 1) % P := by
      have hsub : (r - 1 : Fin P) + 1 = r := sub_add_cancel r 1
      have hlt : (r - 1 : Fin P).val < P := (r - 1 : Fin P).isLt
      have h1 : ((r - 1 : Fin P) + 1 : Fin P).val = ((r - 1 : Fin P).val + 1) % P := by
        rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < P)]
      rw [hsub] at h1
      by_cases hr_zero : r.val = 0
      · rw [hr_zero] at h1 ⊢
        have : (r - 1 : Fin P).val = P - 1 := by
          by_contra hne
          have hlt' : (r - 1 : Fin P).val + 1 < P := by omega
          rw [Nat.mod_eq_of_lt hlt'] at h1; omega
        rw [this, show P + 0 - 1 = P - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · have : (r - 1 : Fin P).val = r.val - 1 := by
          by_cases hlast : (r - 1 : Fin P).val + 1 = P
          · rw [hlast, Nat.mod_self] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        rw [this, show P + r.val - 1 = P + (r.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
    have hk : 1 ≤ j + P + r.val := by omega
    obtain ⟨w, D', hiso, hconn', harith', hm0, hm1, hb, hf⟩ := h_extract (j + P + r.val) hk false
    simp only [Bool.false_eq_true, ↓reduceIte] at hm0 hm1 hb hf
    have hc_0 : altCartan q₀ (j + P + r.val) = 1 := by have := hf_val r; omega
    have hc_1 : altCartan q₀ (j + P + r.val + 1) = 2 := by
      have hnext : altCartan q₀ (j + P + r.val + 1) = altCartan q₀ (j + (r + 1 : Fin P).val) := by
        rw [hfin1, hper_cartan, show j + P + r.val + 1 = j + (P + (r.val + 1)) by omega,
          ← hper_cartan, Nat.add_mod_left, hper_cartan]
      dsimp only [f] at hr1; omega
    have hc_m1 : (altCartan q₀ (j + P + r.val - 1) : ℤ) = f (r - 1) := by
      dsimp only [f]; rw [hfinm1, hper_cartan]
      have : j + P + r.val - 1 = j + (P + r.val - 1) := by omega
      rw [this]
    have hc_2 : (altCartan q₀ (j + P + r.val + 2) : ℤ) = f (r + 2) := by
      dsimp only [f]; rw [hfin2, hper_cartan]
      have : j + P + r.val + 2 = j + (P + (r.val + 2)) := by omega
      rw [this, ← hper_cartan, Nat.add_mod_left, hper_cartan]
    by_contra hbad
    apply hno
    refine ⟨w, D', hiso, hconn', harith', Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)⟩
    rcases not_and_or.mp hbad with hle5 | hle3
    · left; omega
    · right; omega
  have h2b : ∀ r : Fin P, f r = 2 → f (r + 1) = 1 → 4 ≤ f (r - 1) ∧ 6 ≤ f (r + 2) := by
    intro r hr0 hr1
    have hfin1 : (r + 1 : Fin P).val = (r.val + 1) % P := by
      rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < P)]
    have hfin2 : (r + 2 : Fin P).val = (r.val + 2) % P := by
      have h2 : (2 : Fin P).val = 2 % P := rfl
      rw [Fin.val_add, h2, Nat.add_mod_mod]
    have hfinm1 : (r - 1 : Fin P).val = (P + r.val - 1) % P := by
      have hsub : (r - 1 : Fin P) + 1 = r := sub_add_cancel r 1
      have hlt : (r - 1 : Fin P).val < P := (r - 1 : Fin P).isLt
      have h1 : ((r - 1 : Fin P) + 1 : Fin P).val = ((r - 1 : Fin P).val + 1) % P := by
        rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < P)]
      rw [hsub] at h1
      by_cases hr_zero : r.val = 0
      · rw [hr_zero] at h1 ⊢
        have : (r - 1 : Fin P).val = P - 1 := by
          by_contra hne
          have hlt' : (r - 1 : Fin P).val + 1 < P := by omega
          rw [Nat.mod_eq_of_lt hlt'] at h1; omega
        rw [this, show P + 0 - 1 = P - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · have : (r - 1 : Fin P).val = r.val - 1 := by
          by_cases hlast : (r - 1 : Fin P).val + 1 = P
          · rw [hlast, Nat.mod_self] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        rw [this, show P + r.val - 1 = P + (r.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
    have hk : 1 ≤ j + P + r.val := by omega
    obtain ⟨w, D', hiso, hconn', harith', hm0, hm1, hb, hf⟩ := h_extract (j + P + r.val) hk true
    simp only [↓reduceIte] at hm0 hm1 hb hf
    have hc_0 : altCartan q₀ (j + P + r.val) = 2 := by have := hf_val r; omega
    have hc_1 : altCartan q₀ (j + P + r.val + 1) = 1 := by
      have hnext : altCartan q₀ (j + P + r.val + 1) = altCartan q₀ (j + (r + 1 : Fin P).val) := by
        rw [hfin1, hper_cartan, show j + P + r.val + 1 = j + (P + (r.val + 1)) by omega,
          ← hper_cartan, Nat.add_mod_left, hper_cartan]
      dsimp only [f] at hr1; omega
    have hc_m1 : (altCartan q₀ (j + P + r.val - 1) : ℤ) = f (r - 1) := by
      dsimp only [f]; rw [hfinm1, hper_cartan]
      have : j + P + r.val - 1 = j + (P + r.val - 1) := by omega
      rw [this]
    have hc_2 : (altCartan q₀ (j + P + r.val + 2) : ℤ) = f (r + 2) := by
      dsimp only [f]; rw [hfin2, hper_cartan]
      have : j + P + r.val + 2 = j + (P + (r.val + 2)) := by omega
      rw [this, ← hper_cartan, Nat.add_mod_left, hper_cartan]
    by_contra hbad
    apply hno
    refine ⟨w, D', hiso, hconn', harith', Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)⟩
    rcases not_and_or.mp hbad with hle3 | hle5
    · right; omega
    · left; omega
  have h3 : ∀ r : Fin P, f (r - 1) = 1 → f r = 3 → f (r + 1) = 1 →
      6 ≤ f (r - 2) ∧ 6 ≤ f (r + 2) := by
    intro r hrm1 hr0 hrp1
    have hfin_add : ∀ (x : Fin P) (d : ℕ),
        altCartan q₀ (j + P + x.val + d) = altCartan q₀ (j + (x + Fin.ofNat P d).val) := by
      intro x d
      have hval : (x + Fin.ofNat P d).val = (x.val + d) % P := by
        rw [Fin.val_add]; change (x.val + d % P) % P = (x.val + d) % P; rw [Nat.add_mod_mod]
      rw [hval, hper_cartan, show j + P + x.val + d = j + (P + (x.val + d)) by omega,
        ← hper_cartan, Nat.add_mod_left, hper_cartan]
    have hfin_sub1 : ∀ x : Fin P,
        altCartan q₀ (j + P + x.val - 1) = altCartan q₀ (j + (x - 1 : Fin P).val) := by
      intro x
      have hlt : (x - 1 : Fin P).val < P := (x - 1 : Fin P).isLt
      have hsub : (x - 1 : Fin P) + 1 = x := sub_add_cancel x 1
      have h1 : ((x - 1 : Fin P) + 1 : Fin P).val = ((x - 1 : Fin P).val + 1) % P := by
        rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < P)]
      rw [hsub] at h1
      have hm1 : (x - 1 : Fin P).val = (P + x.val - 1) % P := by
        by_cases hx0 : x.val = 0
        · rw [hx0] at h1 ⊢
          have : (x - 1 : Fin P).val = P - 1 := by
            by_contra hne
            rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          rw [this, show P + 0 - 1 = P - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · have : (x - 1 : Fin P).val = x.val - 1 := by
            by_cases hlast : (x - 1 : Fin P).val + 1 = P
            · rw [hlast, Nat.mod_self] at h1; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          rw [this, show P + x.val - 1 = P + (x.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hper_cartan, show j + P + x.val - 1 = j + (P + x.val - 1) by omega]
    constructor
    · by_contra hle5
      have hk : 1 ≤ j + P + (r - 1 : Fin P).val := by omega
      obtain ⟨w, D', hiso, hconn', harith', hm0, hm1, hb, hf⟩ :=
        h_extract (j + P + (r - 1 : Fin P).val) hk false
      simp only [Bool.false_eq_true, ↓reduceIte] at hm0 hm1 hb hf
      have hc0 : (altCartan q₀ (j + P + (r - 1 : Fin P).val) : ℤ) = f (r - 1) :=
        (hf_val (r - 1)).symm
      have hc1 : (altCartan q₀ (j + P + (r - 1 : Fin P).val + 1) : ℤ) = f r := by
        have h := hfin_add (r - 1) 1
        have hof1 : Fin.ofNat P 1 = 1 := rfl
        rw [hof1, sub_add_cancel] at h
        dsimp only [f]; omega
      have hcb : (altCartan q₀ (j + P + (r - 1 : Fin P).val - 1) : ℤ) = f (r - 2) := by
        have h := hfin_sub1 (r - 1)
        rw [fin_sub_one_sub_one] at h
        dsimp only [f]; omega
      have hcf : (altCartan q₀ (j + P + (r - 1 : Fin P).val + 2) : ℤ) = f (r + 1) := by
        have h := hfin_add (r - 1) 2
        have hof2 : Fin.ofNat P 2 = 2 := rfl
        rw [hof2, fin_sub_one_add_two] at h
        dsimp only [f]; omega
      exact hno ⟨w, D', hiso, hconn', harith',
        Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)⟩
    · by_contra hle5
      have hk : 1 ≤ j + P + r.val := by omega
      obtain ⟨w, D', hiso, hconn', harith', hm0, hm1, hb, hf⟩ :=
        h_extract (j + P + r.val) hk true
      simp only [↓reduceIte] at hm0 hm1 hb hf
      have hc0 : (altCartan q₀ (j + P + r.val) : ℤ) = f r := (hf_val r).symm
      have hc1 : (altCartan q₀ (j + P + r.val + 1) : ℤ) = f (r + 1) := by
        have h := hfin_add r 1
        have hof1 : Fin.ofNat P 1 = 1 := rfl
        rw [hof1] at h
        dsimp only [f]; omega
      have hcb : (altCartan q₀ (j + P + r.val - 1) : ℤ) = f (r - 1) := by
        have h := hfin_sub1 r
        dsimp only [f]; omega
      have hcf : (altCartan q₀ (j + P + r.val + 2) : ℤ) = f (r + 2) := by
        have h := hfin_add r 2
        have hof2 : Fin.ofNat P 2 = 2 := rfl
        rw [hof2] at h
        dsimp only [f]; omega
      exact hno ⟨w, D', hiso, hconn', harith',
        Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)⟩
  exact sl2_two_round_contraction hPge3 f (hprod_eq inferInstance)
    (fun r ↦ Nat.cast_le.mpr (hge1 (j + r.val))) h1 h2a h2b h3

end AlternatingPeriodicity

end PaperLib.NicholsAlgebra
