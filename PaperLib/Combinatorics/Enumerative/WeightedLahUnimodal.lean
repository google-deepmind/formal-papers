/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.WeightedLah

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Symmetry and Unimodality of Weighted Lah Numbers

This module develops symmetric unimodal polynomials `Polynomial.IsSymmUnimodal` over `ℕ[X]`,
proves that symmetric unimodality is preserved under polynomial multiplication via centered block
decompositions, and applies the blockwise rotation factorization `Nat.weightPoly_eq_sum` to show
that $\ell \mapsto W(\ell, n, m)$ is symmetric and unimodal on $[0, n - m]$.

## Main declarations

- `Polynomial.IsSymmUnimodal`, `Polynomial.IsSymmUnimodal.mul`: predicate for symmetric unimodal
  polynomials of a given degree bound and closure under polynomial multiplication.
- `Nat.isSymmUnimodal_weightPoly`, `Nat.weightedLah_symm`, `Nat.weightedLah_zero_le`,
  `Nat.weightedLah_one_le`: symmetry and unimodality inequalities for weighted Lah numbers.

## References

* Neil J. Y. Fan, Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, arXiv:2110.11549
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Polynomial

namespace Polynomial

section SymmUnimodal

/-- A polynomial `p : Polynomial ℕ` is symmetric and unimodal of degree bound `d` if
`p.coeff k = p.coeff (d - k)` for all `k ≤ d`, `p.coeff k = 0` for `d < k`, and
`p.coeff i ≤ p.coeff j` whenever `i ≤ j ≤ d / 2`. -/
def IsSymmUnimodal (d : ℕ) (p : Polynomial ℕ) : Prop :=
  (∀ k ≤ d, p.coeff k = p.coeff (d - k)) ∧
  (∀ k, d < k → p.coeff k = 0) ∧
  (∀ i j, i ≤ j → j ≤ d / 2 → p.coeff i ≤ p.coeff j)

/-- Unfolded definition of `Polynomial.IsSymmUnimodal`. -/
lemma isSymmUnimodal_def (d : ℕ) (p : Polynomial ℕ) :
    p.IsSymmUnimodal d =
      ((∀ k ≤ d, p.coeff k = p.coeff (d - k)) ∧
      (∀ k, d < k → p.coeff k = 0) ∧
      (∀ i j, i ≤ j → j ≤ d / 2 → p.coeff i ≤ p.coeff j)) := rfl

@[simp, grind =] lemma isSymmUnimodal_iff {d : ℕ} {p : Polynomial ℕ} :
    p.IsSymmUnimodal d ↔
      (∀ k ≤ d, p.coeff k = p.coeff (d - k)) ∧
      (∀ k, d < k → p.coeff k = 0) ∧
      (∀ i j, i ≤ j → j ≤ d / 2 → p.coeff i ≤ p.coeff j) := Iff.rfl

/-- Symmetry of coefficients below the degree bound `d`. -/
lemma IsSymmUnimodal.coeff_sub {d : ℕ} {p : Polynomial ℕ} (hp : p.IsSymmUnimodal d)
    {k : ℕ} (hk : k ≤ d) : p.coeff k = p.coeff (d - k) :=
  hp.1 k hk

/-- Coefficients strictly above the degree bound `d` vanish. -/
lemma IsSymmUnimodal.coeff_eq_zero {d : ℕ} {p : Polynomial ℕ} (hp : p.IsSymmUnimodal d)
    {k : ℕ} (hk : d < k) : p.coeff k = 0 :=
  hp.2.1 k hk

/-- Monotonicity of coefficients on `[0, d / 2]`. -/
lemma IsSymmUnimodal.coeff_le_of_le {d : ℕ} {p : Polynomial ℕ} (hp : p.IsSymmUnimodal d)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d / 2) : p.coeff i ≤ p.coeff j :=
  hp.2.2 i j hij hj

/-- Symmetric unimodal inequality relative to the degree bound `d`: `p.coeff i ≤ p.coeff j`
whenever `i ≤ j` and `i + j ≤ d`. -/
lemma IsSymmUnimodal.coeff_le_of_add_le {d : ℕ} {p : Polynomial ℕ} (hp : p.IsSymmUnimodal d)
    {i j : ℕ} (hij : i ≤ j) (hsum : i + j ≤ d) : p.coeff i ≤ p.coeff j := by
  by_cases hj : j ≤ d / 2
  · exact hp.coeff_le_of_le hij hj
  · rw [hp.coeff_sub (by omega : j ≤ d)]
    exact hp.coeff_le_of_le (by omega) (by omega)

/-- The zero polynomial is symmetric and unimodal of any degree bound `d`. -/
lemma isSymmUnimodal_zero (d : ℕ) : (0 : Polynomial ℕ).IsSymmUnimodal d :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ le_rfl⟩

/-- The unit polynomial `1` is symmetric and unimodal of degree bound `0`. -/
lemma isSymmUnimodal_one : (1 : Polynomial ℕ).IsSymmUnimodal 0 := by
  refine ⟨fun k hk ↦ by rw [Nat.le_zero.mp hk], fun k hk ↦ ?_, fun i j _ hj ↦ ?_⟩
  · simp [coeff_one, show k ≠ 0 by omega]
  · have hi : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi; subst hj0; rfl

/-- Closure of `Polynomial.IsSymmUnimodal d` under addition. -/
theorem IsSymmUnimodal.add {d : ℕ} {p q : Polynomial ℕ} (hp : p.IsSymmUnimodal d)
    (hq : q.IsSymmUnimodal d) : (p + q).IsSymmUnimodal d := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun i j hij hj ↦ ?_⟩
  · simp [hp.coeff_sub hk, hq.coeff_sub hk]
  · simp [hp.coeff_eq_zero hk, hq.coeff_eq_zero hk]
  · simp only [coeff_add]
    exact Nat.add_le_add (hp.coeff_le_of_le hij hj) (hq.coeff_le_of_le hij hj)

/-- Closure of `Polynomial.IsSymmUnimodal d` under multiplication by constants `C c`. -/
theorem IsSymmUnimodal.C_mul {d : ℕ} (c : ℕ) {p : Polynomial ℕ} (hp : p.IsSymmUnimodal d) :
    (C c * p).IsSymmUnimodal d := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun i j hij hj ↦ ?_⟩
  · simp [hp.coeff_sub hk]
  · simp [hp.coeff_eq_zero hk]
  · simp only [coeff_C_mul]
    exact Nat.mul_le_mul_left c (hp.coeff_le_of_le hij hj)

/-- Closure of `Polynomial.IsSymmUnimodal d` under finite sums. -/
lemma isSymmUnimodal_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial ℕ)
    (hf : ∀ x ∈ s, (f x).IsSymmUnimodal d) : (∑ x ∈ s, f x).IsSymmUnimodal d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isSymmUnimodal_zero d
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma isSymmUnimodal_X_pow_mul {a d : ℕ} {p : Polynomial ℕ} (hp : p.IsSymmUnimodal d) :
    (X ^ a * p).IsSymmUnimodal (d + 2 * a) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun i j hij hj ↦ ?_⟩
  · simp only [mul_comm (X ^ a), coeff_mul_X_pow']
    by_cases hka : a ≤ k
    · by_cases hkda : k ≤ d + a
      · have hda : a ≤ d + 2 * a - k := by omega
        simp only [hka, ↓reduceIte, hda]
        rw [hp.coeff_sub (by omega : k - a ≤ d)]
        congr 1; omega
      · have hgt : d < k - a := by omega
        have hlt : ¬ (a ≤ d + 2 * a - k) := by omega
        simp only [hka, ↓reduceIte, hlt, hp.coeff_eq_zero hgt]
    · have hda : a ≤ d + 2 * a - k := by omega
      have hgt : d < d + 2 * a - k - a := by omega
      simp only [hka, ↓reduceIte, hda, hp.coeff_eq_zero hgt]
  · simp only [mul_comm (X ^ a), coeff_mul_X_pow']
    split_ifs with h
    · exact hp.coeff_eq_zero (by omega)
    · rfl
  · simp only [mul_comm (X ^ a), coeff_mul_X_pow']
    split_ifs with hi hj'
    · exact hp.coeff_le_of_le (by omega) (by omega)
    · exfalso; omega
    · exact Nat.zero_le _
    · exact le_rfl

private noncomputable def geomBlock (u : ℕ) : Polynomial ℕ :=
  ∑ j ∈ Finset.range (u + 1), (X : Polynomial ℕ) ^ j

private lemma coeff_geomBlock (u k : ℕ) :
    (geomBlock u).coeff k = if k ≤ u then 1 else 0 := by
  simp only [geomBlock, finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · rfl

private lemma coeff_geomBlock_mul (u v r : ℕ) :
    (geomBlock u * geomBlock v).coeff r =
      if r ≤ u + v then min r u + 1 - (r - v) else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (geomBlock u).coeff i * (geomBlock v).coeff j) r]
  have hfilter :
      (∑ i ∈ Finset.range (r + 1), (geomBlock u).coeff i * (geomBlock v).coeff (r - i)) =
        ((Finset.range (r + 1)).filter fun i ↦ i ≤ u ∧ r - i ≤ v).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_geomBlock, coeff_geomBlock]
    split_ifs <;> simp_all
  rw [hfilter]
  split_ifs with hr
  · have hset :
        (Finset.range (r + 1)).filter (fun i ↦ i ≤ u ∧ r - i ≤ v) =
          Finset.Icc (r - v) (min r u) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hset, Nat.card_Icc]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    omega

private lemma isSymmUnimodal_geomBlock_mul (u v : ℕ) :
    (geomBlock u * geomBlock v).IsSymmUnimodal (u + v) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun i j hij hj ↦ ?_⟩
  · simp only [coeff_geomBlock_mul, hk, ↓reduceIte, show u + v - k ≤ u + v by omega]
    omega
  · simp [coeff_geomBlock_mul, show ¬ (k ≤ u + v) by omega]
  · have hi_le : i ≤ u + v := by omega
    have hj_le : j ≤ u + v := by omega
    simp only [coeff_geomBlock_mul, hi_le, hj_le, ↓reduceIte]
    omega

private lemma symmUnimodal_decomp {d : ℕ} {p : Polynomial ℕ} (hp : p.IsSymmUnimodal d) :
    let c : ℕ → ℕ := fun a ↦ if a = 0 then p.coeff 0 else p.coeff a - p.coeff (a - 1)
    p = ∑ a ∈ Finset.range (d / 2 + 1), C (c a) * (X ^ a * geomBlock (d - 2 * a)) := by
  intro c
  have hsum_c : ∀ k ≤ d / 2, ∑ a ∈ Finset.range (k + 1), c a = p.coeff k := by
    intro k hk
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hle := hp.coeff_le_of_le (Nat.le_add_right k 1) hk
      omega
  ext k
  rw [finsetSum_coeff]
  have hterm : ∀ a ∈ Finset.range (d / 2 + 1),
      (C (c a) * (X ^ a * geomBlock (d - 2 * a))).coeff k =
        if a ≤ k ∧ k ≤ d - a then c a else 0 := fun a ha ↦ by
    have ha' : a ≤ d / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [coeff_C_mul, mul_comm (X ^ a), coeff_mul_X_pow', coeff_geomBlock]
    by_cases h1 : a ≤ k <;> by_cases h2 : k ≤ d - a
    · have h3 : k - a ≤ d - 2 * a := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (k - a ≤ d - 2 * a) := by omega
      simp [h1, h2, h3]
    · simp [h1]
    · simp [h1]
  rw [Finset.sum_congr rfl hterm]
  rcases le_or_gt k d with hkd | hkd
  · by_cases hk2 : k ≤ d / 2
    · have hfil : ∑ a ∈ Finset.range (d / 2 + 1), (if a ≤ k ∧ k ≤ d - a then c a else 0) =
          ∑ a ∈ Finset.range (k + 1), c a := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ d / 2 + 1))]
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hka : k ≤ d - a := by omega
          simp [hak, hka]
        · intro a ha hnot
          rw [Finset.mem_range] at ha hnot
          have : ¬ (a ≤ k ∧ k ≤ d - a) := by omega
          simp [this]
      rw [hfil, hsum_c k hk2]
    · have hk' : d - k ≤ d / 2 := by omega
      have hfil : ∑ a ∈ Finset.range (d / 2 + 1), (if a ≤ k ∧ k ≤ d - a then c a else 0) =
          ∑ a ∈ Finset.range (d - k + 1), c a := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : d - k + 1 ≤ d / 2 + 1))]
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hadk : a ≤ d - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hak : a ≤ k := by omega
          have hka : k ≤ d - a := by omega
          simp [hak, hka]
        · intro a ha hnot
          rw [Finset.mem_range] at ha hnot
          have : ¬ (a ≤ k ∧ k ≤ d - a) := by omega
          simp [this]
      rw [hfil, hsum_c (d - k) hk', hp.coeff_sub hkd]
  · rw [hp.coeff_eq_zero hkd]
    symm
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have : ¬ (a ≤ k ∧ k ≤ d - a) := by omega
    simp [this]

/-- Closure of `Polynomial.IsSymmUnimodal` under polynomial multiplication: if `p` and `q` are
symmetric and unimodal of degree bounds `d₁` and `d₂`, then `p * q` is symmetric and unimodal
of degree bound `d₁ + d₂`. -/
theorem IsSymmUnimodal.mul {d₁ d₂ : ℕ} {p q : Polynomial ℕ} (hp : p.IsSymmUnimodal d₁)
    (hq : q.IsSymmUnimodal d₂) : (p * q).IsSymmUnimodal (d₁ + d₂) := by
  let c₁ : ℕ → ℕ := fun a ↦ if a = 0 then p.coeff 0 else p.coeff a - p.coeff (a - 1)
  let c₂ : ℕ → ℕ := fun b ↦ if b = 0 then q.coeff 0 else q.coeff b - q.coeff (b - 1)
  have hdec₁ : p = ∑ a ∈ Finset.range (d₁ / 2 + 1), C (c₁ a) * (X ^ a * geomBlock (d₁ - 2 * a)) :=
    symmUnimodal_decomp hp
  have hdec₂ : q = ∑ b ∈ Finset.range (d₂ / 2 + 1), C (c₂ b) * (X ^ b * geomBlock (d₂ - 2 * b)) :=
    symmUnimodal_decomp hq
  rw [hdec₁, hdec₂, Finset.sum_mul]
  refine isSymmUnimodal_sum _ (d₁ + d₂) _ fun a ha ↦ ?_
  rw [Finset.mul_sum]
  refine isSymmUnimodal_sum _ (d₁ + d₂) _ fun b hb ↦ ?_
  have ha' : a ≤ d₁ / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ d₂ / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hdeg : (d₁ - 2 * a) + (d₂ - 2 * b) + 2 * (a + b) = d₁ + d₂ := by omega
  have halg :
      C (c₁ a) * (X ^ a * geomBlock (d₁ - 2 * a)) * (C (c₂ b) * (X ^ b * geomBlock (d₂ - 2 * b))) =
        C (c₁ a * c₂ b) * (X ^ (a + b) * (geomBlock (d₁ - 2 * a) * geomBlock (d₂ - 2 * b))) := by
    rw [Polynomial.C_mul, pow_add]; ring
  rw [halg, ← hdeg]
  exact ((isSymmUnimodal_X_pow_mul (isSymmUnimodal_geomBlock_mul _ _)).C_mul _)

/-- Non-vacuity and non-tautology witnesses for `Polynomial.IsSymmUnimodal`. -/
theorem exists_isSymmUnimodal_and_not :
    (∃ p : Polynomial ℕ, p.IsSymmUnimodal 2 ∧ p.coeff 1 = 2) ∧
    (∃ p : Polynomial ℕ, (∀ k, 2 < k → p.coeff k = 0) ∧ ¬ p.IsSymmUnimodal 2) := by
  refine ⟨⟨(X + 1) ^ 2, ?_, ?_⟩, ⟨1 + X ^ 2, fun k hk ↦ ?_, fun h ↦ ?_⟩⟩
  · have hX1 : (X + 1 : Polynomial ℕ).IsSymmUnimodal 1 := by
      have hg : (X + 1 : Polynomial ℕ) = geomBlock 1 * geomBlock 0 := by
        simp [geomBlock, Finset.sum_range_succ, add_comm]
      rw [hg]
      exact isSymmUnimodal_geomBlock_mul 1 0
    rw [pow_two]
    exact hX1.mul hX1
  · have hsq : ((X + 1 : Polynomial ℕ) ^ 2) = X ^ 2 + C 2 * X + 1 := by
      simp [pow_two]; ring
    simp only [hsq, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_one]
    norm_num
  · simp [coeff_one, coeff_X_pow, show k ≠ 0 by omega, show k ≠ 2 by omega]
  · have hle := h.coeff_le_of_le (show (0 : ℕ) ≤ 1 by omega) (by decide)
    simp only [coeff_add, coeff_one, coeff_X_pow] at hle
    norm_num at hle

end SymmUnimodal

end Polynomial

namespace Nat

section WeightedLahUnimodal

private lemma isSymmUnimodal_geomBlock_sum (u : ℕ) :
    (∑ j ∈ Finset.range (u + 1), (X : Polynomial ℕ) ^ j).IsSymmUnimodal u := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun i j hij hj ↦ ?_⟩
  · simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> omega
  · simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> omega
  · simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> omega

/-- For any finite linearly ordered type `α` and `m ≤ Fintype.card α`, the generating polynomial
`weightPoly α m` is symmetric and unimodal of degree bound `Fintype.card α - m`. -/
theorem isSymmUnimodal_weightPoly (α : Type*) [Fintype α] [LinearOrder α] {m : ℕ}
    (hm : m ≤ Fintype.card α) :
    (weightPoly α m).IsSymmUnimodal (Fintype.card α - m) := by
  classical
  rw [weightPoly_eq_sum]
  refine Polynomial.isSymmUnimodal_sum _ _ _ fun P hP ↦ ?_
  obtain ⟨hcard, hnd, _, _, _⟩ := mem_weightedLahSetOn_iff.mp hP
  have hsum_len := weightedLahOn_sum_length hP
  have hprod : ∀ S : Finset (List α), (∀ L ∈ S, 1 ≤ L.length) →
      (∏ L ∈ S, ∑ j ∈ Finset.range L.length, (X : Polynomial ℕ) ^ j).IsSymmUnimodal
        (∑ L ∈ S, (L.length - 1)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa using Polynomial.isSymmUnimodal_one
    | @insert L S hLS ih =>
      rw [Finset.prod_insert hLS, Finset.sum_insert hLS]
      have hL1 : 1 ≤ L.length := hS L (Finset.mem_insert_self L S)
      have hL_uni : (∑ j ∈ Finset.range L.length, (X : Polynomial ℕ) ^ j).IsSymmUnimodal
          (L.length - 1) := by
        simpa [Nat.sub_add_cancel hL1] using isSymmUnimodal_geomBlock_sum (L.length - 1)
      exact hL_uni.mul (ih fun L' hL' ↦ hS L' (Finset.mem_insert_of_mem hL'))
  have hdeg : ∑ L ∈ P, (L.length - 1) = Fintype.card α - m := by
    have hadd : ∑ L ∈ P, (L.length - 1) + P.card = ∑ L ∈ P, L.length := by
      rw [show P.card = ∑ _L ∈ P, 1 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      have hpos : 1 ≤ L.length := List.length_pos_iff.mpr (hnd L hL).1
      omega
    omega
  rw [← hdeg]
  exact hprod P fun L hL ↦ List.length_pos_iff.mpr (hnd L hL).1

/-- Symmetry of weighted Lah numbers: $W(\ell, n, m) = W(n - m - \ell, n, m)$ whenever
$m \le n$ and $\ell \le n - m$. -/
theorem weightedLah_symm {l n m : ℕ} (hmn : m ≤ n) (hl : l ≤ n - m) :
    weightedLah l n m = weightedLah (n - m - l) n m := by
  have hsym := (isSymmUnimodal_weightPoly (Fin n) (by simpa using hmn)).coeff_sub
    (by simpa using hl)
  simpa [weightedLah_def] using hsym

/-- Unimodality lower bound at weight `0`: $W(0, n, m) \le W(\ell, n, m)$ whenever $m \le n$ and
$\ell \le n - m$. -/
theorem weightedLah_zero_le {l n m : ℕ} (hmn : m ≤ n) (hl : l ≤ n - m) :
    weightedLah 0 n m ≤ weightedLah l n m := by
  have hle := (isSymmUnimodal_weightPoly (Fin n) (by simpa using hmn)).coeff_le_of_add_le
    (Nat.zero_le l) (by simpa using hl)
  simpa [weightedLah_def] using hle

/-- Unimodality lower bound at weight `1`: $W(1, n, m) \le W(\ell, n, m)$ whenever $m \le n$ and
$1 \le \ell \le n - m - 1$. -/
theorem weightedLah_one_le {l n m : ℕ} (hmn : m ≤ n) (hl1 : 1 ≤ l) (hl2 : l ≤ n - m - 1) :
    weightedLah 1 n m ≤ weightedLah l n m := by
  have hle := (isSymmUnimodal_weightPoly (Fin n) (by simpa using hmn)).coeff_le_of_add_le
    hl1 (by simpa using (by omega : 1 + l ≤ n - m))
  simpa [weightedLah_def] using hle

end WeightedLahUnimodal

end Nat
