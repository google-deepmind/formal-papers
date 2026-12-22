module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.SatCert

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sign Vectors and Rational Affine Motzkin Certificates

This module defines base-3 sign-vector encodings (`signCode`, `matchesSignCode`) for finite affine
hyperplane arrangements in `ℝ^n` and proves soundness and completeness of finite rational Motzkin
infeasibility certificates (`IsAffineMotzkinWitness`).

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib

/-! ### 4. Sign Vectors and Affine Motzkin Certificates -/

section AffineMotzkin

/-- Base-3 sign digit of `code` at hyperplane index `j` (`0` = `< 0`, `1` = `= 0`, `2` = `> 0`). -/
def signCode (code j : ℕ) : ℕ :=
  (code / 3 ^ j) % 3

theorem signCode_def (code j : ℕ) : signCode code j = (code / 3 ^ j) % 3 := by rfl

theorem signCode_lt_three (code j : ℕ) : signCode code j < 3 :=
  Nat.mod_lt _ (by omega)

@[simp]
theorem signCode_zero (j : ℕ) : signCode 0 j = 0 := by
  simp [signCode]

/-- A shift vector `s : Fin n → ℝ` realizes sign vector `code` on affine hyperplanes `H`. -/
def matchesSignCode (n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (code : ℕ)
    (s : Fin n → ℝ) : Prop :=
  ∀ j : Fin H.length,
    (signCode code j.val = 0 → affineEval n (H.get j) s < 0) ∧
    (signCode code j.val = 1 → affineEval n (H.get j) s = 0) ∧
    (signCode code j.val = 2 → 0 < affineEval n (H.get j) s)

theorem matchesSignCode_def (n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (code : ℕ) (s : Fin n → ℝ) :
    matchesSignCode n H code s ↔
      ∀ j : Fin H.length,
        (signCode code j.val = 0 → affineEval n (H.get j) s < 0) ∧
        (signCode code j.val = 1 → affineEval n (H.get j) s = 0) ∧
        (signCode code j.val = 2 → 0 < affineEval n (H.get j) s) := by rfl

theorem exists_signCode_matches (n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (s : Fin n → ℝ) :
    ∃ code : ℕ, code < 3 ^ H.length ∧ matchesSignCode n H code s := by
  let digit : ℕ → ℕ := fun j ↦
    if h : j < H.length then
      if affineEval n (H.get ⟨j, h⟩) s < 0 then 0
      else if affineEval n (H.get ⟨j, h⟩) s = 0 then 1
      else 2
    else 0
  have hdig_lt : ∀ j, digit j < 3 := by
    intro j; simp only [digit]; split_ifs <;> omega
  let code : ℕ := ∑ j : Fin H.length, digit j.val * 3 ^ j.val
  have hbase : ∀ (m : ℕ) (d : ℕ → ℕ), (∀ j, d j < 3) →
      (∑ j : Fin m, d j.val * 3 ^ j.val) < 3 ^ m ∧
      ∀ j : Fin m, ((∑ r : Fin m, d r.val * 3 ^ r.val) / 3 ^ j.val) % 3 = d j.val := by
    intro m d hd
    induction m with
    | zero => exact ⟨by simp, fun j ↦ Fin.elim0 j⟩
    | succ m ih =>
      obtain ⟨hlt, hmod⟩ := ih
      have hsplit : ∑ j : Fin (m + 1), d j.val * 3 ^ j.val =
          (∑ j : Fin m, d j.val * 3 ^ j.val) + d m * 3 ^ m := Fin.sum_univ_castSucc _
      refine ⟨?_, ?_⟩
      · rw [hsplit, pow_succ]
        have hdm : d m ≤ 2 := by have := hd m; omega
        have hmul : d m * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ hdm
        omega
      · intro j
        rw [hsplit]
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.val_last]
          rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
            Nat.mod_eq_of_lt (hd m)]
        | cast j' =>
          simp only [Fin.val_castSucc]
          have hpow : 3 ^ m = 3 ^ j'.val * (3 * 3 ^ (m - 1 - j'.val)) := by
            rw [← pow_succ', ← pow_add]
            congr 1; omega
          rw [hpow, ← mul_assoc, mul_comm (d m), mul_assoc,
            Nat.add_mul_div_left _ _ (by positivity)]
          rw [show d m * (3 * 3 ^ (m - 1 - j'.val)) = 3 * (d m * 3 ^ (m - 1 - j'.val)) by ring,
            Nat.add_mul_mod_self_left]
          exact hmod j'
  obtain ⟨hlt, hmod⟩ := hbase H.length digit hdig_lt
  refine ⟨code, hlt, fun j ↦ ?_⟩
  have hsc : signCode code j.val = digit j.val := hmod j
  dsimp only [digit] at hsc
  simp only [j.isLt, ↓reduceDIte] at hsc
  rw [show (⟨j.val, j.isLt⟩ : Fin H.length) = j from Fin.eta j j.isLt] at hsc
  split_ifs at hsc with hlt0 heq0
  · exact ⟨fun _ ↦ hlt0, fun h ↦ by omega, fun h ↦ by omega⟩
  · exact ⟨fun h ↦ by omega, fun _ ↦ heq0, fun h ↦ by omega⟩
  · have hgt0 : 0 < affineEval n (H.get j) s := by
      rcases lt_trichotomy (affineEval n (H.get j) s) 0 with h | h | h
      · exact (hlt0 h).elim
      · exact (heq0 h).elim
      · exact h
    exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ hgt0⟩

/-- Rational affine Motzkin witness certifying that no `s : Fin n → ℝ` realizes sign vector
on affine hyperplanes `H`. -/
def IsAffineMotzkinWitness (n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (code : ℕ)
    (u y : List ℚ) (y0 : ℚ) : Prop :=
  0 ≤ y0 ∧
  (∀ j : Fin H.length, signCode code j.val ≠ 1 → u.getD j.val 0 = 0) ∧
  (∀ j : Fin H.length,
    0 ≤ y.getD j.val 0 ∧ (signCode code j.val = 1 → y.getD j.val 0 = 0)) ∧
  (0 < y0 ∨ ∃ j : Fin H.length, 0 < y.getD j.val 0) ∧
  (∀ i : Fin n,
    (∑ j : Fin H.length,
      (u.getD j.val 0 * ((H.get j).1 i : ℚ) +
        y.getD j.val 0 *
          (if signCode code j.val = 0 then -((H.get j).1 i : ℚ)
            else ((H.get j).1 i : ℚ)))) = 0) ∧
  (∑ j : Fin H.length,
    (u.getD j.val 0 * ((H.get j).2 : ℚ) +
      y.getD j.val 0 *
        (if signCode code j.val = 0 then -((H.get j).2 : ℚ) else ((H.get j).2 : ℚ)))) + y0 = 0

theorem isAffineMotzkinWitness_def (n : ℕ) (H : List ((Fin n → ℤ) × ℤ)) (code : ℕ)
    (u y : List ℚ) (y0 : ℚ) :
    IsAffineMotzkinWitness n H code u y y0 ↔
      0 ≤ y0 ∧
      (∀ j : Fin H.length, signCode code j.val ≠ 1 → u.getD j.val 0 = 0) ∧
      (∀ j : Fin H.length,
        0 ≤ y.getD j.val 0 ∧ (signCode code j.val = 1 → y.getD j.val 0 = 0)) ∧
      (0 < y0 ∨ ∃ j : Fin H.length, 0 < y.getD j.val 0) ∧
      (∀ i : Fin n,
        (∑ j : Fin H.length,
          (u.getD j.val 0 * ((H.get j).1 i : ℚ) +
            y.getD j.val 0 *
              (if signCode code j.val = 0 then -((H.get j).1 i : ℚ)
                else ((H.get j).1 i : ℚ)))) = 0) ∧
      (∑ j : Fin H.length,
        (u.getD j.val 0 * ((H.get j).2 : ℚ) +
          y.getD j.val 0 *
            (if signCode code j.val = 0 then -((H.get j).2 : ℚ) else ((H.get j).2 : ℚ)))) +
          y0 = 0 := by rfl

theorem not_matchesSignCode_of_isAffineMotzkinWitness {n : ℕ}
    {H : List ((Fin n → ℤ) × ℤ)} {code : ℕ} {u y : List ℚ} {y0 : ℚ}
    (hw : IsAffineMotzkinWitness n H code u y y0) :
    ¬ ∃ s : Fin n → ℝ, matchesSignCode n H code s := by
  rintro ⟨s, hs⟩
  obtain ⟨hy0_nn, hu_supp, hy_supp, hpos_ex, hcoef, hconst⟩ := hw
  -- Compute `∑ j, (u_j * eval_j(s) + y_j * ±eval_j(s)) + y0`: it is both `= 0` and `> 0`.
  have hsum_zero :
      (∑ j : Fin H.length,
        ((u.getD j.val 0 : ℝ) * affineEval n (H.get j) s +
          (y.getD j.val 0 : ℝ) *
            (if signCode code j.val = 0 then -affineEval n (H.get j) s
             else affineEval n (H.get j) s))) + (y0 : ℝ) = 0 := by
    have hexpand : ∀ j : Fin H.length,
        (u.getD j.val 0 : ℝ) * affineEval n (H.get j) s +
          (y.getD j.val 0 : ℝ) *
            (if signCode code j.val = 0 then -affineEval n (H.get j) s
             else affineEval n (H.get j) s) =
        ((u.getD j.val 0 : ℝ) * ((H.get j).2 : ℝ) +
          (y.getD j.val 0 : ℝ) *
            (if signCode code j.val = 0 then -((H.get j).2 : ℝ) else ((H.get j).2 : ℝ))) +
        ∑ i : Fin n,
          ((u.getD j.val 0 : ℝ) * ((H.get j).1 i : ℝ) +
            (y.getD j.val 0 : ℝ) *
              (if signCode code j.val = 0 then -((H.get j).1 i : ℝ) else ((H.get j).1 i : ℝ))) *
          s i := by
      intro j
      simp only [affineEval_def]
      split_ifs <;> simp only [neg_add, ← Finset.sum_neg_distrib, mul_add, Finset.mul_sum,
        add_mul, Finset.sum_add_distrib] <;> ring_nf
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h1 : ∑ i : Fin n, ∑ j : Fin H.length,
        ((u.getD j.val 0 : ℝ) * ((H.get j).1 i : ℝ) +
          (y.getD j.val 0 : ℝ) *
            (if signCode code j.val = 0 then -((H.get j).1 i : ℝ) else ((H.get j).1 i : ℝ))) *
        s i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      have hci : (∑ j : Fin H.length,
          ((u.getD j.val 0 : ℝ) * ((H.get j).1 i : ℝ) +
            (y.getD j.val 0 : ℝ) *
              (if signCode code j.val = 0 then -((H.get j).1 i : ℝ)
                else ((H.get j).1 i : ℝ)))) =
          0 := by
        have hq := congr_arg (algebraMap ℚ ℝ) (hcoef i)
        simp only [map_sum, map_add, map_mul, map_zero, eq_ratCast] at hq
        convert hq using 2 with j
        split_ifs <;> push_cast <;> ring
      rw [hci, zero_mul]
    have h2 : (∑ j : Fin H.length,
        ((u.getD j.val 0 : ℝ) * ((H.get j).2 : ℝ) +
          (y.getD j.val 0 : ℝ) *
            (if signCode code j.val = 0 then -((H.get j).2 : ℝ) else ((H.get j).2 : ℝ)))) +
        (y0 : ℝ) = 0 := by
      have hq := congr_arg (algebraMap ℚ ℝ) hconst
      simp only [map_add, map_sum, map_mul, map_zero, eq_ratCast] at hq
      convert hq using 3 with j
      split_ifs <;> push_cast <;> ring
    rw [h1, add_zero, h2]
  have hterm_nn : ∀ j : Fin H.length,
      0 ≤ (u.getD j.val 0 : ℝ) * affineEval n (H.get j) s +
        (y.getD j.val 0 : ℝ) *
          (if signCode code j.val = 0 then -affineEval n (H.get j) s
           else affineEval n (H.get j) s) := by
    intro j
    have hlt3 : signCode code j.val < 3 := Nat.mod_lt _ (by omega)
    have hj := hs j
    have hyj : (0 : ℝ) ≤ y.getD j.val 0 := Rat.cast_nonneg.mpr (hy_supp j).1
    by_cases h0 : signCode code j.val = 0
    · have hu0 : u.getD j.val 0 = 0 := hu_supp j (by omega)
      have hev : affineEval n (H.get j) s < 0 := hj.1 h0
      simp only [hu0, Rat.cast_zero, zero_mul, zero_add, h0, ↓reduceIte]
      exact mul_nonneg hyj (by linarith)
    · by_cases h1 : signCode code j.val = 1
      · have hy0' : y.getD j.val 0 = 0 := (hy_supp j).2 h1
        have hev : affineEval n (H.get j) s = 0 := hj.2.1 h1
        rw [hy0', hev]; simp
      · have h2 : signCode code j.val = 2 := by omega
        have hu0 : u.getD j.val 0 = 0 := hu_supp j (by omega)
        have hev : 0 < affineEval n (H.get j) s := hj.2.2 h2
        simp only [hu0, Rat.cast_zero, zero_mul, zero_add, h0, ↓reduceIte]
        exact mul_nonneg hyj hev.le
  have hsum_pos :
      0 < (∑ j : Fin H.length,
        ((u.getD j.val 0 : ℝ) * affineEval n (H.get j) s +
          (y.getD j.val 0 : ℝ) *
            (if signCode code j.val = 0 then -affineEval n (H.get j) s
             else affineEval n (H.get j) s))) + (y0 : ℝ) := by
    rcases hpos_ex with hy0_pos | ⟨j₀, hj₀_pos⟩
    · have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hterm_nn j
      have h2 : (0 : ℝ) < y0 := Rat.cast_pos.mpr hy0_pos
      linarith
    · have hlt3 : signCode code j₀.val < 3 := Nat.mod_lt _ (by omega)
      have hj₀ := hs j₀
      have hne1 : signCode code j₀.val ≠ 1 := by
        intro h1; have := (hy_supp j₀).2 h1; linarith
      have ht_pos : 0 < (u.getD j₀.val 0 : ℝ) * affineEval n (H.get j₀) s +
          (y.getD j₀.val 0 : ℝ) *
            (if signCode code j₀.val = 0 then -affineEval n (H.get j₀) s
             else affineEval n (H.get j₀) s) := by
        have hyj : (0 : ℝ) < y.getD j₀.val 0 := Rat.cast_pos.mpr hj₀_pos
        have hu0 : u.getD j₀.val 0 = 0 := hu_supp j₀ hne1
        by_cases h0 : signCode code j₀.val = 0
        · have hev : affineEval n (H.get j₀) s < 0 := hj₀.1 h0
          simp only [hu0, Rat.cast_zero, zero_mul, zero_add, h0, ↓reduceIte]
          exact mul_pos hyj (by linarith)
        · have h2 : signCode code j₀.val = 2 := by omega
          have hev : 0 < affineEval n (H.get j₀) s := hj₀.2.2 h2
          simp only [hu0, Rat.cast_zero, zero_mul, zero_add, h0, ↓reduceIte]
          exact mul_pos hyj hev
      have hle := Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ j₀)
      have hy0r : (0 : ℝ) ≤ y0 := Rat.cast_nonneg.mpr hy0_nn
      linarith
  linarith

theorem exists_isAffineMotzkinWitness_of_not_matches {n : ℕ}
    {H : List ((Fin n → ℤ) × ℤ)} {code : ℕ}
    (hno : ¬ ∃ s : Fin n → ℝ, matchesSignCode n H code s) :
    ∃ u y : List ℚ, ∃ y0 : ℚ, IsAffineMotzkinWitness n H code u y y0 := by
  classical
  -- Homogenize `(s_0, ..., s_{n-1}, t) ∈ ℝ^{n+1}` with `t > 0` and apply Motzkin's theorem.
  let eqIdx : List (Fin H.length) :=
    (List.finRange H.length).filter fun j ↦ signCode code j.val = 1
  let gtIdx : List (Fin H.length) :=
    (List.finRange H.length).filter fun j ↦ signCode code j.val ≠ 1
  let A : Matrix (Fin eqIdx.length) (Fin (n + 1)) ℚ := Matrix.of fun r c ↦
    let j := eqIdx.get r
    Fin.lastCases ((H.get j).2 : ℚ) (fun i ↦ ((H.get j).1 i : ℚ)) c
  let C : Matrix (Fin (gtIdx.length + 1)) (Fin (n + 1)) ℚ := Matrix.of fun r c ↦
    Fin.lastCases
      (Fin.lastCases (1 : ℚ) (fun _ ↦ 0) c)
      (fun r' ↦
        let j := gtIdx.get r'
        let sg : ℚ := if signCode code j.val = 0 then -1 else 1
        sg * Fin.lastCases ((H.get j).2 : ℚ) (fun i ↦ ((H.get j).1 i : ℚ)) c)
      r
  have hno_hom : ¬ ∃ x : Fin (n + 1) → ℝ,
      A.map (algebraMap ℚ ℝ) *ᵥ x = 0 ∧
      ∀ r : Fin (gtIdx.length + 1), 0 < (C.map (algebraMap ℚ ℝ) *ᵥ x) r := by
    rintro ⟨x, hAx, hCx⟩
    have ht_pos : 0 < x (Fin.last n) := by
      have hlast := hCx (Fin.last gtIdx.length)
      simp only [C, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Fin.lastCases_last, Fin.sum_univ_castSucc, Fin.lastCases_castSucc, map_zero, zero_mul,
        Finset.sum_const_zero, zero_add, map_one, one_mul] at hlast
      exact hlast
    let s : Fin n → ℝ := fun i ↦ x i.castSucc / x (Fin.last n)
    apply hno
    refine ⟨s, fun j ↦ ?_⟩
    have hlt3 : signCode code j.val < 3 := Nat.mod_lt _ (by omega)
    have heval_eq : x (Fin.last n) * affineEval n (H.get j) s =
        ((H.get j).2 : ℝ) * x (Fin.last n) +
        ∑ i : Fin n, ((H.get j).1 i : ℝ) * x i.castSucc := by
      simp only [affineEval_def, s, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [ht_pos.ne']
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hmem : j ∈ gtIdx := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [h0]⟩
      obtain ⟨r', hr'⟩ := List.mem_iff_get.mp hmem
      have hpos := hCx r'.castSucc
      simp only [C, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Fin.lastCases_castSucc, hr', h0, ↓reduceIte, Fin.sum_univ_castSucc, Fin.lastCases_last,
        eq_ratCast, Rat.cast_mul, Rat.cast_neg, Rat.cast_one, Rat.cast_intCast] at hpos
      have hneg : 0 < -(x (Fin.last n) * affineEval n (H.get j) s) := by
        rw [heval_eq]
        convert hpos using 1
        simp only [neg_add, ← Finset.sum_neg_distrib]
        ring_nf
      nlinarith
    · intro h1
      have hmem : j ∈ eqIdx := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [h1]⟩
      obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
      have heq0 := congr_fun hAx r
      simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, hr,
        Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last, eq_ratCast,
        Rat.cast_intCast, Pi.zero_apply] at heq0
      have hmul0 : x (Fin.last n) * affineEval n (H.get j) s = 0 := by
        rw [heval_eq]; linarith
      exact (mul_eq_zero.mp hmul0).resolve_left ht_pos.ne'
    · intro h2
      have hmem : j ∈ gtIdx := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [h2]⟩
      obtain ⟨r', hr'⟩ := List.mem_iff_get.mp hmem
      have hpos := hCx r'.castSucc
      have hne0 : signCode code j.val ≠ 0 := by omega
      simp only [C, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Fin.lastCases_castSucc, hr', hne0, ↓reduceIte, Fin.sum_univ_castSucc, Fin.lastCases_last,
        eq_ratCast, Rat.cast_intCast, one_mul] at hpos
      have hpos' : 0 < x (Fin.last n) * affineEval n (H.get j) s := by
        rw [heval_eq]; linarith
      nlinarith
  have hno_rat : ¬ ∃ x : Fin (n + 1) → ℝ,
      A.map (algebraMap ℚ ℝ) *ᵥ x = 0 ∧
      ∀ r : Fin (gtIdx.length + 1), 0 < (C.map (algebraMap ℚ ℝ) *ᵥ x + 0) r := by
    simpa using hno_hom
  -- Apply Motzkin's theorem over `ℝ`, then round rationally via `exists_rat_mulVec_eq_near`.
  obtain ⟨uR, yR, hyR_nn, hcombR, hcaseR⟩ :=
    (not_exists_mulVec_eq_and_pos_iff_motzkin
      (A.map (algebraMap ℚ ℝ)) 0 (C.map (algebraMap ℚ ℝ)) 0).mp hno_rat
  have hyR_sum1 : ∑ r : Fin (gtIdx.length + 1), yR r = 1 := by
    simp only [dotProduct_zero, add_zero, lt_self_iff_false, false_or, le_refl,
      true_and] at hcaseR
    exact hcaseR
  have hyR_ne : yR ≠ 0 := by
    intro h0
    rw [h0] at hyR_sum1
    simp at hyR_sum1
  -- Extract a rational `(uQ, yQ)` with `yQ ≥ 0`, `yQ ≠ 0`, `Aᵀ uQ + Cᵀ yQ = 0`.
  let K := eqIdx.length + (gtIdx.length + 1)
  let M : Matrix (Fin (n + 1)) (Fin K) ℚ := Matrix.of fun c kidx ↦
    Fin.addCases (fun r ↦ A r c) (fun r ↦ C r c) kidx
  -- Restrict to the nonzero support `{ r | 0 < yR r }` of `yR`, forcing `yQ r = 0` off it.
  let zeroRows : List (Fin (gtIdx.length + 1)) :=
    (List.finRange (gtIdx.length + 1)).filter fun r ↦ yR r = 0
  let Maug : Matrix (Fin (n + 1 + zeroRows.length)) (Fin K) ℚ := Matrix.of fun row col ↦
    Fin.addCases
      (fun c ↦ M c col)
      (fun zr ↦ if col = Fin.natAdd eqIdx.length (zeroRows.get zr) then 1 else 0)
      row
  let zR : Fin K → ℝ := Fin.addCases uR yR
  have hMz : Maug.map (algebraMap ℚ ℝ) *ᵥ zR = 0 := by
    ext row
    cases row using Fin.addCases with
    | left c =>
      change ∑ col : Fin (eqIdx.length + (gtIdx.length + 1)),
          (Maug.map (algebraMap ℚ ℝ)) (Fin.castAdd zeroRows.length c) col * zR col = 0
      rw [Fin.sum_univ_add]
      simp only [Maug, M, Matrix.map_apply, Matrix.of_apply, Fin.addCases_left,
        Fin.addCases_right, zR]
      have hc := congr_fun hcombR c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Pi.add_apply, Pi.zero_apply] at hc
      linarith
    | right zr =>
      simp only [Maug, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Fin.addCases_right, Pi.zero_apply]
      rw [Finset.sum_eq_single (Fin.natAdd eqIdx.length (zeroRows.get zr))]
      · simp only [↓reduceIte, map_one, one_mul, zR, Fin.addCases_right]
        have hmem : zeroRows.get zr ∈ zeroRows := List.get_mem _ _
        simpa [zeroRows] using (List.mem_filter.mp hmem).2
      · intro col _ hne
        simp only [hne, ↓reduceIte, map_zero, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hpos_exR : ∃ r₀ : Fin (gtIdx.length + 1), 0 < yR r₀ := by
    by_contra hall; push Not at hall
    apply hyR_ne; ext r; exact le_antisymm (hall r) (hyR_nn r)
  obtain ⟨r₀, hr₀_pos⟩ := hpos_exR
  let posFin : Finset (Fin (gtIdx.length + 1)) := Finset.univ.filter fun r ↦ 0 < yR r
  have hpos_ne : posFin.Nonempty :=
    ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀_pos⟩⟩
  let δ : ℝ := (posFin.image yR).min' (hpos_ne.image yR)
  have hδ_pos : 0 < δ := by
    have hmem := Finset.min'_mem (posFin.image yR) (hpos_ne.image yR)
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
    dsimp only [δ]; rw [← hreq]; exact (Finset.mem_filter.mp hr).2
  have hMz' : Maug.map (algebraMap ℚ ℝ) *ᵥ zR = ratVecToReal 0 := by
    rw [hMz]; ext row; simp
  obtain ⟨zQ, hMzQ, hclose⟩ := exists_rat_mulVec_eq_near Maug 0 zR hMz' hδ_pos
  let uQ : Fin eqIdx.length → ℚ := fun r ↦ zQ (Fin.castAdd _ r)
  let yQ : Fin (gtIdx.length + 1) → ℚ := fun r ↦ zQ (Fin.natAdd eqIdx.length r)
  have hyQ_nn : ∀ r : Fin (gtIdx.length + 1), 0 ≤ yQ r := by
    intro r
    by_cases h0 : yR r = 0
    · have hmem : r ∈ zeroRows := List.mem_filter.mpr ⟨List.mem_finRange r, by simp [h0]⟩
      obtain ⟨zr, hzr⟩ := List.mem_iff_get.mp hmem
      have hz0 := congr_fun hMzQ (Fin.natAdd (n + 1) zr)
      simp only [Maug, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right,
        Pi.zero_apply] at hz0
      rw [Finset.sum_eq_single (Fin.natAdd eqIdx.length r)] at hz0
      · simp only [hzr, ↓reduceIte, one_mul] at hz0
        exact le_of_eq hz0.symm
      · intro col _ hne
        simp only [hzr, hne, ↓reduceIte, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · have hpos : 0 < yR r := lt_of_le_of_ne (hyR_nn r) (Ne.symm h0)
      have hle : δ ≤ yR r := Finset.min'_le _ _
        (Finset.mem_image_of_mem yR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
      have hcl := hclose (Fin.natAdd eqIdx.length r)
      simp only [zR, Fin.addCases_right, abs_lt] at hcl
      have : (0 : ℝ) < yQ r := by
        change (0 : ℝ) < (zQ (Fin.natAdd eqIdx.length r) : ℝ); linarith
      exact (Rat.cast_pos.mp this).le
  have hyQ_r0 : 0 < yQ r₀ := by
    have hle : δ ≤ yR r₀ := Finset.min'_le _ _
      (Finset.mem_image_of_mem yR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀_pos⟩))
    have hcl := hclose (Fin.natAdd eqIdx.length r₀)
    simp only [zR, Fin.addCases_right, abs_lt] at hcl
    have : (0 : ℝ) < yQ r₀ := by
      change (0 : ℝ) < (zQ (Fin.natAdd eqIdx.length r₀) : ℝ); linarith
    exact Rat.cast_pos.mp this
  have hcombQ : ∀ c : Fin (n + 1),
      (∑ r : Fin eqIdx.length, A r c * uQ r) +
        (∑ r : Fin (gtIdx.length + 1), C r c * yQ r) = 0 := by
    intro c
    have hc := congr_fun hMzQ (Fin.castAdd zeroRows.length c)
    change ∑ col : Fin (eqIdx.length + (gtIdx.length + 1)),
        Maug (Fin.castAdd zeroRows.length c) col * zQ col = 0 at hc
    rw [Fin.sum_univ_add] at hc
    simp only [Maug, M, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] at hc
    exact hc
  -- Map `uQ`, `yQ` back to `List ℚ` of length `H.length` plus `y0 := yQ (Fin.last _)`.
  have hEqNodup : eqIdx.Nodup := (List.nodup_finRange H.length).filter _
  have hGtNodup : gtIdx.Nodup := (List.nodup_finRange H.length).filter _
  have heq_spec : ∀ r : Fin eqIdx.length, signCode code (eqIdx.get r).val = 1 := fun r ↦ by
    have hmem : eqIdx.get r ∈ eqIdx := List.get_mem eqIdx r
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have hgt_spec : ∀ r : Fin gtIdx.length, signCode code (gtIdx.get r).val ≠ 1 := fun r ↦ by
    have hmem : gtIdx.get r ∈ gtIdx := List.get_mem gtIdx r
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  let uFun : Fin H.length → ℚ := fun j ↦
    if h : ∃ r : Fin eqIdx.length, eqIdx.get r = j then uQ h.choose else 0
  let yFun : Fin H.length → ℚ := fun j ↦
    if h : ∃ r : Fin gtIdx.length, gtIdx.get r = j then yQ h.choose.castSucc else 0
  let y0 : ℚ := yQ (Fin.last gtIdx.length)
  have hu_get : ∀ j : Fin H.length, (List.ofFn uFun).getD j.val 0 = uFun j := fun j ↦ by
    simp [List.getD_eq_getElem?_getD, j.isLt]
  have hy_get : ∀ j : Fin H.length, (List.ofFn yFun).getD j.val 0 = yFun j := fun j ↦ by
    simp [List.getD_eq_getElem?_getD, j.isLt]
  have hu_at : ∀ r : Fin eqIdx.length, uFun (eqIdx.get r) = uQ r := by
    intro r
    have hex : ∃ r' : Fin eqIdx.length, eqIdx.get r' = eqIdx.get r := ⟨r, rfl⟩
    simp only [uFun, hex, ↓reduceDIte]
    congr 1
    exact (List.Nodup.get_inj_iff hEqNodup).mp hex.choose_spec
  have hy_at : ∀ r : Fin gtIdx.length, yFun (gtIdx.get r) = yQ r.castSucc := by
    intro r
    have hex : ∃ r' : Fin gtIdx.length, gtIdx.get r' = gtIdx.get r := ⟨r, rfl⟩
    simp only [yFun, hex, ↓reduceDIte]
    congr 1
    exact congr_arg Fin.castSucc ((List.Nodup.get_inj_iff hGtNodup).mp hex.choose_spec)
  have hu_zero_of_ne1 : ∀ j : Fin H.length, signCode code j.val ≠ 1 → uFun j = 0 := by
    intro j hne1
    simp only [uFun]
    split_ifs with hex
    · obtain ⟨r, hr⟩ := hex
      exact (hne1 (hr ▸ heq_spec r)).elim
    · rfl
  have hy_zero_of_eq1 : ∀ j : Fin H.length, signCode code j.val = 1 → yFun j = 0 := by
    intro j h1
    simp only [yFun]
    split_ifs with hex
    · obtain ⟨r, hr⟩ := hex
      exact ((hr ▸ hgt_spec r) h1).elim
    · rfl
  refine ⟨List.ofFn uFun, List.ofFn yFun, y0, hyQ_nn _, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hne1
    rw [hu_get]; exact hu_zero_of_ne1 j hne1
  · intro j
    rw [hy_get]
    refine ⟨?_, hy_zero_of_eq1 j⟩
    simp only [yFun]
    split_ifs
    · exact hyQ_nn _
    · exact le_rfl
  · cases r₀ using Fin.lastCases with
    | last => exact Or.inl hyQ_r0
    | cast r' =>
      refine Or.inr ⟨gtIdx.get r', ?_⟩
      rw [hy_get, hy_at]; exact hyQ_r0
  · intro i
    have hci := hcombQ i.castSucc
    have hsum_u : ∑ j : Fin H.length, uFun j * ((H.get j).1 i : ℚ) =
        ∑ r : Fin eqIdx.length, A r i.castSucc * uQ r := by
      have h1 : ∑ j : Fin H.length, uFun j * ((H.get j).1 i : ℚ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin H.length ↦ signCode code j.val = 1),
            uFun j * ((H.get j).1 i : ℚ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
        have hne1 : signCode code j.val ≠ 1 := by simpa using hnot
        simp [hu_zero_of_ne1 j hne1]
      rw [h1]
      refine (Finset.sum_bij (fun r _ ↦ eqIdx.get r) ?_ ?_ ?_ ?_).symm
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_spec r⟩
      · intro r₁ _ r₂ _ h; exact (List.Nodup.get_inj_iff hEqNodup).mp h
      · intro j hj
        have hmem : j ∈ eqIdx := List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
        exact ⟨r, Finset.mem_univ _, hr⟩
      · intro r _
        simp only [A, Matrix.of_apply, Fin.lastCases_castSucc, hu_at r, mul_comm]
    have hsum_y : ∑ j : Fin H.length, yFun j *
          (if signCode code j.val = 0 then -((H.get j).1 i : ℚ) else ((H.get j).1 i : ℚ)) =
        ∑ r : Fin (gtIdx.length + 1), C r i.castSucc * yQ r := by
      rw [Fin.sum_univ_castSucc]
      have hlast0 : C (Fin.last gtIdx.length) i.castSucc * yQ (Fin.last gtIdx.length) = 0 := by
        simp [C]
      rw [hlast0, add_zero]
      have h1 : ∑ j : Fin H.length, yFun j *
            (if signCode code j.val = 0 then -((H.get j).1 i : ℚ) else ((H.get j).1 i : ℚ)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin H.length ↦ signCode code j.val ≠ 1),
            yFun j *
              (if signCode code j.val = 0 then -((H.get j).1 i : ℚ)
                else ((H.get j).1 i : ℚ)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
        have h1' : signCode code j.val = 1 := by simpa using hnot
        simp [hy_zero_of_eq1 j h1']
      rw [h1]
      refine (Finset.sum_bij (fun r _ ↦ gtIdx.get r) ?_ ?_ ?_ ?_).symm
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_spec r⟩
      · intro r₁ _ r₂ _ h; exact (List.Nodup.get_inj_iff hGtNodup).mp h
      · intro j hj
        have hmem : j ∈ gtIdx := List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
        exact ⟨r, Finset.mem_univ _, hr⟩
      · intro r _
        simp only [C, Matrix.of_apply, Fin.lastCases_castSucc, hy_at r]
        split_ifs <;> ring
    simp_rw [hu_get, hy_get]
    rw [Finset.sum_add_distrib, hsum_u, hsum_y]
    exact hci
  · have hcl := hcombQ (Fin.last n)
    have hsum_u : ∑ j : Fin H.length, uFun j * ((H.get j).2 : ℚ) =
        ∑ r : Fin eqIdx.length, A r (Fin.last n) * uQ r := by
      have h1 : ∑ j : Fin H.length, uFun j * ((H.get j).2 : ℚ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin H.length ↦ signCode code j.val = 1),
            uFun j * ((H.get j).2 : ℚ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
        have hne1 : signCode code j.val ≠ 1 := by simpa using hnot
        simp [hu_zero_of_ne1 j hne1]
      rw [h1]
      refine (Finset.sum_bij (fun r _ ↦ eqIdx.get r) ?_ ?_ ?_ ?_).symm
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_spec r⟩
      · intro r₁ _ r₂ _ h; exact (List.Nodup.get_inj_iff hEqNodup).mp h
      · intro j hj
        have hmem : j ∈ eqIdx := List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
        exact ⟨r, Finset.mem_univ _, hr⟩
      · intro r _; simp only [A, Matrix.of_apply, Fin.lastCases_last, hu_at r, mul_comm]
    have hsum_y : (∑ j : Fin H.length, yFun j *
          (if signCode code j.val = 0 then -((H.get j).2 : ℚ) else ((H.get j).2 : ℚ))) + y0 =
        ∑ r : Fin (gtIdx.length + 1), C r (Fin.last n) * yQ r := by
      rw [Fin.sum_univ_castSucc]
      have hlast : C (Fin.last gtIdx.length) (Fin.last n) * yQ (Fin.last gtIdx.length) = y0 := by
        simp [C, y0]
      rw [hlast]
      congr 1
      have h1 : ∑ j : Fin H.length, yFun j *
            (if signCode code j.val = 0 then -((H.get j).2 : ℚ) else ((H.get j).2 : ℚ)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin H.length ↦ signCode code j.val ≠ 1),
            yFun j *
              (if signCode code j.val = 0 then -((H.get j).2 : ℚ) else ((H.get j).2 : ℚ)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
        have h1' : signCode code j.val = 1 := by simpa using hnot
        simp [hy_zero_of_eq1 j h1']
      rw [h1]
      refine (Finset.sum_bij (fun r _ ↦ gtIdx.get r) ?_ ?_ ?_ ?_).symm
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_spec r⟩
      · intro r₁ _ r₂ _ h; exact (List.Nodup.get_inj_iff hGtNodup).mp h
      · intro j hj
        have hmem : j ∈ gtIdx := List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
        exact ⟨r, Finset.mem_univ _, hr⟩
      · intro r _
        simp only [C, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, hy_at r]
        split_ifs <;> ring
    simp_rw [hu_get, hy_get]
    rw [Finset.sum_add_distrib, add_assoc, hsum_u, hsum_y]
    exact hcl

end AffineMotzkin

end PaperLib
