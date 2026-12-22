module

public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Units

/-!
# Matrix Three-Unit Decompositions over Associative Rings

For an arbitrary associative unital ring `R` and any dimension `n ≥ 2`, Henriksen's theorem shows
that every `n × n` matrix over `R` can be written as a sum of three units in
`Matrix (Fin n) (Fin n) R`. This module gives an elementary constructive proof via an
upper-bidiagonal times companion-shift unit factorization together with strictly upper and lower
triangular unit shifts, extends the result to arbitrary finite index types of cardinality at least
`2`, records the explicit `2 × 2` Kaplansky–Henriksen formula, and exhibits the sharpness failure
for `1 × 1` integer matrices.

## Main declarations

- `Matrix.isUnit_one_add_of_pow_eq_zero` and `Matrix.isUnit_neg_one_add_of_pow_eq_zero`:
  invertibility of nilpotent-shifted `±1` elements.
- `Matrix.exists_isUnit_add_isUnit_add_isUnit`: Henriksen's three-unit decomposition over `[Ring R]`
  for `Matrix (Fin n) (Fin n) R` when `2 ≤ n`.
- `Matrix.exists_isUnit_add_isUnit_add_isUnit_of_card`: three-unit decomposition for
  `Matrix ι ι R` when `2 ≤ Fintype.card ι`.
- `Matrix.threeUnitLeftTwo`, `Matrix.threeUnitMidTwo`, `Matrix.threeUnitRightTwo`, and
  `Matrix.exists_isUnit_add_isUnit_add_isUnit_fin_two`: explicit `2 × 2` three-unit formula and
  evaluation API.
- `Matrix.not_exists_isUnit_add_isUnit_add_isUnit_fin_one_int`: `1 × 1` sharpness counterexample
  showing `4 • (1 : Matrix (Fin 1) (Fin 1) ℤ)` is not a sum of three units.

## References

* Andrey R. Chekhlov, Peter V. Danchev, *Solution to the Uniformly Fully Inert Subgroups Problem
  for Abelian Groups*, arXiv:2307.15932 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

section NilpotentUnits

variable {n : ℕ} {R : Type*} [Ring R]

private lemma strictlyUpper_pow_eq_zero_of_lt {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + k → (N ^ k) i j = 0
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [Matrix.one_apply_ne hne]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : (m : ℕ) < (i : ℕ) + k
    · rw [strictlyUpper_pow_eq_zero_of_lt hN k i m hm, zero_mul]
    · have hmj : j ≤ m := Fin.le_def.mpr (by omega)
      rw [hN m j hmj, mul_zero]

private lemma strictlyUpper_pow_card_eq_zero {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) : N ^ n = 0 := by
  ext i j
  exact strictlyUpper_pow_eq_zero_of_lt hN n i j (by omega)

private lemma strictlyLower_pow_eq_zero_of_lt {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) + k → (N ^ k) i j = 0
  | 0, i, j, hij => by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [Matrix.one_apply_ne hne]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m ≤ j
    · rw [hN m j hm, mul_zero]
    · have him : (i : ℕ) < (m : ℕ) + k := by
        have hjm : (j : ℕ) < (m : ℕ) := Fin.lt_def.mpr (not_le.mp hm)
        omega
      rw [strictlyLower_pow_eq_zero_of_lt hN k i m him, zero_mul]

private lemma strictlyLower_pow_card_eq_zero {N : Matrix (Fin n) (Fin n) R}
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) : N ^ n = 0 := by
  ext i j
  exact strictlyLower_pow_eq_zero_of_lt hN n i j (by omega)

/-- If an element `x` of a ring `S` satisfies `x ^ m = 0`, then `1 + x` is a unit. -/
theorem isUnit_one_add_of_pow_eq_zero {S : Type*} [Ring S] {x : S} {m : ℕ} (hx : x ^ m = 0) :
    IsUnit (1 + x) := by
  let s : S := ∑ k ∈ Finset.range m, (-x) ^ k
  have hpow : (-x) ^ m = 0 := by
    rw [neg_eq_neg_one_mul, (Commute.neg_one_left x).mul_pow, hx, mul_zero]
  have hs_left : (1 + x) * s = 1 := by
    dsimp only [s]
    rw [add_mul, one_mul, Finset.mul_sum]
    have hmul : ∑ k ∈ Finset.range m, x * (-x) ^ k =
        -∑ k ∈ Finset.range m, (-x) ^ (k + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', neg_mul, neg_neg]
    rw [hmul, ← sub_eq_add_neg]
    simpa [hpow] using Finset.sum_range_sub' (fun k ↦ (-x) ^ k) m
  have hs_right : s * (1 + x) = 1 := by
    dsimp only [s]
    rw [mul_add, mul_one, Finset.sum_mul]
    have hmul : ∑ k ∈ Finset.range m, (-x) ^ k * x =
        -∑ k ∈ Finset.range m, (-x) ^ (k + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ, mul_neg, neg_neg]
    rw [hmul, ← sub_eq_add_neg]
    simpa [hpow] using Finset.sum_range_sub' (fun k ↦ (-x) ^ k) m
  exact ⟨⟨1 + x, s, hs_left, hs_right⟩, rfl⟩

/-- If an element `x` of a ring `S` satisfies `x ^ m = 0`, then `-1 + x` is a unit. -/
theorem isUnit_neg_one_add_of_pow_eq_zero {S : Type*} [Ring S] {x : S} {m : ℕ} (hx : x ^ m = 0) :
    IsUnit (-1 + x) := by
  have hneg : (-x) ^ m = 0 := by
    rw [neg_eq_neg_one_mul, (Commute.neg_one_left x).mul_pow, hx, mul_zero]
  have hu : IsUnit (-(1 + (-x))) := (isUnit_one_add_of_pow_eq_zero hneg).neg
  rw [neg_add, neg_neg] at hu
  exact hu

private lemma isUnit_upperTriangular_one (N : Matrix (Fin n) (Fin n) R)
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) : IsUnit (1 + N) :=
  isUnit_one_add_of_pow_eq_zero (strictlyUpper_pow_card_eq_zero hN)

private lemma isUnit_upperTriangular_neg_one (N : Matrix (Fin n) (Fin n) R)
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) : IsUnit (-1 + N) :=
  isUnit_neg_one_add_of_pow_eq_zero (strictlyUpper_pow_card_eq_zero hN)

private lemma isUnit_lowerTriangular_one (N : Matrix (Fin n) (Fin n) R)
    (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) : IsUnit (1 + N) :=
  isUnit_one_add_of_pow_eq_zero (strictlyLower_pow_card_eq_zero hN)

end NilpotentUnits

section HenriksenThreeUnits

variable {R : Type*} [Ring R]

private def bidiagUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    (if i = j then (1 : R) else 0) + if (i : ℕ) + 1 = (j : ℕ) then A i i else 0

private lemma isUnit_bidiagUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsUnit (bidiagUnit A) := by
  let N : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then A i i else 0
  have heq : bidiagUnit A = 1 + N := by
    ext i j
    simp only [bidiagUnit, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, N]
  rw [heq]
  refine isUnit_upperTriangular_one N fun i j hji ↦ ?_
  have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by
    have : (j : ℕ) ≤ (i : ℕ) := Fin.le_def.mp hji
    omega
  simp [N, hne]

private def companionShift {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    (if (i : ℕ) = (j : ℕ) + 1 then (1 : R) else 0) +
      (if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then (1 : R) else 0) +
      (if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then A i j else 0)

private def companionShiftInv {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  let last : Fin n := ⟨n - 1, by omega⟩
  Matrix.of fun i j ↦
    (if (i : ℕ) + 1 = (j : ℕ) then (1 : R) else 0) +
      (if (i : ℕ) + 1 = n ∧ (j : ℕ) = 0 then (1 : R) else 0) +
      (if (i : ℕ) + 2 = n ∧ (j : ℕ) = 0 then -A last last else 0)

private lemma sum_eq_single_term {n : ℕ} (k : Fin n) (f : Fin n → R) (p : Fin n → Prop)
    [DecidablePred p] (hp : ∀ m, p m ↔ m = k) :
    ∑ m : Fin n, (if p m then f m else 0) = f k := by
  have hsub : ∀ m : Fin n, (if p m then f m else 0) = if m = k then f k else 0 := fun m ↦ by
    by_cases hm : m = k
    · subst hm; simp [(hp m).mpr rfl]
    · simp [hm, mt (hp m).mp hm]
  simp_rw [hsub, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [ite_true]

private lemma companionShift_mul_inv {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    companionShift A * companionShiftInv hn A = 1 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let penult : Fin n := ⟨n - 2, by omega⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hstep : ∀ m : Fin n, companionShift A i m * companionShiftInv hn A m j =
      (if (i : ℕ) = (m : ℕ) + 1 then companionShiftInv hn A m j else 0) +
        (if (i : ℕ) = 0 ∧ (m : ℕ) + 1 = n then companionShiftInv hn A m j else 0) +
        (if (i : ℕ) + 1 = n ∧ (m : ℕ) + 1 = n then A i m * companionShiftInv hn A m j else 0) :=
    fun m ↦ by
      simp only [companionShift, Matrix.of_apply, add_mul]
      split_ifs <;> simp
  simp_rw [hstep, Finset.sum_add_distrib]
  by_cases hi0 : (i : ℕ) = 0
  · have hsum1 : ∑ m : Fin n,
        (if (i : ℕ) = (m : ℕ) + 1 then companionShiftInv hn A m j else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        have hne : (i : ℕ) ≠ (m : ℕ) + 1 := by omega
        simp [hne]
    have hsum2 : ∑ m : Fin n,
        (if (i : ℕ) = 0 ∧ (m : ℕ) + 1 = n then companionShiftInv hn A m j else 0) =
        companionShiftInv hn A last j :=
      sum_eq_single_term last (fun m ↦ companionShiftInv hn A m j)
        (fun m ↦ (i : ℕ) = 0 ∧ (m : ℕ) + 1 = n) fun m ↦ by
          simp only [last, Fin.ext_iff]
          constructor
          · rintro ⟨_, hm⟩; omega
          · intro hm; exact ⟨hi0, by omega⟩
    have hsum3 : ∑ m : Fin n,
        (if (i : ℕ) + 1 = n ∧ (m : ℕ) + 1 = n then A i m * companionShiftInv hn A m j else 0) =
        0 := Finset.sum_eq_zero fun m _ ↦ by
      have hne : ¬ ((i : ℕ) + 1 = n ∧ (m : ℕ) + 1 = n) := by omega
      simp [hne]
    rw [hsum1, hsum2, hsum3, zero_add, add_zero]
    simp only [companionShiftInv, Matrix.of_apply, last]
    by_cases hj : i = j
    · subst hj
      split_ifs <;> first | (simp; done) | (exfalso; omega)
    · have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext (by omega))
      split_ifs <;> first | (simp; done) | (exfalso; omega)
  · by_cases hilast : (i : ℕ) + 1 = n
    · have hsum1 : ∑ m : Fin n,
          (if (i : ℕ) = (m : ℕ) + 1 then companionShiftInv hn A m j else 0) =
          companionShiftInv hn A penult j :=
        sum_eq_single_term penult (fun m ↦ companionShiftInv hn A m j)
          (fun m ↦ (i : ℕ) = (m : ℕ) + 1) fun m ↦ by
            simp only [penult, Fin.ext_iff]
            omega
      have hsum2 : ∑ m : Fin n,
          (if (i : ℕ) = 0 ∧ (m : ℕ) + 1 = n then companionShiftInv hn A m j else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [hi0]
      have hsum3 : ∑ m : Fin n,
          (if (i : ℕ) + 1 = n ∧ (m : ℕ) + 1 = n
            then A i m * companionShiftInv hn A m j else 0) =
          A last last * companionShiftInv hn A last j := by
        have hi_eq : i = last := Fin.ext (by simp [last]; omega)
        have heq := sum_eq_single_term last (fun m ↦ A i m * companionShiftInv hn A m j)
          (fun m ↦ (i : ℕ) + 1 = n ∧ (m : ℕ) + 1 = n) fun m ↦ by
            simp only [last, Fin.ext_iff]
            constructor
            · rintro ⟨_, hm⟩; omega
            · intro hm; exact ⟨hilast, by omega⟩
        simpa [hi_eq] using heq
      rw [hsum1, hsum2, hsum3, add_zero]
      simp only [companionShiftInv, Matrix.of_apply, penult, last]
      by_cases hj : i = j
      · subst hj
        split_ifs <;> first | (simp; done) | (exfalso; omega)
      · have hjlast : (j : ℕ) + 1 ≠ n := fun h ↦ hj (Fin.ext (by omega))
        split_ifs <;> first | (simp; done) | (exfalso; omega)
    · let prev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hsum1 : ∑ m : Fin n,
          (if (i : ℕ) = (m : ℕ) + 1 then companionShiftInv hn A m j else 0) =
          companionShiftInv hn A prev j :=
        sum_eq_single_term prev (fun m ↦ companionShiftInv hn A m j)
          (fun m ↦ (i : ℕ) = (m : ℕ) + 1) fun m ↦ by
            simp only [prev, Fin.ext_iff]
            omega
      have hsum2 : ∑ m : Fin n,
          (if (i : ℕ) = 0 ∧ (m : ℕ) + 1 = n then companionShiftInv hn A m j else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by simp [hi0]
      have hsum3 : ∑ m : Fin n,
          (if (i : ℕ) + 1 = n ∧ (m : ℕ) + 1 = n
            then A i m * companionShiftInv hn A m j else 0) =
          0 := Finset.sum_eq_zero fun m _ ↦ by simp [hilast]
      rw [hsum1, hsum2, hsum3, add_zero, add_zero]
      simp only [companionShiftInv, Matrix.of_apply, prev]
      by_cases hj : i = j
      · subst hj
        split_ifs <;> first | (simp; done) | (exfalso; omega)
      · have hne : ((i : ℕ) - 1) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext (by omega))
        split_ifs <;> first | (simp; done) | (exfalso; omega)

private lemma companionShiftInv_zero {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R)
    (i : Fin n) :
    companionShiftInv hn A i ⟨0, by omega⟩ =
      (if (i : ℕ) + 1 = n then (1 : R) else 0) +
        (if (i : ℕ) + 2 = n then -A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ else 0) := by
  simp [companionShiftInv]

private lemma companionShiftInv_last {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R)
    (i : Fin n) :
    companionShiftInv hn A i ⟨n - 1, by omega⟩ =
      if (i : ℕ) + 1 = n - 1 then (1 : R) else 0 := by
  have h0 : n - 1 ≠ 0 := by omega
  simp [companionShiftInv, h0]

private lemma companionShiftInv_succ {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) (hj : (j : ℕ) + 1 < n) :
    companionShiftInv hn A i ⟨(j : ℕ) + 1, hj⟩ =
      if (i : ℕ) + 1 = (j : ℕ) + 1 then (1 : R) else 0 := by
  simp [companionShiftInv]

private lemma companionShift_inv_mul {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    companionShiftInv hn A * companionShift A = 1 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  ext i j
  rw [Matrix.mul_apply]
  have hstep : ∀ m : Fin n, companionShiftInv hn A i m * companionShift A m j =
      (if (m : ℕ) = (j : ℕ) + 1 then companionShiftInv hn A i m else 0) +
        (if (m : ℕ) = 0 ∧ (j : ℕ) + 1 = n then companionShiftInv hn A i m else 0) +
        (if (m : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then
          companionShiftInv hn A i m * A m j else 0) := by
    intro m
    simp only [companionShift, Matrix.of_apply, mul_add]
    split_ifs <;> simp
  simp_rw [hstep, Finset.sum_add_distrib]
  by_cases hjlast : (j : ℕ) + 1 = n
  · have hsum1 : ∑ m : Fin n,
        (if (m : ℕ) = (j : ℕ) + 1 then companionShiftInv hn A i m else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        have hne : (m : ℕ) ≠ (j : ℕ) + 1 := by omega
        simp [hne]
    have hsum2 : ∑ m : Fin n,
        (if (m : ℕ) = 0 ∧ (j : ℕ) + 1 = n then companionShiftInv hn A i m else 0) =
        companionShiftInv hn A i ⟨0, by omega⟩ :=
      sum_eq_single_term ⟨0, by omega⟩ (fun m ↦ companionShiftInv hn A i m)
        (fun m ↦ (m : ℕ) = 0 ∧ (j : ℕ) + 1 = n) fun m ↦ by
          simp only [Fin.ext_iff]
          constructor
          · rintro ⟨hm, _⟩; exact hm
          · intro hm; exact ⟨hm, hjlast⟩
    have hsum3 : ∑ m : Fin n,
        (if (m : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then companionShiftInv hn A i m * A m j else 0) =
        companionShiftInv hn A i last * A last last := by
      have hj_eq : j = last := Fin.ext (by simp [last]; omega)
      have heq := sum_eq_single_term last (fun m ↦ companionShiftInv hn A i m * A m j)
        (fun m ↦ (m : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n) fun m ↦ by
          simp only [last, Fin.ext_iff]
          constructor
          · rintro ⟨hm, _⟩; omega
          · intro hm; exact ⟨by omega, hjlast⟩
      simpa [hj_eq] using heq
    rw [hsum1, hsum2, hsum3, zero_add]
    dsimp only [last]
    rw [companionShiftInv_zero, companionShiftInv_last]
    by_cases hi : i = j
    · subst hi
      have h2 : (i : ℕ) + 2 ≠ n := by omega
      have h3 : n ≠ n - 1 := by omega
      simp [Matrix.one_apply_eq, hjlast, h2, h3]
    · by_cases hi2 : (i : ℕ) + 2 = n
      · have hi1 : (i : ℕ) + 1 = n - 1 := by omega
        have hn1 : n - 1 ≠ n := by omega
        simp [Matrix.one_apply_ne hi, hi2, hi1, hn1]
      · have hilast : (i : ℕ) + 1 ≠ n := fun h ↦ hi (Fin.ext (by omega))
        have hi1 : (i : ℕ) + 1 ≠ n - 1 := by
          have := i.isLt
          omega
        simp [Matrix.one_apply_ne hi, hilast, hi2, hi1]
  · have hj_lt : (j : ℕ) + 1 < n := by
      have := j.isLt
      omega
    let nxt : Fin n := ⟨(j : ℕ) + 1, hj_lt⟩
    have hsum1 : ∑ m : Fin n,
        (if (m : ℕ) = (j : ℕ) + 1 then companionShiftInv hn A i m else 0) =
        companionShiftInv hn A i nxt :=
      sum_eq_single_term nxt (fun m ↦ companionShiftInv hn A i m)
        (fun m ↦ (m : ℕ) = (j : ℕ) + 1) fun m ↦ by
          simp only [nxt, Fin.ext_iff]
    have hsum2 : ∑ m : Fin n,
        (if (m : ℕ) = 0 ∧ (j : ℕ) + 1 = n then companionShiftInv hn A i m else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [hjlast]
    have hsum3 : ∑ m : Fin n,
        (if (m : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then companionShiftInv hn A i m * A m j else 0) =
        0 := Finset.sum_eq_zero fun m _ ↦ by simp [hjlast]
    rw [hsum1, hsum2, hsum3, add_zero, add_zero]
    dsimp only [nxt]
    rw [companionShiftInv_succ hn A i j hj_lt]
    by_cases hi : i = j
    · subst hi
      simp [Matrix.one_apply_eq]
    · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hi
      simp [Matrix.one_apply_ne hi, hne]

private lemma isUnit_companionShift {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    IsUnit (companionShift A) :=
  ⟨⟨companionShift A, companionShiftInv hn A,
    companionShift_mul_inv hn A, companionShift_inv_mul hn A⟩, rfl⟩

private lemma bidiagUnit_mul_companionShift_diag {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (bidiagUnit A * companionShift A) i i = A i i := by
  rw [Matrix.mul_apply]
  have hstep : ∀ m : Fin n, bidiagUnit A i m * companionShift A m i =
      (if i = m then companionShift A m i else 0) +
        (if (i : ℕ) + 1 = (m : ℕ) then A i i * companionShift A m i else 0) := by
    intro m
    simp only [bidiagUnit, Matrix.of_apply, add_mul]
    split_ifs <;> simp
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [ite_true]
  by_cases hilast : (i : ℕ) + 1 = n
  · have hsum2 : ∑ m : Fin n,
        (if (i : ℕ) + 1 = (m : ℕ) then A i i * companionShift A m i else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        have hne : (i : ℕ) + 1 ≠ (m : ℕ) := by omega
        simp [hne]
    rw [hsum2, add_zero]
    simp only [companionShift, Matrix.of_apply]
    split_ifs <;> first | (simp; done) | (exfalso; omega)
  · let nxt : Fin n := ⟨(i : ℕ) + 1, by omega⟩
    have hsum2 : ∑ m : Fin n,
        (if (i : ℕ) + 1 = (m : ℕ) then A i i * companionShift A m i else 0) =
        A i i * companionShift A nxt i :=
      sum_eq_single_term nxt (fun m ↦ A i i * companionShift A m i)
        (fun m ↦ (i : ℕ) + 1 = (m : ℕ)) fun m ↦ by
          simp only [nxt, Fin.ext_iff]
          omega
    rw [hsum2]
    have hci : companionShift A i i = 0 := by
      simp only [companionShift, Matrix.of_apply]
      split_ifs <;> first | (simp; done) | (exfalso; omega)
    have hcnxt : companionShift A nxt i = 1 := by
      simp only [companionShift, Matrix.of_apply, nxt]
      split_ifs <;> first | (simp; done) | (exfalso; omega)
    rw [hci, hcnxt, zero_add, mul_one]

/-- **Henriksen's three-unit theorem (`Fin n`)**: for every associative ring `R` with identity and
every `n ≥ 2`, each `n × n` matrix over `R` is the sum of three units in
`Matrix (Fin n) (Fin n) R`. -/
theorem exists_isUnit_add_isUnit_add_isUnit {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    ∃ U₁ U₂ U₃ : Matrix (Fin n) (Fin n) R,
      IsUnit U₁ ∧ IsUnit U₂ ∧ IsUnit U₃ ∧ A = U₁ + U₂ + U₃ := by
  let U₁ : Matrix (Fin n) (Fin n) R := bidiagUnit A * companionShift A
  let D : Matrix (Fin n) (Fin n) R := A - U₁
  let N₂ : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if i < j then D i j else 0
  let N₃ : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if j < i then D i j else 0
  let U₂ : Matrix (Fin n) (Fin n) R := -1 + N₂
  let U₃ : Matrix (Fin n) (Fin n) R := 1 + N₃
  refine ⟨U₁, U₂, U₃, (isUnit_bidiagUnit A).mul (isUnit_companionShift hn A),
    isUnit_upperTriangular_neg_one N₂ (fun i j hji ↦ by simp [N₂, not_lt.mpr hji]),
    isUnit_lowerTriangular_one N₃ (fun i j hij ↦ by simp [N₃, not_lt.mpr hij]), ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply, U₂, U₃, N₂, N₃]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := hij.ne
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp [hne, hij, hnot, D]
  · have hdiag : A i i = U₁ i i := (bidiagUnit_mul_companionShift_diag hn A i).symm
    simp [hdiag]
  · have hne : i ≠ j := hji.ne'
    have hnot : ¬ i < j := not_lt.mpr hji.le
    simp [hne, hnot, hji, D]

private def reindexRingEquivFin {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) :
    Matrix ι ι R ≃+* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R where
  toFun A := Matrix.of fun i j ↦ A (e.symm i) (e.symm j)
  invFun B := Matrix.of fun i j ↦ B (e i) (e j)
  left_inv A := by ext i j; simp
  right_inv B := by ext i j; simp
  map_mul' A B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv e _ _ fun k ↦ by simp
  map_add' A B := by ext i j; simp

/-- **Henriksen's three-unit theorem (arbitrary finite index)**: for every associative ring `R` and
every finite index type `ι` with `2 ≤ Fintype.card ι`, each matrix in `Matrix ι ι R` is the sum of
three units. -/
theorem exists_isUnit_add_isUnit_add_isUnit_of_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (A : Matrix ι ι R) :
    ∃ U₁ U₂ U₃ : Matrix ι ι R,
      IsUnit U₁ ∧ IsUnit U₂ ∧ IsUnit U₃ ∧ A = U₁ + U₂ + U₃ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let re := reindexRingEquivFin (R := R) e
  obtain ⟨V₁, V₂, V₃, h₁, h₂, h₃, hsum⟩ :=
    exists_isUnit_add_isUnit_add_isUnit hι (re A)
  refine ⟨re.symm V₁, re.symm V₂, re.symm V₃, h₁.map re.symm.toMonoidHom,
    h₂.map re.symm.toMonoidHom, h₃.map re.symm.toMonoidHom, ?_⟩
  calc
    A = re.symm (re A) := (re.symm_apply_apply A).symm
    _ = re.symm (V₁ + V₂ + V₃) := by rw [hsum]
    _ = re.symm V₁ + re.symm V₂ + re.symm V₃ := by simp [map_add]

section ExplicitTwoByTwo

/-- First unit summand `[[a, a*d + 1], [1, d]]` in the explicit `2 × 2` three-unit
decomposition of `A = [[a, b], [c, d]]`. -/
def threeUnitLeftTwo (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => A 0 0
    | 0, 1 => A 0 0 * A 1 1 + 1
    | 1, 0 => 1
    | 1, 1 => A 1 1

/-- Definitional specification of `Matrix.threeUnitLeftTwo`. -/
theorem threeUnitLeftTwo_def (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    threeUnitLeftTwo A i j =
      match i, j with
      | 0, 0 => A 0 0
      | 0, 1 => A 0 0 * A 1 1 + 1
      | 1, 0 => 1
      | 1, 1 => A 1 1 := by
  rfl

@[simp, grind =]
theorem threeUnitLeftTwo_zero_zero (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitLeftTwo A 0 0 = A 0 0 := by rfl

@[simp, grind =]
theorem threeUnitLeftTwo_zero_one (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitLeftTwo A 0 1 = A 0 0 * A 1 1 + 1 := by rfl

@[simp, grind =]
theorem threeUnitLeftTwo_one_zero (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitLeftTwo A 1 0 = 1 := by rfl

@[simp, grind =]
theorem threeUnitLeftTwo_one_one (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitLeftTwo A 1 1 = A 1 1 := by rfl

/-- Second unit summand `[[-1, b - a*d - 1], [0, -1]]` in the explicit `2 × 2` three-unit
decomposition of `A = [[a, b], [c, d]]`. -/
def threeUnitMidTwo (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 0, 1 => A 0 1 - A 0 0 * A 1 1 - 1
    | 1, 0 => 0
    | 1, 1 => -1

/-- Definitional specification of `Matrix.threeUnitMidTwo`. -/
theorem threeUnitMidTwo_def (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    threeUnitMidTwo A i j =
      match i, j with
      | 0, 0 => -1
      | 0, 1 => A 0 1 - A 0 0 * A 1 1 - 1
      | 1, 0 => 0
      | 1, 1 => -1 := by
  rfl

@[simp, grind =]
theorem threeUnitMidTwo_zero_zero (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitMidTwo A 0 0 = -1 := by rfl

@[simp, grind =]
theorem threeUnitMidTwo_zero_one (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitMidTwo A 0 1 = A 0 1 - A 0 0 * A 1 1 - 1 := by rfl

@[simp, grind =]
theorem threeUnitMidTwo_one_zero (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitMidTwo A 1 0 = 0 := by rfl

@[simp, grind =]
theorem threeUnitMidTwo_one_one (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitMidTwo A 1 1 = -1 := by rfl

/-- Third unit summand `[[1, 0], [c - 1, 1]]` in the explicit `2 × 2` three-unit decomposition of
`A = [[a, b], [c, d]]`. -/
def threeUnitRightTwo (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => A 1 0 - 1
    | 1, 1 => 1

/-- Definitional specification of `Matrix.threeUnitRightTwo`. -/
theorem threeUnitRightTwo_def (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    threeUnitRightTwo A i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => A 1 0 - 1
      | 1, 1 => 1 := by
  rfl

@[simp, grind =]
theorem threeUnitRightTwo_zero_zero (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitRightTwo A 0 0 = 1 := by rfl

@[simp, grind =]
theorem threeUnitRightTwo_zero_one (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitRightTwo A 0 1 = 0 := by rfl

@[simp, grind =]
theorem threeUnitRightTwo_one_zero (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitRightTwo A 1 0 = A 1 0 - 1 := by rfl

@[simp, grind =]
theorem threeUnitRightTwo_one_one (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitRightTwo A 1 1 = 1 := by rfl

private lemma neg_add_neg_add_add_eq_zero {x y : R} : (-x + -y) + (x + y) = 0 := by
  rw [add_assoc (-x) (-y) (x + y), ← add_assoc (-y) x y, add_comm (-y) x,
    add_assoc x (-y) y, neg_add_cancel, add_zero, neg_add_cancel]

/-- `Matrix.threeUnitLeftTwo A` is always a unit in `Matrix (Fin 2) (Fin 2) R`. -/
theorem isUnit_threeUnitLeftTwo (A : Matrix (Fin 2) (Fin 2) R) :
    IsUnit (threeUnitLeftTwo A) := by
  let inv : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -A 1 1
    | 0, 1 => A 1 1 * A 0 0 + 1
    | 1, 0 => 1
    | 1, 1 => -A 0 0
  have h1 : threeUnitLeftTwo A * inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv, mul_add, add_mul, mul_assoc]
  have h2 : inv * threeUnitLeftTwo A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv, mul_add, add_mul, mul_assoc,
        neg_add_neg_add_add_eq_zero]
  exact ⟨⟨threeUnitLeftTwo A, inv, h1, h2⟩, rfl⟩

/-- `Matrix.threeUnitMidTwo A` is always a unit in `Matrix (Fin 2) (Fin 2) R`. -/
theorem isUnit_threeUnitMidTwo (A : Matrix (Fin 2) (Fin 2) R) :
    IsUnit (threeUnitMidTwo A) := by
  let inv : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 0, 1 => -(A 0 1 - A 0 0 * A 1 1 - 1)
    | 1, 0 => 0
    | 1, 1 => -1
  have h1 : threeUnitMidTwo A * inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv]
  have h2 : inv * threeUnitMidTwo A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv]
  exact ⟨⟨threeUnitMidTwo A, inv, h1, h2⟩, rfl⟩

/-- `Matrix.threeUnitRightTwo A` is always a unit in `Matrix (Fin 2) (Fin 2) R`. -/
theorem isUnit_threeUnitRightTwo (A : Matrix (Fin 2) (Fin 2) R) :
    IsUnit (threeUnitRightTwo A) := by
  let inv : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => -(A 1 0 - 1)
    | 1, 1 => 1
  have h1 : threeUnitRightTwo A * inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv]
  have h2 : inv * threeUnitRightTwo A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv]
  exact ⟨⟨threeUnitRightTwo A, inv, h1, h2⟩, rfl⟩

/-- The explicit `2 × 2` three-unit summands add back to `A`. -/
@[simp, grind =]
theorem threeUnitLeftTwo_add_threeUnitMidTwo_add_threeUnitRightTwo
    (A : Matrix (Fin 2) (Fin 2) R) :
    threeUnitLeftTwo A + threeUnitMidTwo A + threeUnitRightTwo A = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_assoc, add_left_comm]

/-- Explicit `2 × 2` specialization of Henriksen's three-unit decomposition. -/
theorem exists_isUnit_add_isUnit_add_isUnit_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    ∃ U₁ U₂ U₃ : Matrix (Fin 2) (Fin 2) R,
      IsUnit U₁ ∧ IsUnit U₂ ∧ IsUnit U₃ ∧ A = U₁ + U₂ + U₃ :=
  ⟨threeUnitLeftTwo A, threeUnitMidTwo A, threeUnitRightTwo A,
    isUnit_threeUnitLeftTwo A, isUnit_threeUnitMidTwo A, isUnit_threeUnitRightTwo A,
    (threeUnitLeftTwo_add_threeUnitMidTwo_add_threeUnitRightTwo A).symm⟩

end ExplicitTwoByTwo

section Sharpness

private lemma int_entry_isUnit_fin_one {U : Matrix (Fin 1) (Fin 1) ℤ} (hU : IsUnit U) :
    U 0 0 = 1 ∨ U 0 0 = -1 := by
  rcases hU with ⟨u, rfl⟩
  have hmul : (u : Matrix (Fin 1) (Fin 1) ℤ) 0 0 *
      ((u⁻¹ : (Matrix (Fin 1) (Fin 1) ℤ)ˣ) : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = 1 := by
    have h := congrFun (congrFun u.mul_inv 0) 0
    simpa [Matrix.mul_apply] using h
  have hmul' : ((u⁻¹ : (Matrix (Fin 1) (Fin 1) ℤ)ˣ) : Matrix (Fin 1) (Fin 1) ℤ) 0 0 *
      (u : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = 1 := by
    have h := congrFun (congrFun u.inv_mul 0) 0
    simpa [Matrix.mul_apply] using h
  exact Int.isUnit_iff.mp
    ⟨⟨(u : Matrix (Fin 1) (Fin 1) ℤ) 0 0,
      ((u⁻¹ : (Matrix (Fin 1) (Fin 1) ℤ)ˣ) : Matrix (Fin 1) (Fin 1) ℤ) 0 0, hmul, hmul'⟩, rfl⟩

/-- **Sharpness at dimension `n = 1`**: over `ℤ`, the `1 × 1` matrix `4 • 1` cannot be written as
a sum of three units in `Matrix (Fin 1) (Fin 1) ℤ`. -/
theorem not_exists_isUnit_add_isUnit_add_isUnit_fin_one_int :
    ¬ ∃ U₁ U₂ U₃ : Matrix (Fin 1) (Fin 1) ℤ,
      IsUnit U₁ ∧ IsUnit U₂ ∧ IsUnit U₃ ∧
        (4 • (1 : Matrix (Fin 1) (Fin 1) ℤ)) = U₁ + U₂ + U₃ := by
  rintro ⟨U₁, U₂, U₃, h₁, h₂, h₃, hsum⟩
  have he : (4 : ℤ) = U₁ 0 0 + U₂ 0 0 + U₃ 0 0 := by
    have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ ↦ M 0 0) hsum
    simpa [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.add_apply] using h0
  rcases int_entry_isUnit_fin_one h₁ with h1 | h1 <;>
    rcases int_entry_isUnit_fin_one h₂ with h2 | h2 <;>
    rcases int_entry_isUnit_fin_one h₃ with h3 | h3 <;>
    omega

end Sharpness

end HenriksenThreeUnits

end Matrix
