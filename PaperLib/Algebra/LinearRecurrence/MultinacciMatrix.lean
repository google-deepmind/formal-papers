module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.Algebra.LinearRecurrence.Companion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bidirectional Multinacci Sequences and Generalized Fibonacci Matrices

This module develops the general theory of order-$n$ multinacci (generalized Fibonacci) sequences
$(t_k)_{k \in \mathbb{Z}}$ and their associated $n \times n$ generalized Fibonacci matrices $F_n^k$
over an arbitrary commutative ring $R$.

## Main declarations

* `LinearRecurrence.multinacciInitMatrix`: the initial $n \times n$ generalized Fibonacci matrix
  $F_n$ over a commutative ring $R$, with $1$s along the top row and subdiagonal.
* `LinearRecurrence.multinacciInitMatrixInv`: the explicit two-sided inverse $F_n^{-1}$.
* `LinearRecurrence.multinacciInitGL`: $F_n$ bundled as an element of $\mathrm{GL}_n(R)$.
* `LinearRecurrence.det_multinacciInitMatrix`: determinant formula $\det(F_n) = (-1)^{n-1}$ for
  $n > 0$.
* `LinearRecurrence.multinacci`: the bidirectional generalized Fibonacci sequence
  $(t_k)_{k \in \mathbb{Z}}$ of order $n$, together with initial values `multinacci_of_lt_pred` and
  `multinacci_pred`, forward recurrence `multinacci_add_order`, backward recurrence
  `multinacci_neg_recurrence`, bidirectional uniqueness `multinacci_unique`, and Fibonacci
  ($n = 2$) and tribonacci ($n = 3$) specializations.
* `LinearRecurrence.multinacciMatrix`: the explicit entry-sum matrix $F_n^k$ for $k \in \mathbb{Z}$
  over $R$, column formulas (`multinacciMatrix_col_zero`, `multinacciMatrix_col_one`,
  `multinacciMatrix_col_last`), $2 \times 2$ specialization `multinacciMatrix_two`, equality with
  integer powers $(F_n)^k$ in $\mathrm{GL}_n(R)$ (`multinacciMatrix_eq_multinacciInitGL_zpow`),
  exponent addition `multinacciMatrix_add`, direct inversion `inv_multinacciMatrix`, determinant
  formulas (`det_multinacciMatrix`, `det_multinacciMatrix_natCast`, `isUnit_det_multinacciMatrix`,
  `det_multinacciMatrix_ne_zero`), and the general linear group element `multinacciGL`.

## Source correspondence

* `def:multinacci-init`: `LinearRecurrence.multinacciInitMatrix`,
  `LinearRecurrence.multinacciInitMatrixInv`, `LinearRecurrence.multinacciInitGL`,
  `LinearRecurrence.det_multinacciInitMatrix`.
* `def:multinacci-seq`, `prop:multinacci-recurrence`: `LinearRecurrence.multinacci`,
  `LinearRecurrence.multinacci_of_lt_pred`, `LinearRecurrence.multinacci_pred`,
  `LinearRecurrence.multinacci_add_order`, `LinearRecurrence.multinacci_neg_recurrence`,
  `LinearRecurrence.multinacci_unique`, `LinearRecurrence.multinacci_two_natCast`,
  `LinearRecurrence.multinacci_three_zero`, `LinearRecurrence.multinacci_three_one`,
  `LinearRecurrence.multinacci_three_two`, `LinearRecurrence.multinacci_three_add_three`.
* `def:multinacci-matrix`, `thm:multinacci-matrix-zpow`, `cor:multinacci-matrix-inv-det`:
  `LinearRecurrence.multinacciMatrix`, `LinearRecurrence.multinacciMatrix_col_zero`,
  `LinearRecurrence.multinacciMatrix_col_one`, `LinearRecurrence.multinacciMatrix_col_last`,
  `LinearRecurrence.multinacciMatrix_two`, `LinearRecurrence.multinacciMatrix_zero`,
  `LinearRecurrence.multinacciMatrix_one`,
  `LinearRecurrence.multinacciMatrix_eq_multinacciInitGL_zpow`,
  `LinearRecurrence.multinacciMatrix_natCast`, `LinearRecurrence.multinacciMatrix_add`,
  `LinearRecurrence.multinacciMatrix_mul_neg`, `LinearRecurrence.multinacciMatrix_neg_mul`,
  `LinearRecurrence.inv_multinacciMatrix`, `LinearRecurrence.det_multinacciMatrix_natCast`,
  `LinearRecurrence.det_multinacciMatrix`, `LinearRecurrence.isUnit_det_multinacciMatrix`,
  `LinearRecurrence.det_multinacciMatrix_ne_zero`, `LinearRecurrence.multinacciGL`.

## References

* Munesh Kumari, Jagmohan Tanti, *On the role of the Fibonacci matrix as key in modified ECC*,
  arXiv:2112.11013 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix Polynomial

namespace LinearRecurrence

/-! ## Initial Generalized Fibonacci Matrix $F_n$ and its Inverse -/

/-- The initial generalized Fibonacci (multinacci) matrix $F_n$ of order $n$ over a commutative
ring $R$, with $1$s along the top row ($i = 0$) and the subdiagonal ($j + 1 = i$), and $0$s
elsewhere. -/
@[expose]
def multinacciInitMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then 1
    else if (j : ℕ) + 1 = (i : ℕ) then 1
    else 0

/-- Defining equation for `multinacciInitMatrix`. -/
theorem multinacciInitMatrix_def (n : ℕ) (R : Type*) [CommRing R] :
    multinacciInitMatrix n R = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) = 0 then 1
      else if (j : ℕ) + 1 = (i : ℕ) then 1
      else 0 := rfl

/-- Entry evaluation of `multinacciInitMatrix`. -/
@[simp, grind =]
theorem multinacciInitMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    multinacciInitMatrix n R i j =
      if (i : ℕ) = 0 then 1
      else if (j : ℕ) + 1 = (i : ℕ) then 1
      else 0 := rfl

/-- The explicit inverse matrix $F_n^{-1}$ of `multinacciInitMatrix n R` over a commutative ring
$R$, with $1$s on the superdiagonal ($j = i + 1$) in rows $i + 1 < n$, and
$(1, -1, \dots, -1)$ in the bottom row $i = n - 1$. -/
@[expose]
def multinacciInitMatrixInv (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 < n then
      if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
    else
      if (j : ℕ) = 0 then 1 else -1

/-- Defining equation for `multinacciInitMatrixInv`. -/
theorem multinacciInitMatrixInv_def (n : ℕ) (R : Type*) [CommRing R] :
    multinacciInitMatrixInv n R = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) + 1 < n then
        if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
      else
        if (j : ℕ) = 0 then 1 else -1 := rfl

/-- Entry evaluation of `multinacciInitMatrixInv`. -/
@[simp, grind =]
theorem multinacciInitMatrixInv_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    multinacciInitMatrixInv n R i j =
      if (i : ℕ) + 1 < n then
        if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
      else
        if (j : ℕ) = 0 then 1 else -1 := rfl

/-- Right-inverse identity $F_n F_n^{-1} = I_n$. -/
@[simp]
theorem multinacciInitMatrix_mul_inv (n : ℕ) (R : Type*) [CommRing R] :
    multinacciInitMatrix n R * multinacciInitMatrixInv n R = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hn : 0 < n := Nat.zero_le (i : ℕ) |>.trans_lt i.isLt
  by_cases hi : (i : ℕ) = 0
  · have hsum :
        (∑ j : Fin n, multinacciInitMatrix n R i j * multinacciInitMatrixInv n R j k) =
          ∑ j : Fin n, multinacciInitMatrixInv n R j k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hi]
    rw [hsum]
    let jLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jLast)]
    have hLast : multinacciInitMatrixInv n R jLast k = if (k : ℕ) = 0 then 1 else -1 := by
      have hnot : ¬ ((jLast : ℕ) + 1 < n) := by
        dsimp [jLast]
        omega
      simp [multinacciInitMatrixInv_apply, hnot]
    rw [hLast]
    by_cases hk : (k : ℕ) = 0
    · have hik : i = k := Fin.ext (by omega)
      rw [ite_eq_left hk, ite_eq_left hik]
      suffices hrest : ∑ j ∈ Finset.univ.erase jLast, multinacciInitMatrixInv n R j k = 0 by
        rw [hrest, add_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : j ≠ jLast := (Finset.mem_erase.mp hj).1
      have hjlt : (j : ℕ) + 1 < n := by
        have : (j : ℕ) ≠ n - 1 := fun hval ↦ hjne (Fin.ext hval)
        omega
      simp [multinacciInitMatrixInv_apply, hjlt, hk]
    · have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      rw [ite_eq_right hk, ite_eq_right hik]
      let jPrev : Fin n := ⟨(k : ℕ) - 1, by omega⟩
      have hjPrev_ne : jPrev ≠ jLast := by
        intro h
        have : (jPrev : ℕ) = (jLast : ℕ) := congrArg Fin.val h
        dsimp [jPrev, jLast] at this
        omega
      have hjPrev_mem : jPrev ∈ Finset.univ.erase jLast :=
        Finset.mem_erase.mpr ⟨hjPrev_ne, Finset.mem_univ jPrev⟩
      rw [Finset.sum_eq_single jPrev]
      · have hjPrev_lt : (jPrev : ℕ) + 1 < n := by
          dsimp [jPrev]
          omega
        have hjPrev_eq : (k : ℕ) = (jPrev : ℕ) + 1 := by
          dsimp [jPrev]
          omega
        simp [multinacciInitMatrixInv_apply, hjPrev_lt, hjPrev_eq]
      · intro j hj hne
        have hjne : j ≠ jLast := (Finset.mem_erase.mp hj).1
        have hjlt : (j : ℕ) + 1 < n := by
          have : (j : ℕ) ≠ n - 1 := fun hval ↦ hjne (Fin.ext hval)
          omega
        have hkne : (k : ℕ) ≠ (j : ℕ) + 1 := by
          intro hval
          apply hne
          ext
          dsimp [jPrev]
          omega
        simp [multinacciInitMatrixInv_apply, hjlt, hkne]
      · intro hnot
        exact False.elim (hnot hjPrev_mem)
  · let jPrev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single jPrev]
    · have hjPrev_eq : (jPrev : ℕ) + 1 = (i : ℕ) := by
        dsimp [jPrev]
        omega
      simp only [multinacciInitMatrix_apply, hi, ↓reduceIte, hjPrev_eq, one_mul,
        multinacciInitMatrixInv_apply]
      by_cases hik : i = k
      · subst hik
        simp
      · have hval : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hik (Fin.ext h.symm)
        simp [hik, hval]
    · intro j _ hne
      have hj_ne : (j : ℕ) + 1 ≠ (i : ℕ) := by
        intro hval
        apply hne
        ext
        dsimp [jPrev]
        omega
      simp [multinacciInitMatrix_apply, hi, hj_ne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ jPrev))

/-- Left-inverse identity $F_n^{-1} F_n = I_n$. -/
@[simp]
theorem multinacciInitMatrixInv_mul (n : ℕ) (R : Type*) [CommRing R] :
    multinacciInitMatrixInv n R * multinacciInitMatrix n R = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hn : 0 < n := Nat.zero_le (i : ℕ) |>.trans_lt i.isLt
  by_cases hi : (i : ℕ) + 1 < n
  · let jNext : Fin n := ⟨(i : ℕ) + 1, hi⟩
    rw [Finset.sum_eq_single jNext]
    · have hjNext_ne : (jNext : ℕ) ≠ 0 := by
        dsimp [jNext]
        omega
      simp only [multinacciInitMatrixInv_apply, hi, ↓reduceIte, jNext, one_mul,
        multinacciInitMatrix_apply, hjNext_ne, Nat.add_right_cancel_iff]
      by_cases hik : i = k
      · subst hik
        simp
      · have hval : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hik (Fin.ext h.symm)
        simp [hik, hval]
    · intro j _ hne
      have hj_ne : (j : ℕ) ≠ (i : ℕ) + 1 := fun hval ↦ hne (Fin.ext hval)
      simp [multinacciInitMatrixInv_apply, hi, hj_ne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ jNext))
  · have hi_eq : (i : ℕ) = n - 1 := by omega
    let jZero : Fin n := ⟨0, hn⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jZero)]
    have hZero :
        multinacciInitMatrixInv n R i jZero * multinacciInitMatrix n R jZero k = 1 := by
      simp [multinacciInitMatrixInv_apply, hi, multinacciInitMatrix_apply, jZero]
    rw [hZero]
    by_cases hk : (k : ℕ) + 1 < n
    · have hik : i ≠ k := by
        intro h
        have : (i : ℕ) = (k : ℕ) := congrArg Fin.val h
        omega
      rw [ite_eq_right hik]
      let jNext : Fin n := ⟨(k : ℕ) + 1, hk⟩
      have hjNext_ne : jNext ≠ jZero := by
        intro h
        have : (jNext : ℕ) = 0 := congrArg Fin.val h
        dsimp [jNext] at this
        omega
      have hjNext_mem : jNext ∈ Finset.univ.erase jZero :=
        Finset.mem_erase.mpr ⟨hjNext_ne, Finset.mem_univ jNext⟩
      rw [Finset.sum_eq_single jNext]
      · simp [multinacciInitMatrixInv_apply, hi, multinacciInitMatrix_apply, jNext]
      · intro j hj hne
        have hj_ne0 : (j : ℕ) ≠ 0 := by
          intro hval
          exact (Finset.mem_erase.mp hj).1 (Fin.ext hval)
        have hkj_ne : (k : ℕ) + 1 ≠ (j : ℕ) := fun hval ↦ hne (Fin.ext hval.symm)
        simp [multinacciInitMatrix_apply, hj_ne0, hkj_ne]
      · intro hnot
        exact False.elim (hnot hjNext_mem)
    · have hik : i = k := Fin.ext (by omega)
      rw [ite_eq_left hik]
      suffices hrest :
          ∑ j ∈ Finset.univ.erase jZero,
            multinacciInitMatrixInv n R i j * multinacciInitMatrix n R j k = 0 by
        rw [hrest, add_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ne0 : (j : ℕ) ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hval)
      have hkj_ne : (k : ℕ) + 1 ≠ (j : ℕ) := by
        have := j.isLt
        omega
      simp [multinacciInitMatrix_apply, hj_ne0, hkj_ne]

/-- The initial generalized Fibonacci matrix $F_n$ bundled as an element of the general linear
group $\mathrm{GL}_n(R)$. -/
@[expose]
def multinacciInitGL (n : ℕ) (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨multinacciInitMatrix n R, multinacciInitMatrixInv n R,
    multinacciInitMatrix_mul_inv n R, multinacciInitMatrixInv_mul n R⟩

/-- Coercing `multinacciInitGL n R` to a matrix recovers `multinacciInitMatrix n R`. -/
@[simp, grind =]
theorem coe_multinacciInitGL (n : ℕ) (R : Type*) [CommRing R] :
    ((multinacciInitGL n R : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      multinacciInitMatrix n R := rfl

/-- Coercing `(multinacciInitGL n R)⁻¹` to a matrix recovers `multinacciInitMatrixInv n R`. -/
@[grind =]
theorem coe_multinacciInitGL_inv (n : ℕ) (R : Type*) [CommRing R] :
    (((multinacciInitGL n R)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = multinacciInitMatrixInv n R := rfl

/-- Ring homomorphisms map `multinacciInitMatrix n R` to `multinacciInitMatrix n S`. -/
@[simp]
theorem map_multinacciInitMatrix (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (multinacciInitMatrix n R).map f = multinacciInitMatrix n S := by
  ext i j
  simp only [Matrix.map_apply, multinacciInitMatrix_apply]
  split_ifs <;> simp

/-- Ring homomorphisms map `multinacciInitMatrixInv n R` to `multinacciInitMatrixInv n S`. -/
@[simp]
theorem map_multinacciInitMatrixInv (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (multinacciInitMatrixInv n R).map f = multinacciInitMatrixInv n S := by
  ext i j
  simp only [Matrix.map_apply, multinacciInitMatrixInv_apply]
  split_ifs <;> simp

/-- Ring homomorphisms preserve `multinacciInitGL` under `Matrix.GeneralLinearGroup.map`. -/
@[simp]
theorem map_multinacciInitGL (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (multinacciInitGL n R) = multinacciInitGL n S := by
  ext i j
  change (multinacciInitMatrix n R).map f i j = multinacciInitMatrix n S i j
  rw [map_multinacciInitMatrix]

/-- Conjugating the companion matrix of the order-$n$ multinacci recurrence by `Fin.revPerm`
yields `multinacciInitMatrix n R`. -/
private lemma multinacciInitMatrix_eq_submatrix_companionMatrix (n : ℕ) (R : Type*) [CommRing R] :
    multinacciInitMatrix n R =
      (LinearRecurrence.companionMatrix ⟨n, fun _ ↦ (1 : R)⟩).submatrix
        Fin.revPerm Fin.revPerm := by
  ext i j
  rw [Matrix.submatrix_apply, Fin.revPerm_apply, Fin.revPerm_apply, multinacciInitMatrix_apply]
  by_cases hi : (i : ℕ) = 0
  · have hnot : ¬ ((i.rev : ℕ) + 1 < n) := by
      rw [Fin.val_rev, hi]
      have := i.isLt
      omega
    rw [ite_eq_left hi, LinearRecurrence.companionMatrix_apply_of_not_lt _ hnot]
  · have hlt : (i.rev : ℕ) + 1 < n := by
      rw [Fin.val_rev]
      have := i.isLt
      omega
    rw [ite_eq_right hi, LinearRecurrence.companionMatrix_apply_of_lt _ hlt]
    by_cases hji : (j : ℕ) + 1 = (i : ℕ)
    · have hrev : (⟨(i.rev : ℕ) + 1, hlt⟩ : Fin n) = j.rev := by
        ext
        simp only [Fin.val_rev]
        have := i.isLt
        omega
      rw [ite_eq_left hji, ite_eq_left hrev]
    · have hrev : (⟨(i.rev : ℕ) + 1, hlt⟩ : Fin n) ≠ j.rev := by
        intro h
        apply hji
        have hval : (i.rev : ℕ) + 1 = (j.rev : ℕ) := congrArg Fin.val h
        simp only [Fin.val_rev] at hval
        have := i.isLt
        have := j.isLt
        omega
      rw [ite_eq_right hji, ite_eq_right hrev]

/-- For $n > 0$, the determinant of the initial generalized Fibonacci matrix $F_n$ is
$\det(F_n) = (-1)^{n-1}$. -/
theorem det_multinacciInitMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    (multinacciInitMatrix n R).det = (-1 : R) ^ (n - 1) := by
  let E : LinearRecurrence R := ⟨n, fun _ ↦ 1⟩
  rw [multinacciInitMatrix_eq_submatrix_companionMatrix,
    Matrix.det_submatrix_equiv_self Fin.revPerm, LinearRecurrence.det_companionMatrix]
  have hc0 : E.charPoly.coeff 0 = -1 := by
    rw [LinearRecurrence.charPoly, coeff_sub, coeff_monomial_apply, ite_eq_right hn.ne, zero_sub,
      finsetSum_coeff, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [E]
    · intro i _ hne
      rw [coeff_monomial_apply, ite_eq_right (fun hval ↦ hne (Fin.ext hval.symm))]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [hc0]
  have hn_eq : E.order = (n - 1) + 1 := by
    change n = (n - 1) + 1
    omega
  rw [hn_eq, pow_succ, mul_assoc, neg_one_mul, neg_neg, mul_one]

/-! ## Bidirectional Generalized Fibonacci (Multinacci) Sequence -/

/-- Multiplying any $n \times n$ matrix $A$ on the left by `multinacciInitMatrix n R` evaluates
the top row ($i = 0$) as the column sum $\sum_{r : \mathrm{Fin}\, n} A_{r, j}$. -/
private lemma multinacciInitMatrix_mul_apply_zero {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    (multinacciInitMatrix n R * A) ⟨0, hn⟩ j = ∑ r : Fin n, A r j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [multinacciInitMatrix_apply]

/-- Multiplying any $n \times n$ matrix $A$ on the left by `multinacciInitMatrix n R` shifts
sub-top rows down by one index: $(F_n A)_{i+1, j} = A_{i, j}$. -/
private lemma multinacciInitMatrix_mul_apply_succ {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {i : ℕ} (hi : i + 1 < n) (j : Fin n) :
    (multinacciInitMatrix n R * A) ⟨i + 1, hi⟩ j = A ⟨i, Nat.lt_of_succ_lt hi⟩ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, Nat.lt_of_succ_lt hi⟩]
  · simp [multinacciInitMatrix_apply]
  · intro r _ hne
    have hr : (r : ℕ) ≠ i := fun h ↦ hne (Fin.ext h)
    simp [multinacciInitMatrix_apply, hr]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- In any integer power $(F_n)^s$ ($s \in \mathbb{Z}$) of `multinacciInitGL n R`, row $i$ equals
row $0$ of $(F_n)^{s - i}$. -/
private lemma multinacciInitGL_zpow_apply_eq_zero_row {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (s : ℤ) (i j : Fin n) :
    ((multinacciInitGL n R ^ s).val) i j =
      ((multinacciInitGL n R ^ (s - (i : ℤ))).val) ⟨0, hn⟩ j := by
  obtain ⟨m, hm⟩ := i
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hstep : ((multinacciInitGL n R ^ s).val) =
        multinacciInitMatrix n R * ((multinacciInitGL n R ^ (s - 1)).val) := by
      have hpow : multinacciInitGL n R ^ s =
          multinacciInitGL n R * multinacciInitGL n R ^ (s - 1) := by
        rw [← zpow_one_add, add_sub_cancel]
      exact congrArg Units.val hpow
    rw [hstep, multinacciInitMatrix_mul_apply_succ _ hm, ih (s - 1) (Nat.lt_of_succ_lt hm)]
    refine congrArg (fun t ↦ ((multinacciInitGL n R ^ t).val) ⟨0, hn⟩ j) ?_
    push_cast
    ring

/-- The bidirectional generalized Fibonacci (multinacci) sequence $(t_k)_{k \in \mathbb{Z}}$ of
order $n$, defined for $n > 0$ by the $(0, 0)$ entry of $(F_n)^{k - (n - 1)}$ in
$\mathrm{GL}_n(\mathbb{Z})$ (and $0$ when $n = 0$). -/
@[expose]
def multinacci (n : ℕ) (k : ℤ) : ℤ :=
  if hn : 0 < n then
    ((multinacciInitGL n ℤ ^ (k - ((n : ℤ) - 1))).val) ⟨0, hn⟩ ⟨0, hn⟩
  else 0

/-- Defining equation for `multinacci`. -/
theorem multinacci_def (n : ℕ) (k : ℤ) :
    multinacci n k =
      if hn : 0 < n then
        ((multinacciInitGL n ℤ ^ (k - ((n : ℤ) - 1))).val) ⟨0, hn⟩ ⟨0, hn⟩
      else 0 := rfl

/-- Column $0$ of $(F_n)^s$ over $\mathbb{Z}$ gives the window of multinacci terms
$i \mapsto t_{s + n - 1 - i}$. -/
private lemma multinacciInitGL_int_zpow_col_zero {n : ℕ} (hn : 0 < n) (s : ℤ) (i : Fin n) :
    ((multinacciInitGL n ℤ ^ s).val) i ⟨0, hn⟩ = multinacci n (s + (n : ℤ) - 1 - (i : ℤ)) := by
  rw [multinacciInitGL_zpow_apply_eq_zero_row hn, multinacci, dite_eq_left hn]
  refine congrArg (fun t ↦ ((multinacciInitGL n ℤ ^ t).val) ⟨0, hn⟩ ⟨0, hn⟩) ?_
  ring

/-- Initial conditions $t_0 = t_1 = \dots = t_{n-2} = 0$ for the generalized Fibonacci sequence of
order $n$. -/
theorem multinacci_of_lt_pred {n : ℕ} {i : ℕ} (hi : i + 1 < n) :
    multinacci n (i : ℤ) = 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  let r : Fin n := ⟨n - 1 - i, by omega⟩
  have hval : (i : ℤ) = 0 + (n : ℤ) - 1 - (r : ℤ) := by
    dsimp [r]
    omega
  rw [hval, ← multinacciInitGL_int_zpow_col_zero hn 0 r]
  have hr0 : r ≠ ⟨0, hn⟩ := by
    intro h
    have : (r : ℕ) = 0 := congrArg Fin.val h
    dsimp [r] at this
    omega
  simp [hr0]

/-- Initial condition $t_{n-1} = 1$ for the generalized Fibonacci sequence of positive order $n$. -/
@[simp]
theorem multinacci_pred {n : ℕ} (hn : 0 < n) :
    multinacci n ((n : ℤ) - 1) = 1 := by
  have h := multinacciInitGL_int_zpow_col_zero hn 0 ⟨0, hn⟩
  simpa using h.symm

/-- Forward recurrence relation $t_{k+n} = \sum_{j=0}^{n-1} t_{k+j}$ for the generalized Fibonacci
sequence of positive order $n$, valid for all $k \in \mathbb{Z}$. -/
theorem multinacci_add_order {n : ℕ} (hn : 0 < n) (k : ℤ) :
    multinacci n (k + (n : ℤ)) = ∑ j : Fin n, multinacci n (k + (j : ℤ)) := by
  have hstep :
      ((multinacciInitGL n ℤ ^ (k + 1)).val) ⟨0, hn⟩ ⟨0, hn⟩ =
        ∑ r : Fin n, ((multinacciInitGL n ℤ ^ k).val) r ⟨0, hn⟩ := by
    have hpow : multinacciInitGL n ℤ ^ (k + 1) =
        multinacciInitGL n ℤ * multinacciInitGL n ℤ ^ k := by
      rw [← zpow_one_add, add_comm 1 k]
    have hval : ((multinacciInitGL n ℤ ^ (k + 1)).val) =
        multinacciInitMatrix n ℤ * ((multinacciInitGL n ℤ ^ k).val) :=
      congrArg Units.val hpow
    rw [hval, multinacciInitMatrix_mul_apply_zero hn]
  have hLHS :
      ((multinacciInitGL n ℤ ^ (k + 1)).val) ⟨0, hn⟩ ⟨0, hn⟩ = multinacci n (k + (n : ℤ)) := by
    rw [multinacciInitGL_int_zpow_col_zero hn (k + 1) ⟨0, hn⟩]
    refine congrArg (multinacci n) (by push_cast; ring)
  rw [← hLHS, hstep]
  simp_rw [multinacciInitGL_int_zpow_col_zero hn k]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (multinacci n) ?_
  rw [Fin.revPerm_apply, Fin.val_rev]
  have := j.isLt
  omega

/-- Backward recurrence relation $t_{-k} = t_{-k+n} - \sum_{j=1}^{n-1} t_{-k+j}$ for the
generalized Fibonacci sequence of positive order $n$, valid for all $k \in \mathbb{Z}$. -/
theorem multinacci_neg_recurrence {n : ℕ} (hn : 0 < n) (k : ℤ) :
    multinacci n (-k) =
      multinacci n (-k + (n : ℤ)) - ∑ j ∈ Finset.Ico 1 n, multinacci n (-k + (j : ℤ)) := by
  have hrec := multinacci_add_order hn (-k)
  have hsum :
      (∑ j : Fin n, multinacci n (-k + (j : ℤ))) =
        multinacci n (-k) + ∑ j ∈ Finset.Ico 1 n, multinacci n (-k + (j : ℤ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ multinacci n (-k + (m : ℤ))) n]
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, add_zero]
  linarith

/-- Bidirectional uniqueness of the order-$n$ multinacci sequence: any two-sided sequence
$s : \mathbb{Z} \to \mathbb{Z}$ satisfying the initial conditions
$s_0 = \dots = s_{n-2} = 0$, $s_{n-1} = 1$, and the recurrence
$s_{k+n} = \sum_{j=0}^{n-1} s_{k+j}$ for all $k \in \mathbb{Z}$ coincides with `multinacci n`. -/
theorem multinacci_unique {n : ℕ} (hn : 0 < n) {s : ℤ → ℤ}
    (hinit0 : ∀ i : ℕ, i + 1 < n → s (i : ℤ) = 0)
    (hinit1 : s ((n : ℤ) - 1) = 1)
    (hrec : ∀ k : ℤ, s (k + (n : ℤ)) = ∑ j : Fin n, s (k + (j : ℤ))) :
    ∀ k : ℤ, s k = multinacci n k := by
  have hnonneg : ∀ m : ℕ, s (m : ℤ) = multinacci n (m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < n
      · by_cases hlt : m + 1 < n
        · rw [hinit0 m hlt, multinacci_of_lt_pred hlt]
        · have hmeq : (m : ℤ) = (n : ℤ) - 1 := by omega
          rw [hmeq, hinit1, multinacci_pred hn]
      · have hsub : (m : ℤ) = ((m - n : ℕ) : ℤ) + (n : ℤ) := by omega
        rw [hsub, hrec, multinacci_add_order hn]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have harg : ((m - n : ℕ) : ℤ) + (j : ℤ) = ((m - n + (j : ℕ) : ℕ) : ℤ) := by push_cast; ring
        rw [harg]
        exact ih (m - n + (j : ℕ)) (by have := j.isLt; omega)
  have hneg : ∀ m : ℕ, s (-(m : ℤ)) = multinacci n (-(m : ℤ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · simpa using hnonneg 0
      · have hshift : ∀ j : Fin n, 0 < (j : ℕ) →
            s (-((m + 1 : ℕ) : ℤ) + (j : ℤ)) = multinacci n (-((m + 1 : ℕ) : ℤ) + (j : ℤ)) := by
          intro j hj
          by_cases hle : m + 1 ≤ (j : ℕ)
          · have harg : -((m + 1 : ℕ) : ℤ) + (j : ℤ) = (((j : ℕ) - (m + 1) : ℕ) : ℤ) := by omega
            rw [harg]
            exact hnonneg ((j : ℕ) - (m + 1))
          · have harg : -((m + 1 : ℕ) : ℤ) + (j : ℤ) = -(((m + 1 - (j : ℕ) : ℕ) : ℤ)) := by omega
            rw [harg]
            exact ih (m + 1 - (j : ℕ)) (by omega)
        have htop : s (-((m + 1 : ℕ) : ℤ) + (n : ℤ)) =
            multinacci n (-((m + 1 : ℕ) : ℤ) + (n : ℤ)) := by
          by_cases hle : m + 1 ≤ n
          · have harg : -((m + 1 : ℕ) : ℤ) + (n : ℤ) = ((n - (m + 1) : ℕ) : ℤ) := by omega
            rw [harg]
            exact hnonneg (n - (m + 1))
          · have harg : -((m + 1 : ℕ) : ℤ) + (n : ℤ) = -(((m + 1 - n : ℕ) : ℤ)) := by omega
            rw [harg]
            exact ih (m + 1 - n) (by omega)
        have h1 := hrec (-((m + 1 : ℕ) : ℤ))
        have h2 := multinacci_add_order hn (-((m + 1 : ℕ) : ℤ))
        have hsum_eq :
            ∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), s (-((m + 1 : ℕ) : ℤ) + (j : ℤ)) =
              ∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
                multinacci n (-((m + 1 : ℕ) : ℤ) + (j : ℤ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ hshift j ?_
          have hne : j ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hj).1
          have : (j : ℕ) ≠ 0 := fun hv ↦ hne (Fin.ext hv)
          omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))] at h1 h2
        simp only [Nat.cast_zero, add_zero] at h1 h2
        linarith
  intro k
  cases k with
  | ofNat m => exact hnonneg m
  | negSucc m =>
    have hneg_eq : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hneg_eq]
    exact hneg (m + 1)

/-- For $n = 2$, the non-negative terms of the multinacci sequence coincide with the classical
Fibonacci numbers `Nat.fib k`. -/
theorem multinacci_two_natCast (k : ℕ) :
    multinacci 2 (k : ℤ) = (Nat.fib k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact multinacci_of_lt_pred (by decide)
    · simpa using multinacci_pred (n := 2) (by decide)
    · have hrec := multinacci_add_order (n := 2) (by decide) (k : ℤ)
      rw [Fin.sum_univ_two] at hrec
      simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, ← Nat.cast_add] at hrec
      rw [hrec, ih k (by omega), ih (k + 1) (by omega), Nat.fib_add_two, Nat.cast_add]

/-- First initial value $t_0 = 0$ of the tribonacci sequence ($n = 3$). -/
@[simp]
theorem multinacci_three_zero : multinacci 3 0 = 0 :=
  multinacci_of_lt_pred (i := 0) (by decide)

/-- Second initial value $t_1 = 0$ of the tribonacci sequence ($n = 3$). -/
@[simp]
theorem multinacci_three_one : multinacci 3 1 = 0 :=
  multinacci_of_lt_pred (i := 1) (by decide)

/-- Third initial value $t_2 = 1$ of the tribonacci sequence ($n = 3$). -/
@[simp]
theorem multinacci_three_two : multinacci 3 2 = 1 :=
  multinacci_pred (n := 3) (by decide)

/-- Tribonacci recurrence $t_{k+3} = t_k + t_{k+1} + t_{k+2}$ for $n = 3$. -/
theorem multinacci_three_add_three (k : ℤ) :
    multinacci 3 (k + 3) = multinacci 3 k + multinacci 3 (k + 1) + multinacci 3 (k + 2) := by
  simpa [Fin.sum_univ_three, add_assoc] using
    multinacci_add_order (n := 3) (by decide) k

/-! ## Generalized Fibonacci (Multinacci) Matrix $F_n^k$ -/

/-- The generalized Fibonacci (multinacci) matrix $F_n^k$ of order $n$ and exponent
$k \in \mathbb{Z}$ over a commutative ring $R$, defined explicitly by the multinacci entry sums:
$(F_n^k)_{i, j} = \sum_{m=1}^{n-j} t_{k - m + n - 1 - i}$. -/
@[expose]
def multinacciMatrix (n : ℕ) (R : Type*) [CommRing R] (k : ℤ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    ∑ m ∈ Finset.Icc 1 (n - (j : ℕ)),
      (multinacci n (k - (m : ℤ) + (n : ℤ) - 1 - (i : ℤ)) : R)

/-- Defining equation for `multinacciMatrix`. -/
theorem multinacciMatrix_def (n : ℕ) (R : Type*) [CommRing R] (k : ℤ) :
    multinacciMatrix n R k = Matrix.of fun (i j : Fin n) ↦
      ∑ m ∈ Finset.Icc 1 (n - (j : ℕ)),
        (multinacci n (k - (m : ℤ) + (n : ℤ) - 1 - (i : ℤ)) : R) := rfl

/-- Entry evaluation of `multinacciMatrix`. -/
@[simp, grind =]
theorem multinacciMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (k : ℤ) (i j : Fin n) :
    multinacciMatrix n R k i j =
      ∑ m ∈ Finset.Icc 1 (n - (j : ℕ)),
        (multinacci n (k - (m : ℤ) + (n : ℤ) - 1 - (i : ℤ)) : R) := rfl

/-- Ring homomorphisms map `multinacciMatrix n R k` to `multinacciMatrix n S k`. -/
@[simp]
theorem map_multinacciMatrix (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : ℤ) :
    (multinacciMatrix n R k).map f = multinacciMatrix n S k := by
  ext i j
  simp [multinacciMatrix_apply]

/-- Reindexing a sum over `Finset.Icc 1 n` to a sum over `Fin n` by reversal $j \mapsto n - j$. -/
private lemma sum_Icc_one_eq_sum_fin {n : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ j : Fin n, f (n - (j : ℕ)) := by
  refine Finset.sum_bij (fun m hm ↦ ⟨n - m, by
    rw [Finset.mem_Icc] at hm
    omega⟩) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_univ _
  · intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_Icc] at hm₁ hm₂
    have hval : n - m₁ = n - m₂ := congrArg Fin.val h
    omega
  · intro j _
    refine ⟨n - (j : ℕ), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have := j.isLt
      omega
    · ext
      dsimp
      have := j.isLt
      omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    dsimp
    exact congrArg f (by omega)

/-- The first column ($j = 0$) of the generalized Fibonacci matrix $F_n^k$ has entries
$(F_n^k)_{i, 0} = t_{k + n - 1 - i}$. -/
theorem multinacciMatrix_col_zero {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ)
    (i : Fin n) :
    multinacciMatrix n R k i ⟨0, hn⟩ = (multinacci n (k + (n : ℤ) - 1 - (i : ℤ)) : R) := by
  rw [multinacciMatrix_apply]
  simp only [Nat.sub_zero]
  rw [sum_Icc_one_eq_sum_fin]
  have hrec := congrArg (Int.cast (R := R)) (multinacci_add_order hn (k - 1 - (i : ℤ)))
  have harg : k - 1 - (i : ℤ) + (n : ℤ) = k + (n : ℤ) - 1 - (i : ℤ) := by ring
  rw [harg, Int.cast_sum] at hrec
  rw [hrec]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun t ↦ (multinacci n t : R)) ?_
  have := j.isLt
  omega

/-- The second column ($j = 1$) of $F_n^k$ for $n > 1$ has entries
$(F_n^k)_{i, 1} = \sum_{m=1}^{n-1} t_{k - m + n - 1 - i}$. -/
theorem multinacciMatrix_col_one {n : ℕ} (hn : 1 < n) (R : Type*) [CommRing R] (k : ℤ)
    (i : Fin n) :
    multinacciMatrix n R k i ⟨1, hn⟩ =
      ∑ m ∈ Finset.Icc 1 (n - 1), (multinacci n (k - (m : ℤ) + (n : ℤ) - 1 - (i : ℤ)) : R) := rfl

/-- The last column ($j = n - 1$) of the generalized Fibonacci matrix $F_n^k$ has entries
$(F_n^k)_{i, n-1} = t_{k + n - 2 - i}$. -/
theorem multinacciMatrix_col_last {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ)
    (i : Fin n) :
    multinacciMatrix n R k i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      (multinacci n (k + (n : ℤ) - 2 - (i : ℤ)) : R) := by
  rw [multinacciMatrix_apply]
  have hsub : n - (n - 1) = 1 := by omega
  simp only [hsub, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
  exact congrArg (fun t ↦ (multinacci n t : R)) (by ring)

/-- Peeling off the $m = 1$ term from a sum over `Finset.Icc 1 (d + 1)`. -/
private lemma sum_Icc_one_succ {R : Type*} [AddCommMonoid R] (d : ℕ) (f : ℤ → R) :
    ∑ m ∈ Finset.Icc 1 (d + 1), f (m : ℤ) =
      f 1 + ∑ m ∈ Finset.Icc 1 d, f ((m : ℤ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      Nat.cast_add, Nat.cast_one, add_assoc]

/-- Multiplying `multinacciMatrix n R k` on the left by `multinacciInitMatrix n R` shifts the
exponent $k$ to $k + 1$. -/
theorem multinacciInitMatrix_mul_multinacciMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R]
    (k : ℤ) :
    multinacciInitMatrix n R * multinacciMatrix n R k = multinacciMatrix n R (k + 1) := by
  ext i j
  obtain ⟨m, hm⟩ := i
  rcases m with _ | m
  · rw [multinacciInitMatrix_mul_apply_zero hn, multinacciMatrix_apply]
    simp_rw [multinacciMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrec := congrArg (Int.cast (R := R)) (multinacci_add_order hn (k - (r : ℤ)))
    rw [Int.cast_sum, ← Equiv.sum_comp Fin.revPerm] at hrec
    have hLHS :
        (multinacci n (k + 1 - (r : ℤ) + (n : ℤ) - 1 - ((⟨0, hn⟩ : Fin n) : ℤ)) : R) =
          (multinacci n (k - (r : ℤ) + (n : ℤ)) : R) :=
      congrArg (fun t ↦ (multinacci n t : R)) (by push_cast; ring)
    rw [hLHS, hrec]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (fun t ↦ (multinacci n t : R)) ?_
    rw [Fin.revPerm_apply, Fin.val_rev]
    have hs : (s : ℕ) + 1 ≤ n := s.isLt
    rw [Nat.cast_sub hs, Nat.cast_add, Nat.cast_one]
    ring
  · rw [multinacciInitMatrix_mul_apply_succ _ hm, multinacciMatrix_apply, multinacciMatrix_apply]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (fun t ↦ (multinacci n t : R)) ?_
    push_cast
    ring

/-- At $k = 0$, the generalized Fibonacci matrix $F_n^0$ is the $n \times n$ identity matrix
$I_n$. -/
@[simp]
theorem multinacciMatrix_zero {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    multinacciMatrix n R 0 = 1 := by
  ext i j
  obtain ⟨mi, hmi⟩ := i
  induction mi generalizing j with
  | zero =>
    obtain ⟨mj, hmj⟩ := j
    rcases mj with _ | mj
    · rw [multinacciMatrix_col_zero hn]
      simp [multinacci_pred hn]
    · rw [multinacciMatrix_apply, Matrix.one_apply, ite_eq_right (by intro h; cases h)]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hm_le : m ≤ n - (mj + 1) := hm.2
      have harg : (0 : ℤ) - (m : ℤ) + (n : ℤ) - 1 - ((⟨0, hn⟩ : Fin n) : ℤ) =
          ((n - 1 - m : ℕ) : ℤ) := by
        push_cast
        omega
      rw [harg, multinacci_of_lt_pred (by omega), Int.cast_zero]
  | succ mi ih =>
    obtain ⟨mj, hmj⟩ := j
    rcases mj with _ | mj
    · rw [multinacciMatrix_col_zero hn, Matrix.one_apply, ite_eq_right (by intro h; cases h)]
      have harg : (0 : ℤ) + (n : ℤ) - 1 - ((⟨mi + 1, hmi⟩ : Fin n) : ℤ) =
          ((n - 2 - mi : ℕ) : ℤ) := by
        push_cast
        omega
      rw [harg, multinacci_of_lt_pred (by omega), Int.cast_zero]
    · have hstep :
          multinacciMatrix n R 0 ⟨mi, Nat.lt_of_succ_lt hmi⟩ ⟨mj, Nat.lt_of_succ_lt hmj⟩ =
            multinacciMatrix n R 0 ⟨mi + 1, hmi⟩ ⟨mj + 1, hmj⟩ := by
        rw [multinacciMatrix_apply, multinacciMatrix_apply]
        have hsub : n - mj = (n - (mj + 1)) + 1 := by omega
        rw [show (⟨mj, Nat.lt_of_succ_lt hmj⟩ : Fin n).val = mj from rfl,
          show (⟨mj + 1, hmj⟩ : Fin n).val = mj + 1 from rfl, hsub]
        let f : ℤ → R := fun t ↦ (multinacci n ((n : ℤ) - 1 - (mi : ℤ) - t) : R)
        have h1 :
            (∑ m ∈ Finset.Icc 1 (n - (mj + 1) + 1),
              (multinacci n (0 - (m : ℤ) + (n : ℤ) - 1 -
                ((⟨mi, Nat.lt_of_succ_lt hmi⟩ : Fin n) : ℤ)) : R)) =
              ∑ m ∈ Finset.Icc 1 (n - (mj + 1) + 1), f (m : ℤ) := by
          refine Finset.sum_congr rfl fun m _ ↦ congrArg (fun t ↦ (multinacci n t : R)) ?_
          push_cast
          ring
        have h2 :
            (∑ m ∈ Finset.Icc 1 (n - (mj + 1)),
              (multinacci n (0 - (m : ℤ) + (n : ℤ) - 1 -
                ((⟨mi + 1, hmi⟩ : Fin n) : ℤ)) : R)) =
              ∑ m ∈ Finset.Icc 1 (n - (mj + 1)), f ((m : ℤ) + 1) := by
          refine Finset.sum_congr rfl fun m _ ↦ congrArg (fun t ↦ (multinacci n t : R)) ?_
          push_cast
          ring
        rw [h1, h2, sum_Icc_one_succ]
        have hf1 : f 1 = 0 := by
          dsimp [f]
          have harg : (n : ℤ) - 1 - (mi : ℤ) - 1 = ((n - 2 - mi : ℕ) : ℤ) := by omega
          rw [harg, multinacci_of_lt_pred (by omega), Int.cast_zero]
        rw [hf1, zero_add]
      rw [← hstep, ih ⟨mj, Nat.lt_of_succ_lt hmj⟩, Matrix.one_apply, Matrix.one_apply]
      simp [Fin.ext_iff]

/-- The generalized Fibonacci matrix $F_n^k$ defined by multinacci entry sums coincides for every
$k \in \mathbb{Z}$ with the $k$-th integer power of `multinacciInitGL n R` in
$\mathrm{GL}_n(R)$. -/
theorem multinacciMatrix_eq_multinacciInitGL_zpow {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R]
    (k : ℤ) :
    multinacciMatrix n R k = ((multinacciInitGL n R ^ k).val) := by
  induction k using Int.induction_on with
  | zero => simp [multinacciMatrix_zero hn]
  | succ k ih =>
    rw [← multinacciInitMatrix_mul_multinacciMatrix hn, ih]
    have hpow : multinacciInitGL n R ^ ((k : ℤ) + 1) =
        multinacciInitGL n R * multinacciInitGL n R ^ (k : ℤ) := by
      rw [← zpow_one_add, add_comm 1 (k : ℤ)]
    exact (congrArg Units.val hpow).symm
  | pred k ih =>
    have hmul :
        multinacciInitMatrix n R * multinacciMatrix n R (-(k : ℤ) - 1) =
          multinacciInitMatrix n R * ((multinacciInitGL n R ^ (-(k : ℤ) - 1)).val) := by
      rw [multinacciInitMatrix_mul_multinacciMatrix hn, sub_add_cancel, ih]
      have hpow :
          multinacciInitGL n R ^ (-(k : ℤ)) =
            multinacciInitGL n R * multinacciInitGL n R ^ (-(k : ℤ) - 1) := by
        rw [← zpow_one_add, add_sub_cancel]
      exact congrArg Units.val hpow
    have hcancel := congrArg (multinacciInitMatrixInv n R * ·) hmul
    simpa [← Matrix.mul_assoc] using hcancel

/-- At $k = 1$, the generalized Fibonacci matrix $F_n^1$ equals `multinacciInitMatrix n R`. -/
@[simp]
theorem multinacciMatrix_one {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    multinacciMatrix n R 1 = multinacciInitMatrix n R := by
  rw [multinacciMatrix_eq_multinacciInitGL_zpow hn, zpow_one, coe_multinacciInitGL]

/-- For non-negative exponents $k \in \mathbb{N}$, $F_n^k$ equals the $k$-th matrix power of
`multinacciInitMatrix n R`. -/
theorem multinacciMatrix_natCast {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℕ) :
    multinacciMatrix n R (k : ℤ) = multinacciInitMatrix n R ^ k := by
  rw [multinacciMatrix_eq_multinacciInitGL_zpow hn, zpow_natCast, Units.val_pow_eq_pow_val,
    coe_multinacciInitGL]

/-- Exponent addition law $F_n^{k+l} = F_n^k F_n^l$ for generalized Fibonacci matrices
($k, l \in \mathbb{Z}$). -/
theorem multinacciMatrix_add {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k l : ℤ) :
    multinacciMatrix n R (k + l) = multinacciMatrix n R k * multinacciMatrix n R l := by
  rw [multinacciMatrix_eq_multinacciInitGL_zpow hn, multinacciMatrix_eq_multinacciInitGL_zpow hn,
    multinacciMatrix_eq_multinacciInitGL_zpow hn, zpow_add, Units.val_mul]

/-- Right-inverse identity $F_n^k F_n^{-k} = I_n$ for generalized Fibonacci matrices. -/
@[simp]
theorem multinacciMatrix_mul_neg {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    multinacciMatrix n R k * multinacciMatrix n R (-k) = 1 := by
  rw [← multinacciMatrix_add hn, add_neg_cancel, multinacciMatrix_zero hn]

/-- Left-inverse identity $F_n^{-k} F_n^k = I_n$ for generalized Fibonacci matrices. -/
@[simp]
theorem multinacciMatrix_neg_mul {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    multinacciMatrix n R (-k) * multinacciMatrix n R k = 1 := by
  rw [← multinacciMatrix_add hn, neg_add_cancel, multinacciMatrix_zero hn]

/-- The matrix inverse $(F_n^k)^{-1}$ of `multinacciMatrix n R k` is obtained directly by negating
the exponent to $F_n^{-k}$. -/
theorem inv_multinacciMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    (multinacciMatrix n R k)⁻¹ = multinacciMatrix n R (-k) :=
  Matrix.inv_eq_right_inv (multinacciMatrix_mul_neg hn R k)

/-- For $n > 0$ and $k \in \mathbb{N}$, the determinant of $F_n^k$ is
$\det(F_n^k) = (-1)^{k(n-1)}$. -/
theorem det_multinacciMatrix_natCast {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℕ) :
    (multinacciMatrix n R (k : ℤ)).det = (-1 : R) ^ (k * (n - 1)) := by
  rw [multinacciMatrix_natCast hn, Matrix.det_pow, det_multinacciInitMatrix hn, ← pow_mul, mul_comm]

/-- For $n > 0$ and any $k \in \mathbb{Z}$, the determinant of $F_n^k$ is
$\det(F_n^k) = (-1)^{|k|(n-1)}$. -/
theorem det_multinacciMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    (multinacciMatrix n R k).det = (-1 : R) ^ (k.natAbs * (n - 1)) := by
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    exact det_multinacciMatrix_natCast hn R k.natAbs
  · have hmul : (multinacciMatrix n R k).det * (multinacciMatrix n R (-k)).det = 1 := by
      rw [← Matrix.det_mul, multinacciMatrix_mul_neg hn, Matrix.det_one]
    have hneg : -k = (k.natAbs : ℤ) := by omega
    rw [hneg, det_multinacciMatrix_natCast hn] at hmul
    have hsq : ((-1 : R) ^ (k.natAbs * (n - 1))) * ((-1 : R) ^ (k.natAbs * (n - 1))) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      (multinacciMatrix n R k).det = (multinacciMatrix n R k).det * 1 := (mul_one _).symm
      _ = (multinacciMatrix n R k).det *
            (((-1 : R) ^ (k.natAbs * (n - 1))) * ((-1 : R) ^ (k.natAbs * (n - 1)))) := by
          rw [hsq]
      _ = ((multinacciMatrix n R k).det * ((-1 : R) ^ (k.natAbs * (n - 1)))) *
            ((-1 : R) ^ (k.natAbs * (n - 1))) := by
          ring
      _ = (-1 : R) ^ (k.natAbs * (n - 1)) := by
          rw [hmul, one_mul]

/-- The determinant of $F_n^k$ is a unit in $R$ for all $n > 0$ and $k \in \mathbb{Z}$. -/
theorem isUnit_det_multinacciMatrix {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    IsUnit (multinacciMatrix n R k).det := by
  rw [det_multinacciMatrix hn]
  exact isUnit_neg_one.pow _

/-- Over a nontrivial commutative ring $R$, the determinant of $F_n^k$ is nonzero for all
$n > 0$ and $k \in \mathbb{Z}$. -/
theorem det_multinacciMatrix_ne_zero {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] [Nontrivial R]
    (k : ℤ) :
    (multinacciMatrix n R k).det ≠ 0 :=
  (isUnit_det_multinacciMatrix hn R k).ne_zero

/-- The generalized Fibonacci matrix $F_n^k$ ($n > 0$, $k \in \mathbb{Z}$) bundled as an element
of $\mathrm{GL}_n(R)$ with explicit inverse $F_n^{-k}$. -/
@[expose]
def multinacciGL {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨multinacciMatrix n R k, multinacciMatrix n R (-k),
    multinacciMatrix_mul_neg hn R k, multinacciMatrix_neg_mul hn R k⟩

/-- Defining equation for `multinacciGL`. -/
theorem multinacciGL_def {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    multinacciGL hn R k =
      ⟨multinacciMatrix n R k, multinacciMatrix n R (-k),
        multinacciMatrix_mul_neg hn R k, multinacciMatrix_neg_mul hn R k⟩ := by
  rfl

/-- Coercing `multinacciGL hn R k` to a matrix recovers `multinacciMatrix n R k`. -/
@[simp, grind =]
theorem coe_multinacciGL {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    ((multinacciGL hn R k : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      multinacciMatrix n R k := by
  rfl

/-- Coercing `(multinacciGL hn R k)⁻¹` to a matrix recovers `multinacciMatrix n R (-k)`. -/
@[grind =]
theorem coe_multinacciGL_inv {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    (((multinacciGL hn R k)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      multinacciMatrix n R (-k) := by
  rfl

/-- In $\mathrm{GL}_n(R)$, `multinacciGL hn R k` coincides with `(multinacciInitGL n R) ^ k`. -/
theorem multinacciGL_eq_multinacciInitGL_zpow {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R]
    (k : ℤ) :
    multinacciGL hn R k = multinacciInitGL n R ^ k :=
  Units.ext (multinacciMatrix_eq_multinacciInitGL_zpow hn R k)

/-- At $k = 0$, `multinacciGL hn R 0` is the identity element of $\mathrm{GL}_n(R)$. -/
@[simp]
theorem multinacciGL_zero {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    multinacciGL hn R 0 = 1 := by
  rw [multinacciGL_eq_multinacciInitGL_zpow, zpow_zero]

/-- At $k = 1$, `multinacciGL hn R 1` is `multinacciInitGL n R`. -/
@[simp]
theorem multinacciGL_one {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    multinacciGL hn R 1 = multinacciInitGL n R := by
  rw [multinacciGL_eq_multinacciInitGL_zpow, zpow_one]

/-- Exponent addition law $F_n^{k+l} = F_n^k F_n^l$ in $\mathrm{GL}_n(R)$. -/
theorem multinacciGL_add {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k l : ℤ) :
    multinacciGL hn R (k + l) = multinacciGL hn R k * multinacciGL hn R l := by
  rw [multinacciGL_eq_multinacciInitGL_zpow, multinacciGL_eq_multinacciInitGL_zpow,
    multinacciGL_eq_multinacciInitGL_zpow, zpow_add]

/-- Negating the exponent inverts `multinacciGL hn R k` in $\mathrm{GL}_n(R)$. -/
@[simp]
theorem multinacciGL_neg {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] (k : ℤ) :
    multinacciGL hn R (-k) = (multinacciGL hn R k)⁻¹ := by
  rw [multinacciGL_eq_multinacciInitGL_zpow, multinacciGL_eq_multinacciInitGL_zpow, zpow_neg]

/-- Top-left entry $(0, 0)$ of $F_2^k$: $(F_2^k)_{0, 0} = t_{k+1}$. -/
theorem multinacciMatrix_two_zero_zero (R : Type*) [CommRing R] (k : ℤ) :
    multinacciMatrix 2 R k 0 0 = (multinacci 2 (k + 1) : R) := by
  change multinacciMatrix 2 R k 0 ⟨0, by decide⟩ = _
  rw [multinacciMatrix_col_zero (n := 2) (by decide) R k 0, Fin.val_zero]
  exact congrArg (fun t ↦ (multinacci 2 t : R)) (by push_cast; ring)

/-- Top-right entry $(0, 1)$ of $F_2^k$: $(F_2^k)_{0, 1} = t_k$. -/
theorem multinacciMatrix_two_zero_one (R : Type*) [CommRing R] (k : ℤ) :
    multinacciMatrix 2 R k 0 1 = (multinacci 2 k : R) := by
  change multinacciMatrix 2 R k 0 ⟨2 - 1, by decide⟩ = _
  rw [multinacciMatrix_col_last (n := 2) (by decide) R k 0, Fin.val_zero]
  exact congrArg (fun t ↦ (multinacci 2 t : R)) (by push_cast; ring)

/-- Bottom-left entry $(1, 0)$ of $F_2^k$: $(F_2^k)_{1, 0} = t_k$. -/
theorem multinacciMatrix_two_one_zero (R : Type*) [CommRing R] (k : ℤ) :
    multinacciMatrix 2 R k 1 0 = (multinacci 2 k : R) := by
  change multinacciMatrix 2 R k 1 ⟨0, by decide⟩ = _
  rw [multinacciMatrix_col_zero (n := 2) (by decide) R k 1, Fin.val_one]
  exact congrArg (fun t ↦ (multinacci 2 t : R)) (by push_cast; ring)

/-- Bottom-right entry $(1, 1)$ of $F_2^k$: $(F_2^k)_{1, 1} = t_{k-1}$. -/
theorem multinacciMatrix_two_one_one (R : Type*) [CommRing R] (k : ℤ) :
    multinacciMatrix 2 R k 1 1 = (multinacci 2 (k - 1) : R) := by
  change multinacciMatrix 2 R k 1 ⟨2 - 1, by decide⟩ = _
  rw [multinacciMatrix_col_last (n := 2) (by decide) R k 1, Fin.val_one]
  exact congrArg (fun t ↦ (multinacci 2 t : R)) (by push_cast; ring)

/-- For $n = 2$, the generalized Fibonacci matrix $F_2^k$ takes the classical $2 \times 2$
Fibonacci matrix form $\begin{bmatrix} t_{k+1} & t_k \\ t_k & t_{k-1} \end{bmatrix}$. -/
theorem multinacciMatrix_two (R : Type*) [CommRing R] (k : ℤ) :
    multinacciMatrix 2 R k =
      Matrix.of ![![(multinacci 2 (k + 1) : R), (multinacci 2 k : R)],
                  ![(multinacci 2 k : R), (multinacci 2 (k - 1) : R)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, multinacciMatrix_two_zero_zero,
      multinacciMatrix_two_zero_one, multinacciMatrix_two_one_zero,
      multinacciMatrix_two_one_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]

end LinearRecurrence
