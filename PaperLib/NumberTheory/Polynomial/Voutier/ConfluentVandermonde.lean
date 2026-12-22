module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.NumberTheory.Polynomial.Voutier.Rodrigues

import Mathlib.Tactic

/-!
# Generalized Confluent Vandermonde Determinant and Hadamard Inequality

This module establishes the matrix-algebra foundation for Voutier's confluent Vandermonde
interpolation determinant (1996, §§3–4):

1. **Exact confluent Vandermonde determinant (`det_cvMat`)**: for any block list `L` of `(a, m)`
   pairs over a commutative ring `R`, the generalized confluent Vandermonde matrix with binomial
   rows `C(j, u) * a^(j - u)` (`0 ≤ u < m`) has exact determinant
   `∏_{block p < block q} (a_q - a_p)^(m_p * m_q)`.
2. **Discrete Rodrigues row-reduction (`det_rodriguesCVMatGen`, `det_rodriguesCVMat`)**: over any
   field of characteristic zero (and in particular `ℂ`), replacing the binomial rows
   `C(j, u) * a^(j - u)` by the discrete Rodrigues rows `Q_{N, u}(j) * a^(j - u)` (for nonzero
   nodes `a ≠ 0`) is a unit lower-triangular row operation and preserves the determinant.
3. **Hadamard's row-norm inequality (`hadamard_row_sq`)**: `‖det B‖^2 ≤ ∏ i, ∑ j, ‖B i j‖^2` for
   complex square matrices, proved directly via eigenvalues of `B * Bᴴ` and AM–GM.

## References

* P. Voutier, *An effective lower bound for the height of algebraic numbers*, *Acta Arithmetica*
  **74** (1996), no. 1, 81–95, `doi:10.4064/aa-74-1-81-95`.
* M. Laurent, *Sur quelques résultats récents de transcendance*, *Astérisque* **198–200** (1991),
  209–230.
* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberField.Voutier

open scoped Matrix BigOperators Polynomial ComplexOrder
open Polynomial

/-! ### Section 1: Generalized Confluent Vandermonde Determinant -/

/-- Expand a block specification `[(a₁, m₁), ...]` into row parameters `(a, u)` (`0 ≤ u < m`). -/
def cvRowData {R : Type*} : List (R × ℕ) → List (R × ℕ)
  | [] => []
  | (a, m) :: rest => (List.range m).map (fun u => (a, u)) ++ cvRowData rest

/-- Total number of rows (sum of multiplicities) of a block specification `L`. -/
def cvLen {R : Type*} : List (R × ℕ) → ℕ
  | [] => 0
  | (_, m) :: rest => m + cvLen rest

/-- The length of `cvRowData L` equals `cvLen L`. -/
@[simp]
theorem cvRowData_length {R : Type*} (L : List (R × ℕ)) :
    (cvRowData L).length = cvLen L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    simp [cvRowData, cvLen, ih]

/-- Exact generalized confluent Vandermonde determinant product:
`∏_{i < j} (a_j - a_i)^(m_i * m_j)`. -/
def cvProd {R : Type*} [CommRing R] : List (R × ℕ) → R
  | [] => 1
  | (z, m) :: rest =>
    (rest.map fun p => (p.1 - z) ^ (m * p.2)).prod * cvProd rest

/-- Generalized confluent Vandermonde matrix associated to block list `L`:
row `i` with `(a, u) = (cvRowData L)[i]` has entry `(Nat.choose j u : R) * a ^ (j - u)`. -/
def cvMat {R : Type*} [CommRing R] (L : List (R × ℕ)) :
    Matrix (Fin (cvLen L)) (Fin (cvLen L)) R :=
  Matrix.of fun i j =>
    let p := (cvRowData L)[i.val]'(by rw [cvRowData_length]; exact i.isLt)
    (Nat.choose j.val p.2 : R) * p.1 ^ (j.val - p.2)

private lemma cvRowData_get_cons_lt {R : Type*} (z : R) (m : ℕ) (rest : List (R × ℕ))
    (k : ℕ) (hk : k < m) :
    (cvRowData ((z, m) :: rest))[k]'(by
      rw [cvRowData_length]; simp only [cvLen]; omega) = (z, k) := by
  simp only [cvRowData]
  rw [List.getElem_append_left (by simp [hk])]
  simp

private lemma cvRowData_get_cons_ge {R : Type*} (z : R) (m : ℕ) (rest : List (R × ℕ))
    (k : ℕ) (hge : m ≤ k) (hlt : k < m + cvLen rest) :
    (cvRowData ((z, m) :: rest))[k]'(by
      rw [cvRowData_length]; exact hlt) =
    (cvRowData rest)[k - m]'(by rw [cvRowData_length]; omega) := by
  simp only [cvRowData]
  rw [List.getElem_append_right (by simp [hge])]
  simp

private lemma cvRowData_prev_of_pos {R : Type*} (L : List (R × ℕ)) (r : ℕ)
    (hr : r < cvLen L) (hpos : 0 < ((cvRowData L)[r]'(by rw [cvRowData_length]; exact hr)).2) :
    0 < r ∧
      (cvRowData L)[r - 1]'(by rw [cvRowData_length]; omega) =
        (((cvRowData L)[r]'(by rw [cvRowData_length]; exact hr)).1,
         ((cvRowData L)[r]'(by rw [cvRowData_length]; exact hr)).2 - 1) := by
  induction L generalizing r with
  | nil => simp [cvLen] at hr
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    by_cases hrm : r < m
    · have hget := cvRowData_get_cons_lt a m tl r hrm
      rw [hget] at hpos ⊢
      simp only at hpos
      refine ⟨hpos, ?_⟩
      rw [cvRowData_get_cons_lt a m tl (r - 1) (by omega)]
    · push Not at hrm
      have hget := cvRowData_get_cons_ge a m tl r hrm hr
      rw [hget] at hpos ⊢
      obtain ⟨hsub_pos, hprev⟩ := ih (r - m) (by simp only [cvLen] at hr; omega) hpos
      refine ⟨by omega, ?_⟩
      have hge1 : m ≤ r - 1 := by omega
      rw [cvRowData_get_cons_ge a m tl (r - 1) hge1 (by simp only [cvLen] at hr ⊢; omega)]
      have heq : r - 1 - m = r - m - 1 := by omega
      simpa only [heq] using hprev

private lemma binom_shift_identity {R : Type*} [CommRing R] (a z : R) (j' u' : ℕ) :
    (Nat.choose (j' + 1) (u' + 1) : R) * a ^ (j' + 1 - (u' + 1)) -
      z * ((Nat.choose j' (u' + 1) : R) * a ^ (j' - (u' + 1))) =
      (Nat.choose j' u' : R) * a ^ (j' - u') +
        (a - z) * ((Nat.choose j' (u' + 1) : R) * a ^ (j' - (u' + 1))) := by
  by_cases hju : j' < u' + 1
  · rw [Nat.choose_eq_zero_of_lt hju, Nat.cast_zero, zero_mul, mul_zero, sub_zero, mul_zero,
      add_zero]
    by_cases hju' : j' = u'
    · subst hju'; simp
    · have hlt : j' < u' := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega : j' + 1 < u' + 1),
        Nat.choose_eq_zero_of_lt hlt]
      simp
  · push Not at hju
    have hsub : j' + 1 - (u' + 1) = (j' - (u' + 1)) + 1 := by omega
    have hsub2 : j' - u' = (j' - (u' + 1)) + 1 := by omega
    rw [Nat.choose_succ_succ, Nat.cast_add, hsub, hsub2, pow_succ]
    ring

private lemma prod_cvRowData_sub {R : Type*} [CommRing R] (z : R) (rest : List (R × ℕ)) :
    (∏ i : Fin (cvLen rest),
      (((cvRowData rest)[i.val]'(by rw [cvRowData_length]; exact i.isLt)).1 - z)) =
      (rest.map fun p => (p.1 - z) ^ p.2).prod := by
  induction rest with
  | nil => exact Finset.prod_eq_one fun i _ => Fin.elim0 i
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    change (∏ i : Fin (m + cvLen tl),
      (((cvRowData ((a, m) :: tl))[i.val]'(by
        rw [cvRowData_length]; exact i.isLt)).1 - z)) = _
    rw [Fin.prod_univ_add]
    have hleft :
        (∏ i : Fin m,
          (((cvRowData ((a, m) :: tl))[((Fin.castAdd (cvLen tl) i).val)]'(by
            rw [cvRowData_length]; exact (Fin.castAdd (cvLen tl) i).isLt)).1 - z)) =
          (a - z) ^ m := by
      have hcongr : ∀ i : Fin m,
          (((cvRowData ((a, m) :: tl))[i.val]'(by
            rw [cvRowData_length]; simp only [cvLen]; omega)).1 - z) = a - z := by
        intro i
        rw [cvRowData_get_cons_lt a m tl i.val i.isLt]
      simp only [Fin.val_castAdd]
      rw [Finset.prod_congr rfl fun i _ => hcongr i]
      simp
    have hright :
        (∏ i : Fin (cvLen tl),
          (((cvRowData ((a, m) :: tl))[((Fin.natAdd m i).val)]'(by
            rw [cvRowData_length]; exact (Fin.natAdd m i).isLt)).1 - z)) =
          (tl.map fun p => (p.1 - z) ^ p.2).prod := by
      rw [← ih]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.val_natAdd]
      rw [cvRowData_get_cons_ge a m tl (m + i.val) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel_left]
    simp only [List.map_cons, List.prod_cons]
    exact congrArg₂ (· * ·) hleft hright

private lemma det_cvMat_cons_succ {R : Type*} [CommRing R] (z : R) (m : ℕ)
    (rest : List (R × ℕ)) :
    (cvMat ((z, m + 1) :: rest)).det =
      (rest.map fun p => (p.1 - z) ^ p.2).prod * (cvMat ((z, m) :: rest)).det := by
  set L1 := (z, m + 1) :: rest
  set L0 := (z, m) :: rest
  have hlen1 : cvLen L1 = cvLen L0 + 1 := by simp [L1, L0, cvLen]; omega
  set N0 := cvLen L0
  -- Reindex `cvMat L1` to `Fin (N0 + 1)`
  let e : Fin (cvLen L1) ≃ Fin (N0 + 1) := finCongr hlen1
  set A : Matrix (Fin (N0 + 1)) (Fin (N0 + 1)) R := Matrix.reindex e e (cvMat L1)
  have hdetA : A.det = (cvMat L1).det := Matrix.det_reindex_self e (cvMat L1)
  -- Upper bidiagonal `U` with `1` on diagonal and `-z` on superdiagonal
  let U : Matrix (Fin (N0 + 1)) (Fin (N0 + 1)) R :=
    Matrix.of fun i j => if i = j then 1 else if i.val + 1 = j.val then -z else 0
  have hU_ut : U.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hne2 : i.val + 1 ≠ j.val := by
      have : j.val < i.val := hij
      omega
    simp [U, hne, hne2]
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_ut]
    simp [U]
  set M := A * U
  have hdetM : M.det = (cvMat L1).det := by
    rw [Matrix.det_mul, hdetA, hdetU, mul_one]
  -- Evaluate entries of `M`
  have hM_entry : ∀ i j : Fin (N0 + 1),
      M i j =
        let p := (cvRowData L1)[i.val]'(by rw [cvRowData_length, hlen1]; exact i.isLt)
        if j.val = 0 then (Nat.choose 0 p.2 : R) * p.1 ^ (0 - p.2)
        else (Nat.choose j.val p.2 : R) * p.1 ^ (j.val - p.2) -
          z * ((Nat.choose (j.val - 1) p.2 : R) * p.1 ^ (j.val - 1 - p.2)) := by
    intro i j
    simp only [M, Matrix.mul_apply]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      rw [hj_eq, Finset.sum_eq_single (0 : Fin (N0 + 1))]
      · simp [A, U, cvMat, e]
      · intro k _ hk0
        have hk_ne : k ≠ 0 := hk0
        simp [U, hk_ne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      let jprev : Fin (N0 + 1) := ⟨j.val - 1, by omega⟩
      have hne_prev : jprev ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp [jprev] at this; omega
      have hsum : ∑ k : Fin (N0 + 1), A i k * U k j = A i j * U j j + A i jprev * U jprev j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({j, jprev} : Finset (Fin (N0 + 1))))]
        · rw [Finset.sum_pair hne_prev.symm]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hk1 : k ≠ j := hk.1
          have hk2 : k.val + 1 ≠ j.val := by
            intro h; apply hk.2; exact Fin.ext (by dsimp [jprev]; omega)
          simp [U, hk1, hk2]
      rw [hsum]
      simp only [hj0, ↓reduceIte, U, hne_prev, jprev, Nat.sub_add_cancel hjpos, A, cvMat, e,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm,
        finCongr_apply, Fin.val_cast]
      ring
  -- Row 0 of `M` is `[1, 0, ..., 0]`
  have hM_row0 : ∀ j : Fin (N0 + 1), M 0 j = if j = 0 then 1 else 0 := by
    intro j
    rw [hM_entry 0 j]
    have hp0 : (cvRowData L1)[0]'(by rw [cvRowData_length, hlen1]; omega) = (z, 0) :=
      cvRowData_get_cons_lt z (m + 1) rest 0 (by omega)
    simp only [Fin.val_zero, hp0]
    by_cases hj : j = 0
    · subst hj; simp
    · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [hj0, ↓reduceIte, hj, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hpow : z ^ j.val = z * z ^ (j.val - 1) := by
        cases h : j.val with
        | zero => exact absurd h hj0
        | succ k => simp [pow_succ']
      rw [hpow, sub_self]
  -- Expand `det M` along row 0
  have hdet_sub : M.det = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (N0 + 1))]
    · simp [hM_row0]
    · intro j _ hj
      simp [hM_row0, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Express `M.submatrix Fin.succ Fin.succ = B * cvMat L0` with lower-triangular `B`
  let B : Matrix (Fin N0) (Fin N0) R :=
    Matrix.of fun r c =>
      if r.val < m then
        if c = r then 1 else 0
      else
        let p := (cvRowData L0)[r.val]'(by rw [cvRowData_length]; exact r.isLt)
        if c = r then p.1 - z
        else if 0 < p.2 ∧ c.val + 1 = r.val then 1 else 0
  have hB_lt : B.IsLowerTriangular := by
    intro r c hrc
    have hne : c ≠ r := ne_of_gt hrc
    have hne2 : c.val + 1 ≠ r.val := by
      have : r.val < c.val := hrc
      omega
    by_cases hrm : r.val < m
    · simp [B, hrm, hne]
    · simp [B, hrm, hne, hne2]
  have hsub_eq : M.submatrix Fin.succ Fin.succ = B * cvMat L0 := by
    ext r c
    rw [Matrix.submatrix_apply, Matrix.mul_apply, hM_entry r.succ c.succ]
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    by_cases hrm : r.val < m
    · have hp1 : (cvRowData L1)[r.val + 1]'(by rw [cvRowData_length, hlen1]; omega) =
          (z, r.val + 1) := cvRowData_get_cons_lt z (m + 1) rest (r.val + 1) (by omega)
      have hp0 : (cvRowData L0)[r.val]'(by rw [cvRowData_length]; exact r.isLt) =
          (z, r.val) := cvRowData_get_cons_lt z m rest r.val hrm
      rw [hp1, binom_shift_identity, sub_self, zero_mul, add_zero]
      rw [Finset.sum_eq_single r]
      · simp [B, hrm, cvMat, hp0]
      · intro k _ hkr
        simp [B, hrm, hkr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hrm
      have hr_lt : r.val < m + cvLen rest := r.isLt
      have hge1 : m + 1 ≤ r.val + 1 := by omega
      have hget1 : (cvRowData L1)[r.val + 1]'(by rw [cvRowData_length, hlen1]; omega) =
          (cvRowData rest)[r.val - m]'(by rw [cvRowData_length]; omega) := by
        simpa [L1] using cvRowData_get_cons_ge z (m + 1) rest (r.val + 1) hge1 (by omega)
      have hget0 : (cvRowData L0)[r.val]'(by rw [cvRowData_length]; exact r.isLt) =
          (cvRowData rest)[r.val - m]'(by rw [cvRowData_length]; omega) :=
        cvRowData_get_cons_ge z m rest r.val hrm r.isLt
      have hp_eq : (cvRowData L1)[r.val + 1]'(by rw [cvRowData_length, hlen1]; omega) =
          (cvRowData L0)[r.val]'(by rw [cvRowData_length]; exact r.isLt) := by
        rw [hget1, hget0]
      set p := (cvRowData L0)[r.val]'(by rw [cvRowData_length]; exact r.isLt)
      rw [hp_eq]
      cases hu : p.2 with
      | zero =>
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        rw [Finset.sum_eq_single r]
        · simp only [B, not_lt.mpr hrm, ↓reduceIte, cvMat, Matrix.of_apply, p, hu,
            Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          rw [pow_succ]; ring
        · intro k _ hkr
          simp [B, not_lt.mpr hrm, hkr, p, hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ u' =>
        have hpos : 0 < p.2 := by omega
        obtain ⟨hrpos, hprev_eq⟩ := cvRowData_prev_of_pos L0 r.val r.isLt hpos
        let rprev : Fin N0 := ⟨r.val - 1, by omega⟩
        have hne_rp : rprev ≠ r := by
          intro h; have := congrArg Fin.val h; dsimp [rprev] at this; omega
        rw [binom_shift_identity]
        rw [← Finset.sum_subset (Finset.subset_univ ({r, rprev} : Finset (Fin N0)))]
        · rw [Finset.sum_pair hne_rp.symm]
          have hterm_r : B r r * cvMat L0 r c =
              (p.1 - z) * ((Nat.choose c.val (u' + 1) : R) * p.1 ^ (c.val - (u' + 1))) := by
            simp [B, not_lt.mpr hrm, cvMat, p, hu]
          have hterm_rp : B r rprev * cvMat L0 rprev c =
              (Nat.choose c.val u' : R) * p.1 ^ (c.val - u') := by
            have h1 : B r rprev = 1 := by
              simp [B, not_lt.mpr hrm, hne_rp, p, hu, rprev, Nat.sub_add_cancel hrpos]
            rw [h1, one_mul]
            simp only [cvMat, Matrix.of_apply, rprev]
            rw [hprev_eq]
            simp [p, hu]
          rw [hterm_r, hterm_rp, add_comm]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hk1 : k ≠ r := hk.1
          have hk2 : k.val + 1 ≠ r.val := by
            intro h; apply hk.2; exact Fin.ext (by dsimp [rprev]; omega)
          simp [B, not_lt.mpr hrm, hk1, hk2]
  -- Compute `det B`
  have hdetB : B.det = (rest.map fun p => (p.1 - z) ^ p.2).prod := by
    rw [Matrix.det_of_isLowerTriangular B hB_lt]
    have hB_diag : ∀ r : Fin N0, B r r =
        if r.val < m then 1
        else ((cvRowData L0)[r.val]'(by rw [cvRowData_length]; exact r.isLt)).1 - z := by
      intro r
      simp [B]
    simp_rw [hB_diag]
    have hlen0 : N0 = m + cvLen rest := rfl
    rw [← Equiv.prod_comp (finCongr hlen0).symm]
    rw [Fin.prod_univ_add]
    have hleft :
        (∏ i : Fin m,
          if ((finCongr hlen0).symm (Fin.castAdd (cvLen rest) i)).val < m then (1 : R)
          else ((cvRowData L0)[((finCongr hlen0).symm (Fin.castAdd (cvLen rest) i)).val]'(by
            rw [cvRowData_length]; exact ((finCongr hlen0).symm _).isLt)).1 - z) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      simp [i.isLt]
    have hright :
        (∏ i : Fin (cvLen rest),
          if ((finCongr hlen0).symm (Fin.natAdd m i)).val < m then (1 : R)
          else ((cvRowData L0)[((finCongr hlen0).symm (Fin.natAdd m i)).val]'(by
            rw [cvRowData_length]; exact ((finCongr hlen0).symm _).isLt)).1 - z) =
          (rest.map fun p => (p.1 - z) ^ p.2).prod := by
      rw [← prod_cvRowData_sub z rest]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hnot : ¬(((finCongr hlen0).symm (Fin.natAdd m i)).val < m) := by simp
      simp only [hnot, ↓reduceIte]
      have hval : ((finCongr hlen0).symm (Fin.natAdd m i)).val = m + i.val := by simp
      have hget := cvRowData_get_cons_ge z m rest (m + i.val) (by omega) (by omega)
      simp only [L0, hval, hget, Nat.add_sub_cancel_left]
    rw [hleft, one_mul, hright]
  rw [← hdetM, hdet_sub, hsub_eq, Matrix.det_mul, hdetB]

/-- Exact determinant of the generalized confluent Vandermonde matrix `cvMat L`. -/
theorem det_cvMat {R : Type*} [CommRing R] (L : List (R × ℕ)) :
    (cvMat L).det = cvProd L := by
  induction L with
  | nil =>
    simp only [cvProd]
    exact Matrix.det_fin_zero
  | cons hd tl ih =>
    rcases hd with ⟨z, m⟩
    induction m with
    | zero =>
      have hlen0 : cvLen ((z, 0) :: tl) = cvLen tl := by simp [cvLen]
      have hre : Matrix.reindex (finCongr hlen0) (finCongr hlen0) (cvMat ((z, 0) :: tl)) =
          cvMat tl := by
        ext i j
        simp [cvMat, cvRowData]
      rw [← Matrix.det_reindex_self (finCongr hlen0) (cvMat ((z, 0) :: tl)), hre, ih]
      simp [cvProd]
    | succ m ihm =>
      rw [det_cvMat_cons_succ, ihm]
      simp only [cvProd, ← mul_assoc]
      congr 1
      clear ihm ih
      induction tl with
      | nil => simp
      | cons p ps ihp =>
        simp only [List.map_cons, List.prod_cons]
        rw [show (m + 1) * p.2 = p.2 + m * p.2 by ring, pow_add]
        calc (p.1 - z) ^ p.2 * (ps.map fun q => (q.1 - z) ^ q.2).prod *
              ((p.1 - z) ^ (m * p.2) * (ps.map fun q => (q.1 - z) ^ (m * q.2)).prod)
            = ((p.1 - z) ^ p.2 * (p.1 - z) ^ (m * p.2)) *
              ((ps.map fun q => (q.1 - z) ^ q.2).prod *
                (ps.map fun q => (q.1 - z) ^ (m * q.2)).prod) := by ring
          _ = ((p.1 - z) ^ p.2 * (p.1 - z) ^ (m * p.2)) *
              (ps.map fun q => (q.1 - z) ^ ((m + 1) * q.2)).prod := by rw [ihp]

/-! ### Section 2: Rodrigues Row-Reduction and Hadamard's Row-Norm Inequality -/

/-- Discrete Rodrigues variant of `cvMat L` over `ℂ`: row `(a, u)` has entry
`Q_{N, u}(j) * a ^ ((j : ℤ) - u)` where `N = cvLen L`. -/
noncomputable def rodriguesCVMat (L : List (ℂ × ℕ)) :
    Matrix (Fin (cvLen L)) (Fin (cvLen L)) ℂ :=
  Matrix.of fun i j =>
    let p := (cvRowData L)[i.val]'(by rw [cvRowData_length]; exact i.isLt)
    (((rodriguesPoly (cvLen L) p.2).eval (j.val : ℚ) : ℚ) : ℂ) * p.1 ^ ((j.val : ℤ) - (p.2 : ℤ))

private lemma cvRowData_sub_k {R : Type*} (L : List (R × ℕ)) (i : ℕ)
    (hi : i < cvLen L) (k : ℕ)
    (hk : k ≤ ((cvRowData L)[i]'(by rw [cvRowData_length]; exact hi)).2) :
    k ≤ i ∧
      (cvRowData L)[i - k]'(by rw [cvRowData_length]; omega) =
        (((cvRowData L)[i]'(by rw [cvRowData_length]; exact hi)).1,
         ((cvRowData L)[i]'(by rw [cvRowData_length]; exact hi)).2 - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hki, hget⟩ := ih (by omega)
    have hpos : 0 < ((cvRowData L)[i - k]'(by rw [cvRowData_length]; omega)).2 := by
      rw [hget]; dsimp; omega
    obtain ⟨hik_pos, hprev⟩ := cvRowData_prev_of_pos L (i - k) (by omega) hpos
    refine ⟨by omega, ?_⟩
    have hprev' : (cvRowData L)[i - (k + 1)]'(by rw [cvRowData_length]; omega) =
        (cvRowData L)[i - k - 1]'(by rw [cvRowData_length]; omega) := by
      congr 1
    rw [hprev', hprev, hget]
    exact Prod.ext rfl (by dsimp; omega)

/-- Over `ℂ`, replacing binomial rows by discrete Rodrigues rows preserves the determinant
when all nodes in `L` are nonzero. -/
theorem det_rodriguesCVMat (L : List (ℂ × ℕ)) (hL : ∀ p ∈ L, p.1 ≠ 0) :
    (rodriguesCVMat L).det = (cvMat L).det := by
  set N := cvLen L
  have hrow_ne : ∀ i : Fin N,
      ((cvRowData L)[i.val]'(by rw [cvRowData_length]; exact i.isLt)).1 ≠ 0 := by
    intro i
    have hmem : ∀ M : List (ℂ × ℕ), (∀ p ∈ M, p.1 ≠ 0) → ∀ q ∈ cvRowData M, q.1 ≠ 0 := by
      intro M hM q hq
      induction M with
      | nil => simp [cvRowData] at hq
      | cons hd tl ih =>
        rcases hd with ⟨a, m⟩
        simp only [cvRowData, List.mem_append, List.mem_map] at hq
        rcases hq with ⟨u, _, rfl⟩ | htl
        · exact hM (a, m) (by simp)
        · exact ih (fun p hp => hM p (by simp [hp])) htl
    exact hmem L hL _ (List.getElem_mem _)
  -- Choose expansion coefficients `c u r` for `rodriguesPoly N u` in the `binomPoly` basis
  choose c hc using fun u : ℕ => exists_rodriguesPoly_eq_binomPoly_add N u
  -- Build unit lower-triangular row transformation `T`
  let T : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i k =>
      let p := (cvRowData L)[i.val]'(by rw [cvRowData_length]; exact i.isLt)
      if k = i then 1
      else if k.val < i.val ∧ i.val - k.val ≤ p.2 then
        ((c p.2 (p.2 - (i.val - k.val)) : ℚ) : ℂ) * p.1 ^ (-((i.val - k.val : ℕ) : ℤ))
      else 0
  have hT_lt : T.IsLowerTriangular := by
    intro i k hik
    have hne : k ≠ i := ne_of_gt hik
    have hnot : ¬(k.val < i.val ∧ i.val - k.val ≤
        ((cvRowData L)[i.val]'(by rw [cvRowData_length]; exact i.isLt)).2) := by
      intro h; exact absurd h.1 (not_lt.mpr (le_of_lt hik))
    simp only [T, Matrix.of_apply, hne, ↓reduceIte, hnot]
  have hdetT : T.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular T hT_lt]
    simp only [T, Matrix.of_apply, ↓reduceIte, Finset.prod_const_one]
  -- Show `rodriguesCVMat L = T * cvMat L`
  have hmat : rodriguesCVMat L = T * cvMat L := by
    ext i j
    set p := (cvRowData L)[i.val]'(by rw [cvRowData_length]; exact i.isLt)
    have hp_ne : p.1 ≠ 0 := hrow_ne i
    have hpoly : (((rodriguesPoly N p.2).eval (j.val : ℚ) : ℚ) : ℂ) =
        (Nat.choose j.val p.2 : ℂ) +
          ∑ r ∈ Finset.range p.2, ((c p.2 r : ℚ) : ℂ) * (Nat.choose j.val r : ℂ) := by
      have hq := congrArg (Polynomial.evalRingHom (j.val : ℚ)) (hc p.2)
      simp only [map_add, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        eval_binomPoly_nat] at hq
      have hcast := congrArg (Rat.cast (K := ℂ)) hq
      simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] using hcast
    -- First evaluate `rodriguesCVMat L i j`
    have hlhs : rodriguesCVMat L i j =
        (Nat.choose j.val p.2 : ℂ) * p.1 ^ (j.val - p.2) +
          ∑ r ∈ Finset.range p.2,
            (((c p.2 r : ℚ) : ℂ) * p.1 ^ (-((p.2 - r : ℕ) : ℤ))) *
              ((Nat.choose j.val r : ℂ) * p.1 ^ (j.val - r)) := by
      simp only [rodriguesCVMat, Matrix.of_apply]
      change (((rodriguesPoly N p.2).eval (j.val : ℚ) : ℚ) : ℂ) *
        p.1 ^ ((j.val : ℤ) - (p.2 : ℤ)) = _
      rw [hpoly, add_mul, Finset.sum_mul]
      congr 1
      · by_cases hjp : p.2 ≤ j.val
        · rw [show (j.val : ℤ) - (p.2 : ℤ) = ((j.val - p.2 : ℕ) : ℤ) by omega, zpow_natCast]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hrp : r < p.2 := Finset.mem_range.mp hr
        by_cases hjr : r ≤ j.val
        · have hz : p.1 ^ (-((p.2 - r : ℕ) : ℤ)) * p.1 ^ (j.val - r) =
              p.1 ^ ((j.val : ℤ) - (p.2 : ℤ)) := by
            rw [← zpow_natCast p.1 (j.val - r), ← zpow_add₀ hp_ne]
            congr 1; omega
          calc ((c p.2 r : ℚ) : ℂ) * (Nat.choose j.val r : ℂ) * p.1 ^ ((j.val : ℤ) - (p.2 : ℤ))
              = ((c p.2 r : ℚ) : ℂ) * (Nat.choose j.val r : ℂ) *
                  (p.1 ^ (-((p.2 - r : ℕ) : ℤ)) * p.1 ^ (j.val - r)) := by rw [hz]
            _ = (((c p.2 r : ℚ) : ℂ) * p.1 ^ (-((p.2 - r : ℕ) : ℤ))) *
                  ((Nat.choose j.val r : ℂ) * p.1 ^ (j.val - r)) := by ring
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
          simp
    -- Now match with `(T * cvMat L) i j`
    rw [hlhs, Matrix.mul_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [T, cvMat, p]
    · have hpi_le : p.2 ≤ i.val := (cvRowData_sub_k L i.val i.isLt p.2 le_rfl).1
      have hcond_of_ne : ∀ k ∈ Finset.univ.erase i, T i k * cvMat L k j ≠ 0 →
          k.val < i.val ∧ i.val - k.val ≤ p.2 := by
        intro k hk hne
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        by_contra h
        apply hne
        simp only [T, Matrix.of_apply, hki, ↓reduceIte]
        change (if k.val < i.val ∧ i.val - k.val ≤ p.2 then _ else 0) * _ = 0
        simp only [h, ↓reduceIte, zero_mul]
      symm
      refine Finset.sum_bij_ne_zero (fun k _ _ => p.2 - (i.val - k.val)) ?_ ?_ ?_ ?_
      · intro k hk hne
        have hcnd := hcond_of_ne k hk hne
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ hne₁ k₂ hk₂ hne₂ heq
        have hc₁ := hcond_of_ne k₁ hk₁ hne₁
        have hc₂ := hcond_of_ne k₂ hk₂ hne₂
        exact Fin.ext (by omega)
      · intro r hr hne_r
        have hrp : r < p.2 := Finset.mem_range.mp hr
        let k : Fin N := ⟨i.val - (p.2 - r), by omega⟩
        have hki : k ≠ i := by
          intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
        have hklt : k.val < i.val ∧ i.val - k.val ≤ p.2 := by dsimp [k]; omega
        have hsub : i.val - k.val = p.2 - r := by dsimp [k]; omega
        have hsub2 : p.2 - (p.2 - r) = r := by omega
        have hgetk := (cvRowData_sub_k L i.val i.isLt (p.2 - r) (Nat.sub_le p.2 r)).2
        have hval : T i k * cvMat L k j =
            (((c p.2 r : ℚ) : ℂ) * p.1 ^ (-((p.2 - r : ℕ) : ℤ))) *
              ((Nat.choose j.val r : ℂ) * p.1 ^ (j.val - r)) := by
          have hT : T i k = ((c p.2 r : ℚ) : ℂ) * p.1 ^ (-((p.2 - r : ℕ) : ℤ)) := by
            simp only [T, Matrix.of_apply, hki, ↓reduceIte]
            change (if k.val < i.val ∧ i.val - k.val ≤ p.2 then
              ((c p.2 (p.2 - (i.val - k.val)) : ℚ) : ℂ) * p.1 ^ (-((i.val - k.val : ℕ) : ℤ))
              else 0) = _
            split_ifs
            rw [hsub, hsub2]
          have hC : cvMat L k j = (Nat.choose j.val r : ℂ) * p.1 ^ (j.val - r) := by
            simp only [cvMat, Matrix.of_apply, k]
            rw [hgetk]
            change (Nat.choose j.val (p.2 - (p.2 - r)) : ℂ) * p.1 ^ (j.val - (p.2 - (p.2 - r))) = _
            rw [hsub2]
          rw [hT, hC]
        refine ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, ?_, ?_⟩
        · rw [hval]; exact hne_r
        · rw [hsub, hsub2]
      · intro k hk hne
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        have hklt := hcond_of_ne k hk hne
        set d := i.val - k.val
        have hkd : k.val = i.val - d := by omega
        have hgetk := (cvRowData_sub_k L i.val i.isLt d hklt.2).2
        have hT : T i k = ((c p.2 (p.2 - d) : ℚ) : ℂ) * p.1 ^ (-(d : ℤ)) := by
          simp only [T, Matrix.of_apply, hki, ↓reduceIte]
          change (if k.val < i.val ∧ i.val - k.val ≤ p.2 then
            ((c p.2 (p.2 - (i.val - k.val)) : ℚ) : ℂ) * p.1 ^ (-((i.val - k.val : ℕ) : ℤ))
            else 0) = _
          split_ifs
          · rfl
          · exact absurd hklt ‹_›
        have hC : cvMat L k j = (Nat.choose j.val (p.2 - d) : ℂ) * p.1 ^ (j.val - (p.2 - d)) := by
          simp only [cvMat, Matrix.of_apply]
          have hget' : (cvRowData L)[k.val]'(by rw [cvRowData_length]; exact k.isLt) =
              (p.1, p.2 - d) := by
            have h1 : (cvRowData L)[k.val]'(by rw [cvRowData_length]; exact k.isLt) =
                (cvRowData L)[i.val - d]'(by rw [cvRowData_length]; omega) := by
              congr 1
            rw [h1, hgetk]
          rw [hget']
        have hsub : p.2 - (p.2 - d) = d := by omega
        rw [hT, hC, hsub]
  rw [hmat, Matrix.det_mul, hdetT, one_mul]

/-- **Hadamard's determinant inequality** in row-$\ell^2$ form for complex square matrices:
`‖det B‖^2 ≤ ∏ i, ∑ j, ‖B i j‖^2`. -/
theorem hadamard_row_sq {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    ‖B.det‖ ^ 2 ≤ ∏ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  by_cases hzero : ∃ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hrow0 : ∀ j : Fin N, B i₀ j = 0 := by
      intro j
      have hsq0 : ‖B i₀ j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hi₀ j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hdet0 : B.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0
    rw [hdet0, norm_zero, zero_pow two_ne_zero]
    exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  · push Not at hzero
    have hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, ‖B i j‖ ^ 2 := fun i =>
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm (hzero i))
    let r : Fin N → ℝ := fun i => Real.sqrt (∑ j : Fin N, ‖B i j‖ ^ 2)
    have hr_pos : ∀ i, 0 < r i := fun i => Real.sqrt_pos.mpr (hpos i)
    -- Normalize rows: `A = diag(r⁻¹) * B`, so `B = diag(r) * A`
    let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => ((r i)⁻¹ : ℂ) * B i j
    have hB_eq : B = Matrix.diagonal (fun i => (r i : ℂ)) * A := by
      ext i j
      simp only [Matrix.diagonal_mul, A, Matrix.of_apply]
      rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hr_pos i).ne',
        Complex.ofReal_one, one_mul]
    have hdet_rel : ‖B.det‖ ^ 2 = (∏ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) * ‖A.det‖ ^ 2 := by
      have hdetB : B.det = (∏ i : Fin N, (r i : ℂ)) * A.det := by
        conv_lhs => rw [hB_eq]
        rw [Matrix.det_mul, Matrix.det_diagonal]
      rw [hdetB, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos i).le, Real.sq_sqrt (hpos i).le]
    -- Show `‖A.det‖^2 ≤ 1` via eigenvalues of `H = A * Aᴴ` and AM–GM
    have hA_det_le : ‖A.det‖ ^ 2 ≤ 1 := by
      set H : Matrix (Fin N) (Fin N) ℂ := A * Aᴴ
      have hH_psd : H.PosSemidef := by
        simpa [H, Matrix.conjTranspose_conjTranspose] using
          Matrix.posSemidef_conjTranspose_mul_self Aᴴ
      have hH_herm : H.IsHermitian := hH_psd.isHermitian
      have hlam_nn : ∀ i : Fin N, 0 ≤ hH_herm.eigenvalues i := fun i =>
        hH_psd.eigenvalues_nonneg i
      have hdetH : (∏ i : Fin N, hH_herm.eigenvalues i) = ‖A.det‖ ^ 2 := by
        have h1 : H.det = ((∏ i : Fin N, hH_herm.eigenvalues i : ℝ) : ℂ) := by
          rw [hH_herm.det_eq_prod_eigenvalues, Complex.ofReal_prod]
          rfl
        have h2 : H.det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
          rw [show H = A * Aᴴ from rfl, Matrix.det_mul, Matrix.det_conjTranspose,
            Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        exact Complex.ofReal_injective (h1.symm.trans h2)
      have htrH : (∑ i : Fin N, hH_herm.eigenvalues i) = (N : ℝ) := by
        have h1 : H.trace = ((∑ i : Fin N, hH_herm.eigenvalues i : ℝ) : ℂ) := by
          rw [hH_herm.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
          rfl
        have h2 : H.trace = ((N : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, H, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have hrow : ∀ i : Fin N, ∑ j : Fin N, A i j * star (A i j) = (1 : ℂ) := by
            intro i
            have hnorm_row : ∑ j : Fin N, ‖A i j‖ ^ 2 = 1 := by
              have hterm : ∀ j, ‖A i j‖ ^ 2 = (r i)⁻¹ ^ 2 * ‖B i j‖ ^ 2 := by
                intro j
                simp only [A, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real,
                  Real.norm_of_nonneg (hr_pos i).le, mul_pow]
              simp_rw [hterm, ← Finset.mul_sum]
              rw [inv_pow, Real.sq_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
            have hsum_c : ∑ j : Fin N, A i j * star (A i j) =
                ((∑ j : Fin N, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
            rw [hsum_c, hnorm_row, Complex.ofReal_one]
          simp_rw [hrow]
          simp
        exact Complex.ofReal_injective (h1.symm.trans h2)
      -- Apply weighted AM–GM with weights `1 / N`
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin N => (N : ℝ)⁻¹) hH_herm.eigenvalues
        (fun _ _ => inv_nonneg.mpr hN_pos.le)
        (by simp [mul_inv_cancel₀ hN_pos.ne'])
        (fun i _ => hlam_nn i)
      have hrhs : ∑ i : Fin N, (N : ℝ)⁻¹ * hH_herm.eigenvalues i = 1 := by
        rw [← Finset.mul_sum, htrH, inv_mul_cancel₀ hN_pos.ne']
      rw [hrhs] at hamgm
      have hprod_rpow : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ),
          (∀ i ∈ s, 0 ≤ f i) →
          ∏ i ∈ s, f i ^ (N : ℝ)⁻¹ = (∏ i ∈ s, f i) ^ (N : ℝ)⁻¹ := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
            Real.mul_rpow (hf a (Finset.mem_insert_self a s))
              (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      rw [hprod_rpow Finset.univ hH_herm.eigenvalues (fun i _ => hlam_nn i), hdetH] at hamgm
      have hpowN := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) hamgm hN_pos.le
      rw [← Real.rpow_mul (sq_nonneg _), inv_mul_cancel₀ hN_pos.ne', Real.rpow_one,
        Real.one_rpow] at hpowN
      exact hpowN
    rw [hdet_rel]
    calc (∏ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) * ‖A.det‖ ^ 2
        ≤ (∏ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hA_det_le
            (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      _ = ∏ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2 := mul_one _

/-! ### Section 4: Combinatorial and Algebraic API for `cvLen`, `cvRowData`, `cvProd` -/

/-- `cvLen` is additive on list concatenation. -/
theorem cvLen_append {R : Type*} (A B : List (R × ℕ)) :
    cvLen (A ++ B) = cvLen A + cvLen B := by
  induction A with
  | nil => simp [cvLen]
  | cons a rest ih => simp [cvLen, ih, Nat.add_assoc]

/-- `cvLen` of a constant-multiplicity mapped list equals `m * L.length`. -/
theorem cvLen_map_const {R α : Type*} (L : List α) (f : α → R) (m : ℕ) :
    cvLen (L.map fun x => (f x, m)) = m * L.length := by
  induction L with
  | nil => simp [cvLen]
  | cons a rest ih => simp [cvLen, ih]; ring

/-- `cvLen` of a `flatMap` equals the sum of the lengths of its blocks. -/
theorem cvLen_flatMap {R α : Type*} (L : List α) (g : α → List (R × ℕ)) :
    cvLen (L.flatMap g) = (L.map fun x => cvLen (g x)).sum := by
  induction L with
  | nil => simp [cvLen]
  | cons a rest ih => simp [List.flatMap_cons, cvLen_append, ih]

/-- If every block entry in `L` has nonzero first coordinate, so does every entry of
`cvRowData L`. -/
theorem cvRowData_fst_ne_zero {R : Type*} [Zero R] (L : List (R × ℕ))
    (hL : ∀ q ∈ L, q.1 ≠ 0) : ∀ q ∈ cvRowData L, q.1 ≠ 0 := by
  intro q hq
  induction L with
  | nil => simp [cvRowData] at hq
  | cons hd tl ih =>
    rcases hd with ⟨a, r⟩
    simp only [cvRowData, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨u, _, rfl⟩ | htl
    · exact hL (a, r) (by simp)
    · exact ih (fun x hx => hL x (by simp [hx])) htl

/-- Entry formula for the discrete Rodrigues confluent Vandermonde matrix `rodriguesCVMat L`. -/
theorem rodriguesCVMat_apply (L : List (ℂ × ℕ)) (i j : Fin (cvLen L)) :
    let p := (cvRowData L)[i.val]'(by rw [cvRowData_length]; exact i.isLt)
    rodriguesCVMat L i j =
      ((((rodriguesPoly (cvLen L) p.2).eval (j.val : ℚ) : ℚ) : ℂ) *
        p.1 ^ ((j.val : ℤ) - (p.2 : ℤ))) := by
  simp [rodriguesCVMat]

/-- Product over rows of `cvRowData L` factored by blocks of `L`. -/
theorem prod_cvRowData {R S : Type*} [CommMonoid S] (L : List (R × ℕ)) (f : R × ℕ → S) :
    (∏ i : Fin (cvLen L),
      f ((cvRowData L)[i.val]'(by rw [cvRowData_length]; exact i.isLt))) =
      (L.map fun p => ∏ u ∈ Finset.range p.2, f (p.1, u)).prod := by
  induction L with
  | nil =>
    exact Finset.prod_eq_one fun i _ => Fin.elim0 i
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    have hsplit :
        (∏ i : Fin (cvLen ((a, m) :: tl)),
          f ((cvRowData ((a, m) :: tl))[i.val]'(by rw [cvRowData_length]; exact i.isLt))) =
        (∏ i : Fin (m + cvLen tl),
          f ((cvRowData ((a, m) :: tl))[i.val]'(by
            rw [cvRowData_length]; exact i.isLt))) := rfl
    rw [hsplit, Fin.prod_univ_add]
    have hleft :
        (∏ i : Fin m,
          f ((cvRowData ((a, m) :: tl))[(Fin.castAdd (cvLen tl) i).val]'(by
            rw [cvRowData_length]; exact (Fin.castAdd (cvLen tl) i).isLt))) =
          ∏ u ∈ Finset.range m, f (a, u) := by
      rw [← Fin.prod_univ_eq_prod_range (fun u => f (a, u))]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      simpa [Fin.val_castAdd] using cvRowData_get_cons_lt a m tl i.val i.isLt
    have hright :
        (∏ i : Fin (cvLen tl),
          f ((cvRowData ((a, m) :: tl))[(Fin.natAdd m i).val]'(by
            rw [cvRowData_length]; exact (Fin.natAdd m i).isLt))) =
          (tl.map fun p => ∏ u ∈ Finset.range p.2, f (p.1, u)).prod := by
      rw [← ih]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      have hge : m ≤ m + i.val := Nat.le_add_right m i.val
      have hlt : m + i.val < m + cvLen tl := Nat.add_lt_add_left i.isLt m
      have hget := cvRowData_get_cons_ge a m tl (m + i.val) hge hlt
      simpa [Fin.val_natAdd, Nat.add_sub_cancel_left] using hget
    simp only [List.map_cons, List.prod_cons]
    exact congrArg₂ (· * ·) hleft hright

/-- Multiplicative splitting of `cvProd` on list concatenation. -/
theorem cvProd_append {R : Type*} [CommRing R] (A B : List (R × ℕ)) :
    cvProd (A ++ B) =
      (A.map fun a => (B.map fun b => (b.1 - a.1) ^ (a.2 * b.2)).prod).prod *
        cvProd A * cvProd B := by
  induction A with
  | nil => simp [cvProd]
  | cons a rest ih =>
    simp only [List.cons_append, cvProd, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]
    ring

/-- Product over `(List.finRange d).map f` equals `∏ i : Fin d, f i`. -/
theorem list_prod_finRange {R : Type*} [CommMonoid R] {d : ℕ} (f : Fin d → R) :
    ((List.finRange d).map f).prod = ∏ i : Fin d, f i := by
  have hnd : (List.finRange d).Nodup := List.nodup_finRange d
  rw [← List.prod_toFinset f hnd, List.toFinset_finRange]

/-- Explicit ordered-pair product formula for `cvProd` on a `finRange`-indexed block. -/
theorem cvProd_finRange_map {R : Type*} [CommRing R] {d : ℕ} (v : Fin d → R) (m : ℕ) :
    cvProd ((List.finRange d).map fun i => (v i, m)) =
      (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j), (v j - v i)) ^ (m * m) := by
  have haux : ∀ L : List (Fin d), L.Pairwise (· < ·) →
      cvProd (L.map fun i => (v i, m)) =
        (L.map fun i =>
          ((L.filter fun j => decide (i < j)).map fun j => v j - v i).prod).prod ^ (m * m) := by
    intro L hL
    induction L with
    | nil => simp [cvProd]
    | cons a tl ih =>
      rw [List.pairwise_cons] at hL
      rcases hL with ⟨ha, htl⟩
      simp only [List.map_cons, cvProd, List.map_map, ih htl, mul_pow, List.prod_cons]
      congr 1
      · have hfilt : (a :: tl).filter (fun j => decide (a < j)) = tl := by
          rw [List.filter_cons]
          have hnot : decide (a < a) = false := by simp
          rw [hnot]
          simpa using List.filter_eq_self.mpr (fun b hb => decide_eq_true (ha b hb))
        rw [hfilt]
        clear ih htl ha hfilt
        induction tl with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.prod_cons, Function.comp_apply, mul_pow, ihb]
      · congr 1
        refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
        have hnot : decide (b < a) = false := by
          simp [not_lt.mpr (le_of_lt (ha b hb))]
        simp [hnot]
  rw [haux (List.finRange d) (List.pairwise_lt_finRange d)]
  refine congrArg (· ^ (m * m)) ?_
  rw [list_prod_finRange]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hnd : ((List.finRange d).filter fun j => decide (i < j)).Nodup :=
    (List.nodup_finRange d).filter _
  rw [← List.prod_toFinset _ hnd]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j
  simp

/-- Norm of a complex list product equals the product of norms. -/
theorem norm_list_prod_complex (L : List ℂ) : ‖L.prod‖ = (L.map norm).prod := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih]

private lemma list_prod_ge_one (L : List ℝ) (h : ∀ x ∈ L, (1 : ℝ) ≤ x) : 1 ≤ L.prod := by
  induction L with
  | nil => simp
  | cons r rs ih =>
    simp only [List.prod_cons]
    have hr : 1 ≤ r := h r (by simp)
    have hrs : 1 ≤ rs.prod := ih (fun y hy => h y (by simp [hy]))
    nlinarith

/-- Lower bound on `‖cvProd (L.flatMap g)‖` when all cross-block products have norm `≥ 1`. -/
theorem norm_cvProd_flatMap_ge {α : Type*} (L : List α) (g : α → List (ℂ × ℕ))
    (hcross : ∀ a ∈ L, ∀ b ∈ L, a ≠ b →
      1 ≤ ‖((g a).map fun x => ((g b).map fun y => (y.1 - x.1) ^ (x.2 * y.2)).prod).prod‖)
    (hnd : L.Nodup) :
    (L.map fun a => ‖cvProd (g a)‖).prod ≤ ‖cvProd (L.flatMap g)‖ := by
  induction L with
  | nil => simp [cvProd]
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_nmem, htl_nd⟩
    rw [List.flatMap_cons, cvProd_append, norm_mul, norm_mul, List.map_cons, List.prod_cons]
    have hcr : 1 ≤ ‖((g a).map fun x =>
        ((tl.flatMap g).map fun y => (y.1 - x.1) ^ (x.2 * y.2)).prod).prod‖ := by
      have hfac :
          ((g a).map fun x =>
            ((tl.flatMap g).map fun y => (y.1 - x.1) ^ (x.2 * y.2)).prod).prod =
            (tl.map fun b =>
              ((g a).map fun x =>
                ((g b).map fun y => (y.1 - x.1) ^ (x.2 * y.2)).prod).prod).prod := by
        clear ih hcross ha_nmem htl_nd
        induction tl with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
            List.prod_cons, ← ihb]
          clear ihb
          induction (g a) with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.map_cons, List.prod_cons, ihx]; ring
      rw [hfac, norm_list_prod_complex, List.map_map]
      refine list_prod_ge_one _ fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => ha_nmem (h ▸ hb)
      exact hcross a (by simp) b (by simp [hb]) hab
    have htl_ih := ih (fun x hx y hy hxy => hcross x (by simp [hx]) y (by simp [hy]) hxy) htl_nd
    have hprod_nn : 0 ≤ (tl.map fun b => ‖cvProd (g b)‖).prod :=
      List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
        exact norm_nonneg _
    calc ‖cvProd (g a)‖ * (tl.map fun b => ‖cvProd (g b)‖).prod
        = 1 * ‖cvProd (g a)‖ * (tl.map fun b => ‖cvProd (g b)‖).prod := by ring
      _ ≤ ‖((g a).map fun x =>
            ((tl.flatMap g).map fun y => (y.1 - x.1) ^ (x.2 * y.2)).prod).prod‖ *
            ‖cvProd (g a)‖ * ‖cvProd (tl.flatMap g)‖ := by
          have h1 : 1 * ‖cvProd (g a)‖ ≤
              ‖((g a).map fun x =>
                ((tl.flatMap g).map fun y => (y.1 - x.1) ^ (x.2 * y.2)).prod).prod‖ *
                ‖cvProd (g a)‖ := mul_le_mul_of_nonneg_right hcr (norm_nonneg _)
          exact mul_le_mul h1 htl_ih hprod_nn (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end PaperLib.NumberField.Voutier
