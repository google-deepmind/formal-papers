/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.Primrec.Arithmetic
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Entrywise GCD and Primitive Recursive Encodings for Integer Matrices

Reusable arithmetic and computability infrastructure for finite integer matrices and vectors,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
All public declarations live in `namespace PaperLib.Matrix`.

## Main definitions

* `PaperLib.Matrix.instPrimcodableMatrix`: scoped `Primcodable` instance on
  `Matrix (Fin m) (Fin n) α`.
* `PaperLib.Matrix.entryGcd`: greatest common divisor of the absolute values of all entries of a
  finite integer matrix.
* `PaperLib.Matrix.vecGcd`: greatest common divisor of the absolute values of all coordinates of a
  finite integer vector.
* `PaperLib.Matrix.toListList`: canonical row-major `List (List ℤ)` encoding of an integer matrix.
* `PaperLib.Matrix.listDet`: Laplace-expansion determinant on list-encoded integer matrices.
* `PaperLib.Matrix.IsUnimodularList`: predicate that a list-encoded matrix represents an element
  of `GL (Fin n) ℤ`.
* `PaperLib.Matrix.listEntryGcd`: list-level entrywise greatest common divisor.
* `PaperLib.Matrix.listShiftDiag`: diagonal shift `L - c I` on list-encoded matrices.

## Main results

* `PaperLib.Matrix.dvd_entryGcd_iff`, `PaperLib.Matrix.intCast_dvd_entryGcd_iff`: universal
  divisibility characterization of `entryGcd`.
* `PaperLib.Matrix.entryGcd_unit_mul`, `PaperLib.Matrix.entryGcd_mul_unit`,
  `PaperLib.Matrix.entryGcd_unit_mul_unit`: invariance of `entryGcd` under multiplication by
  unimodular matrices in `GL m ℤ` and `GL n ℤ`.
* `PaperLib.Matrix.vecGcd_dvd_mulVec`, `PaperLib.Matrix.vecGcd_unit_mulVec`: divisibility under
  matrix-vector multiplication and invariance under `GL n ℤ`.
* `PaperLib.Matrix.listDet_toListList`, `PaperLib.Matrix.primrec_listDet`: agreement of
  `listDet` with `Matrix.det` and primitive recursiveness.
* `PaperLib.Matrix.isUnimodularList_iff`, `PaperLib.Matrix.primrecPred_isUnimodularList`,
  `PaperLib.Matrix.primrecPred_isUnit_det`: unimodular characterization and primitive
  recursiveness.
* `PaperLib.Matrix.listEntryGcd_toListList`, `PaperLib.Matrix.primrec_listEntryGcd`,
  `PaperLib.Matrix.primrec_entryGcd`: agreement and primitive recursiveness of entrywise GCD.
* `PaperLib.Matrix.listShiftDiag_toListList`, `PaperLib.Matrix.primrec_listShiftDiag`: agreement
  and primitive recursiveness of diagonal shift.

## References

* C. Bandt, *Self-similar sets. V. Integer matrices and fractal tilings of ℝⁿ*,
  Proc. Amer. Math. Soc. 112 (1991), 549–562, `doi:10.1090/s0002-9939-1991-1036982-1`.
* S. Lang, *Algebra*, revised 3rd edition, Graduate Texts in Mathematics 211, Springer, New York,
  2002, `doi:10.1007/978-1-4613-0041-0`.

## Tags

integer matrix, entrywise gcd, unimodular matrix, primitive recursive, list encoding
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

/-- Scoped `Primcodable` instance on finite-indexed matrices via `Fin m → Fin n → α`. -/
scoped instance instPrimcodableMatrix {m n : ℕ} {α : Type*} [Primcodable α] :
    Primcodable (Matrix (Fin m) (Fin n) α) :=
  inferInstanceAs (Primcodable (Fin m → Fin n → α))

private lemma finset_gcd_mul_natAbs {ι : Type*} [Fintype ι] (c : ℤ) (f : ι → ℤ) :
    (Finset.univ.gcd fun i ↦ (c * f i).natAbs) =
      c.natAbs * Finset.univ.gcd fun i ↦ (f i).natAbs := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [← zero_dvd_iff, Finset.dvd_gcd_iff]
  · refine Nat.dvd_antisymm ?_ ?_
    · have hc_dvd : c.natAbs ∣ Finset.univ.gcd fun i ↦ (c * f i).natAbs :=
        Finset.dvd_gcd_iff.mpr fun i _ ↦ by simp [Int.natAbs_mul]
      rcases hc_dvd with ⟨k, hk⟩
      rw [hk]
      refine mul_dvd_mul_left c.natAbs (Finset.dvd_gcd_iff.mpr fun i _ ↦ ?_)
      have hmul : c.natAbs * k ∣ c.natAbs * (f i).natAbs := by
        rw [← hk, ← Int.natAbs_mul]
        exact Finset.gcd_dvd (Finset.mem_univ i)
      exact (Nat.mul_dvd_mul_iff_left (Int.natAbs_pos.mpr hc)).mp hmul
    · exact Finset.dvd_gcd_iff.mpr fun i _ ↦ by
        simpa [Int.natAbs_mul] using mul_dvd_mul_left c.natAbs (Finset.gcd_dvd (Finset.mem_univ i))

/-! ### Integer matrix entry GCD -/

section EntryGcd

variable {l m n : Type*}

/-- The greatest common divisor of the absolute values of all entries of a finite integer
matrix. -/
def entryGcd [Fintype m] [Fintype n] (A : Matrix m n ℤ) : ℕ :=
  (Finset.univ : Finset (m × n)).gcd fun p ↦ (A p.1 p.2).natAbs

/-- Unfolding equation for `PaperLib.Matrix.entryGcd`. -/
theorem entryGcd_def [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    entryGcd A = (Finset.univ : Finset (m × n)).gcd fun p ↦ (A p.1 p.2).natAbs := by
  rfl

/-- A natural number divides `entryGcd A` iff it divides `(A i j).natAbs` for all `i, j`. -/
theorem dvd_entryGcd_iff [Fintype m] [Fintype n] {A : Matrix m n ℤ} {d : ℕ} :
    d ∣ entryGcd A ↔ ∀ i j, d ∣ (A i j).natAbs := by
  simp [entryGcd, Finset.dvd_gcd_iff]

/-- An integer divides `(entryGcd A : ℤ)` iff it divides every entry `A i j`. -/
theorem intCast_dvd_entryGcd_iff [Fintype m] [Fintype n] {A : Matrix m n ℤ} {d : ℤ} :
    d ∣ (entryGcd A : ℤ) ↔ ∀ i j, d ∣ A i j := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, dvd_entryGcd_iff]
  simp [Int.natAbs_dvd_natAbs]

/-- `entryGcd A` divides the absolute value of every entry of `A`. -/
theorem entryGcd_dvd_natAbs [Fintype m] [Fintype n] (A : Matrix m n ℤ) (i : m) (j : n) :
    entryGcd A ∣ (A i j).natAbs :=
  dvd_entryGcd_iff.mp dvd_rfl i j

/-- `(entryGcd A : ℤ)` divides every entry of `A`. -/
theorem intCast_entryGcd_dvd [Fintype m] [Fintype n] (A : Matrix m n ℤ) (i : m) (j : n) :
    (entryGcd A : ℤ) ∣ A i j :=
  intCast_dvd_entryGcd_iff.mp dvd_rfl i j

/-- The entry GCD of an integer matrix vanishes iff the matrix is zero. -/
@[simp]
theorem entryGcd_eq_zero_iff [Fintype m] [Fintype n] {A : Matrix m n ℤ} :
    entryGcd A = 0 ↔ A = 0 := by
  rw [← zero_dvd_iff, dvd_entryGcd_iff]
  simp only [zero_dvd_iff, Int.natAbs_eq_zero]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by simp [h]⟩

/-- The entry GCD of the zero matrix is `0`. -/
@[simp]
theorem entryGcd_zero [Fintype m] [Fintype n] : entryGcd (0 : Matrix m n ℤ) = 0 :=
  entryGcd_eq_zero_iff.mpr rfl

/-- The entry GCD of the identity matrix on a nonempty index type is `1`. -/
@[simp]
theorem entryGcd_one [Fintype m] [DecidableEq m] [Nonempty m] :
    entryGcd (1 : Matrix m m ℤ) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty m›
  simpa using entryGcd_dvd_natAbs (1 : Matrix m m ℤ) i i

/-- Negating an integer matrix preserves its entry GCD. -/
@[simp]
theorem entryGcd_neg [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    entryGcd (-A) = entryGcd A :=
  Nat.dvd_antisymm
    (dvd_entryGcd_iff.mpr fun i j ↦ by simpa using entryGcd_dvd_natAbs (-A) i j)
    (dvd_entryGcd_iff.mpr fun i j ↦ by simpa using entryGcd_dvd_natAbs A i j)

/-- Transposing an integer matrix preserves its entry GCD. -/
@[simp]
theorem entryGcd_transpose [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    entryGcd Aᵀ = entryGcd A :=
  Nat.dvd_antisymm
    (dvd_entryGcd_iff.mpr fun i j ↦ entryGcd_dvd_natAbs Aᵀ j i)
    (dvd_entryGcd_iff.mpr fun i j ↦ entryGcd_dvd_natAbs A j i)

/-- Scalar multiplication scales the entry GCD by `c.natAbs`. -/
theorem entryGcd_smul [Fintype m] [Fintype n] (c : ℤ) (A : Matrix m n ℤ) :
    entryGcd (c • A) = c.natAbs * entryGcd A :=
  finset_gcd_mul_natAbs c fun p : m × n ↦ A p.1 p.2

/-- Left multiplication by an integer matrix preserves divisibility by `entryGcd A`. -/
theorem entryGcd_dvd_mul_left [Fintype l] [Fintype m] [Fintype n]
    (P : Matrix l m ℤ) (A : Matrix m n ℤ) : entryGcd A ∣ entryGcd (P * A) := by
  refine Int.ofNat_dvd.mp (intCast_dvd_entryGcd_iff.mpr fun i j ↦ ?_)
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (intCast_entryGcd_dvd A k j) (P i k)

/-- Right multiplication by an integer matrix preserves divisibility by `entryGcd A`. -/
theorem entryGcd_dvd_mul_right [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (Q : Matrix n l ℤ) : entryGcd A ∣ entryGcd (A * Q) := by
  refine Int.ofNat_dvd.mp (intCast_dvd_entryGcd_iff.mpr fun i j ↦ ?_)
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (intCast_entryGcd_dvd A i k) (Q k j)

/-- Left multiplication by a unimodular integer matrix preserves `entryGcd`. -/
theorem entryGcd_unit_mul [Fintype m] [DecidableEq m] [Fintype n]
    (U : GL m ℤ) (A : Matrix m n ℤ) : entryGcd ((U : Matrix m m ℤ) * A) = entryGcd A := by
  refine Nat.dvd_antisymm ?_ (entryGcd_dvd_mul_left (U : Matrix m m ℤ) A)
  have h := entryGcd_dvd_mul_left ((U⁻¹ : GL m ℤ) : Matrix m m ℤ) ((U : Matrix m m ℤ) * A)
  rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at h

/-- Right multiplication by a unimodular integer matrix preserves `entryGcd`. -/
theorem entryGcd_mul_unit [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (V : GL n ℤ) : entryGcd (A * (V : Matrix n n ℤ)) = entryGcd A := by
  refine Nat.dvd_antisymm ?_ (entryGcd_dvd_mul_right A (V : Matrix n n ℤ))
  have h := entryGcd_dvd_mul_right (A * (V : Matrix n n ℤ)) ((V⁻¹ : GL n ℤ) : Matrix n n ℤ)
  rwa [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at h

/-- Two-sided multiplication by unimodular integer matrices preserves `entryGcd`. -/
theorem entryGcd_unit_mul_unit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : GL m ℤ) (A : Matrix m n ℤ) (V : GL n ℤ) :
    entryGcd ((U : Matrix m m ℤ) * A * (V : Matrix n n ℤ)) = entryGcd A := by
  rw [entryGcd_mul_unit, entryGcd_unit_mul]

end EntryGcd

/-! ### Integer vector entry GCD -/

section VecGcd

variable {m n : Type*}

/-- The greatest common divisor of the absolute values of all entries of a finite integer
vector. -/
def vecGcd [Fintype n] (v : n → ℤ) : ℕ :=
  Finset.univ.gcd fun i ↦ (v i).natAbs

/-- Unfolding equation for `PaperLib.Matrix.vecGcd`. -/
theorem vecGcd_def [Fintype n] (v : n → ℤ) :
    vecGcd v = Finset.univ.gcd fun i ↦ (v i).natAbs := by
  rfl

/-- A natural number divides `vecGcd v` iff it divides `(v i).natAbs` for every `i`. -/
theorem dvd_vecGcd_iff [Fintype n] {v : n → ℤ} {d : ℕ} :
    d ∣ vecGcd v ↔ ∀ i, d ∣ (v i).natAbs := by
  simp [vecGcd, Finset.dvd_gcd_iff]

/-- An integer divides `(vecGcd v : ℤ)` iff it divides every coordinate `v i`. -/
theorem intCast_dvd_vecGcd_iff [Fintype n] {v : n → ℤ} {d : ℤ} :
    d ∣ (vecGcd v : ℤ) ↔ ∀ i, d ∣ v i := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, dvd_vecGcd_iff]
  simp [Int.natAbs_dvd_natAbs]

/-- `vecGcd v` divides `(v i).natAbs` for every `i`. -/
theorem vecGcd_dvd_natAbs [Fintype n] (v : n → ℤ) (i : n) : vecGcd v ∣ (v i).natAbs :=
  dvd_vecGcd_iff.mp dvd_rfl i

/-- `(vecGcd v : ℤ)` divides `v i` for every `i`. -/
theorem intCast_vecGcd_dvd [Fintype n] (v : n → ℤ) (i : n) : (vecGcd v : ℤ) ∣ v i :=
  intCast_dvd_vecGcd_iff.mp dvd_rfl i

/-- The vector entry GCD vanishes iff the vector is zero. -/
@[simp]
theorem vecGcd_eq_zero_iff [Fintype n] {v : n → ℤ} : vecGcd v = 0 ↔ v = 0 := by
  rw [← zero_dvd_iff, dvd_vecGcd_iff]
  simp [funext_iff]

/-- The vector entry GCD of the zero vector is `0`. -/
@[simp]
theorem vecGcd_zero [Fintype n] : vecGcd (0 : n → ℤ) = 0 :=
  vecGcd_eq_zero_iff.mpr rfl

/-- Negating an integer vector preserves its entry GCD. -/
@[simp]
theorem vecGcd_neg [Fintype n] (v : n → ℤ) : vecGcd (-v) = vecGcd v :=
  Nat.dvd_antisymm
    (dvd_vecGcd_iff.mpr fun i ↦ by simpa using vecGcd_dvd_natAbs (-v) i)
    (dvd_vecGcd_iff.mpr fun i ↦ by simpa using vecGcd_dvd_natAbs v i)

/-- Scalar multiplication scales `vecGcd` by `c.natAbs`. -/
theorem vecGcd_smul [Fintype n] (c : ℤ) (v : n → ℤ) : vecGcd (c • v) = c.natAbs * vecGcd v :=
  finset_gcd_mul_natAbs c v

/-- Left multiplication by an integer matrix preserves divisibility by `vecGcd`. -/
theorem vecGcd_dvd_mulVec [Fintype m] [Fintype n] (A : Matrix m n ℤ) (v : n → ℤ) :
    vecGcd v ∣ vecGcd (A *ᵥ v) :=
  Int.ofNat_dvd.mp <|
    intCast_dvd_vecGcd_iff.mpr fun i ↦ Matrix.dvd_mulVec_apply (intCast_vecGcd_dvd v) A i

/-- Left multiplication by a unimodular integer matrix preserves `vecGcd`. -/
theorem vecGcd_unit_mulVec [Fintype n] [DecidableEq n] (U : GL n ℤ) (v : n → ℤ) :
    vecGcd ((U : Matrix n n ℤ) *ᵥ v) = vecGcd v := by
  refine Nat.dvd_antisymm ?_ (vecGcd_dvd_mulVec (U : Matrix n n ℤ) v)
  have h := vecGcd_dvd_mulVec ((U⁻¹ : GL n ℤ) : Matrix n n ℤ) ((U : Matrix n n ℤ) *ᵥ v)
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec] at h

end VecGcd

/-! ### Canonical list-of-lists encoding and primitive recursiveness -/

section ListEncoding

/-- Row-major canonical encoding of an integer matrix as a list of rows. -/
def toListList {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin n ↦ A i j

/-- Unfolding equation for `PaperLib.Matrix.toListList`. -/
theorem toListList_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    toListList A = List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin n ↦ A i j := by
  rfl

/-- The row-major list encoding of an `m × n` matrix has `m` rows. -/
@[simp]
theorem length_toListList {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (toListList A).length = m := by
  simp [toListList]

/-- Every row in the list encoding of an `m × n` matrix has length `n`. -/
theorem mem_toListList_length {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {row : List ℤ}
    (hrow : row ∈ toListList A) : row.length = n := by
  rw [toListList, List.mem_ofFn] at hrow
  rcases hrow with ⟨i, rfl⟩
  simp

/-- The row-major list encoding `PaperLib.Matrix.toListList` is injective for fixed dimensions. -/
theorem toListList_injective {m n : ℕ} : Function.Injective (@toListList m n) := by
  intro A B h
  ext i j
  have hi := congrArg (fun L : List (List ℤ) ↦ (L.getD i.val []).getD j.val 0) h
  simpa [toListList, List.getD_eq_getElem?_getD] using hi

/-- Two square integer matrices have the same row-major list encoding iff they have the same
dimension and are heterogeneously equal. -/
theorem toListList_eq_iff_square {n₁ n₂ : ℕ} {A : Matrix (Fin n₁) (Fin n₁) ℤ}
    {B : Matrix (Fin n₂) (Fin n₂) ℤ} :
    toListList A = toListList B ↔ n₁ = n₂ ∧ HEq A B := by
  constructor
  · intro h
    have hn : n₁ = n₂ := by simpa using congrArg List.length h
    subst hn
    exact ⟨rfl, heq_of_eq (toListList_injective h)⟩
  · rintro ⟨rfl, hAB⟩
    rw [eq_of_heq hAB]

/-- The row-major list encoding `PaperLib.Matrix.toListList` is primitive recursive. -/
theorem primrec_toListList (m n : ℕ) : Primrec (@toListList m n) := by
  change Primrec fun A : Fin m → Fin n → ℤ ↦
    List.ofFn fun i : Fin m ↦ List.ofFn fun j : Fin n ↦ A i j
  refine Primrec.list_ofFn fun i ↦ Primrec.list_ofFn fun j ↦ ?_
  exact Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i)) (Primrec.const j)

/-! #### Laplace-expansion determinant on list-encoded matrices -/

private def listDetFold (row ds : List ℤ) : ℤ :=
  ((List.range row.length).foldl
    (fun (acc : ℤ × Bool) (j : ℕ) ↦
      let term := row.getD j 0 * ds.getD j 0
      (if acc.2 then acc.1 + term else acc.1 - term, !acc.2))
    (0, true)).1

/-- Determinant of a list-encoded integer matrix computed by Laplace expansion along row `0`,
with `listDet [] = 1`. -/
def listDet : List (List ℤ) → ℤ
  | [] => 1
  | row :: rest =>
    listDetFold row
      ((List.range row.length).map fun j ↦ listDet (rest.map (·.eraseIdx j)))
termination_by L => L.length
decreasing_by simp

/-- The list determinant of the empty matrix is `1`. -/
@[simp]
theorem listDet_nil : listDet [] = 1 := by
  simp [listDet]

private lemma list_ofFn_eraseIdx {n : ℕ} (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    (List.ofFn f).eraseIdx j.val = List.ofFn (f ∘ j.succAbove) := by
  refine List.ext_getElem ?_ ?_
  · simp [List.length_eraseIdx, j.isLt]
  · intro k hk₁ hk₂
    simp only [List.length_ofFn] at hk₂
    rw [List.getElem_eraseIdx, List.getElem_ofFn]
    split_ifs with hlt <;> simp [Fin.succAbove, Fin.lt_def, hlt]

private lemma listDetFold_ofFn_aux {k : ℕ} (f g : Fin k → ℤ) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (List.range m).foldl
        (fun (acc : ℤ × Bool) (j : ℕ) ↦
          let term := (List.ofFn f).getD j 0 * (List.ofFn g).getD j 0
          (if acc.2 then acc.1 + term else acc.1 - term, !acc.2))
        (0, true) =
      (∑ j : Fin m, (-1 : ℤ) ^ (j : ℕ) * f ⟨j, lt_of_lt_of_le j.isLt hm⟩ *
          g ⟨j, lt_of_lt_of_le j.isLt hm⟩,
        decide (Even m))
  | 0, _ => by simp
  | m + 1, hm => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      listDetFold_ofFn_aux f g m (Nat.le_of_succ_le hm)]
    have hlt : m < k := hm
    have hf : (List.ofFn f).getD m 0 = f ⟨m, hlt⟩ := by simp [List.getD_eq_getElem?_getD, hlt]
    have hg : (List.ofFn g).getD m 0 = g ⟨m, hlt⟩ := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hf, hg, Fin.sum_univ_castSucc]
    refine Prod.ext ?_ ?_
    · by_cases hev : Even m
      · simp [hev, Even.neg_one_pow hev]
      · simp [hev, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev), sub_eq_add_neg]
    · by_cases hev : Even m <;> simp [hev, Nat.even_add_one]

private lemma listDetFold_ofFn {k : ℕ} (f g : Fin k → ℤ) :
    listDetFold (List.ofFn f) (List.ofFn g) = ∑ j : Fin k, (-1 : ℤ) ^ (j : ℕ) * f j * g j := by
  simpa [listDetFold] using congrArg Prod.fst (listDetFold_ofFn_aux f g k le_rfl)

/-- The Laplace-expansion list determinant agrees with `Matrix.det` on
`PaperLib.Matrix.toListList`. -/
theorem listDet_toListList : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ),
    listDet (toListList A) = A.det
  | 0, A => by simp [toListList]
  | n + 1, A => by
    have hcons :
        toListList A =
          List.ofFn (fun j : Fin (n + 1) ↦ A 0 j) ::
            List.ofFn (fun i : Fin n ↦ List.ofFn fun j : Fin (n + 1) ↦ A i.succ j) := by
      simp [toListList, List.ofFn_succ]
    rw [hcons, listDet]
    have hmap :
        ((List.range (List.ofFn (fun j : Fin (n + 1) ↦ A 0 j)).length).map fun j ↦
          listDet
            ((List.ofFn (fun i : Fin n ↦ List.ofFn fun j : Fin (n + 1) ↦ A i.succ j)).map
              (·.eraseIdx j))) =
        List.ofFn fun j : Fin (n + 1) ↦ (A.submatrix Fin.succ j.succAbove).det := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      simp only [List.length_ofFn] at hk₂
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hsub :
          (List.ofFn (fun i : Fin n ↦ List.ofFn fun j : Fin (n + 1) ↦ A i.succ j)).map
            (·.eraseIdx k) =
          toListList (A.submatrix Fin.succ (Fin.succAbove ⟨k, hk₂⟩)) := by
        rw [List.map_ofFn, toListList]
        congr 1
        funext i
        exact list_ofFn_eraseIdx (fun j ↦ A i.succ j) ⟨k, hk₂⟩
      rw [hsub, listDet_toListList]
    rw [hmap, listDetFold_ofFn, Matrix.det_succ_row_zero]

private lemma primrec_list_eraseIdx :
    Primrec₂ (List.eraseIdx : List ℤ → ℕ → List ℤ) := by
  have h : Primrec₂ fun (l : List ℤ) (j : ℕ) ↦ l.take j ++ l.drop (j + 1) :=
    Primrec.list_append.comp₂
      (Primrec.list_take.comp₂ Primrec.snd.to₂ Primrec.fst.to₂)
      (Primrec.list_drop.comp₂ (Primrec.succ.comp Primrec.snd).to₂ Primrec.fst.to₂)
  exact h.of_eq fun l j ↦ (List.eraseIdx_eq_take_drop_succ l j).symm

private lemma primrec_listDetFold : Primrec₂ listDetFold := by
  let P := (List ℤ × List ℤ) × ((ℤ × Bool) × ℕ)
  have hrow : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hds : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hacc1 : Primrec fun p : P ↦ p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hacc2 : Primrec fun p : P ↦ p.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hj : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hterm : Primrec fun p : P ↦ p.1.1.getD p.2.2 0 * p.1.2.getD p.2.2 0 :=
    Computability.primrec_int_mul.comp
      ((Primrec.list_getD (0 : ℤ)).comp hrow hj) ((Primrec.list_getD (0 : ℤ)).comp hds hj)
  have hsum : Primrec fun p : P ↦
      if p.2.1.2 = true then p.2.1.1 + p.1.1.getD p.2.2 0 * p.1.2.getD p.2.2 0
      else p.2.1.1 - p.1.1.getD p.2.2 0 * p.1.2.getD p.2.2 0 :=
    Primrec.ite (Primrec.eq.comp hacc2 (Primrec.const true))
      (Computability.primrec_int_add.comp hacc1 hterm)
      (Computability.primrec_int_sub.comp hacc1 hterm)
  have hfold : Primrec fun p : List ℤ × List ℤ ↦
      (List.range p.1.length).foldl
        (fun (acc : ℤ × Bool) (j : ℕ) ↦
          let term := p.1.getD j 0 * p.2.getD j 0
          (if acc.2 then acc.1 + term else acc.1 - term, !acc.2))
        (0, true) :=
    Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (Primrec.const ((0 : ℤ), true))
      (hsum.pair (Primrec.not.comp hacc2)).to₂
  exact Primrec₂.mk (Primrec.fst.comp hfold)

/-- The list determinant `PaperLib.Matrix.listDet` is primitive recursive. -/
theorem primrec_listDet : Primrec listDet := by
  let l : List (List ℤ) → List (List (List ℤ)) := fun L ↦
    List.casesOn (motive := fun _ ↦ List (List (List ℤ))) L [] fun row rest ↦
      (List.range row.length).map fun j ↦ rest.map fun r ↦ r.eraseIdx j
  let g : List (List ℤ) → List ℤ → Option ℤ := fun L ds ↦
    some (List.casesOn (motive := fun _ ↦ ℤ) L (1 : ℤ) fun row _ ↦ listDetFold row ds)
  have hl : Primrec l := by
    have hrange :
        Primrec fun p : List (List ℤ) × (List ℤ × List (List ℤ)) ↦
          List.range p.2.1.length :=
      Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
    have hinner :
        Primrec fun q : (List (List ℤ) × (List ℤ × List (List ℤ))) × ℕ ↦
          q.1.2.2.map fun r ↦ r.eraseIdx q.2 :=
      Primrec.list_map
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (primrec_list_eraseIdx.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
    exact (Primrec.list_casesOn (α := List (List ℤ)) (β := List ℤ) Primrec.id
      (Primrec.const ([] : List (List (List ℤ))))
      (Primrec.list_map hrange hinner.to₂).to₂).of_eq fun _ ↦ rfl
  have hg : Primrec₂ g := by
    have hval :
        Primrec fun p : List (List ℤ) × List ℤ ↦
          List.casesOn (motive := fun _ ↦ ℤ) p.1 (1 : ℤ) fun row _ ↦ listDetFold row p.2 :=
      Primrec.list_casesOn Primrec.fst (Primrec.const (1 : ℤ))
        (primrec_listDetFold.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.fst)).to₂
    exact (Primrec.option_some.comp hval).to₂
  refine Primrec.nat_omega_rec' listDet Primrec.list_length hl hg ?_ ?_
  · intro L L' hL'
    cases L with
    | nil => simp [l] at hL'
    | cons row rest =>
      simp only [l, List.mem_map] at hL'
      rcases hL' with ⟨j, _, rfl⟩
      simp
  · intro L
    cases L with
    | nil => simp [g, l]
    | cons row rest =>
      simp only [g, l, List.map_map]
      rw [listDet]
      rfl

/-! #### Unimodular list matrices -/

/-- A list-encoded integer matrix is unimodular if it encodes some `g : GL (Fin n) ℤ`. -/
def IsUnimodularList (L : List (List ℤ)) : Prop :=
  ∃ (n : ℕ) (g : GL (Fin n) ℤ), toListList (g : Matrix (Fin n) (Fin n) ℤ) = L

/-- Unfolding equation for `PaperLib.Matrix.IsUnimodularList`. -/
theorem isUnimodularList_def (L : List (List ℤ)) :
    IsUnimodularList L ↔
      ∃ (n : ℕ) (g : GL (Fin n) ℤ), toListList (g : Matrix (Fin n) (Fin n) ℤ) = L :=
  Iff.rfl

/-- A list of integer lists encodes a unimodular matrix iff it is square and has Laplace
determinant `1` or `-1`. -/
theorem isUnimodularList_iff (L : List (List ℤ)) :
    IsUnimodularList L ↔
      (∀ row ∈ L, row.length = L.length) ∧ (listDet L = 1 ∨ listDet L = -1) := by
  constructor
  · rintro ⟨n, g, rfl⟩
    refine ⟨fun row hrow ↦ ?_, ?_⟩
    · rw [length_toListList]
      exact mem_toListList_length _ hrow
    · rw [listDet_toListList]
      exact Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  · rintro ⟨hsq, hdet⟩
    let n := L.length
    let A : Matrix (Fin n) (Fin n) ℤ := fun i j ↦ (L.getD i.val []).getD j.val 0
    have hA : toListList A = L := by
      refine List.ext_getElem (by simp [n]) fun i hi₁ hi₂ ↦ ?_
      have hlen : L[i].length = n := hsq L[i] (List.getElem_mem hi₂)
      refine List.ext_getElem (by simpa [toListList] using hlen.symm) fun j hj₁ hj₂ ↦ ?_
      simp only [toListList, List.getElem_ofFn, A]
      simp [List.getD_eq_getElem?_getD, hi₂, hj₂]
    have hunit_det : IsUnit A.det := by
      rw [Int.isUnit_iff, ← listDet_toListList, hA]
      exact hdet
    rcases (Matrix.isUnit_iff_isUnit_det A).mpr hunit_det with ⟨g, hg⟩
    exact ⟨n, g, by simpa [hg] using hA⟩

/-- Recognizing unimodular list-encoded matrices is primitive recursive. -/
theorem primrecPred_isUnimodularList : PrimrecPred IsUnimodularList := by
  have hsq : PrimrecPred fun L : List (List ℤ) ↦ ∀ row ∈ L, row.length = L.length := by
    have hrel : PrimrecRel fun (row : List ℤ) (k : ℕ) ↦ row.length = k :=
      Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
    exact (PrimrecRel.forall_mem_list hrel).comp Primrec.id Primrec.list_length
  have hdet : PrimrecPred fun L : List (List ℤ) ↦ listDet L = 1 ∨ listDet L = -1 :=
    (Primrec.eq.comp primrec_listDet (Primrec.const (1 : ℤ))).or
      (Primrec.eq.comp primrec_listDet (Primrec.const (-1 : ℤ)))
  exact (hsq.and hdet).of_eq fun L ↦ (isUnimodularList_iff L).symm

/-- Testing whether an `n × n` integer matrix has unit determinant is primitive recursive. -/
theorem primrecPred_isUnit_det (n : ℕ) :
    PrimrecPred fun A : Matrix (Fin n) (Fin n) ℤ ↦ IsUnit A.det := by
  have hdet : Primrec fun A : Matrix (Fin n) (Fin n) ℤ ↦ listDet (toListList A) :=
    primrec_listDet.comp (primrec_toListList n n)
  have hpred : PrimrecPred fun A : Matrix (Fin n) (Fin n) ℤ ↦
      listDet (toListList A) = 1 ∨ listDet (toListList A) = -1 :=
    (Primrec.eq.comp hdet (Primrec.const (1 : ℤ))).or
      (Primrec.eq.comp hdet (Primrec.const (-1 : ℤ)))
  exact hpred.of_eq fun A ↦ by rw [listDet_toListList, Int.isUnit_iff]

/-! #### List-level entry GCD -/

/-- Entrywise GCD of a list-encoded integer matrix. -/
def listEntryGcd (L : List (List ℤ)) : ℕ :=
  (L.flatten.map Int.natAbs).foldl Nat.gcd 0

/-- Unfolding equation for `PaperLib.Matrix.listEntryGcd`. -/
theorem listEntryGcd_def (L : List (List ℤ)) :
    listEntryGcd L = (L.flatten.map Int.natAbs).foldl Nat.gcd 0 := by
  rfl

private lemma dvd_foldl_gcd_iff : ∀ (xs : List ℕ) (a d : ℕ),
    d ∣ xs.foldl Nat.gcd a ↔ d ∣ a ∧ ∀ x ∈ xs, d ∣ x
  | [], a, d => by simp
  | x :: xs, a, d => by
    simp [dvd_foldl_gcd_iff xs (Nat.gcd a x) d, Nat.dvd_gcd_iff, and_assoc]

/-- `PaperLib.Matrix.listEntryGcd` agrees with `PaperLib.Matrix.entryGcd` on
`PaperLib.Matrix.toListList`. -/
theorem listEntryGcd_toListList {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    listEntryGcd (toListList A) = entryGcd A := by
  have hiff : ∀ d : ℕ, d ∣ listEntryGcd (toListList A) ↔ d ∣ entryGcd A := by
    intro d
    rw [listEntryGcd, dvd_foldl_gcd_iff, dvd_entryGcd_iff]
    simp only [dvd_zero, true_and]
    constructor
    · intro h i j
      refine h (A i j).natAbs (List.mem_map.mpr ⟨A i j, List.mem_flatten.mpr ?_, rfl⟩)
      exact ⟨List.ofFn (fun k : Fin n ↦ A i k),
        List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
    · intro h x hx
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases List.mem_flatten.mp hz with ⟨row, hrow, hzrow⟩
      rcases List.mem_ofFn.mp hrow with ⟨i, rfl⟩
      rcases List.mem_ofFn.mp hzrow with ⟨j, rfl⟩
      exact h i j
  exact Nat.dvd_antisymm ((hiff _).mp dvd_rfl) ((hiff _).mpr dvd_rfl)

/-- The list-level entry GCD `PaperLib.Matrix.listEntryGcd` is primitive recursive. -/
theorem primrec_listEntryGcd : Primrec listEntryGcd := by
  have hmap : Primrec fun L : List (List ℤ) ↦ L.flatten.map Int.natAbs :=
    Primrec.list_map Primrec.list_flatten
      (Computability.primrec_int_natAbs.comp Primrec.snd).to₂
  exact Primrec.list_foldl hmap (Primrec.const 0)
    (Primrec.nat_gcd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Computing `PaperLib.Matrix.entryGcd` on `Fin m × Fin n` integer matrices is primitive
recursive. -/
theorem primrec_entryGcd (m n : ℕ) : Primrec (@entryGcd (Fin m) (Fin n) _ _) :=
  (primrec_listEntryGcd.comp (primrec_toListList m n)).of_eq fun A ↦
    listEntryGcd_toListList A

/-! #### Diagonal shift on list-encoded matrices -/

/-- Subtracts `c` from the `(i, i)` entry of each row `i` of a list-encoded integer matrix. -/
def listShiftDiag (L : List (List ℤ)) (c : ℤ) : List (List ℤ) :=
  (List.range L.length).map fun i ↦
    let row := L.getD i []
    (List.range row.length).map fun j ↦
      if j = i then row.getD j 0 - c else row.getD j 0

/-- Unfolding equation for `PaperLib.Matrix.listShiftDiag`. -/
theorem listShiftDiag_def (L : List (List ℤ)) (c : ℤ) :
    listShiftDiag L c =
      (List.range L.length).map fun i ↦
        let row := L.getD i []
        (List.range row.length).map fun j ↦
          if j = i then row.getD j 0 - c else row.getD j 0 := by
  rfl

/-- `PaperLib.Matrix.listShiftDiag` corresponds to subtracting `c • 1` on
`PaperLib.Matrix.toListList`. -/
theorem listShiftDiag_toListList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) :
    listShiftDiag (toListList A) c = toListList (A - c • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  refine List.ext_getElem (by simp [listShiftDiag]) fun i hi₁ hi₂ ↦ ?_
  have hi : i < n := by simpa using hi₂
  refine List.ext_getElem (by simp [listShiftDiag, toListList, List.getD_eq_getElem?_getD, hi])
    fun j hj₁ hj₂ ↦ ?_
  have hj : j < n := by simpa [toListList] using hj₂
  simp only [listShiftDiag, toListList, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, hj, ↓reduceDIte, Option.getD_some,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h).symm
    simp [hij, hji]

/-- Diagonal shifting `PaperLib.Matrix.listShiftDiag` is primitive recursive. -/
theorem primrec_listShiftDiag : Primrec₂ listShiftDiag := by
  let P := (List (List ℤ) × ℤ) × ℕ
  have hrow : Primrec fun p : P ↦ p.1.1.getD p.2 [] :=
    (Primrec.list_getD ([] : List ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hinner : Primrec fun q : P × ℕ ↦
      let row := q.1.1.1.getD q.1.2 []
      if q.2 = q.1.2 then row.getD q.2 0 - q.1.1.2 else row.getD q.2 0 := by
    have hval : Primrec fun q : P × ℕ ↦ (q.1.1.1.getD q.1.2 []).getD q.2 0 :=
      (Primrec.list_getD (0 : ℤ)).comp (hrow.comp Primrec.fst) Primrec.snd
    have hc : Primrec fun q : P × ℕ ↦ q.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hcond : PrimrecPred fun q : P × ℕ ↦ q.2 = q.1.2 :=
      Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
    exact Primrec.ite hcond (Computability.primrec_int_sub.comp hval hc) hval
  have houter : Primrec fun p : P ↦
      let row := p.1.1.getD p.2 []
      (List.range row.length).map fun j ↦
        if j = p.2 then row.getD j 0 - p.1.2 else row.getD j 0 :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hrow)) hinner.to₂
  exact Primrec₂.mk <|
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) houter.to₂

end ListEncoding

end PaperLib.Matrix
