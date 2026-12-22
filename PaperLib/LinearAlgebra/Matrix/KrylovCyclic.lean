/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.RE
public import PaperLib.LinearAlgebra.Matrix.EntryGcd

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE

/-!
# Krylov Matrices, Cyclic-Vector Grid Testing, and List-Level Computability

This module (`namespace PaperLib.Matrix`) develops the Krylov matrix
$K(A, v) = [v \mid A v \mid \cdots \mid A^{n-1} v]$ for an $n \times n$ integer matrix $A$ and
vector $v \in \mathbb{Z}^n$, together with:

1. **Polynomial equivariance**: $K(A, p(A) v) = p(A) K(A, v)$ for every $p \in \mathbb{Z}[X]$,
   hence $\det K(A, p(A) v) = \det(p(A)) \det K(A, v)$.
2. **Finite grid test for rational cyclicity**: $\det K(A, v)$ vanishes identically on
   $\mathbb{Z}^n$ if and only if it vanishes on the finite grid $\{0, 1, \dots, n\}^n$.
3. **List-level Krylov matrices and box enumeration**: primitive-recursive encodings `listKrylov`
   and `listBox` matching `krylovMatrix` and finite integer boxes, yielding computability of the
   non-cyclicity grid predicate and recursive enumerability of unimodular cyclic vectors.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.krylovMatrix`: the $n \times n$ Krylov matrix with columns $A^j v$.
* `PaperLib.Matrix.listDot`, `PaperLib.Matrix.listMulVec`, `PaperLib.Matrix.listMatPowVec`,
  `PaperLib.Matrix.listTranspose`, `PaperLib.Matrix.listKrylov`: list-level matrix-vector product,
  matrix-power iterates, and Krylov matrix construction.
* `PaperLib.Matrix.listBox`: finite enumeration of integer lists of fixed length in a box.

## Main results

* `PaperLib.Matrix.krylovMatrix_aeval_mulVec`, `PaperLib.Matrix.det_krylovMatrix_aeval_mulVec`:
  polynomial equivariance of `krylovMatrix` and its determinant.
* `PaperLib.Matrix.det_krylovMatrix_eq_zero_of_grid`: grid zero-test on $\{0, \dots, n\}^n$.
* `PaperLib.Matrix.listKrylov_toListList`, `PaperLib.Matrix.listDet_listKrylov_toListList`,
  `PaperLib.Matrix.primrec_listKrylov`, `PaperLib.Matrix.primrec_listBox`: list-level agreement
  and primitive recursiveness.
* `PaperLib.Matrix.computablePred_forall_mem_list`,
  `PaperLib.Matrix.computablePred_notCyclicGrid`, `PaperLib.Matrix.rePred_exists_krylov_unit`:
  computable bounded-list universal quantification, computability of rational non-cyclicity, and
  recursive enumerability of integral cyclicity.

## References

* K. Hoffman and R. Kunze, *Linear Algebra*, 2nd ed., Prentice-Hall, Englewood Cliffs, NJ, 1971,
  ISBN 0-13-536797-2.
* G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*, Enseign. Math. (2)
  **58** (2012), no. 1–2, 189–203, doi:10.4171/lem/58-1-9.

## Tags

krylov matrix, cyclic vector, integer matrix, computable predicate, recursively enumerable
-/

public section

open scoped _root_.Matrix

namespace PaperLib.Matrix

section KrylovMatrix

variable {n : ℕ}

/-- The $n \times n$ Krylov matrix whose $j$-th column is $A^j v$. -/
def krylovMatrix (A : _root_.Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    _root_.Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ ((A ^ (j : ℕ)) *ᵥ v) i

/-- Unfolding equation for `PaperLib.Matrix.krylovMatrix`. -/
theorem krylovMatrix_def (A : _root_.Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    krylovMatrix A v = fun (i j : Fin n) ↦ ((A ^ (j : ℕ)) *ᵥ v) i := by
  rfl

/-- Entry formula for `PaperLib.Matrix.krylovMatrix`. -/
@[simp]
theorem krylovMatrix_apply (A : _root_.Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ)
    (i j : Fin n) : krylovMatrix A v i j = ((A ^ (j : ℕ)) *ᵥ v) i := by
  rfl

/-- Scalar multiplication in the seed vector scales `krylovMatrix` linearly. -/
theorem krylovMatrix_smul (A : _root_.Matrix (Fin n) (Fin n) ℤ) (c : ℤ) (v : Fin n → ℤ) :
    krylovMatrix A (c • v) = c • krylovMatrix A v := by
  ext i j
  rw [krylovMatrix_apply, _root_.Matrix.smul_apply, krylovMatrix_apply, _root_.Matrix.mulVec_smul,
    Pi.smul_apply]

/-- Left multiplication by any matrix commuting with `A` commutes with forming `krylovMatrix`. -/
theorem krylovMatrix_mulVec_of_commute {A B : _root_.Matrix (Fin n) (Fin n) ℤ}
    (hAB : Commute A B) (v : Fin n → ℤ) :
    krylovMatrix A (B *ᵥ v) = B * krylovMatrix A v := by
  ext i j
  have hcomm : A ^ (j : ℕ) * B = B * A ^ (j : ℕ) := (hAB.pow_left (j : ℕ)).eq
  calc
    krylovMatrix A (B *ᵥ v) i j = ((A ^ (j : ℕ) * B) *ᵥ v) i := by
      rw [krylovMatrix_apply, _root_.Matrix.mulVec_mulVec]
    _ = (B *ᵥ ((A ^ (j : ℕ)) *ᵥ v)) i := by
      rw [hcomm, ← _root_.Matrix.mulVec_mulVec]
    _ = (B * krylovMatrix A v) i j := by
      simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.mul_apply, krylovMatrix_apply]

/-- Polynomial equivariance of `krylovMatrix`: $K(A, p(A) v) = p(A) K(A, v)$. -/
theorem krylovMatrix_aeval_mulVec (A : _root_.Matrix (Fin n) (Fin n) ℤ) (p : Polynomial ℤ)
    (v : Fin n → ℤ) :
    krylovMatrix A (Polynomial.aeval A p *ᵥ v) = Polynomial.aeval A p * krylovMatrix A v := by
  refine krylovMatrix_mulVec_of_commute ?_ v
  change A * Polynomial.aeval A p = Polynomial.aeval A p * A
  have hcomm :
      Polynomial.aeval A (Polynomial.X : Polynomial ℤ) * Polynomial.aeval A p =
        Polynomial.aeval A p * Polynomial.aeval A (Polynomial.X : Polynomial ℤ) := by
    rw [← map_mul, ← map_mul, mul_comm]
  simpa only [Polynomial.aeval_X] using hcomm

/-- Determinant multiplicativity under polynomial action on the seed vector:
$\det K(A, p(A) v) = \det(p(A)) \det K(A, v)$. -/
theorem det_krylovMatrix_aeval_mulVec (A : _root_.Matrix (Fin n) (Fin n) ℤ) (p : Polynomial ℤ)
    (v : Fin n → ℤ) :
    (krylovMatrix A (Polynomial.aeval A p *ᵥ v)).det =
      (Polynomial.aeval A p).det * (krylovMatrix A v).det := by
  rw [krylovMatrix_aeval_mulVec, _root_.Matrix.det_mul]

/-- The image of a coordinate vector `w` under `krylovMatrix A v` equals `p(A) *ᵥ v` where `p`
is the polynomial with coefficients `w`. -/
theorem krylovMatrix_mulVec_eq_aeval (A : _root_.Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    krylovMatrix A v *ᵥ w =
      Polynomial.aeval A (∑ j : Fin n, Polynomial.C (w j) * Polynomial.X ^ (j : ℕ)) *ᵥ v := by
  ext i
  simp only [_root_.Matrix.mulVec, dotProduct, krylovMatrix_apply, map_sum, map_mul,
    Polynomial.aeval_C, map_pow, Polynomial.aeval_X, _root_.Matrix.sum_apply,
    _root_.Matrix.smul_apply, smul_eq_mul, Algebra.algebraMap_eq_smul_one,
    _root_.Matrix.smul_mul, _root_.Matrix.one_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end KrylovMatrix

section GridZeroTest

private lemma exists_poly_det_krylovMatrix_update {n : ℕ}
    (A : _root_.Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) (k : Fin n) :
    ∃ P : Polynomial ℤ, P.natDegree ≤ n ∧
      ∀ t : ℤ, P.eval t = (krylovMatrix A (Function.update v k t)).det := by
  let linEntry : Fin n → Fin n → Polynomial ℤ := fun i j ↦
    Polynomial.C (∑ m ∈ Finset.univ.erase k, (A ^ (j : ℕ)) i m * v m) +
      Polynomial.C ((A ^ (j : ℕ)) i k) * Polynomial.X
  have hlin_deg : ∀ i j, (linEntry i j).natDegree ≤ 1 := fun i j ↦ by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp only [Polynomial.natDegree_C, Nat.zero_le]
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hlin_eval : ∀ i j (t : ℤ),
      (linEntry i j).eval t = krylovMatrix A (Function.update v k t) i j := fun i j t ↦ by
    simp only [linEntry, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, krylovMatrix_apply, _root_.Matrix.mulVec, dotProduct]
    have hsplit :
        ∑ m : Fin n, (A ^ (j : ℕ)) i m * Function.update v k t m =
          (A ^ (j : ℕ)) i k * t +
            ∑ m ∈ Finset.univ.erase k, (A ^ (j : ℕ)) i m * v m := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun m : Fin n ↦ (A ^ (j : ℕ)) i m * Function.update v k t m) (Finset.mem_univ k)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [hsplit, add_comm]
  let P : Polynomial ℤ :=
    ∑ σ : Equiv.Perm (Fin n),
      Polynomial.C (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, linEntry (σ i) i
  refine ⟨P, ?_, fun t ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc
      ∑ i : Fin n, (linEntry (σ i) i).natDegree ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ ↦ hlin_deg (σ i) i
      _ = n := by simp
  · rw [_root_.Matrix.det_apply]
    change Polynomial.evalRingHom t P = _
    simp only [P, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, map_prod]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ hlin_eval (σ i) i t

private lemma poly_eq_zero_of_eval_grid {n : ℕ} {P : Polynomial ℤ} (hdeg : P.natDegree ≤ n)
    (heval : ∀ m : ℕ, m ≤ n → P.eval (m : ℤ) = 0) : P = 0 := by
  by_contra hP
  let S : Finset ℤ := (Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ)
  have hScard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact heval m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have hle : S.card ≤ P.natDegree :=
    (Finset.card_le_card hSsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

/-- **Finite Grid Zero-Test for Krylov Determinants**: if $\det K(A, v) = 0$ for every integer
vector $v \in \{0, 1, \dots, n\}^n$, then $\det K(A, v) = 0$ for every $v \in \mathbb{Z}^n$. -/
theorem det_krylovMatrix_eq_zero_of_grid {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ)
    (hgrid : ∀ v : Fin n → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ (n : ℤ)) → (krylovMatrix A v).det = 0) :
    ∀ v : Fin n → ℤ, (krylovMatrix A v).det = 0 := by
  let badCount : (Fin n → ℤ) → ℕ :=
    fun v ↦ (Finset.univ.filter fun i : Fin n ↦ ¬ (0 ≤ v i ∧ v i ≤ (n : ℤ))).card
  suffices hmain : ∀ (c : ℕ) (v : Fin n → ℤ), badCount v = c → (krylovMatrix A v).det = 0 from
    fun v ↦ hmain (badCount v) v rfl
  intro c
  induction c with
  | zero =>
    intro v hv
    refine hgrid v fun i ↦ ?_
    by_contra hi
    have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ ¬ (0 ≤ v j ∧ v j ≤ (n : ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hpos : 0 < badCount v := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ c ih =>
    intro v hv
    have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ ¬ (0 ≤ v j ∧ v j ≤ (n : ℤ))).card := by
      change 0 < badCount v
      omega
    have hne : (Finset.univ.filter fun j : Fin n ↦ ¬ (0 ≤ v j ∧ v j ≤ (n : ℤ))).Nonempty :=
      Finset.card_pos.mp hpos
    obtain ⟨k, hk⟩ := hne
    obtain ⟨P, hPdeg, hPeval⟩ := exists_poly_det_krylovMatrix_update A v k
    have hPzero : P = 0 := by
      refine poly_eq_zero_of_eval_grid hPdeg fun m hm ↦ ?_
      rw [hPeval (m : ℤ)]
      have hbad : badCount (Function.update v k (m : ℤ)) = c := by
        have hsub :
            (Finset.univ.filter fun j : Fin n ↦
              ¬ (0 ≤ Function.update v k (m : ℤ) j ∧ Function.update v k (m : ℤ) j ≤ (n : ℤ))) =
            (Finset.univ.filter fun j : Fin n ↦ ¬ (0 ≤ v j ∧ v j ≤ (n : ℤ))).erase k := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hjk : j = k
          · subst hjk
            simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false,
              not_not]
            exact ⟨Int.natCast_nonneg m, Int.ofNat_le.mpr hm⟩
          · simp [hjk]
        change (Finset.univ.filter _).card = c
        rw [hsub, Finset.card_erase_of_mem hk]
        change badCount v - 1 = c
        omega
      exact ih (Function.update v k (m : ℤ)) hbad
    have h1 := hPeval (v k)
    rw [hPzero, Polynomial.eval_zero, Function.update_eq_self] at h1
    exact h1.symm

end GridZeroTest

section ListKrylov

/-- Dot product of two integer lists, padding missing entries with `0`. -/
def listDot (u v : List ℤ) : ℤ :=
  (List.range u.length).foldl (fun acc j ↦ acc + u.getD j 0 * v.getD j 0) 0

/-- Matrix-vector multiplication on list-encoded integer matrices and vectors. -/
def listMulVec (L : List (List ℤ)) (v : List ℤ) : List ℤ :=
  L.map fun row ↦ listDot row v

/-- The `k`-th iterate `L^k * v` of list-encoded matrix-vector multiplication. -/
def listMatPowVec (L : List (List ℤ)) (v : List ℤ) : ℕ → List ℤ
  | 0 => v
  | k + 1 => listMulVec L (listMatPowVec L v k)

/-- Row-major transpose of a list of column vectors into `n` rows. -/
def listTranspose (n : ℕ) (cols : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map fun i ↦ cols.map fun col ↦ col.getD i 0

/-- List-encoded Krylov matrix `[v | L v | ... | L^(n-1) v]` where `n = L.length`. -/
def listKrylov (L : List (List ℤ)) (v : List ℤ) : List (List ℤ) :=
  listTranspose L.length ((List.range L.length).map (listMatPowVec L v))

private lemma listDot_ofFn_aux {n : ℕ} (u v : Fin n → ℤ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (List.range m).foldl
        (fun acc j ↦ acc + (List.ofFn u).getD j 0 * (List.ofFn v).getD j 0) 0 =
      ∑ j : Fin m, u ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ * v ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  | 0, _ => by simp
  | m + 1, hm => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      listDot_ofFn_aux u v m (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
    have hlt : m < n := hm
    simp [List.getD_eq_getElem?_getD, hlt]

private lemma listDot_ofFn {n : ℕ} (u v : Fin n → ℤ) :
    listDot (List.ofFn u) (List.ofFn v) = dotProduct u v := by
  simpa [listDot, dotProduct] using listDot_ofFn_aux u v n le_rfl

/-- `listMulVec` agrees with `Matrix.mulVec` on `toListList` and `List.ofFn`. -/
theorem listMulVec_toListList {m n : ℕ} (A : _root_.Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    listMulVec (toListList A) (List.ofFn v) = List.ofFn (A *ᵥ v) := by
  rw [listMulVec, toListList_def, List.map_ofFn]
  congr 1
  funext i
  exact listDot_ofFn (fun j ↦ A i j) v

/-- `listMatPowVec` agrees with `(A ^ k) *ᵥ v` on `toListList` and `List.ofFn`. -/
theorem listMatPowVec_toListList {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    ∀ k : ℕ, listMatPowVec (toListList A) (List.ofFn v) k = List.ofFn ((A ^ k) *ᵥ v)
  | 0 => by simp [listMatPowVec]
  | k + 1 => by
    rw [listMatPowVec, listMatPowVec_toListList A v k, listMulVec_toListList,
      _root_.Matrix.mulVec_mulVec, ← pow_succ']

/-- `PaperLib.Matrix.listKrylov` agrees with `PaperLib.Matrix.krylovMatrix` on `toListList`. -/
theorem listKrylov_toListList {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    listKrylov (toListList A) (List.ofFn v) = toListList (krylovMatrix A v) := by
  rw [listKrylov, length_toListList, listTranspose]
  conv_rhs => rw [toListList_def]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < n := by simpa using hi₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  have hj : j < n := by simpa using hj₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    listMatPowVec_toListList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
    Option.getD_some, krylovMatrix]

/-- `listDet (listKrylov (toListList A) (List.ofFn v))` equals `(krylovMatrix A v).det`. -/
theorem listDet_listKrylov_toListList {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) :
    listDet (listKrylov (toListList A) (List.ofFn v)) = (krylovMatrix A v).det := by
  rw [listKrylov_toListList, listDet_toListList]

private lemma primrec_listDot : Primrec₂ listDot := by
  let P := (List ℤ × List ℤ) × (ℤ × ℕ)
  have hu : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hv : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hacc : Primrec fun p : P ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hstep : Primrec fun p : P ↦ p.2.1 + p.1.1.getD p.2.2 0 * p.1.2.getD p.2.2 0 :=
    Computability.primrec_int_add.comp hacc
      (Computability.primrec_int_mul.comp
        ((Primrec.list_getD (0 : ℤ)).comp hu hj)
        ((Primrec.list_getD (0 : ℤ)).comp hv hj))
  exact Primrec₂.mk <| Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.const (0 : ℤ))
    hstep.to₂

private lemma primrec_listMulVec : Primrec₂ listMulVec :=
  Primrec₂.mk <| Primrec.list_map Primrec.fst
    (primrec_listDot.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂

private lemma primrec_listMatPowVec :
    Primrec fun p : (List (List ℤ) × List ℤ) × ℕ ↦ listMatPowVec p.1.1 p.1.2 p.2 := by
  have hstep : Primrec₂ fun (lv : List (List ℤ) × List ℤ) (q : ℕ × List ℤ) ↦
      listMulVec lv.1 q.2 :=
    Primrec₂.mk <| primrec_listMulVec.comp
      (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  have hrec := Primrec.nat_rec (Primrec.snd (α := List (List ℤ)) (β := List ℤ)) hstep
  exact Primrec.of_eq hrec fun p ↦ by
    obtain ⟨⟨L, v⟩, k⟩ := p
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [listMatPowVec]
      rw [← ih]

private lemma primrec_listTranspose : Primrec₂ listTranspose := by
  have hinner : Primrec fun p : (ℕ × List (List ℤ)) × ℕ ↦
      p.1.2.map fun col ↦ col.getD p.2 0 :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      ((Primrec.list_getD (0 : ℤ)).comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  exact Primrec₂.mk <| Primrec.list_map (Primrec.list_range.comp Primrec.fst) hinner.to₂

/-- `PaperLib.Matrix.listKrylov` is primitive recursive. -/
theorem primrec_listKrylov : Primrec₂ listKrylov := by
  have hcols : Primrec fun p : List (List ℤ) × List ℤ ↦
      (List.range p.1.length).map (listMatPowVec p.1 p.2) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      primrec_listMatPowVec.to₂
  exact Primrec₂.mk <| primrec_listTranspose.comp (Primrec.list_length.comp Primrec.fst) hcols

end ListKrylov

section BoxEnumeration

/-- All integer lists of length `n` whose entries lie in `{lo, lo + 1, ..., lo + width - 1}`. -/
def listBox (lo : ℤ) (width : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 =>
    ((listBox lo width n).map fun v ↦
      (List.range width).map fun k : ℕ ↦ (lo + Int.ofNat k) :: v).flatten

/-- Membership characterization of `PaperLib.Matrix.listBox`. -/
theorem mem_listBox_iff (lo : ℤ) (width : ℕ) :
    ∀ (n : ℕ) (v : List ℤ),
      v ∈ listBox lo width n ↔
        v.length = n ∧ ∀ x ∈ v, lo ≤ x ∧ x < lo + (width : ℤ)
  | 0, v => by
    cases v with
    | nil => simp [listBox]
    | cons a as => simp [listBox]
  | n + 1, v => by
    cases v with
    | nil =>
      simp [listBox]
    | cons a as =>
      simp only [listBox, List.mem_flatten, List.mem_map, List.length_cons,
        Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, ha⟩
        rcases List.mem_map.mp ha with ⟨k, hk, heq⟩
        have hklt : k < width := List.mem_range.mp hk
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        obtain ⟨hlen, hall⟩ := (mem_listBox_iff lo width n w).mp hw
        simp only [Int.ofNat_eq_natCast]
        exact ⟨hlen, ⟨by omega, by omega⟩, hall⟩
      · rintro ⟨hlen, ⟨hlo, hhi⟩, hall⟩
        refine ⟨_, ⟨as, (mem_listBox_iff lo width n as).mpr ⟨hlen, hall⟩, rfl⟩, ?_⟩
        refine List.mem_map.mpr ⟨(a - lo).toNat, List.mem_range.mpr (by omega), ?_⟩
        simp only [List.cons.injEq, Int.ofNat_eq_natCast, and_true]
        omega

/-- `PaperLib.Matrix.listBox` is primitive recursive. -/
theorem primrec_listBox :
    Primrec fun p : (ℤ × ℕ) × ℕ ↦ listBox p.1.1 p.1.2 p.2 := by
  let S := (ℤ × ℕ) × (ℕ × List (List ℤ))
  have hinner : Primrec fun q : (S × List ℤ) × ℕ ↦ (q.1.1.1.1 + Int.ofNat q.2) :: q.1.2 :=
    Primrec.list_cons.comp
      (Computability.primrec_int_add.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Computability.primrec_int_ofNat.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)
  have hmid : Primrec fun r : S × List ℤ ↦
      (List.range r.1.1.2).map fun k : ℕ ↦ (r.1.1.1 + Int.ofNat k) :: r.2 :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      hinner.to₂
  have hstep : Primrec₂ fun (lw : ℤ × ℕ) (q : ℕ × List (List ℤ)) ↦
      (q.2.map fun v ↦ (List.range lw.2).map fun k : ℕ ↦ (lw.1 + Int.ofNat k) :: v).flatten :=
    Primrec₂.mk <| Primrec.list_flatten.comp
      (Primrec.list_map (Primrec.snd.comp Primrec.snd) hmid.to₂)
  have hrec := Primrec.nat_rec (Primrec.const (α := ℤ × ℕ) ([[]] : List (List ℤ))) hstep
  exact Primrec.of_eq hrec fun p ↦ by
    obtain ⟨⟨lo, width⟩, n⟩ := p
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [listBox]
      rw [← ih]

/-- Checking a computable predicate over all elements of a computably generated list is
computable. -/
theorem computablePred_forall_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Prop} (hf : Computable f)
    (hp : ComputablePred fun q : α × β ↦ p q.1 q.2) :
    ComputablePred fun a ↦ ∀ b ∈ f a, p a b := by
  classical
  have hstep : Computable fun q : α × (Bool × β) ↦ q.2.1 && decide (p q.1 q.2.2) :=
    Primrec.and.to_comp.comp
      (Computable.fst.comp Computable.snd)
      (hp.decide.comp (Computable.pair Computable.fst (Computable.snd.comp Computable.snd)))
  have hfold : Computable fun a : α ↦
      (f a).foldl (fun acc b ↦ acc && decide (p a b)) true :=
    Computable.list_foldl hf (Computable.const true) hstep.to₂
  refine Computable.computablePred (hfold.of_eq fun a ↦ ?_)
  have aux : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc b ↦ acc && decide (p a b)) init =
        (init && decide (∀ b ∈ l, p a b)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, ih]
      cases init <;> by_cases hx : p a x <;> by_cases hxs : ∀ b ∈ xs, p a b <;> simp [hx, hxs]
  simpa using aux (f a) true

/-- Recognizing list-encoded matrices whose Krylov determinant vanishes on the grid
$\{0, \dots, n\}^n$ is computable. -/
theorem computablePred_notCyclicGrid :
    ComputablePred fun L : List (List ℤ) ↦
      ∀ v ∈ listBox 0 (L.length + 1) L.length, listDet (listKrylov L v) = 0 := by
  have hbox : Computable fun L : List (List ℤ) ↦ listBox 0 (L.length + 1) L.length :=
    primrec_listBox.to_comp.comp
      (Computable.pair
        (Computable.pair (Computable.const (0 : ℤ))
          (Primrec.succ.to_comp.comp Primrec.list_length.to_comp))
        Primrec.list_length.to_comp)
  have hdet : ComputablePred fun p : List (List ℤ) × List ℤ ↦ listDet (listKrylov p.1 p.2) = 0 :=
    (Primrec.eq.comp (primrec_listDet.comp primrec_listKrylov)
      (Primrec.const (0 : ℤ))).computablePred
  exact computablePred_forall_mem_list hbox hdet

/-- Recognizing list-encoded unimodular matrices of positive dimension admitting an integral
cyclic vector (Krylov determinant `±1`) is recursively enumerable (`REPred`). -/
theorem rePred_exists_krylov_unit :
    REPred fun L : List (List ℤ) ↦
      IsUnimodularList L ∧ 0 < L.length ∧
        ∃ v : List ℤ, v.length = L.length ∧
          (listDet (listKrylov L v) = 1 ∨ listDet (listKrylov L v) = -1) := by
  let Q : List (List ℤ) → List ℤ → Prop := fun L v ↦
    IsUnimodularList L ∧ 0 < L.length ∧ v.length = L.length ∧
      (listDet (listKrylov L v) = 1 ∨ listDet (listKrylov L v) = -1)
  have hQ : PrimrecPred fun p : List (List ℤ) × List ℤ ↦ Q p.1 p.2 := by
    have h1 : PrimrecPred fun p : List (List ℤ) × List ℤ ↦ IsUnimodularList p.1 :=
      primrecPred_isUnimodularList.comp Primrec.fst
    have h2 : PrimrecPred fun p : List (List ℤ) × List ℤ ↦ 0 < p.1.length :=
      Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.fst)
    have h3 : PrimrecPred fun p : List (List ℤ) × List ℤ ↦ p.2.length = p.1.length :=
      Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.list_length.comp Primrec.fst)
    have hdet : Primrec fun p : List (List ℤ) × List ℤ ↦ listDet (listKrylov p.1 p.2) :=
      primrec_listDet.comp primrec_listKrylov
    have h4 : PrimrecPred fun p : List (List ℤ) × List ℤ ↦
        listDet (listKrylov p.1 p.2) = 1 ∨ listDet (listKrylov p.1 p.2) = -1 :=
      (Primrec.eq.comp hdet (Primrec.const (1 : ℤ))).or
        (Primrec.eq.comp hdet (Primrec.const (-1 : ℤ)))
    exact h1.and (h2.and (h3.and h4))
  have hQcomp : ComputablePred fun r : (List (List ℤ) × ℕ) × List ℤ ↦ Q r.1.1 r.2 :=
    (hQ.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).computablePred
  have hdec : ComputablePred fun q : List (List ℤ) × ℕ ↦
      ∃ v : List ℤ, Encodable.decode q.2 = some v ∧ Q q.1 v :=
    ComputablePred.exists_eq_some_and (Computable.decode.comp Computable.snd) hQcomp
  refine (ComputablePred.rePred_exists
    (p := fun L k ↦ ∃ v : List ℤ, Encodable.decode k = some v ∧ Q L v) hdec).of_eq fun L ↦ ?_
  constructor
  · rintro ⟨k, v, _, h1, h2, h3, h4⟩
    exact ⟨h1, h2, v, h3, h4⟩
  · rintro ⟨h1, h2, v, h3, h4⟩
    exact ⟨Encodable.encode v, v, Encodable.encodek v, h1, h2, h3, h4⟩

end BoxEnumeration

end PaperLib.Matrix
