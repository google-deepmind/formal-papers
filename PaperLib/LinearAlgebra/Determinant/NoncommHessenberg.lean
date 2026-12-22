/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.LowerHessenberg
public import PaperLib.LinearAlgebra.Matrix.NoncommDet

import PaperLib.Algebra.Quaternion.SplitQuaternion

/-!
# Noncommutative Lower-Hessenberg Determinants and Cereceda Recurrence Matrices

This module extends `PaperLib.LinearAlgebra.Matrix.NoncommDet` (`Matrix.ncDet`) with:

1. **Column-ordered noncommutative determinants and `3 × 3` expansion**: `Matrix.ncDet_fin_three`
   and the column-ordered Leibniz determinant `Matrix.colLeibnizDet M := Mᵀ.ncDet`, together
   with transpose duality, low-order formulas (`0`–`3`), ring-homomorphism naturality, and
   `Matrix.det` coincidence over `[CommRing R]`.
2. **Noncommutative lower-Hessenberg last-row reduction**: `Matrix.IsLowerHessenberg.ncDet_succ`
   over any associative ring `[Ring R]` and the central-entry reduction
   `Matrix.IsLowerHessenberg.ncDet_succ_of_algebraMap` over an associative `S`-algebra `R`.
3. **Cereceda recurrence matrices**: J. L. Cereceda's `(n + 1) × (n + 1)` lower-Hessenberg
   determinantal representation `Matrix.cerecedaMatrix` for order-three linear recurrences,
   proving `Matrix.ncDet_cerecedaMatrix_eq`, commutative `Matrix.det_cerecedaMatrix_eq`, and
   unit/field corollaries.
4. **Separation and sharpness witnesses**: `SplitQuaternion ℤ` separation of `Matrix.ncDet`
   from `Matrix.colLeibnizDet` (`Matrix.exists_noncomm_ncDet_ne_colLeibnizDet`), and rational
   sharpness of both invertibility conditions (`Matrix.cerecedaMatrix_sharpness_aInv_ne`,
   `Matrix.cerecedaMatrix_sharpness_wInv_ne`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Matrix.colLeibnizDet`: column-ordered noncommutative Leibniz determinant `Mᵀ.ncDet`.
* `Matrix.cerecedaMatrix`: `(m × m)` lower-Hessenberg Cereceda recurrence matrix over an
  associative `S`-algebra `R`.

## Main results

* `Matrix.ncDet_fin_three`: explicit `3 × 3` row-ordered noncommutative determinant expansion.
* `Matrix.colLeibnizDet_eq_ncDet_transpose`, `Matrix.colLeibnizDet_def`,
  `Matrix.colLeibnizDet_transpose`, `Matrix.colLeibnizDet_zero`, `Matrix.colLeibnizDet_one`,
  `Matrix.colLeibnizDet_two`, `Matrix.colLeibnizDet_three`, `Matrix.colLeibnizDet_map`,
  `Matrix.colLeibnizDet_eq_det`: characterizations, low-order formulas, naturality, and
  commutative coincidence for `colLeibnizDet`.
* `Matrix.IsLowerHessenberg.ncDet_succ`, `Matrix.IsLowerHessenberg.ncDet_succ_of_algebraMap`:
  noncommutative and central-entry lower-Hessenberg last-row reductions for `Matrix.ncDet`.
* `Matrix.cerecedaMatrix_def`, `Matrix.cerecedaMatrix_apply`,
  `Matrix.isLowerHessenberg_cerecedaMatrix`, `Matrix.submatrix_castLE_cerecedaMatrix`,
  `Matrix.map_cerecedaMatrix`, `Matrix.map_algHom_cerecedaMatrix`,
  `Matrix.map_cerecedaMatrix_self`: structural and homomorphism properties of `cerecedaMatrix`.
* `Matrix.ncDet_cerecedaMatrix_eq`, `Matrix.det_cerecedaMatrix_eq`,
  `Matrix.ncDet_cerecedaMatrix_eq_of_isUnit`, `Matrix.det_cerecedaMatrix_eq_of_isUnit`,
  `Matrix.det_cerecedaMatrix_field_eq`: noncommutative, commutative, unit, and field Cereceda
  determinantal identities.
* `Matrix.exists_noncomm_ncDet_ne_colLeibnizDet`, `Matrix.cerecedaMatrix_sharpness_aInv_ne`,
  `Matrix.cerecedaMatrix_sharpness_wInv_ne`: noncommutativity and sharpness witnesses.

## References

* J. L. Cereceda, *Determinantal representations for generalized Fibonacci and tribonacci numbers*,
  Int. J. Contemp. Math. Sciences **9** (2014), no. 6, 269–285, doi:10.12988/ijcms.2014.4323.
* N. D. Cahill, J. R. D'Errico, D. A. Narayan, and J. Y. Narayan, *Fibonacci determinants*,
  College Math. J. **33** (2002), no. 3, 221–225, doi:10.1080/07468342.2002.11921945.
* I. M. Gelfand, S. I. Gelfand, V. Retakh, and R. L. Wilson, *Quasideterminants*,
  Adv. Math. **193** (2005), no. 1, 56–141, doi:10.1016/j.aim.2004.03.018.
* R. Vein and P. Dale, *Determinants and Their Applications in Mathematical Physics*,
  Springer, 1999, doi:10.1007/b98968.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, 2001,
  doi:10.1007/978-1-4419-8616-0.
* Gamaliel Cerda-Morales, *Introduction to generalized Leonardo-Alwyn hybrid numbers*,
  arXiv:2405.13074 (2024) (source licensed under CC BY 4.0).

## Tags

noncommutative determinant, lower-Hessenberg matrix, Cereceda matrix, tribonacci recurrence,
split quaternions
-/

public section

namespace Matrix

open Equiv Equiv.Perm Finset

/-! ### 1. Three-by-three `ncDet` and column-ordered noncommutative determinants -/

section NoncommThreeAndCol

variable {R : Type*} [Ring R]

/-- Explicit `3 × 3` expansion of `Matrix.ncDet` over an arbitrary associative ring `R`,
preserving strict row multiplication order `M 0 _ * M 1 _ * M 2 _` in every summand. -/
theorem ncDet_fin_three (M : Matrix (Fin 3) (Fin 3) R) :
    M.ncDet =
      M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 -
      M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 +
      M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 := by
  rw [ncDet_succ_row_zero, Fin.sum_univ_three]
  simp only [ncDet_fin_two, submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_zsmul, Fin.isValue,
    Fin.zero_succAbove]
  have h10 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  rw [h10, h11, h20, h21]
  norm_num
  simp only [sub_eq_add_neg, mul_add, mul_neg, mul_assoc]
  abel

/-- The column-ordered noncommutative determinant of `M : Matrix (Fin n) (Fin n) R` over an
associative ring `R`, defined as `Mᵀ.ncDet` so entries multiply strictly from column `0` to
column `n - 1`. -/
def colLeibnizDet {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : R :=
  Mᵀ.ncDet

/-- Characterization of `Matrix.colLeibnizDet` in terms of `Matrix.ncDet` on the transpose. -/
theorem colLeibnizDet_eq_ncDet_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.colLeibnizDet = Mᵀ.ncDet := by
  rfl

/-- Definitional Leibniz expansion of `Matrix.colLeibnizDet`. -/
theorem colLeibnizDet_def {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.colLeibnizDet = ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • (List.ofFn fun j : Fin n ↦ M (σ j) j).prod := by
  rw [colLeibnizDet_eq_ncDet_transpose, ncDet_def]
  rfl

/-- Transpose duality: `Mᵀ.colLeibnizDet = M.ncDet`. -/
theorem colLeibnizDet_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Mᵀ.colLeibnizDet = M.ncDet := by
  rw [colLeibnizDet_eq_ncDet_transpose]
  rfl

/-- The column-ordered noncommutative determinant of any `0 × 0` matrix is `1`. -/
@[simp, grind =] theorem colLeibnizDet_zero (M : Matrix (Fin 0) (Fin 0) R) :
    M.colLeibnizDet = 1 := by
  rw [colLeibnizDet_eq_ncDet_transpose, ncDet_fin_zero]

/-- The column-ordered noncommutative determinant of a `1 × 1` matrix is `M 0 0`. -/
@[simp, grind =] theorem colLeibnizDet_one (M : Matrix (Fin 1) (Fin 1) R) :
    M.colLeibnizDet = M 0 0 := by
  rw [colLeibnizDet_eq_ncDet_transpose, ncDet_fin_one]; rfl

/-- Column-ordered noncommutative determinant of a `2 × 2` matrix:
`M 0 0 * M 1 1 - M 1 0 * M 0 1`. -/
theorem colLeibnizDet_two (M : Matrix (Fin 2) (Fin 2) R) :
    M.colLeibnizDet = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
  rw [colLeibnizDet_eq_ncDet_transpose, ncDet_fin_two]; rfl

/-- Explicit `3 × 3` expansion of `Matrix.colLeibnizDet`, multiplying strictly from column `0` to
column `2`. -/
theorem colLeibnizDet_three (M : Matrix (Fin 3) (Fin 3) R) :
    M.colLeibnizDet =
      M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 2 1 * M 1 2 -
      M 1 0 * M 0 1 * M 2 2 + M 1 0 * M 2 1 * M 0 2 +
      M 2 0 * M 0 1 * M 1 2 - M 2 0 * M 1 1 * M 0 2 := by
  rw [colLeibnizDet_eq_ncDet_transpose, ncDet_fin_three]; rfl

/-- Ring-homomorphism naturality of `Matrix.colLeibnizDet`. -/
theorem colLeibnizDet_map {S : Type*} [Ring S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : f M.colLeibnizDet = (M.map f).colLeibnizDet := by
  rw [colLeibnizDet, map_ncDet, transpose_map, colLeibnizDet]

end NoncommThreeAndCol

section ColComm

/-- Over any commutative ring `R`, `Matrix.colLeibnizDet` equals `Matrix.det`. -/
@[simp]
theorem colLeibnizDet_eq_det {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : M.colLeibnizDet = M.det := by
  rw [colLeibnizDet, ncDet_eq_det, det_transpose]

end ColComm

/-! ### 2. Lower-Hessenberg last-row reduction for `Matrix.ncDet` -/

section LowerHessenbergReduction

private lemma prod_ofFn_eq_prod_map_finRange {α : Type*} [Monoid α] :
    ∀ {n : ℕ} (f : Fin n → α), (List.ofFn f).prod = ((List.finRange n).map f).prod
  | 0, _ => by simp
  | _ + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, List.finRange_succ, List.map_cons, List.prod_cons,
      List.map_map]
    exact congrArg (f 0 * ·) (prod_ofFn_eq_prod_map_finRange (f ∘ Fin.succ))

private def hessenbergLift {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin (j : ℕ))) :
    Equiv.Perm (Fin (n + 1)) :=
  Fin.cycleIcc j (Fin.last n) * τ.extendDomain (Fin.castLEEmb j.isLt.le).toEquivRange

private lemma hessenbergLift_apply_lt {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin (j : ℕ)))
    {i : Fin (n + 1)} (hi : (i : ℕ) < j) :
    hessenbergLift j τ i = Fin.castLE j.isLt.le (τ ⟨i, hi⟩) := by
  let emb := Fin.castLEEmb (n := j) (m := n + 1) j.isLt.le
  have hin : i ∈ Set.range emb := ⟨⟨i, hi⟩, rfl⟩
  have hsymm : emb.toEquivRange.symm ⟨i, hin⟩ = ⟨i, hi⟩ := emb.toEquivRange.symm_apply_eq.mpr rfl
  rw [hessenbergLift, Equiv.Perm.mul_apply, τ.extendDomain_apply_subtype emb.toEquivRange hin,
    Function.Embedding.toEquivRange_apply, hsymm]
  exact Fin.cycleIcc_of_lt (Fin.lt_def.mpr (by simp [emb]))

private lemma hessenbergLift_apply_ge_lt {n : ℕ} (j : Fin (n + 1))
    (τ : Equiv.Perm (Fin (j : ℕ))) {i : Fin (n + 1)} (hji : (j : ℕ) ≤ i) (hin : (i : ℕ) < n) :
    hessenbergLift j τ i = ⟨(i : ℕ) + 1, by omega⟩ := by
  let emb := Fin.castLEEmb (n := j) (m := n + 1) j.isLt.le
  have hnot : i ∉ Set.range emb := fun ⟨k, hk⟩ ↦ by
    have := congrArg Fin.val hk; simp [emb] at this; have := k.isLt; omega
  rw [hessenbergLift, Equiv.Perm.mul_apply,
    Equiv.Perm.extendDomain_apply_not_subtype τ emb.toEquivRange hnot,
    Fin.cycleIcc_of_ge_of_lt (Fin.le_def.mpr hji) (Fin.lt_def.mpr hin)]
  exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < n + 1)])

private lemma hessenbergLift_apply_last {n : ℕ} (j : Fin (n + 1))
    (τ : Equiv.Perm (Fin (j : ℕ))) : hessenbergLift j τ (Fin.last n) = j := by
  let emb := Fin.castLEEmb (n := j) (m := n + 1) j.isLt.le
  have hnot : Fin.last n ∉ Set.range emb := fun ⟨k, hk⟩ ↦ by
    have := congrArg Fin.val hk; simp [emb] at this; have := k.isLt; have := j.isLt; omega
  rw [hessenbergLift, Equiv.Perm.mul_apply,
    Equiv.Perm.extendDomain_apply_not_subtype τ emb.toEquivRange hnot]
  exact Fin.cycleIcc_of_last (Fin.le_last j)

private lemma sign_hessenbergLift {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin (j : ℕ))) :
    Equiv.Perm.sign (hessenbergLift j τ) = (-1 : ℤˣ) ^ (n - (j : ℕ)) * Equiv.Perm.sign τ := by
  rw [hessenbergLift, Equiv.Perm.sign_mul, Fin.sign_cycleIcc_of_le (Fin.le_last j),
    Equiv.Perm.sign_extendDomain, Fin.val_last]

private lemma hessenbergLift_injective (n : ℕ) :
    Function.Injective
      (fun p : Σ j : Fin (n + 1), Equiv.Perm (Fin (j : ℕ)) ↦ hessenbergLift p.1 p.2) := by
  rintro ⟨j₁, τ₁⟩ ⟨j₂, τ₂⟩ h
  have hj : j₁ = j₂ := by
    simpa [hessenbergLift_apply_last] using congrArg (fun σ ↦ σ (Fin.last n)) h
  subst hj; refine Sigma.ext rfl (heq_of_eq (Equiv.Perm.ext fun x ↦ ?_))
  have hx := congrArg (fun σ ↦ σ (Fin.castLE j₁.isLt.le x)) h
  rw [hessenbergLift_apply_lt j₁ τ₁ x.isLt, hessenbergLift_apply_lt j₁ τ₂ x.isLt] at hx
  exact Fin.ext (by simpa using congrArg Fin.val hx)

private lemma hessenberg_perm_step {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : ∀ i : Fin (n + 1), (σ i : ℕ) ≤ (i : ℕ) + 1) :
    ∀ d : ℕ, ∀ r : Fin (n + 1), (σ (Fin.last n) : ℕ) ≤ r → (r : ℕ) < n →
      n - 1 - (r : ℕ) = d → (σ r : ℕ) = (r : ℕ) + 1 := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hjr hrn hd
    let x := σ.symm ⟨(r : ℕ) + 1, by omega⟩
    have hσx : (σ x : ℕ) = (r : ℕ) + 1 := by simp [x]
    have hx_ge : (r : ℕ) ≤ x := by have := hσ x; omega
    have hx_lt : (x : ℕ) < n := by
      have := x.isLt
      have : (x : ℕ) ≠ n := fun h ↦ by
        rw [show x = Fin.last n from Fin.ext h] at hσx; omega
      omega
    rcases hx_ge.eq_or_lt with hxr | hrx
    · exact (congrArg (fun z : Fin (n + 1) ↦ (σ z : ℕ)) (Fin.ext hxr)).trans hσx
    · have := ih (n - 1 - (x : ℕ)) (by omega) x (by omega) hx_lt rfl; omega

private lemma exists_hessenbergLift_of_forall_le {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : ∀ i : Fin (n + 1), (σ i : ℕ) ≤ (i : ℕ) + 1) :
    ∃ p : Σ j : Fin (n + 1), Equiv.Perm (Fin (j : ℕ)), hessenbergLift p.1 p.2 = σ := by
  let j := σ (Fin.last n); have hjlt := j.isLt
  have hstep : ∀ r : Fin (n + 1), (j : ℕ) ≤ r → (r : ℕ) < n → (σ r : ℕ) = (r : ℕ) + 1 :=
    fun r hjr hrn ↦ hessenberg_perm_step σ hσ (n - 1 - (r : ℕ)) r hjr hrn rfl
  have hlt_map : ∀ i : Fin (j : ℕ), (σ (Fin.castLE hjlt.le i) : ℕ) < j := by
    intro i; by_contra hge; have hge' : (j : ℕ) ≤ (σ (Fin.castLE hjlt.le i) : ℕ) := by omega
    rcases hge'.eq_or_lt with heq | hgt
    · have hi := congrArg Fin.val
        (σ.injective (Fin.ext heq.symm : σ (Fin.castLE hjlt.le i) = σ (Fin.last n)))
      have : (j : ℕ) ≤ n := Nat.le_of_lt_succ hjlt; simp at hi; omega
    · have := (σ (Fin.castLE hjlt.le i)).isLt
      let r : Fin (n + 1) := ⟨(σ (Fin.castLE hjlt.le i) : ℕ) - 1, by omega⟩
      have hrval : (r : ℕ) = (σ (Fin.castLE hjlt.le i) : ℕ) - 1 := rfl
      have hsr := hstep r (by omega) (by omega)
      have hir := congrArg Fin.val
        (σ.injective (Fin.ext (by omega) : σ r = σ (Fin.castLE hjlt.le i)))
      simp at hir; omega
  let f : Fin (j : ℕ) → Fin (j : ℕ) := fun i ↦ ⟨(σ (Fin.castLE hjlt.le i) : ℕ), hlt_map i⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ Fin.ext (by
    have hσab : σ (Fin.castLE hjlt.le a) = σ (Fin.castLE hjlt.le b) :=
      Fin.ext (by simpa [f] using congrArg Fin.val hab)
    simpa using congrArg Fin.val (σ.injective hσab))
  let τ : Equiv.Perm (Fin (j : ℕ)) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨⟨j, τ⟩, Equiv.Perm.ext fun i ↦ ?_⟩
  by_cases hi : (i : ℕ) < j
  · rw [hessenbergLift_apply_lt j τ hi]; exact Fin.ext (by simp [τ, f])
  · by_cases hin : (i : ℕ) < n
    · rw [hessenbergLift_apply_ge_lt j τ (by omega) hin]
      exact Fin.ext (hstep i (by omega) hin).symm
    · rw [show i = Fin.last n from Fin.ext (by simp; omega), hessenbergLift_apply_last]

private lemma list_finRange_split {n : ℕ} (j : Fin (n + 1)) :
    List.finRange (n + 1) =
      (List.finRange (j : ℕ)).map (Fin.castLE j.isLt.le) ++
        (List.finRange (n - (j : ℕ))).map
          (fun t : Fin (n - (j : ℕ)) ↦ ⟨(j : ℕ) + (t : ℕ), by have := t.isLt; omega⟩) ++
        [Fin.last n] := by
  have hjle : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
  apply List.ext_getElem (by simp; omega)
  intro i hi1 _; rw [List.getElem_finRange]
  simp only [List.append_assoc, List.getElem_append, List.length_map, List.length_finRange]
  split_ifs with h1 h2
  · simp
  · simp [List.getElem_map, List.getElem_finRange]; omega
  · exact Fin.ext (by simp [show i = n by simp at hi1; omega])

/-- **Noncommutative lower-Hessenberg last-row reduction for `Matrix.ncDet`.** For any
lower-Hessenberg `(n + 1) × (n + 1)` matrix `M` over an associative ring `R`, `M.ncDet`
expands along row `n` with leading principal minors on the left and ordered superdiagonal products
multiplied on the right. -/
theorem IsLowerHessenberg.ncDet_succ {R : Type*} [Ring R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsLowerHessenberg) :
    M.ncDet =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (n - (j : ℕ)) •
        ((M.submatrix (Fin.castLE j.isLt.le) (Fin.castLE j.isLt.le)).ncDet *
          ((List.ofFn fun t : Fin (n - (j : ℕ)) ↦
            M ⟨(j : ℕ) + (t : ℕ), by have := t.isLt; omega⟩
              ⟨(j : ℕ) + (t : ℕ) + 1, by have := t.isLt; omega⟩).prod *
            M (Fin.last n) j)) := by
  rw [ncDet_def]
  simp only [prod_ofFn_eq_prod_map_finRange]
  let lift : (Σ j : Fin (n + 1), Equiv.Perm (Fin (j : ℕ))) → Equiv.Perm (Fin (n + 1)) :=
    fun p ↦ hessenbergLift p.1 p.2
  -- Step 1: Restrict the Leibniz sum to permutations in the image of `hessenbergLift`.
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
  · -- Step 2: Factor each lifted product into leading principal minor, superdiagonal, and last row.
    rw [Finset.sum_image (fun p _ q _ hpq ↦ hessenbergLift_injective n hpq), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ncDet_def, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hprod :
        ((List.finRange (n + 1)).map fun i ↦ M i (hessenbergLift j τ i)).prod =
          ((List.finRange (j : ℕ)).map fun i ↦
            M (Fin.castLE j.isLt.le i) (Fin.castLE j.isLt.le (τ i))).prod *
            (((List.finRange (n - (j : ℕ))).map fun t : Fin (n - (j : ℕ)) ↦
              M ⟨(j : ℕ) + (t : ℕ), by have := t.isLt; omega⟩
                ⟨(j : ℕ) + (t : ℕ) + 1, by have := t.isLt; omega⟩).prod *
              M (Fin.last n) j) := by
      conv_lhs => rw [list_finRange_split j]
      simp only [List.map_append, List.prod_append, List.map_map, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      congr 1
      · refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
        simp only [Function.comp_apply]
        rw [hessenbergLift_apply_lt j τ (i := Fin.castLE j.isLt.le i) i.isLt]; simp
      · simp only [hessenbergLift_apply_last]
        refine congrArg (· * M (Fin.last n) j)
          (congrArg List.prod (List.map_congr_left fun t _ ↦ ?_))
        dsimp only [Function.comp_apply]
        rw [hessenbergLift_apply_ge_lt j τ (by dsimp; omega) (by dsimp; have := t.isLt; omega)]
    rw [prod_ofFn_eq_prod_map_finRange, hprod, sign_hessenbergLift, mul_smul,
      Units.smul_def ((-1 : ℤˣ) ^ (n - (j : ℕ))), Units.smul_def (Equiv.Perm.sign τ),
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_mul_assoc, ← Units.smul_def]
    rfl
  · -- Step 3: Non-lifted permutations hit a zero above the superdiagonal by lower-Hessenbergness.
    intro σ _ hnot
    have ⟨i, hi⟩ := Classical.not_forall.mp fun hle ↦
      have ⟨p, hp⟩ := exists_hessenbergLift_of_forall_le σ hle
      hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
    have hlt := hM i (σ i) (Nat.lt_of_not_le hi)
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i, hlt⟩), smul_zero]

/-- **Central-entry lower-Hessenberg last-row reduction.** When the last-row entries and relevant
superdiagonal entries lie in the center `algebraMap S R` of an associative `S`-algebra `R`,
`Matrix.ncDet` reduces to a left `S`-scalar linear combination of leading principal minors. -/
theorem IsLowerHessenberg.ncDet_succ_of_algebraMap
    {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsLowerHessenberg) {c b : ℕ → S}
    (hsup : ∀ j : Fin (n + 1), M (Fin.last n) j ≠ 0 →
      ∀ r : Fin n, (j : ℕ) ≤ r → M r.castSucc r.succ = algebraMap S R (c r))
    (hlast : ∀ j : Fin (n + 1), M (Fin.last n) j = algebraMap S R (b j)) :
    M.ncDet =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (n - (j : ℕ)) •
        (((∏ r ∈ Finset.Ico (j : ℕ) n, c r) * b j) •
          (M.submatrix (Fin.castLE j.isLt.le) (Fin.castLE j.isLt.le)).ncDet) := by
  rw [hM.ncDet_succ]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  by_cases hj : M (Fin.last n) j = 0
  · have hbj : algebraMap S R (b j) = 0 := by rw [← hlast j, hj]
    rw [hj, mul_zero, mul_zero, Algebra.smul_def, map_mul, hbj, mul_zero, zero_mul]
  · have hind : ∀ d a : ℕ, (j : ℕ) ≤ a → ∀ (had : a + d ≤ n),
        (List.ofFn fun t : Fin d ↦
          M ⟨a + (t : ℕ), by have := t.isLt; omega⟩
            ⟨a + (t : ℕ) + 1, by have := t.isLt; omega⟩).prod =
          algebraMap S R (∏ r ∈ Finset.Ico a (a + d), c r) := by
      intro d; induction d with
      | zero => intro a _ _; simp
      | succ d ih =>
        intro a hja had; rw [List.ofFn_succ, List.prod_cons]
        have hr : M ⟨a, by omega⟩ ⟨a + 1, by omega⟩ = algebraMap S R (c a) :=
          (congr (congrArg M (Fin.ext rfl)) (Fin.ext rfl)).trans (hsup j hj ⟨a, by omega⟩ hja)
        have hmap :
            (List.ofFn fun t : Fin d ↦ M ⟨a + ((t.succ : Fin (d + 1)) : ℕ), by omega⟩
              ⟨a + ((t.succ : Fin (d + 1)) : ℕ) + 1, by omega⟩).prod =
              (List.ofFn fun t : Fin d ↦ M ⟨a + 1 + (t : ℕ), by have := t.isLt; omega⟩
                ⟨a + 1 + (t : ℕ) + 1, by have := t.isLt; omega⟩).prod := by
          refine congrArg List.prod (congrArg List.ofFn (funext fun t ↦ ?_))
          simp only [Fin.val_succ]; congr 1 <;> ext <;> simp <;> omega
        simp only [Fin.val_zero, add_zero]
        rw [hr, hmap, ih (a + 1) (by omega) (by omega), ← map_mul,
          show a + 1 + d = a + (d + 1) by omega,
          ← Finset.prod_eq_prod_Ico_succ_bot (by omega : a < a + (d + 1)) c]
    rw [hind (n - (j : ℕ)) (j : ℕ) le_rfl (by omega),
      Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt),
      hlast j, ← map_mul, ← Algebra.commutes, ← Algebra.smul_def]

end LowerHessenbergReduction

/-! ### 3. Cereceda recurrence matrices and determinantal representation -/

section CerecedaMatrix

/-- Cereceda's `m × m` lower-Hessenberg recurrence matrix over an associative `S`-algebra `R`
(0-indexed), representing `x (k + 3) = u • x (k + 2) + v • x (k + 1) + w • x k` with
initial values `x 0 = A`, `x 1 = B`, `x 2 = C` and inverse parameters `aInv`, `wInv`. -/
def cerecedaMatrix {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (u v w : S) (A B C aInv : R) (wInv : S) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  of fun i j : Fin m ↦
    if (i : ℕ) = 0 then if (j : ℕ) = 0 then A else if (j : ℕ) = 1 then 1 else 0
    else if (i : ℕ) = 1 then if (j : ℕ) = 0 then u • A - B
      else if (j : ℕ) = 1 then algebraMap S R u else if (j : ℕ) = 2 then aInv else 0
    else if (i : ℕ) = 2 then if (j : ℕ) = 1 then u • B - C
      else if (j : ℕ) = 2 then algebraMap S R u else if (j : ℕ) = 3 then algebraMap S R w else 0
    else if (i : ℕ) = 3 then if (j : ℕ) = 1 then A
      else if (j : ℕ) = 2 then algebraMap S R (-(v * wInv))
      else if (j : ℕ) = 3 then algebraMap S R u else if (j : ℕ) = 4 then algebraMap S R w else 0
    else if (j : ℕ) + 2 = i then algebraMap S R wInv
      else if (j : ℕ) + 1 = i then algebraMap S R (-(v * wInv))
      else if (j : ℕ) = i then algebraMap S R u
      else if (j : ℕ) = (i : ℕ) + 1 then algebraMap S R w else 0

/-- Definitional equation for `Matrix.cerecedaMatrix`. -/
theorem cerecedaMatrix_def {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (u v w : S) (A B C aInv : R) (wInv : S) (m : ℕ) :
    cerecedaMatrix u v w A B C aInv wInv m =
      of fun i j : Fin m ↦
        if (i : ℕ) = 0 then if (j : ℕ) = 0 then A else if (j : ℕ) = 1 then 1 else 0
        else if (i : ℕ) = 1 then if (j : ℕ) = 0 then u • A - B
          else if (j : ℕ) = 1 then algebraMap S R u else if (j : ℕ) = 2 then aInv else 0
        else if (i : ℕ) = 2 then if (j : ℕ) = 1 then u • B - C
          else if (j : ℕ) = 2 then algebraMap S R u
          else if (j : ℕ) = 3 then algebraMap S R w else 0
        else if (i : ℕ) = 3 then if (j : ℕ) = 1 then A
          else if (j : ℕ) = 2 then algebraMap S R (-(v * wInv))
          else if (j : ℕ) = 3 then algebraMap S R u
          else if (j : ℕ) = 4 then algebraMap S R w else 0
        else if (j : ℕ) + 2 = i then algebraMap S R wInv
          else if (j : ℕ) + 1 = i then algebraMap S R (-(v * wInv))
          else if (j : ℕ) = i then algebraMap S R u
          else if (j : ℕ) = (i : ℕ) + 1 then algebraMap S R w else 0 := by rfl

/-- Entrywise evaluation of `Matrix.cerecedaMatrix`. -/
@[simp, grind =]
theorem cerecedaMatrix_apply {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (u v w : S) (A B C aInv : R) (wInv : S) {m : ℕ} (i j : Fin m) :
    cerecedaMatrix u v w A B C aInv wInv m i j =
      if (i : ℕ) = 0 then if (j : ℕ) = 0 then A else if (j : ℕ) = 1 then 1 else 0
      else if (i : ℕ) = 1 then if (j : ℕ) = 0 then u • A - B
        else if (j : ℕ) = 1 then algebraMap S R u else if (j : ℕ) = 2 then aInv else 0
      else if (i : ℕ) = 2 then if (j : ℕ) = 1 then u • B - C
        else if (j : ℕ) = 2 then algebraMap S R u else if (j : ℕ) = 3 then algebraMap S R w else 0
      else if (i : ℕ) = 3 then if (j : ℕ) = 1 then A
        else if (j : ℕ) = 2 then algebraMap S R (-(v * wInv))
        else if (j : ℕ) = 3 then algebraMap S R u else if (j : ℕ) = 4 then algebraMap S R w else 0
      else if (j : ℕ) + 2 = i then algebraMap S R wInv
        else if (j : ℕ) + 1 = i then algebraMap S R (-(v * wInv))
        else if (j : ℕ) = i then algebraMap S R u
        else if (j : ℕ) = (i : ℕ) + 1 then algebraMap S R w else 0 := by rfl

private lemma cerecedaMatrix_apply_of_four_le {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (u v w : S) (A B C aInv : R) (wInv : S) {m : ℕ} {i j : Fin m} (hi : 4 ≤ (i : ℕ)) :
    cerecedaMatrix u v w A B C aInv wInv m i j =
      if (j : ℕ) + 2 = i then algebraMap S R wInv
      else if (j : ℕ) + 1 = i then algebraMap S R (-(v * wInv))
      else if (j : ℕ) = i then algebraMap S R u
      else if (j : ℕ) = (i : ℕ) + 1 then algebraMap S R w else 0 := by
  rw [cerecedaMatrix_apply]
  simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, show (i : ℕ) ≠ 2 by omega,
    show (i : ℕ) ≠ 3 by omega, ↓reduceIte]

private lemma cerecedaMatrix_superdiag {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (u v w : S) (A B C aInv : R) (wInv : S) {m : ℕ} (r : ℕ) (hr : 2 ≤ r) (hr1 : r + 1 < m) :
    cerecedaMatrix u v w A B C aInv wInv m ⟨r, by omega⟩ ⟨r + 1, hr1⟩ = algebraMap S R w := by
  rw [cerecedaMatrix_apply]
  rcases (show r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | hgt <;> simp
  · simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, ↓reduceIte, show r + 1 + 2 ≠ r by omega,
      show r + 1 + 1 ≠ r by omega]

/-- Every `Matrix.cerecedaMatrix` is lower Hessenberg. -/
@[simp] theorem isLowerHessenberg_cerecedaMatrix {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (u v w : S) (A B C aInv : R) (wInv : S) (m : ℕ) :
    (cerecedaMatrix u v w A B C aInv wInv m).IsLowerHessenberg :=
  isLowerHessenberg_iff.mpr fun i j hij ↦ by
    rw [cerecedaMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Leading `k × k` principal submatrix stability for `Matrix.cerecedaMatrix`. -/
@[simp, grind =] theorem submatrix_castLE_cerecedaMatrix {S R : Type*}
    [CommRing S] [Ring R] [Algebra S R] (u v w : S) (A B C aInv : R) (wInv : S)
    {k m : ℕ} (hk : k ≤ m) :
    (cerecedaMatrix u v w A B C aInv wInv m).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      cerecedaMatrix u v w A B C aInv wInv k := by ext i j; simp

/-- Ring-homomorphism naturality of `Matrix.cerecedaMatrix` along compatible ring homomorphisms
`(g : S →+* S')` and `(f : R →+* R')`. -/
theorem map_cerecedaMatrix {S S' R R' : Type*} [CommRing S] [CommRing S'] [Ring R] [Ring R']
    [Algebra S R] [Algebra S' R'] (g : S →+* S') (f : R →+* R')
    (hfg : ∀ s, f (algebraMap S R s) = algebraMap S' R' (g s))
    (u v w : S) (A B C aInv : R) (wInv : S) (m : ℕ) :
    (cerecedaMatrix u v w A B C aInv wInv m).map f =
      cerecedaMatrix (g u) (g v) (g w) (f A) (f B) (f C) (f aInv) (g wInv) m := by
  ext i j
  have hsmul (s : S) (r : R) : f (s • r) = g s • f r := by
    rw [Algebra.smul_def, map_mul, hfg s, ← Algebra.smul_def]
  simp only [map_apply, cerecedaMatrix_apply, apply_ite f, map_zero, map_one, map_sub,
    hfg, map_neg, map_mul, hsmul]

/-- `S`-algebra homomorphism naturality of `Matrix.cerecedaMatrix` under `Matrix.map`. -/
@[simp] theorem map_algHom_cerecedaMatrix {S R R' : Type*} [CommRing S] [Ring R] [Ring R']
    [Algebra S R] [Algebra S R'] (f : R →ₐ[S] R')
    (u v w : S) (A B C aInv : R) (wInv : S) (m : ℕ) :
    (cerecedaMatrix u v w A B C aInv wInv m).map f =
      cerecedaMatrix u v w (f A) (f B) (f C) (f aInv) wInv m :=
  map_cerecedaMatrix (RingHom.id S) f.toRingHom f.commutes u v w A B C aInv wInv m

/-- Commutative ring-homomorphism naturality of `Matrix.cerecedaMatrix` under `Matrix.map`. -/
@[simp] theorem map_cerecedaMatrix_self {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (u v w A B C aInv wInv : R) (m : ℕ) :
    (cerecedaMatrix u v w A B C aInv wInv m).map f =
      cerecedaMatrix (f u) (f v) (f w) (f A) (f B) (f C) (f aInv) (f wInv) m :=
  map_cerecedaMatrix f f (fun _ ↦ rfl) u v w A B C aInv wInv m

/-- **Cereceda noncommutative determinant theorem.** Over any associative `S`-algebra `R`, for
every sequence `x : ℕ → R` satisfying `x 0 = A`, `x 1 = B`, `x 2 = C`, and
`x (k + 3) = u • x (k + 2) + v • x (k + 1) + w • x k`, the row-ordered noncommutative determinant
`Matrix.ncDet` of `cerecedaMatrix u v w A B C aInv wInv (n + 1)` equals `x n`, provided
`A * aInv = 1` when `2 ≤ n` and `w * wInv = 1` when `3 ≤ n`. -/
theorem ncDet_cerecedaMatrix_eq {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (u v w : S) (A B C aInv : R) (wInv : S) {x : ℕ → R}
    (hx0 : x 0 = A) (hx1 : x 1 = B) (hx2 : x 2 = C)
    (hrec : ∀ k, x (k + 3) = u • x (k + 2) + v • x (k + 1) + w • x k)
    {n : ℕ} (ha : 2 ≤ n → A * aInv = 1) (hw : 3 ≤ n → w * wInv = 1) :
    (cerecedaMatrix u v w A B C aInv wInv (n + 1)).ncDet = x n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcomm (s : S) (r : R) : r * algebraMap S R s = s • r := by
      rw [← Algebra.commutes, ← Algebra.smul_def]
    -- Step 1: Base cases `n = 0, 1, 2, 3`.
    rcases n with _ | _ | _ | _ | k
    · simp [ncDet_fin_one, cerecedaMatrix_apply, hx0]
    · simp [ncDet_fin_two, cerecedaMatrix_apply, hcomm u A, hx1]
    · have ha1 : A * aInv = 1 := ha (by omega); rw [ncDet_fin_three]
      simp [cerecedaMatrix_apply, hcomm u A, hcomm u B, ha1, sub_mul, hx2]
    · have ha1 : A * aInv = 1 := ha (by omega); have hw1 : w * wInv = 1 := hw (by omega)
      have ih1 := ih 1 (by omega) (by intro; omega) (by intro; omega)
      have ih2 := ih 2 (by omega) (fun _ ↦ ha1) (by intro; omega)
      have hterm0 : (cerecedaMatrix u v w A B C aInv wInv 4).ncDet =
          A * (aInv * (algebraMap S R w * A)) +
            x 1 * (algebraMap S R w * (algebraMap S R v * algebraMap S R wInv)) +
            x 2 * algebraMap S R u := by
        rw [(isLowerHessenberg_cerecedaMatrix u v w A B C aInv wInv 4).ncDet_succ,
          Fin.sum_univ_four]
        simp [submatrix_castLE_cerecedaMatrix, ncDet_fin_one, ih1, ih2, List.ofFn_succ,
          cerecedaMatrix_apply, mul_assoc]
      have hww : algebraMap S R w * (algebraMap S R v * algebraMap S R wInv) = algebraMap S R v :=
        by rw [← map_mul, ← map_mul, show w * (v * wInv) = v * (w * wInv) by ring, hw1, mul_one]
      rw [hterm0, ← mul_assoc A aInv, ha1, one_mul, ← Algebra.smul_def, ← hx0, hww,
        hcomm v (x 1), hcomm u (x 2), hrec 0]; abel
    · -- Step 2: Inductive step `n = k + 4` via central-entry lower-Hessenberg reduction.
      have ha1 : A * aInv = 1 := ha (by omega); have hw1 : w * wInv = 1 := hw (by omega)
      let b : ℕ → S := fun j ↦ if j + 2 = k + 4 then wInv else
        if j + 1 = k + 4 then -(v * wInv) else if j = k + 4 then u else 0
      have hb0 : ∀ j : Fin (k + 5), (j : ℕ) < k + 2 → b j = 0 := fun j hj ↦ by
        simp only [b]; split_ifs <;> first | rfl | omega
      have hlast : ∀ j : Fin (k + 5),
          cerecedaMatrix u v w A B C aInv wInv (k + 5) (Fin.last (k + 4)) j =
            algebraMap S R (b j) := fun j ↦ by
        have hne : (j : ℕ) ≠ (k + 4) + 1 := by have := j.isLt; omega
        rw [cerecedaMatrix_apply_of_four_le (hi := by simp)]
        simp only [b, Fin.val_last, hne, ↓reduceIte]; split_ifs <;> simp
      have hsup : ∀ j : Fin (k + 5),
          cerecedaMatrix u v w A B C aInv wInv (k + 5) (Fin.last (k + 4)) j ≠ 0 →
          ∀ r : Fin (k + 4), (j : ℕ) ≤ r →
            cerecedaMatrix u v w A B C aInv wInv (k + 5) r.castSucc r.succ =
              algebraMap S R ((fun _ : ℕ ↦ w) r) := fun j hj r hr ↦ by
        rw [hlast j] at hj
        exact cerecedaMatrix_superdiag u v w A B C aInv wInv r (by
          have : k + 2 ≤ (j : ℕ) := not_lt.mp fun hlt ↦ hj (by rw [hb0 j hlt, map_zero]); omega)
          (by have := r.isLt; omega)
      rw [IsLowerHessenberg.ncDet_succ_of_algebraMap
        (isLowerHessenberg_cerecedaMatrix u v w A B C aInv wInv (k + 5))
        (c := fun _ ↦ w) (b := b) hsup hlast]
      simp only [submatrix_castLE_cerecedaMatrix]
      let j₀ : Fin (k + 5) := ⟨k + 2, by omega⟩
      let j₁ : Fin (k + 5) := ⟨k + 3, by omega⟩
      let j₂ : Fin (k + 5) := ⟨k + 4, by omega⟩
      rw [← Finset.sum_subset (Finset.subset_univ ({j₀, j₁, j₂} : Finset (Fin (k + 5))))]
      · rw [Finset.sum_insert (by simp [j₀, j₁, j₂, Fin.ext_iff]),
          Finset.sum_insert (by simp [j₁, j₂, Fin.ext_iff]), Finset.sum_singleton]
        dsimp only [j₀, j₁, j₂]
        rw [ih (k + 1) (by omega) (fun h ↦ ha (by omega)) (fun h ↦ hw (by omega)),
          ih (k + 2) (by omega) (fun _ ↦ ha1) (fun h ↦ hw (by omega)),
          ih (k + 3) (by omega) (fun _ ↦ ha1) (fun _ ↦ hw1)]
        have hp0 : (∏ _r ∈ Finset.Ico (k + 2) (k + 4), w) * b (k + 2) = w := by
          rw [show Finset.Ico (k + 2) (k + 4) = {k + 2, k + 3} by ext; simp; omega,
            Finset.prod_pair (by omega), show b (k + 2) = wInv by simp [b],
            mul_assoc, hw1, mul_one]
        have hp1 : (∏ _r ∈ Finset.Ico (k + 3) (k + 4), w) * b (k + 3) = -v := by
          rw [show Finset.Ico (k + 3) (k + 4) = {k + 3} by ext; simp,
            Finset.prod_singleton, show b (k + 3) = -(v * wInv) by simp [b],
            show w * -(v * wInv) = -(v * (w * wInv)) by ring, hw1, mul_one]
        rw [hp0, hp1, show (∏ _r ∈ Finset.Ico (k + 4) (k + 4), w) * b (k + 4) = u by simp [b],
          show k + 4 - (k + 2) = 2 by omega, show k + 4 - (k + 3) = 1 by omega,
          show k + 4 - (k + 4) = 0 by omega]
        norm_num [neg_smul, hrec (k + 1)]; abel
      · intro j _ hjnot
        have hbj : b j = 0 := by
          have : (j : ℕ) ≠ k + 2 ∧ (j : ℕ) ≠ k + 3 ∧ (j : ℕ) ≠ k + 4 :=
            ⟨fun h ↦ hjnot (by simp [j₀, Fin.ext_iff, h]),
             fun h ↦ hjnot (by simp [j₁, Fin.ext_iff, h]),
             fun h ↦ hjnot (by simp [j₂, Fin.ext_iff, h])⟩
          simp only [b]; split_ifs <;> first | rfl | omega
        rw [hbj, mul_zero, zero_smul, smul_zero]

/-- **Commutative Cereceda determinant theorem.** Specialization of
`Matrix.ncDet_cerecedaMatrix_eq` to `Matrix.det` when `R` is commutative. -/
theorem det_cerecedaMatrix_eq {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
    (u v w : S) (A B C aInv : R) (wInv : S) {x : ℕ → R}
    (hx0 : x 0 = A) (hx1 : x 1 = B) (hx2 : x 2 = C)
    (hrec : ∀ k, x (k + 3) = u • x (k + 2) + v • x (k + 1) + w • x k)
    {n : ℕ} (ha : 2 ≤ n → A * aInv = 1) (hw : 3 ≤ n → w * wInv = 1) :
    (cerecedaMatrix u v w A B C aInv wInv (n + 1)).det = x n :=
  (ncDet_eq_det _).symm.trans
    (ncDet_cerecedaMatrix_eq u v w A B C aInv wInv hx0 hx1 hx2 hrec ha hw)

/-- Unit-invertibility specialization of `Matrix.ncDet_cerecedaMatrix_eq` using `Ring.inverse`. -/
theorem ncDet_cerecedaMatrix_eq_of_isUnit {S R : Type*}
    [CommRing S] [Ring R] [Algebra S R] (u v w : S) (A B C : R) {x : ℕ → R}
    (hx0 : x 0 = A) (hx1 : x 1 = B) (hx2 : x 2 = C)
    (hrec : ∀ k, x (k + 3) = u • x (k + 2) + v • x (k + 1) + w • x k)
    {n : ℕ} (ha : 2 ≤ n → IsUnit A) (hw : 3 ≤ n → IsUnit w) :
    (cerecedaMatrix u v w A B C (Ring.inverse A) (Ring.inverse w) (n + 1)).ncDet =
      x n :=
  ncDet_cerecedaMatrix_eq u v w A B C (Ring.inverse A) (Ring.inverse w) hx0 hx1 hx2 hrec
    (fun h ↦ Ring.mul_inverse_cancel A (ha h)) (fun h ↦ Ring.mul_inverse_cancel w (hw h))

/-- Unit-invertibility specialization of `Matrix.det_cerecedaMatrix_eq` over a commutative ring
`R` using `Ring.inverse`. -/
theorem det_cerecedaMatrix_eq_of_isUnit {R : Type*} [CommRing R]
    (u v w A B C : R) {x : ℕ → R}
    (hx0 : x 0 = A) (hx1 : x 1 = B) (hx2 : x 2 = C)
    (hrec : ∀ k, x (k + 3) = u * x (k + 2) + v * x (k + 1) + w * x k)
    {n : ℕ} (ha : 2 ≤ n → IsUnit A) (hw : 3 ≤ n → IsUnit w) :
    (cerecedaMatrix u v w A B C (Ring.inverse A) (Ring.inverse w) (n + 1)).det = x n :=
  det_cerecedaMatrix_eq u v w A B C (Ring.inverse A) (Ring.inverse w) hx0 hx1 hx2
    (fun k ↦ by simpa [smul_eq_mul] using hrec k)
    (fun h ↦ Ring.mul_inverse_cancel A (ha h)) (fun h ↦ Ring.mul_inverse_cancel w (hw h))

/-- Field specialization of `Matrix.det_cerecedaMatrix_eq` with `aInv = A⁻¹` and `wInv = w⁻¹`. -/
theorem det_cerecedaMatrix_field_eq {K : Type*} [Field K]
    (u v w A B C : K) {x : ℕ → K}
    (hx0 : x 0 = A) (hx1 : x 1 = B) (hx2 : x 2 = C)
    (hrec : ∀ k, x (k + 3) = u * x (k + 2) + v * x (k + 1) + w * x k)
    {n : ℕ} (ha : 2 ≤ n → A ≠ 0) (hw : 3 ≤ n → w ≠ 0) :
    (cerecedaMatrix u v w A B C A⁻¹ w⁻¹ (n + 1)).det = x n :=
  det_cerecedaMatrix_eq u v w A B C A⁻¹ w⁻¹ hx0 hx1 hx2
    (fun k ↦ by simpa [smul_eq_mul] using hrec k)
    (fun h ↦ mul_inv_cancel₀ (ha h)) (fun h ↦ mul_inv_cancel₀ (hw h))

end CerecedaMatrix

/-! ### 4. Noncommutativity and sharpness witnesses -/

section Witnesses

private def splitQuatTribonacci : ℕ → SplitQuaternion ℤ
  | 0 => SplitQuaternion.i | 1 => SplitQuaternion.j | 2 => SplitQuaternion.k
  | m + 3 => splitQuatTribonacci (m + 2) + splitQuatTribonacci (m + 1) + splitQuatTribonacci m

private def sharpnessSeqA : ℕ → ℚ
  | 0 => 1 | 1 => 0 | 2 => 1
  | m + 3 => sharpnessSeqA (m + 2) + sharpnessSeqA (m + 1) + sharpnessSeqA m

private def sharpnessSeqW : ℕ → ℚ
  | 0 => 1 | 1 => 1 | 2 => 0
  | m + 3 => sharpnessSeqW (m + 2) + sharpnessSeqW (m + 1) + 2 * sharpnessSeqW m

/-- **Noncommutativity separation witness (`SplitQuaternion ℤ`).** On the `3 × 3` Cereceda matrix
over `SplitQuaternion ℤ` with initial values `(i, j, k)` and `(u, v, w) = (1, 1, 1)`, `ncDet`
recovers `x 2 = k`, whereas `colLeibnizDet` differs. -/
theorem exists_noncomm_ncDet_ne_colLeibnizDet :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℤ R)
      (u v w : ℤ) (A B C aInv : R) (wInv : ℤ) (x : ℕ → R),
      x 0 = A ∧ x 1 = B ∧ x 2 = C ∧
      (∀ k, x (k + 3) = u • x (k + 2) + v • x (k + 1) + w • x k) ∧
      A * aInv = 1 ∧
      (cerecedaMatrix u v w A B C aInv wInv 3).ncDet = x 2 ∧
      (cerecedaMatrix u v w A B C aInv wInv 3).colLeibnizDet ≠ x 2 := by
  refine ⟨SplitQuaternion ℤ, inferInstance, inferInstance, 1, 1, 1,
    SplitQuaternion.i, SplitQuaternion.j, SplitQuaternion.k, -SplitQuaternion.i, 1,
    splitQuatTribonacci, rfl, rfl, rfl, fun k ↦ by simp [splitQuatTribonacci], by simp, ?_, ?_⟩
  · exact ncDet_cerecedaMatrix_eq 1 1 1 SplitQuaternion.i SplitQuaternion.j
      SplitQuaternion.k (-SplitQuaternion.i) 1 rfl rfl rfl
      (fun k ↦ by simp [splitQuatTribonacci]) (fun _ ↦ by simp) (fun h ↦ absurd h (by omega))
  · intro hcol; rw [colLeibnizDet_three] at hcol
    simp only [cerecedaMatrix_apply, splitQuatTribonacci, Fin.val_zero,
      Fin.val_one, Fin.val_two, zero_ne_one, ↓reduceIte, one_ne_zero, OfNat.zero_ne_ofNat,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_zsmul, mul_zero, zero_mul, sub_zero, add_zero,
      mul_one, mul_neg, sub_mul, mul_sub] at hcol
    have himJ := congrArg QuaternionAlgebra.imJ hcol; simp at himJ

/-- **Sharpness of `2 ≤ n → A * aInv = 1` at `n = 2`.** Over `ℚ`, taking `aInv = 0` with
`A = 1, B = 0, C = 1` violates `A * aInv = 1` and makes the `3 × 3` Cereceda determinant vanish
instead of equaling `x 2 = 1`. -/
theorem cerecedaMatrix_sharpness_aInv_ne :
    ∃ x : ℕ → ℚ, x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1 ∧
      (∀ k, x (k + 3) = x (k + 2) + x (k + 1) + x k) ∧
      (1 : ℚ) * 0 ≠ 1 ∧
      (cerecedaMatrix (1 : ℚ) 1 1 (1 : ℚ) 0 1 0 1 3).det ≠ x 2 := by
  refine ⟨sharpnessSeqA, rfl, rfl, rfl, fun _ ↦ rfl, by norm_num, ?_⟩
  rw [det_fin_three]; simp [cerecedaMatrix_apply, sharpnessSeqA]

/-- **Sharpness of `3 ≤ n → w * wInv = 1` at `n = 3`.** Over `ℚ`, taking `w = 2, wInv = 0` with
`A = 1, B = 1, C = 0, aInv = 1, u = 1, v = 1` satisfies `A * aInv = 1` yet violates
`w * wInv = 1`, giving a `4 × 4` Cereceda determinant of `2 ≠ 3 = x 3`. -/
theorem cerecedaMatrix_sharpness_wInv_ne :
    ∃ x : ℕ → ℚ, x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0 ∧
      (∀ k, x (k + 3) = x (k + 2) + x (k + 1) + 2 * x k) ∧
      (1 : ℚ) * 1 = 1 ∧ (2 : ℚ) * 0 ≠ 1 ∧
      (cerecedaMatrix (1 : ℚ) 1 2 (1 : ℚ) 1 0 1 0 4).det ≠ x 3 := by
  refine ⟨sharpnessSeqW, rfl, rfl, rfl, fun _ ↦ rfl, by norm_num, by norm_num, ?_⟩
  have hdet : (cerecedaMatrix (1 : ℚ) 1 2 (1 : ℚ) 1 0 1 0 4).det = 2 := by
    rw [← ncDet_eq_det,
      (isLowerHessenberg_cerecedaMatrix _ _ _ _ _ _ _ _ 4).ncDet_succ, Fin.sum_univ_four]
    simp [List.ofFn_succ, cerecedaMatrix_apply, ncDet_fin_one, det_fin_two, det_fin_three]
  rw [hdet, show sharpnessSeqW 3 = 3 by norm_num [sharpnessSeqW]]; norm_num

end Witnesses

end Matrix
