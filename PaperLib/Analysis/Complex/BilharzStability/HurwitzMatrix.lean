/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.BilharzStability.Basic

import TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Sequence

/-!
# Bilharz's Complex Hurwitz Matrix Criterion

This module constructs the `2n × 2n` Bilharz–Hurwitz matrix (`Polynomial.bilharzHurwitzMatrix`)
and its even-order leading principal minors (`Polynomial.bilharzHurwitzDet`) attached to a pair of
real polynomials `(B, C)`, establishes their exact Euclidean minor reduction, and proves Bilharz's
bidirectional complex Routh–Hurwitz criteria for both open left-half-plane stability and open
unit-disk stability:

1. **Bilharz–Hurwitz matrix and minors**:
   `Polynomial.bilharzHurwitzMatrix B C n : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ`, even-order
   minors `Polynomial.bilharzHurwitzDet B C n k`, principal-submatrix bridge, `k = 0` and `k = 1`
   evaluations, and the Euclidean reduction step
   `bilharzHurwitzDet B C n m = (B.coeff n * C.coeff (n - 1)) * bilharzHurwitzDet C (-(B % C))
   (n - 1) (m - 1)` for `2 ≤ n`, `2 ≤ m`.
2. **Cauchy-index and complex Hurwitz criteria**:
   `Polynomial.cauchyIndex_eq_iff_bilharzHurwitzDet_pos`,
   `Polynomial.isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos`,
   `Polynomial.isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos_of_ne_zero`, and the Cayley–Möbius
   unit-disk determinant criterion `Polynomial.isComplexUnitDiskStable_iff_bilharzHurwitzDet_pos`.
3. **Low-degree examples and sharpness**:
   explicit degree-`2` and degree-`3` complex left-half-plane and unit-disk stable examples
   together with pure-imaginary-axis and right-half-plane counterexamples demonstrating sharpness
   of every Bilharz–Hurwitz determinant inequality `0 < bilharzHurwitzDet _ _ n k`.

## Main declarations

* `Polynomial.hurwitzEntry`, `Polynomial.hurwitzEntry_def`, `Polynomial.hurwitzEntry_even`,
  `Polynomial.hurwitzEntry_odd`, `Polynomial.bilharzHurwitzMatrix`,
  `Polynomial.bilharzHurwitzMatrix_def`, `Polynomial.bilharzHurwitzMatrix_apply`,
  `Polynomial.bilharzHurwitzDet`, `Polynomial.bilharzHurwitzDet_def`,
  `Polynomial.bilharzHurwitzDet_eq_det_submatrix`, `Polynomial.bilharzHurwitzDet_self`,
  `Polynomial.bilharzHurwitzDet_one`, `Polynomial.bilharzHurwitzDet_succ_succ`.
* `Polynomial.cauchyIndex_eq_iff_bilharzHurwitzDet_pos`,
  `Polynomial.isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos`,
  `Polynomial.isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos_of_ne_zero`,
  `Polynomial.isComplexUnitDiskStable_iff_bilharzHurwitzDet_pos`.
* `Polynomial.exists_isLeftHalfPlaneStable_bilharz_witnesses`,
  `Polynomial.exists_not_isLeftHalfPlaneStable_bilharz_sharpness`.

## References

* Pavel Khrapov, Nikita Volkov, *Comparative analysis of Jacobi and Gauss-Seidel iterative
  methods*, arXiv:2307.09809 (2023) (source licensed under CC BY 4.0).
-/

open Matrix Polynomial Set SignType

namespace Polynomial

section HurwitzMatrix

/-- Entry `(i, j)` of the `2n × 2n` Bilharz–Hurwitz matrix attached to `(B, C)`. Even rows `2r`
place `B.coeff (n - k)` at `j = r + k` (`0 ≤ k ≤ n`); odd rows `2r + 1` place `C.coeff (n - 1 - k)`
at `j = r + 1 + k` (`0 ≤ k ≤ n - 1`). -/
public noncomputable def hurwitzEntry (B C : ℝ[X]) (n i j : ℕ) : ℝ :=
  let r := i / 2
  if i % 2 = 0 then
    if r ≤ j ∧ j ≤ r + n then B.coeff (n + r - j) else 0
  else
    if r + 1 ≤ j ∧ j ≤ r + n then C.coeff (n + r - j) else 0

/-- Definitional formula for `Polynomial.hurwitzEntry`. -/
public theorem hurwitzEntry_def (B C : ℝ[X]) (n i j : ℕ) :
    hurwitzEntry B C n i j =
      let r := i / 2
      if i % 2 = 0 then
        if r ≤ j ∧ j ≤ r + n then B.coeff (n + r - j) else 0
      else
        if r + 1 ≤ j ∧ j ≤ r + n then C.coeff (n + r - j) else 0 := by rfl

/-- Even-row evaluation of `Polynomial.hurwitzEntry`. -/
public theorem hurwitzEntry_even {B C : ℝ[X]} {n i j : ℕ} (hi : i % 2 = 0) :
    hurwitzEntry B C n i j =
      if i / 2 ≤ j ∧ j ≤ i / 2 + n then B.coeff (n + i / 2 - j) else 0 := by
  simp [hurwitzEntry_def, hi]

/-- Odd-row evaluation of `Polynomial.hurwitzEntry`. -/
public theorem hurwitzEntry_odd {B C : ℝ[X]} {n i j : ℕ} (hi : i % 2 = 1) :
    hurwitzEntry B C n i j =
      if i / 2 + 1 ≤ j ∧ j ≤ i / 2 + n then C.coeff (n + i / 2 - j) else 0 := by
  simp [hurwitzEntry_def, hi]

/-- The `2n × 2n` Bilharz–Hurwitz matrix attached to real polynomials `B` (of degree `n`) and
`C` (of degree `≤ n - 1`). Even rows `2r` list `B`'s descending coefficients shifted to start at
column `r`; odd rows `2r + 1` list `C`'s descending coefficients starting at column `r + 1`. -/
public noncomputable def bilharzHurwitzMatrix (B C : ℝ[X]) (n : ℕ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦ hurwitzEntry B C n i.val j.val

/-- Definitional formula for `Polynomial.bilharzHurwitzMatrix`. -/
public theorem bilharzHurwitzMatrix_def (B C : ℝ[X]) (n : ℕ) :
    bilharzHurwitzMatrix B C n = Matrix.of fun i j ↦ hurwitzEntry B C n i.val j.val := by rfl

/-- Entrywise formula for `Polynomial.bilharzHurwitzMatrix`. -/
@[simp, grind =] public theorem bilharzHurwitzMatrix_apply (B C : ℝ[X]) (n : ℕ)
    (i j : Fin (2 * n)) :
    bilharzHurwitzMatrix B C n i j = hurwitzEntry B C n i.val j.val := by rfl

/-- The `k`-th even-order Bilharz–Hurwitz determinant (`2k × 2k` leading principal minor of
`bilharzHurwitzMatrix B C n`). -/
public noncomputable def bilharzHurwitzDet (B C : ℝ[X]) (n k : ℕ) : ℝ :=
  (Matrix.of fun (i j : Fin (2 * k)) ↦ hurwitzEntry B C n i.val j.val).det

/-- Definitional formula for `Polynomial.bilharzHurwitzDet`. -/
public theorem bilharzHurwitzDet_def (B C : ℝ[X]) (n k : ℕ) :
    bilharzHurwitzDet B C n k =
      (Matrix.of fun (i j : Fin (2 * k)) ↦ hurwitzEntry B C n i.val j.val).det := by rfl

/-- Zeroth Bilharz–Hurwitz determinant (`0 × 0` empty minor) equals `1`. -/
@[simp, grind =] public theorem bilharzHurwitzDet_zero (B C : ℝ[X]) (n : ℕ) :
    bilharzHurwitzDet B C n 0 = 1 := by simp [bilharzHurwitzDet_def]

/-- For `k ≤ n`, `bilharzHurwitzDet B C n k` equals the determinant of the `2k × 2k` leading
principal submatrix of `bilharzHurwitzMatrix B C n`. -/
public theorem bilharzHurwitzDet_eq_det_submatrix (B C : ℝ[X]) {n k : ℕ} (hk : k ≤ n) :
    bilharzHurwitzDet B C n k =
      ((bilharzHurwitzMatrix B C n).submatrix
        (Fin.castLE (by omega : 2 * k ≤ 2 * n))
        (Fin.castLE (by omega : 2 * k ≤ 2 * n))).det := by
  rw [bilharzHurwitzDet_def, bilharzHurwitzMatrix_def]
  congr 1

/-- For `k = n`, `bilharzHurwitzDet B C n n` equals `(bilharzHurwitzMatrix B C n).det`. -/
public theorem bilharzHurwitzDet_self (B C : ℝ[X]) (n : ℕ) :
    bilharzHurwitzDet B C n n = (bilharzHurwitzMatrix B C n).det := by rfl

/-- First Bilharz–Hurwitz determinant (`2 × 2` leading minor): for `1 ≤ n`,
`bilharzHurwitzDet B C n 1 = B.coeff n * C.coeff (n - 1)`. -/
public theorem bilharzHurwitzDet_one {B C : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) :
    bilharzHurwitzDet B C n 1 = B.coeff n * C.coeff (n - 1) := by
  rw [bilharzHurwitzDet_def, Matrix.det_fin_two]
  dsimp [hurwitzEntry]
  have h1 : (1 : ℕ) ≤ n := hn
  simp [h1]

private lemma det_pairSwapMatrix (k : ℕ) :
    (Matrix.of fun (i j : Fin (2 * k)) ↦
      if j.val / 2 = i.val / 2 then
        if i.val % 2 = 0 ∧ j.val % 2 = 1 then (1 : ℝ)
        else if i.val % 2 = 1 ∧ j.val % 2 = 0 then -1
        else 0
      else 0).det = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let P : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ := Matrix.of fun i j ↦
      if j.val / 2 = i.val / 2 then
        if i.val % 2 = 0 ∧ j.val % 2 = 1 then 1
        else if i.val % 2 = 1 ∧ j.val % 2 = 0 then -1
        else 0
      else 0
    let e : Fin 2 ⊕ Fin (2 * k) ≃ Fin (2 * (k + 1)) :=
      { toFun := Sum.elim (fun a ↦ ⟨a.val, by omega⟩) (fun b ↦ ⟨b.val + 2, by omega⟩)
        invFun := fun x ↦ if hx : x.val < 2 then Sum.inl ⟨x.val, hx⟩
          else Sum.inr ⟨x.val - 2, by omega⟩
        left_inv := fun s ↦ by
          rcases s with a | b
          · dsimp; simp [a.isLt]
          · dsimp; simp
        right_inv := fun x ↦ by
          by_cases hx : x.val < 2
          · simp [hx]
          · simp [hx, Nat.sub_add_cancel (Nat.le_of_not_lt hx)] }
    have hdet : P.det = (P.submatrix e e).det := (Matrix.det_reindex_self e.symm P).symm
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let Pk : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := Matrix.of fun i j ↦
      if j.val / 2 = i.val / 2 then
        if i.val % 2 = 0 ∧ j.val % 2 = 1 then 1
        else if i.val % 2 = 1 ∧ j.val % 2 = 0 then -1
        else 0
      else 0
    have hblk : P.submatrix e e = Matrix.fromBlocks B₂ 0 0 Pk := by
      ext x y
      rcases x with a | a <;> rcases y with b | b
      · have hmod : 1 % (2 * (k + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
        fin_cases a <;> fin_cases b <;> (dsimp [P, B₂, e]; simp [hmod])
      · dsimp [P, e]
        have ha := a.isLt
        have hb := b.isLt
        rw [ite_eq_right (by omega)]
      · dsimp [P, e]
        have ha := a.isLt
        have hb := b.isLt
        rw [ite_eq_right (by omega)]
      · dsimp [P, Pk, e]
        have hd : (b.val + 2) / 2 = (a.val + 2) / 2 ↔ b.val / 2 = a.val / 2 := by omega
        have hm1 : (a.val + 2) % 2 = a.val % 2 := by omega
        have hm2 : (b.val + 2) % 2 = b.val % 2 := by omega
        simp only [hd, hm1, hm2]
    have hB₂ : B₂.det = 1 := by rw [Matrix.det_fin_two]; simp [B₂]
    rw [hdet, hblk, Matrix.det_fromBlocks_zero₁₂, hB₂, ih, mul_one]

private lemma det_evenOddElimMatrix (m : ℕ) (Q₁ Q₀ : ℝ) :
    (Matrix.of fun (i j : Fin (2 * m)) ↦
      if i = j then (1 : ℝ)
      else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val + 1 = i.val then -Q₁
      else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val = i.val + 1 then -Q₀
      else 0).det = 1 := by
  let E : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j ↦
    if i = j then 1
    else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val + 1 = i.val then -Q₁
    else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val = i.val + 1 then -Q₀
    else 0
  change E.det = 1
  rw [← Matrix.det_transpose E, Matrix.det_apply]
  have hsingle : ∀ σ : Equiv.Perm (Fin (2 * m)),
      (∀ i : Fin (2 * m), E i (σ i) ≠ 0) → σ = 1 := by
    intro σ hσ
    refine Equiv.ext fun i ↦ ?_
    rw [Equiv.Perm.one_apply]
    have hi := hσ i
    dsimp [E] at hi
    by_cases hmod : i.val % 2 = 1
    · by_contra hne
      have heq : i = σ i ↔ False := iff_false_intro (fun h ↦ hne h.symm)
      simp [heq, hmod] at hi
    · have hodd : ∀ k : Fin (2 * m), k.val % 2 = 1 → σ k = k := fun k hk ↦ by
        by_contra hne
        have hk0 := hσ k
        dsimp [E] at hk0
        have heq : k = σ k ↔ False := iff_false_intro (fun h ↦ hne h.symm)
        simp [heq, hk] at hk0
      by_cases hsi : i = σ i
      · exact hsi.symm
      · have hmod0 : i.val % 2 = 0 := by omega
        have hnot : (σ i).val % 2 = 1 := by
          simp only [hsi, ↓reduceIte, hmod0, true_and] at hi
          split_ifs at hi with h1 h2
          · omega
          · omega
          · exact absurd rfl hi
        have hs2 : σ (σ i) = σ i := hodd (σ i) hnot
        exact absurd (σ.injective hs2).symm hsi
  rw [Finset.sum_eq_single 1]
  · simp [E]
  · intro σ _ hσ1
    have hzero : ∏ i : Fin (2 * m), Eᵀ (σ i) i = 0 := by
      by_contra hprod
      exact hσ1 (hsingle σ fun i hi ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi))
    rw [hzero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin (2 * m)))) h

private noncomputable def elimMatrix (m : ℕ) (Q₁ Q₀ : ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val + 1 = i.val then -Q₁
    else if i.val % 2 = 0 ∧ 2 ≤ i.val ∧ j.val = i.val + 1 then -Q₀
    else 0

private lemma elimMatrix_mul_row0 {B C : ℝ[X]} {n m : ℕ} (Q₁ Q₀ : ℝ) (hm : 2 ≤ m) :
    let H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
      Matrix.of fun i j ↦ hurwitzEntry B C n i.val j.val
    (elimMatrix m Q₁ Q₀ * H) ⟨0, by omega⟩ ⟨0, by omega⟩ = B.coeff n ∧
      ∀ i : Fin (2 * m), i.val ≠ 0 → (elimMatrix m Q₁ Q₀ * H) i ⟨0, by omega⟩ = 0 := by
  intro H
  constructor
  · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * m))]
    · simp [elimMatrix, H, hurwitzEntry]
    · intro j _ hj; simp [elimMatrix, hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i hi
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      have hE0 : elimMatrix m Q₁ Q₀ i ⟨0, by omega⟩ = 0 := by
        dsimp [elimMatrix]
        have hine : i ≠ ⟨0, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hine)]
        by_cases hmod : i.val % 2 = 0
        · have hi2 : 2 ≤ i.val := by omega
          simp [hmod, hi2, show (0 : ℕ) + 1 ≠ i.val by omega]
        · simp [hmod]
      rw [hE0, zero_mul]
    · have hHj0 : H j ⟨0, by omega⟩ = 0 := by
        dsimp [H, hurwitzEntry]
        by_cases hmod : j.val % 2 = 0
        · rw [ite_eq_left hmod, ite_eq_right (by omega)]
        · rw [ite_eq_right hmod]
      rw [hHj0, mul_zero]

private lemma elimMatrix_mul_odd {B C R : ℝ[X]} {n m : ℕ} (Q₁ Q₀ : ℝ) (hn : 1 ≤ n) :
    let H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
      Matrix.of fun i j ↦ hurwitzEntry B C n i.val j.val
    (∀ (r : ℕ) (hrm : r < m) (j : ℕ) (hj : j < 2 * m),
      (elimMatrix m Q₁ Q₀ * H) ⟨2 * r + 1, by omega⟩ ⟨j, hj⟩ =
        hurwitzEntry B C n (2 * r + 1) j) ∧
    (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrm : r < m) (j : ℕ) (_hj2 : 2 ≤ j) (hj : j < 2 * m),
      (elimMatrix m Q₁ Q₀ * H) ⟨2 * r + 1, by omega⟩ ⟨j, hj⟩ =
        hurwitzEntry C R (n - 1) (2 * (r - 1)) (j - 2)) := by
  intro H
  have hodd : ∀ (r : ℕ) (hrm : r < m) (j : ℕ) (hj : j < 2 * m),
      (elimMatrix m Q₁ Q₀ * H) ⟨2 * r + 1, by omega⟩ ⟨j, hj⟩ =
        hurwitzEntry B C n (2 * r + 1) j := by
    intro r hrm j hj
    let i0 : Fin (2 * m) := ⟨2 * r + 1, by omega⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · have hE1 : elimMatrix m Q₁ Q₀ i0 i0 = 1 := by simp [elimMatrix]
      rw [hE1, one_mul]; rfl
    · intro k _ hk
      have hEk : elimMatrix m Q₁ Q₀ i0 k = 0 := by
        simp [elimMatrix, i0, hk.symm, show (2 * r + 1) % 2 = 1 by omega]
      rw [hEk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i0) h
  refine ⟨hodd, fun r _hr1 hrm j _hj2 hj ↦ ?_⟩
  rw [hodd r hrm j hj]
  dsimp [hurwitzEntry]
  have hm1 : (2 * r + 1) % 2 = 1 := by omega
  have hm0 : (2 * (r - 1)) % 2 = 0 := by omega
  have hd1 : (2 * r + 1) / 2 = r := by omega
  have hd0 : (2 * (r - 1)) / 2 = r - 1 := by omega
  simp only [hm1, hm0, hd1, hd0, Nat.one_ne_zero, ↓reduceIte]
  by_cases hc : r + 1 ≤ j ∧ j ≤ r + n
  · have hc2 : r - 1 ≤ j - 2 ∧ j - 2 ≤ r - 1 + (n - 1) := by omega
    rw [ite_eq_left hc, ite_eq_left hc2, show n + r - j = n - 1 + (r - 1) - (j - 2) by omega]
  · have hc2 : ¬ (r - 1 ≤ j - 2 ∧ j - 2 ≤ r - 1 + (n - 1)) := by omega
    rw [ite_eq_right hc, ite_eq_right hc2]

private lemma elimMatrix_mul_even {B C R : ℝ[X]} {n m : ℕ} (Q₁ Q₀ : ℝ) (hn : 2 ≤ n)
    (hCdeg : C.natDegree = n - 1) (hR_hi : ∀ k : ℕ, n - 1 ≤ k → R.coeff k = 0)
    (hrem_coeff : ∀ k : ℕ,
      B.coeff k - Q₁ * (if 1 ≤ k then C.coeff (k - 1) else 0) - Q₀ * C.coeff k = -R.coeff k) :
    let H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
      Matrix.of fun i j ↦ hurwitzEntry B C n i.val j.val
    ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrm : r < m) (j : ℕ) (hj : j < 2 * m),
      (elimMatrix m Q₁ Q₀ * H) ⟨2 * r, by omega⟩ ⟨j, hj⟩ =
        -hurwitzEntry C R (n - 1) (2 * (r - 1) + 1) (j - 2) := by
  intro H r _hr1 hrm j hj
  let i0 : Fin (2 * m) := ⟨2 * r, by omega⟩
  let i1 : Fin (2 * m) := ⟨2 * r - 1, by omega⟩
  let i2 : Fin (2 * m) := ⟨2 * r + 1, by omega⟩
  let jj : Fin (2 * m) := ⟨j, hj⟩
  have hE_sum : (elimMatrix m Q₁ Q₀ * H) i0 jj = H i0 jj - Q₁ * H i1 jj - Q₀ * H i2 jj := by
    have h10 : i1 ≠ i0 := by simp [Fin.ext_iff, i1, i0]; omega
    have h21 : i2 ≠ i1 := by simp [Fin.ext_iff, i2, i1]; omega
    have h20 : i2 ≠ i0 := by simp [Fin.ext_iff, i2, i0]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ i2⟩⟩)]
    have hE0 : elimMatrix m Q₁ Q₀ i0 i0 = 1 := by simp [elimMatrix]
    have hE1 : elimMatrix m Q₁ Q₀ i0 i1 = -Q₁ := by
      simp [elimMatrix, i0, i1, h10.symm, show (2 * r) % 2 = 0 by omega, show 2 ≤ 2 * r by omega,
        show 2 * r - 1 + 1 = 2 * r by omega]
    have hE2 : elimMatrix m Q₁ Q₀ i0 i2 = -Q₀ := by
      simp [elimMatrix, i0, i2, h20.symm, show (2 * r) % 2 = 0 by omega, show 2 ≤ 2 * r by omega,
        show 2 * r + 1 + 1 ≠ 2 * r by omega]
    have hrest : ∑ k ∈ ((Finset.univ.erase i0).erase i1).erase i2,
        elimMatrix m Q₁ Q₀ i0 k * H k jj = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 : k ≠ i2 := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk0 : k ≠ i0 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
      have hEk0 : elimMatrix m Q₁ Q₀ i0 k = 0 := by
        dsimp [elimMatrix]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk0)]
        have hne1 : k.val + 1 ≠ i0.val := fun h ↦ hk1 (Fin.ext (by dsimp [i1, i0] at *; omega))
        have hne2 : k.val ≠ i0.val + 1 := fun h ↦ hk2 (Fin.ext (by dsimp [i2, i0] at *; omega))
        simp [hne1, hne2]
      rw [hEk0, zero_mul]
    rw [hE0, hE1, hE2, hrest]; ring
  rw [hE_sum]
  dsimp [H, hurwitzEntry, i0, i1, i2, jj]
  have hm0 : (2 * r) % 2 = 0 := by omega
  have hm1 : (2 * r - 1) % 2 = 1 := by omega
  have hm2 : (2 * r + 1) % 2 = 1 := by omega
  have hm3 : (2 * (r - 1) + 1) % 2 = 1 := by omega
  have hd0 : (2 * r) / 2 = r := by omega
  have hd1 : (2 * r - 1) / 2 = r - 1 := by omega
  have hd2 : (2 * r + 1) / 2 = r := by omega
  have hd3 : (2 * (r - 1) + 1) / 2 = r - 1 := by omega
  simp only [hm0, hm1, hm2, hm3, ↓reduceIte, hd0, hd1, hd2, hd3, Nat.reduceEqDiff,
    show r - 1 + 1 = r by omega]
  by_cases hlt : j < r
  · simp [show ¬ r ≤ j by omega, show ¬ r + 1 ≤ j by omega, show ¬ r ≤ j - 2 by omega]
  · by_cases heq0 : j = r
    · subst heq0
      have hk := hrem_coeff n
      simp only [show 1 ≤ n by omega, ↓reduceIte] at hk
      have hCn : C.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hRn : R.coeff n = 0 := hR_hi n (by omega)
      rw [hCn, hRn, mul_zero, neg_zero] at hk
      have hc0 : j ≤ j ∧ j ≤ j + n := by omega
      have hc1 : j ≤ j ∧ j ≤ j - 1 + n := by omega
      have hc2 : ¬ (j + 1 ≤ j ∧ j ≤ j + n) := by omega
      have hcr : ¬ (j ≤ j - 2 ∧ j - 2 ≤ j - 1 + (n - 1)) := by omega
      rw [ite_eq_left hc0, ite_eq_left hc1, ite_eq_right hc2, ite_eq_right hcr]
      rw [show n + j - j = n by omega, show n + (j - 1) - j = n - 1 by omega]
      linarith
    · by_cases heq1 : j = r + 1
      · subst heq1
        have hk := hrem_coeff (n - 1)
        simp only [show 1 ≤ n - 1 by omega, ↓reduceIte] at hk
        have hRn1 : R.coeff (n - 1) = 0 := hR_hi (n - 1) le_rfl
        rw [hRn1, neg_zero] at hk
        have hc0 : r ≤ r + 1 ∧ r + 1 ≤ r + n := by omega
        have hc1 : r ≤ r + 1 ∧ r + 1 ≤ r - 1 + n := by omega
        have hc2 : r + 1 ≤ r + 1 ∧ r + 1 ≤ r + n := by omega
        have hcr : ¬ (r ≤ r + 1 - 2 ∧ r + 1 - 2 ≤ r - 1 + (n - 1)) := by omega
        rw [ite_eq_left hc0, ite_eq_left hc1, ite_eq_left hc2, ite_eq_right hcr]
        rw [show n + r - (r + 1) = n - 1 by omega,
          show n + (r - 1) - (r + 1) = n - 2 by omega]
        rw [show n - 1 - 1 = n - 2 by omega] at hk
        linarith
      · by_cases hgt : r + n < j
        · simp [show ¬ j ≤ r + n by omega, show ¬ j ≤ r - 1 + n by omega,
            show ¬ j - 2 ≤ r - 1 + (n - 1) by omega]
        · have hjge : r + 2 ≤ j := by omega
          have hc0 : r ≤ j ∧ j ≤ r + n := by omega
          have hc2 : r + 1 ≤ j ∧ j ≤ r + n := by omega
          have hcr : r ≤ j - 2 ∧ j - 2 ≤ r - 1 + (n - 1) := by omega
          rw [ite_eq_left hc0, ite_eq_left hc2, ite_eq_left hcr]
          by_cases hjtop : j = r + n
          · subst hjtop
            have hk := hrem_coeff 0
            simp only [show ¬ 1 ≤ 0 by omega, ↓reduceIte] at hk
            have hc1 : ¬ (r ≤ r + n ∧ r + n ≤ r - 1 + n) := by omega
            rw [ite_eq_right hc1,
              show n + r - (r + n) = 0 by omega,
              show n - 1 + (r - 1) - (r + n - 2) = 0 by omega]
            linarith
          · have hk := hrem_coeff (n + r - j)
            simp only [show 1 ≤ n + r - j by omega, ↓reduceIte] at hk
            have hc1 : r ≤ j ∧ j ≤ r - 1 + n := by omega
            rw [ite_eq_left hc1,
              show n + (r - 1) - j = n + r - j - 1 by omega,
              show n - 1 + (r - 1) - (j - 2) = n + r - j by omega]
            linarith

/-- **Exact Euclidean reduction of Bilharz–Hurwitz determinants**: for `2 ≤ n`, `2 ≤ m`,
`B.natDegree ≤ n`, and `C.natDegree = n - 1`, `bilharzHurwitzDet B C n m =
(B.coeff n * C.coeff (n - 1)) * bilharzHurwitzDet C (-(B % C)) (n - 1) (m - 1)`. -/
public theorem bilharzHurwitzDet_succ_succ {B C : ℝ[X]} {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hBdeg : B.natDegree ≤ n) (hCdeg : C.natDegree = n - 1) :
    bilharzHurwitzDet B C n m =
      (B.coeff n * C.coeff (n - 1)) * bilharzHurwitzDet C (-(B % C)) (n - 1) (m - 1) := by
  have hC0 : C ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hCdeg; omega
  have hQ_deg : (B / C).degree ≤ 1 := by
    by_cases hlt : B.degree < C.degree
    · rw [(Polynomial.div_eq_zero_iff hC0).mpr hlt]; simp
    · have hle : C.degree ≤ B.degree := not_lt.mp hlt
      have hsum := Polynomial.degree_add_div hC0 hle
      have hCn : C.degree = (n - 1 : ℕ) := by rw [degree_eq_natDegree hC0, hCdeg]
      rcases eq_or_ne (B / C) 0 with hq0 | hqne
      · simp [hq0]
      · rw [hCn, degree_eq_natDegree hqne] at hsum
        have hBn0 : B ≠ 0 := fun h0 ↦ by
          simp only [h0, degree_zero] at hle
          exact hC0 (degree_eq_bot.mp (le_antisymm hle bot_le))
        rw [degree_eq_natDegree hBn0] at hsum
        have hnat : (B / C).natDegree ≤ 1 := by
          have hcast : ((n - 1 : ℕ) : WithBot ℕ) + ((B / C).natDegree : WithBot ℕ) =
              (B.natDegree : WithBot ℕ) := hsum
          norm_cast at hcast; omega
        exact degree_le_natDegree.trans (Nat.cast_le.mpr hnat)
  let Q₁ : ℝ := (B / C).coeff 1
  let Q₀ : ℝ := (B / C).coeff 0
  let R : ℝ[X] := -(B % C)
  have hQ_eq : B / C = Polynomial.C Q₁ * X + Polynomial.C Q₀ :=
    Polynomial.eq_X_add_C_of_degree_le_one hQ_deg
  have hdiv_mod : B - C * (Polynomial.C Q₁ * X + Polynomial.C Q₀) = -R := by
    have hdm := EuclideanDomain.div_add_mod B C
    rw [← hQ_eq]; dsimp [R]; linear_combination -hdm
  have hR_deg : R.natDegree < n - 1 ∨ R = 0 := by
    by_cases h0 : B % C = 0
    · right; simp [R, h0]
    · left; rw [show R = -(B % C) from rfl, natDegree_neg, ← hCdeg]
      exact natDegree_mod_lt B (by omega)
  have hR_hi : ∀ k : ℕ, n - 1 ≤ k → R.coeff k = 0 := fun k hk ↦ by
    rcases hR_deg with hlt | h0
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · simp [h0]
  have hrem_coeff : ∀ k : ℕ,
      B.coeff k - Q₁ * (if 1 ≤ k then C.coeff (k - 1) else 0) - Q₀ * C.coeff k = -R.coeff k := by
    intro k
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff k) hdiv_mod
    have hX : (X * C).coeff k = if 1 ≤ k then C.coeff (k - 1) else 0 := by
      cases k with
      | zero => simp
      | succ k => simp [coeff_X_mul]
    have hmul : (C * (Polynomial.C Q₁ * X + Polynomial.C Q₀)).coeff k =
        Q₁ * (if 1 ≤ k then C.coeff (k - 1) else 0) + Q₀ * C.coeff k := by
      rw [mul_add, ← mul_assoc, mul_comm C (Polynomial.C Q₁), mul_assoc, mul_comm C X,
        mul_comm C (Polynomial.C Q₀), coeff_add, coeff_C_mul, coeff_C_mul, hX]
    rw [coeff_sub, coeff_neg, hmul] at hcoeff
    linarith
  let H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.of fun i j ↦ hurwitzEntry B C n i.val j.val
  let E : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := elimMatrix m Q₁ Q₀
  have hEH_det : (E * H).det = bilharzHurwitzDet B C n m := by
    dsimp [E, H, elimMatrix]
    rw [Matrix.det_mul, det_evenOddElimMatrix m Q₁ Q₀, one_mul, bilharzHurwitzDet_def]
  obtain ⟨hEH_row0, hEH_col0⟩ := elimMatrix_mul_row0 (B := B) (C := C) (n := n) Q₁ Q₀ hm
  obtain ⟨hEH_odd_entry, hEH_odd_ge⟩ := elimMatrix_mul_odd (B := B) (C := C) (R := R) (n := n)
    (m := m) Q₁ Q₀ (by omega)
  have hEH_even := elimMatrix_mul_even Q₁ Q₀ hn hCdeg hR_hi hrem_coeff (m := m)
  let e2m : Fin (2 * m) ≃ Fin ((2 * (m - 1) + 1).succ) := finCongr (by omega)
  let M' : Matrix (Fin ((2 * (m - 1) + 1).succ)) (Fin ((2 * (m - 1) + 1).succ)) ℝ :=
    (E * H).submatrix e2m.symm e2m.symm
  have hdet_M' : (E * H).det = M'.det := (Matrix.det_reindex_self e2m (E * H)).symm
  let H₁ : Matrix (Fin (2 * (m - 1) + 1)) (Fin (2 * (m - 1) + 1)) ℝ :=
    M'.submatrix Fin.succ Fin.succ
  have hdet_step1 : (E * H).det = B.coeff n * H₁.det := by
    rw [hdet_M', Matrix.det_succ_column_zero M', Finset.sum_eq_single 0]
    · have h00 : M' 0 0 = B.coeff n := by
        change (E * H) (e2m.symm 0) (e2m.symm 0) = B.coeff n
        rw [show e2m.symm 0 = ⟨0, by omega⟩ from Fin.ext rfl]
        exact hEH_row0
      rw [h00, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    · intro i _ hi
      have h0 : M' i 0 = 0 := by
        change (E * H) (e2m.symm i) (e2m.symm 0) = 0
        have hval : (e2m.symm i).val ≠ 0 := by
          intro h
          apply hi
          apply Fin.ext
          simpa [e2m] using h
        rw [show e2m.symm 0 = ⟨0, by omega⟩ from Fin.ext rfl]
        exact hEH_col0 (e2m.symm i) hval
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let H₂ : Matrix (Fin (2 * (m - 1))) (Fin (2 * (m - 1))) ℝ := H₁.submatrix Fin.succ Fin.succ
  have hH₁_00 : H₁ ⟨0, by omega⟩ ⟨0, by omega⟩ = C.coeff (n - 1) := by
    change (E * H) ⟨1, by omega⟩ ⟨1, by omega⟩ = C.coeff (n - 1)
    rw [show (⟨1, by omega⟩ : Fin (2 * m)) = ⟨2 * 0 + 1, by omega⟩ from rfl,
      hEH_odd_entry 0 (by omega) 1 (by omega)]
    dsimp [hurwitzEntry]
    simp [show 1 ≤ n by omega]
  have hH₁_col0 : ∀ i : Fin (2 * (m - 1) + 1), i ≠ 0 → H₁ i ⟨0, by omega⟩ = 0 := by
    intro i hi
    have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
    change (E * H) ⟨i.val + 1, by omega⟩ ⟨1, by omega⟩ = 0
    obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' (i.val + 1)
    · have hr1 : 1 ≤ r := by omega
      have hrm : r < m := by have := i.isLt; omega
      have hEq : (⟨i.val + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * r, by omega⟩ := Fin.ext hr
      rw [hEq, hEH_even r hr1 hrm 1 (by omega)]
      dsimp [hurwitzEntry]
      simp only [show (2 * (r - 1) + 1) % 2 = 1 by omega, Nat.one_ne_zero, ↓reduceIte]
      rw [neg_zero]
    · have hr1 : 1 ≤ r := by omega
      have hrm : r < m := by have := i.isLt; omega
      have hEq : (⟨i.val + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * r + 1, by omega⟩ := Fin.ext hr
      rw [hEq, hEH_odd_entry r hrm 1 (by omega)]
      dsimp [hurwitzEntry]
      simp only [show (2 * r + 1) % 2 = 1 by omega, Nat.one_ne_zero, ↓reduceIte,
        show (2 * r + 1) / 2 = r by omega]
      rw [ite_eq_right (by omega)]
  have hdet_step2 : H₁.det = C.coeff (n - 1) * H₂.det := by
    rw [Matrix.det_succ_column_zero H₁, Finset.sum_eq_single 0]
    · have h00 : H₁ 0 0 = C.coeff (n - 1) := hH₁_00
      rw [h00, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    · intro i _ hi
      have h0 : H₁ i 0 = 0 := hH₁_col0 i hi
      rw [h0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let P : Matrix (Fin (2 * (m - 1))) (Fin (2 * (m - 1))) ℝ := Matrix.of fun i j ↦
    if j.val / 2 = i.val / 2 then
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then 1
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then -1
      else 0
    else 0
  let K : Matrix (Fin (2 * (m - 1))) (Fin (2 * (m - 1))) ℝ :=
    Matrix.of fun i j ↦ hurwitzEntry C R (n - 1) i.val j.val
  have hH₂_eq : H₂ = (-P) * K := by
    ext a b
    change (E * H) ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩ = ((-P) * K) a b
    let r' : ℕ := a.val / 2
    have hr'm : r' < m - 1 := by have := a.isLt; dsimp [r']; omega
    by_cases hmod : a.val % 2 = 0
    · have ha_eq : a.val + 2 = 2 * (r' + 1) := by dsimp [r']; omega
      let c₁ : Fin (2 * (m - 1)) := ⟨2 * r' + 1, by omega⟩
      have hLHS : (E * H) ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩ =
          -hurwitzEntry C R (n - 1) (2 * r' + 1) b.val := by
        have hF : (⟨a.val + 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (r' + 1), by omega⟩ :=
          Fin.ext ha_eq
        rw [hF, hEH_even (r' + 1) (by omega) (by omega) (b.val + 2) (by omega)]
        simp [r']
      have hRHS : ((-P) * K) a b = -hurwitzEntry C R (n - 1) (2 * r' + 1) b.val := by
        rw [Matrix.mul_apply, Finset.sum_eq_single c₁]
        · have hc_div : c₁.val / 2 = a.val / 2 := by dsimp [c₁, r']; omega
          have hc_mod : c₁.val % 2 = 1 := by dsimp [c₁]; omega
          simp [P, K, c₁, hc_div, hmod, hc_mod]
        · intro k _ hkc
          have hP0 : (-P) a k = 0 := by
            simp only [Matrix.neg_apply, P, Matrix.of_apply, neg_eq_zero]
            by_cases hd : k.val / 2 = a.val / 2
            · have hk_mod : k.val % 2 = 0 := by
                by_contra h1
                exact hkc (Fin.ext (by dsimp [c₁, r'] at *; omega))
              simp [hd, hmod, hk_mod]
            · simp [hd]
          rw [hP0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      rw [hLHS, hRHS]
    · have hmod1 : a.val % 2 = 1 := by omega
      have ha_eq : a.val + 2 = 2 * (r' + 1) + 1 := by dsimp [r']; omega
      let c₀ : Fin (2 * (m - 1)) := ⟨2 * r', by omega⟩
      have hLHS : (E * H) ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩ =
          hurwitzEntry C R (n - 1) (2 * r') b.val := by
        have hF : (⟨a.val + 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (r' + 1) + 1, by omega⟩ :=
          Fin.ext ha_eq
        rw [hF, hEH_odd_ge (r' + 1) (by omega) (by omega) (b.val + 2) (by omega) (by omega)]
        simp [r']
      have hRHS : ((-P) * K) a b = hurwitzEntry C R (n - 1) (2 * r') b.val := by
        rw [Matrix.mul_apply, Finset.sum_eq_single c₀]
        · have hc_div : c₀.val / 2 = a.val / 2 := by dsimp [c₀, r']; omega
          have hc_mod : c₀.val % 2 = 0 := by dsimp [c₀]; omega
          simp [P, K, c₀, hc_div, hmod1, hc_mod]
        · intro k _ hkc
          have hP0 : (-P) a k = 0 := by
            simp only [Matrix.neg_apply, P, Matrix.of_apply, neg_eq_zero]
            by_cases hd : k.val / 2 = a.val / 2
            · have hk_mod : k.val % 2 = 1 := by
                by_contra h0
                exact hkc (Fin.ext (by dsimp [c₀, r'] at *; omega))
              simp [hd, hmod1, hk_mod]
            · simp [hd]
          rw [hP0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ c₀) h
      rw [hLHS, hRHS]
  have hnegP_det : (-P).det = 1 := by
    rw [Matrix.det_neg, Fintype.card_fin, pow_mul, neg_one_sq, one_pow, one_mul]
    exact det_pairSwapMatrix (m - 1)
  have hH₂_det : H₂.det = bilharzHurwitzDet C R (n - 1) (m - 1) := by
    rw [hH₂_eq, Matrix.det_mul, hnegP_det, one_mul, bilharzHurwitzDet_def]
  rw [← hEH_det, hdet_step1, hdet_step2, hH₂_det, mul_assoc]

end HurwitzMatrix

/-! ### 2. Bilharz–Hurwitz Stability Theorems -/

section BilharzCriteria

private lemma cauchyIndex_le_natDegree (B Q : ℝ[X]) :
    B.cauchyIndex Q Set.univ ≤ B.natDegree := by
  classical
  rw [cauchyIndex_eq_sum]
  simp only [Set.mem_univ, Finset.filter_true]
  have hjump_le : ∀ x ∈ B.roots.toFinset, B.cauchyJump Q x ≤ 1 := fun x _ ↦ by
    rw [cauchyJump_def]
    split_ifs
    · cases (B * Q).derivSignRight x <;> decide
    · norm_num
  have hsum_le : ∑ x ∈ B.roots.toFinset, B.cauchyJump Q x ≤ B.roots.toFinset.card :=
    (Finset.sum_le_sum hjump_le).trans (by simp)
  have hcard1 : B.roots.toFinset.card ≤ B.roots.card := Multiset.toFinset_card_le _
  have hcard2 : B.roots.card ≤ B.natDegree := card_roots' B
  omega

/-- **Bilharz–Hurwitz Cauchy-index equivalence**: for real polynomials `B, C` with
`B.natDegree ≤ n`, `0 < B.coeff n`, and `C.natDegree ≤ n - 1`, `B.cauchyIndex C univ = n` iff
all `n` even-order Bilharz–Hurwitz determinants `bilharzHurwitzDet B C n k` (`1 ≤ k ≤ n`) are
positive. -/
public theorem cauchyIndex_eq_iff_bilharzHurwitzDet_pos :
    ∀ (n : ℕ) (B C : ℝ[X]), B.natDegree ≤ n → 0 < B.coeff n → C.natDegree ≤ n - 1 →
      (B.cauchyIndex C Set.univ = n ↔
        ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 < bilharzHurwitzDet B C n k)
  | 0, B, C, hBdeg, _, _ => by
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero hBdeg
    have hBC : B = Polynomial.C (B.coeff 0) := eq_C_of_natDegree_eq_zero hB0
    rw [hBC, cauchyIndex_C]
    exact ⟨fun _ k hk1 hk0 ↦ absurd hk1 (by omega), fun _ ↦ rfl⟩
  | 1, B, C, hBdeg, hBn, hCdeg => by
    have hBn_ne : B.coeff 1 ≠ 0 := hBn.ne'
    have hBdeg_eq : B.natDegree = 1 := le_antisymm hBdeg (le_natDegree_of_ne_zero hBn_ne)
    have hB0 : B ≠ 0 := fun h0 ↦ by simp [h0] at hBn
    have hBlc : B.leadingCoeff = B.coeff 1 := by rw [leadingCoeff, hBdeg_eq]
    have hCdeg0 : C.natDegree = 0 := Nat.eq_zero_of_le_zero hCdeg
    have hCeq : C = Polynomial.C (C.coeff 0) := eq_C_of_natDegree_eq_zero hCdeg0
    have hdet1 : bilharzHurwitzDet B C 1 1 = B.coeff 1 * C.coeff 0 :=
      bilharzHurwitzDet_one le_rfl
    constructor
    · intro hc k hk1 hkle
      have hk_eq : k = 1 := by omega
      subst hk_eq
      have hC0 : C ≠ 0 := fun h0 ↦ by rw [h0, cauchyIndex_zero_right] at hc; norm_num at hc
      have hC_odd : Odd (B.natDegree + C.natDegree) := by rw [hBdeg_eq, hCdeg0]; exact odd_one
      have hrem : C.cauchyIndex (-(B % C)) Set.univ = 0 := by
        nth_rw 1 [hCeq]; simp
      have hstep := cauchyIndex_univ_eq_add_cauchyIndex_neg_mod hB0 hC0
      have hClc : C.leadingCoeff = C.coeff 0 := by rw [leadingCoeff, hCdeg0]
      have hsgn : (if Odd (B.natDegree + C.natDegree) then
          (sign B.leadingCoeff : ℤ) * sign C.leadingCoeff else 0) =
          (sign (C.coeff 0) : ℤ) := by
        simp [hC_odd, hBlc, hClc, sign_pos hBn]
      rw [hc, hsgn, hrem, add_zero] at hstep
      have hCpos : 0 < C.coeff 0 := by
        rcases lt_trichotomy (C.coeff 0) 0 with h | h | h
        · rw [sign_neg h] at hstep; norm_num at hstep
        · rw [h, sign_zero] at hstep; norm_num at hstep
        · exact h
      rw [hdet1]
      exact mul_pos hBn hCpos
    · intro hpos
      have h1 := hpos 1 le_rfl le_rfl
      rw [hdet1] at h1
      have hCpos : 0 < C.coeff 0 := (mul_pos_iff_of_pos_left hBn).mp h1
      have hC0 : C ≠ 0 := fun h0 ↦ by simp [h0] at hCpos
      have hC_odd : Odd (B.natDegree + C.natDegree) := by rw [hBdeg_eq, hCdeg0]; exact odd_one
      have hrem : C.cauchyIndex (-(B % C)) Set.univ = 0 := by
        nth_rw 1 [hCeq]; simp
      have hClc : C.leadingCoeff = C.coeff 0 := by rw [leadingCoeff, hCdeg0]
      rw [cauchyIndex_univ_eq_add_cauchyIndex_neg_mod hB0 hC0,
        ite_eq_left hC_odd, hBlc, hClc, sign_pos hBn, sign_pos hCpos, hrem]
      norm_num
  | n + 2, B, C, hBdeg, hBn, hCdeg => by
    have hBn_ne : B.coeff (n + 2) ≠ 0 := hBn.ne'
    have hBdeg_eq : B.natDegree = n + 2 := le_antisymm hBdeg (le_natDegree_of_ne_zero hBn_ne)
    have hB0 : B ≠ 0 := fun h0 ↦ by simp [h0] at hBn
    have hBlc : B.leadingCoeff = B.coeff (n + 2) := by rw [leadingCoeff, hBdeg_eq]
    constructor
    · intro hc
      have hC0 : C ≠ 0 := fun h0 ↦ by rw [h0, cauchyIndex_zero_right] at hc; omega
      have hstep := cauchyIndex_univ_eq_add_cauchyIndex_neg_mod hB0 hC0
      have hbnd : C.cauchyIndex (-(B % C)) Set.univ ≤ C.natDegree :=
        cauchyIndex_le_natDegree C (-(B % C))
      have hsgn_le : (if Odd (B.natDegree + C.natDegree) then
          (sign B.leadingCoeff : ℤ) * sign C.leadingCoeff else 0) ≤ 1 := by
        split_ifs
        · cases sign B.leadingCoeff <;> cases sign C.leadingCoeff <;> decide
        · norm_num
      have hCdeg_eq : C.natDegree = n + 1 := by omega
      have hOdd : Odd (B.natDegree + C.natDegree) := by
        rw [hBdeg_eq, hCdeg_eq]; exact ⟨n + 1, by ring⟩
      have hClc : C.leadingCoeff = C.coeff (n + 1) := by rw [leadingCoeff, hCdeg_eq]
      have hsgn_B : (sign B.leadingCoeff : ℤ) = 1 := by
        rw [hBlc, sign_pos hBn, SignType.coe_one]
      have hC_sgn_le : (sign C.leadingCoeff : ℤ) ≤ 1 := by
        cases sign C.leadingCoeff <;> decide
      have hite : (if Odd (B.natDegree + C.natDegree) then
          (sign B.leadingCoeff : ℤ) * sign C.leadingCoeff else 0) =
          (sign (C.coeff (n + 1)) : ℤ) := by
        rw [ite_eq_left hOdd, hsgn_B, one_mul, hClc]
      rw [hc, hite] at hstep
      have hCsgn_eq : (sign (C.coeff (n + 1)) : ℤ) = 1 := by
        rw [hClc] at hC_sgn_le; omega
      have hCn1 : 0 < C.coeff (n + 1) := by
        rcases lt_trichotomy (C.coeff (n + 1)) 0 with h | h | h
        · rw [sign_neg h] at hCsgn_eq; norm_num at hCsgn_eq
        · rw [h, sign_zero] at hCsgn_eq; norm_num at hCsgn_eq
        · exact h
      have hrem_eq : C.cauchyIndex (-(B % C)) Set.univ = (n + 1 : ℕ) := by omega
      have hRdeg : (-(B % C)).natDegree ≤ n := by
        by_cases hrem0 : B % C = 0
        · simp [hrem0]
        · have hlt : (B % C).natDegree < C.natDegree :=
            natDegree_mod_lt B (by rw [hCdeg_eq]; omega)
          rw [natDegree_neg]; omega
      have hIH := (cauchyIndex_eq_iff_bilharzHurwitzDet_pos (n + 1) C (-(B % C))
        hCdeg_eq.le hCn1 hRdeg).mp hrem_eq
      intro k hk1 hkle
      by_cases hk_one : k = 1
      · subst hk_one
        rw [bilharzHurwitzDet_one (by omega)]
        exact mul_pos hBn hCn1
      · have hk2 : 2 ≤ k := by omega
        rw [bilharzHurwitzDet_succ_succ (by omega) hk2 hBdeg hCdeg_eq]
        exact mul_pos (mul_pos hBn hCn1) (hIH (k - 1) (by omega) (by omega))
    · intro hdet
      have h1 := hdet 1 le_rfl (by omega)
      rw [bilharzHurwitzDet_one (by omega)] at h1
      have hCn1 : 0 < C.coeff (n + 1) := (mul_pos_iff_of_pos_left hBn).mp h1
      have hC0 : C ≠ 0 := fun h0 ↦ by simp [h0] at hCn1
      have hCdeg_eq : C.natDegree = n + 1 := le_antisymm hCdeg (le_natDegree_of_ne_zero hCn1.ne')
      have hClc : C.leadingCoeff = C.coeff (n + 1) := by rw [leadingCoeff, hCdeg_eq]
      have hRdeg : (-(B % C)).natDegree ≤ n := by
        by_cases hrem0 : B % C = 0
        · simp [hrem0]
        · have hlt : (B % C).natDegree < C.natDegree :=
            natDegree_mod_lt B (by rw [hCdeg_eq]; omega)
          rw [natDegree_neg]; omega
      have hIH_det : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
          0 < bilharzHurwitzDet C (-(B % C)) (n + 1) j := by
        intro j hj1 hjle
        have hsucc := hdet (j + 1) (by omega) (by omega)
        rw [bilharzHurwitzDet_succ_succ (by omega) (by omega) hBdeg hCdeg_eq,
          Nat.add_sub_cancel] at hsucc
        exact (mul_pos_iff_of_pos_left (mul_pos hBn hCn1)).mp hsucc
      have hrem_eq : C.cauchyIndex (-(B % C)) Set.univ = (n + 1 : ℕ) :=
        (cauchyIndex_eq_iff_bilharzHurwitzDet_pos (n + 1) C (-(B % C))
          hCdeg_eq.le hCn1 hRdeg).mpr hIH_det
      have hOdd : Odd (B.natDegree + C.natDegree) := by
        rw [hBdeg_eq, hCdeg_eq]; exact ⟨n + 1, by ring⟩
      rw [cauchyIndex_univ_eq_add_cauchyIndex_neg_mod hB0 hC0,
        ite_eq_left hOdd, hBlc, hClc, sign_pos hBn, sign_pos hCn1,
        SignType.coe_one, one_mul, hrem_eq]
      push_cast; ring

/-- **Bilharz complex Hurwitz criterion** (normalized real positive leading coefficient): for
`p : ℂ[X]` with `p.natDegree = n`, `0 < p.leadingCoeff.re`, and `p.leadingCoeff.im = 0`, `p` is
left-half-plane stable if and only if all `n` even-order Bilharz–Hurwitz determinants of
`(bilharzMainPoly n p, bilharzAuxPoly n p)` are strictly positive. -/
public theorem isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree = n) (hre : 0 < p.leadingCoeff.re) (him : p.leadingCoeff.im = 0) :
    p.IsLeftHalfPlaneStable ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        0 < bilharzHurwitzDet (bilharzMainPoly n p) (bilharzAuxPoly n p) n k := by
  have hB := natDegree_bilharzMainPoly_eq hdeg hre
  have hBn : 0 < (bilharzMainPoly n p).coeff n := by
    have hcoeff : (bilharzMainPoly n p).coeff n = (bilharzMainPoly n p).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hB.1]
    rw [hcoeff, hB.2]
    exact hre
  have hC := natDegree_bilharzAuxPoly_le_sub_one (n := n) (p := p) (by rw [← hdeg]; exact him)
  rw [isLeftHalfPlaneStable_iff_cauchyIndex_eq hdeg hre him,
    cauchyIndex_eq_iff_bilharzHurwitzDet_pos n (bilharzMainPoly n p) (bilharzAuxPoly n p)
      hB.1.le hBn hC]

/-- **General Bilharz complex Hurwitz criterion**: for any nonzero polynomial `p : ℂ[X]` of degree
`n`, let `p̃ = C p.leadingCoeff⁻¹ * p` be its monic normalization. Then `p` is left-half-plane
stable if and only if all `n` even-order Bilharz–Hurwitz determinants of `(bilharzMainPoly n p̃,
bilharzAuxPoly n p̃)` are strictly positive. -/
public theorem isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos_of_ne_zero {n : ℕ} {p : ℂ[X]}
    (hdeg : p.natDegree = n) (hp : p ≠ 0) :
    p.IsLeftHalfPlaneStable ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        0 < bilharzHurwitzDet
          (bilharzMainPoly n (Polynomial.C p.leadingCoeff⁻¹ * p))
          (bilharzAuxPoly n (Polynomial.C p.leadingCoeff⁻¹ * p)) n k := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hinv : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc
  let q : ℂ[X] := Polynomial.C p.leadingCoeff⁻¹ * p
  have hq_deg : q.natDegree = n := by
    dsimp [q]; rw [natDegree_C_mul hinv, hdeg]
  have hq_lc : q.leadingCoeff = 1 := by
    dsimp [q]; rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  rw [← isLeftHalfPlaneStable_C_mul_iff hinv p]
  exact isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos hq_deg
    (by rw [hq_lc]; norm_num) (by rw [hq_lc]; simp)

/-- **Bilharz unit-disk stability criterion**: a polynomial `f : ℂ[X]` of degree `n` has all roots
strictly inside the open unit disk if and only if `f.eval 1 ≠ 0` and all `n` even-order
Bilharz–Hurwitz determinants of the monically normalized Cayley–Möbius transform
`C (f.eval 1)⁻¹ * cayleyHalfPlaneTransform n f` are strictly positive. -/
public theorem isComplexUnitDiskStable_iff_bilharzHurwitzDet_pos {n : ℕ} {f : ℂ[X]}
    (hdeg : f.natDegree = n) :
    f.IsComplexUnitDiskStable ↔
      f.eval 1 ≠ 0 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n →
          0 < bilharzHurwitzDet
            (bilharzMainPoly n (Polynomial.C (f.eval 1)⁻¹ * cayleyHalfPlaneTransform n f))
            (bilharzAuxPoly n (Polynomial.C (f.eval 1)⁻¹ * cayleyHalfPlaneTransform n f)) n k := by
  rw [isComplexUnitDiskStable_iff_cayleyHalfPlaneTransform hdeg]
  refine and_congr_right fun h1 ↦ ?_
  have hq := natDegree_cayleyHalfPlaneTransform_eq hdeg.le h1
  have hqne : cayleyHalfPlaneTransform n f ≠ 0 :=
    leadingCoeff_ne_zero.mp (hq.2.symm ▸ h1)
  have heq := isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos_of_ne_zero hq.1 hqne
  rwa [hq.2] at heq

end BilharzCriteria

/-! ### 3. Low-Degree Examples and Sharpness -/

section Witnesses

/-- Positive low-degree Bilharz examples: concrete degree-`2` and degree-`3` left-half-plane
stable polynomials and a degree-`2` complex open unit-disk stable polynomial satisfying all
even-order Bilharz–Hurwitz determinant inequalities. -/
public theorem exists_isLeftHalfPlaneStable_bilharz_witnesses :
    (∃ p₂ : ℂ[X], p₂.natDegree = 2 ∧ 0 < p₂.leadingCoeff.re ∧ p₂.leadingCoeff.im = 0 ∧
      p₂.IsLeftHalfPlaneStable ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        0 < bilharzHurwitzDet (bilharzMainPoly 2 p₂) (bilharzAuxPoly 2 p₂) 2 k) ∧
    (∃ p₃ : ℂ[X], p₃.natDegree = 3 ∧ 0 < p₃.leadingCoeff.re ∧ p₃.leadingCoeff.im = 0 ∧
      p₃.IsLeftHalfPlaneStable ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        0 < bilharzHurwitzDet (bilharzMainPoly 3 p₃) (bilharzAuxPoly 3 p₃) 3 k) ∧
    (∃ f₂ : ℂ[X], f₂.natDegree = 2 ∧ f₂.eval 1 ≠ 0 ∧ f₂.IsComplexUnitDiskStable ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        0 < bilharzHurwitzDet
          (bilharzMainPoly 2 (Polynomial.C (f₂.eval 1)⁻¹ * cayleyHalfPlaneTransform 2 f₂))
          (bilharzAuxPoly 2 (Polynomial.C (f₂.eval 1)⁻¹ * cayleyHalfPlaneTransform 2 f₂)) 2 k) := by
  refine ⟨?_, ?_, ?_⟩
  · let p₂ : ℂ[X] := (X - Polynomial.C (-1 : ℂ)) * (X - Polynomial.C (-1 - Complex.I))
    have hm : p₂.Monic := (monic_X_sub_C (-1 : ℂ)).mul (monic_X_sub_C (-1 - Complex.I))
    have hdeg : p₂.natDegree = 2 := by
      dsimp [p₂]
      rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
        natDegree_X_sub_C]
    have hre : 0 < p₂.leadingCoeff.re := by rw [hm.leadingCoeff]; norm_num
    have him : p₂.leadingCoeff.im = 0 := by rw [hm.leadingCoeff]; simp
    have hstab : p₂.IsLeftHalfPlaneStable := by
      rw [isLeftHalfPlaneStable_mul_iff, isLeftHalfPlaneStable_X_sub_C_iff,
        isLeftHalfPlaneStable_X_sub_C_iff]
      constructor <;> norm_num
    exact ⟨p₂, hdeg, hre, him, hstab,
      (isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos hdeg hre him).mp hstab⟩
  · let p₃ : ℂ[X] :=
      (X - Polynomial.C (-1 : ℂ)) * (X - Polynomial.C (-1 - Complex.I)) *
        (X - Polynomial.C (-2 + Complex.I))
    have hm12 : ((X - Polynomial.C (-1 : ℂ)) * (X - Polynomial.C (-1 - Complex.I))).Monic :=
      (monic_X_sub_C _).mul (monic_X_sub_C _)
    have hm : p₃.Monic := hm12.mul (monic_X_sub_C _)
    have hdeg : p₃.natDegree = 3 := by
      dsimp [p₃]
      rw [natDegree_mul hm12.ne_zero (X_sub_C_ne_zero _),
        natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
        natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
    have hre : 0 < p₃.leadingCoeff.re := by rw [hm.leadingCoeff]; norm_num
    have him : p₃.leadingCoeff.im = 0 := by rw [hm.leadingCoeff]; simp
    have hstab : p₃.IsLeftHalfPlaneStable := by
      simp only [p₃, isLeftHalfPlaneStable_mul_iff, isLeftHalfPlaneStable_X_sub_C_iff]
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    exact ⟨p₃, hdeg, hre, him, hstab,
      (isLeftHalfPlaneStable_iff_bilharzHurwitzDet_pos hdeg hre him).mp hstab⟩
  · let f₂ : ℂ[X] := (X - Polynomial.C (1 / 2 : ℂ)) * (X - Polynomial.C (Complex.I / 2))
    have hm : f₂.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
    have hdeg : f₂.natDegree = 2 := by
      dsimp [f₂]
      rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
        natDegree_X_sub_C]
    have h1 : f₂.eval 1 ≠ 0 := by
      dsimp [f₂]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      refine mul_ne_zero (by norm_num) ?_
      intro h0
      have hre := congrArg Complex.re h0
      norm_num at hre
    have hstab : f₂.IsComplexUnitDiskStable := by
      rw [isComplexUnitDiskStable_iff]
      refine ⟨hm.ne_zero, fun z hz ↦ ?_⟩
      dsimp [f₂] at hz
      rw [eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C,
        sub_eq_zero, sub_eq_zero] at hz
      rcases hz with rfl | rfl
      · norm_num
      · simp; norm_num
    exact ⟨f₂, hdeg, h1, hstab,
      ((isComplexUnitDiskStable_iff_bilharzHurwitzDet_pos hdeg).mp hstab).2⟩

/-- Sharpness examples isolating the Bilharz–Hurwitz minor positivity conditions:
1. `X ^ 2 + 1` has `Δ₁ = 0` and fails left-half-plane stability (pure imaginary root `I`).
2. `(X - 1) * (X + (2 + I))` satisfies `0 < Δ₁` (`Δ₁ = 1`), yet fails stability (root `1`) and
   has `Δ₂ = -4 < 0`, showing every higher Bilharz–Hurwitz minor is indispensable. -/
public theorem exists_not_isLeftHalfPlaneStable_bilharz_sharpness :
    (∃ p₁ : ℂ[X], p₁.natDegree = 2 ∧ 0 < p₁.leadingCoeff.re ∧ p₁.leadingCoeff.im = 0 ∧
      ¬ p₁.IsLeftHalfPlaneStable ∧
      bilharzHurwitzDet (bilharzMainPoly 2 p₁) (bilharzAuxPoly 2 p₁) 2 1 = 0) ∧
    (∃ p₂ : ℂ[X], p₂.natDegree = 2 ∧ 0 < p₂.leadingCoeff.re ∧ p₂.leadingCoeff.im = 0 ∧
      ¬ p₂.IsLeftHalfPlaneStable ∧
      0 < bilharzHurwitzDet (bilharzMainPoly 2 p₂) (bilharzAuxPoly 2 p₂) 2 1 ∧
      bilharzHurwitzDet (bilharzMainPoly 2 p₂) (bilharzAuxPoly 2 p₂) 2 2 < 0) := by
  constructor
  · let p₁ : ℂ[X] := X ^ 2 + 1
    have hdeg : p₁.natDegree = 2 := by dsimp [p₁]; rw [← C_1]; compute_degree!
    have hlc : p₁.leadingCoeff = 1 := by
      rw [leadingCoeff, hdeg]; simp [p₁, coeff_X_pow, coeff_one]
    have hre : 0 < p₁.leadingCoeff.re := by rw [hlc]; norm_num
    have him : p₁.leadingCoeff.im = 0 := by rw [hlc]; simp
    have hnot : ¬ p₁.IsLeftHalfPlaneStable := by
      intro hs
      have hlt := hs.re_lt_zero (z := Complex.I) (by simp [p₁, Complex.I_sq])
      simp at hlt
    refine ⟨p₁, hdeg, hre, him, hnot, ?_⟩
    rw [bilharzHurwitzDet_one (by omega)]
    have hc1 : (bilharzAuxPoly 2 p₁).coeff 1 = 0 := by
      simp only [coeff_bilharzAuxPoly, show (1 : ℕ) ≤ 2 by omega, ↓reduceIte]
      dsimp [p₁]
      simp [coeff_X_pow, coeff_one]
    rw [hc1, mul_zero]
  · let p₂ : ℂ[X] := (X - 1) * (X + Polynomial.C (2 + Complex.I))
    have hm : p₂.Monic := (monic_X_sub_C (1 : ℂ)).mul (monic_X_add_C _)
    have hdeg : p₂.natDegree = 2 := by
      dsimp [p₂]
      rw [← C_1, natDegree_mul (X_sub_C_ne_zero _) (X_add_C_ne_zero _), natDegree_X_sub_C,
        natDegree_X_add_C]
    have hre : 0 < p₂.leadingCoeff.re := by rw [hm.leadingCoeff]; norm_num
    have him : p₂.leadingCoeff.im = 0 := by rw [hm.leadingCoeff]; simp
    have hnot : ¬ p₂.IsLeftHalfPlaneStable := by
      intro hs
      have hlt := hs.re_lt_zero (z := 1) (by simp [p₂])
      norm_num at hlt
    have hp₂_exp : p₂ =
        X ^ 2 + Polynomial.C (1 + Complex.I) * X - Polynomial.C (2 + Complex.I) := by
      apply Polynomial.funext; intro z
      simp only [p₂, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one]
      ring
    have hc2_p₂ : p₂.coeff 2 = 1 := by
      rw [hp₂_exp]; simp [coeff_X_pow, coeff_one]
    have hc1_p₂ : p₂.coeff 1 = 1 + Complex.I := by
      rw [hp₂_exp]; simp [coeff_X_pow]
    have hc0_p₂ : p₂.coeff 0 = -(2 + Complex.I) := by
      rw [hp₂_exp]; simp [coeff_X_pow]
    have hc2_B : (bilharzMainPoly 2 p₂).coeff 2 = 1 := by
      simp only [coeff_bilharzMainPoly, le_rfl, ↓reduceIte, hc2_p₂]
      simp
    have hc1_B : (bilharzMainPoly 2 p₂).coeff 1 = 1 := by
      simp only [coeff_bilharzMainPoly, show (1 : ℕ) ≤ 2 by omega, ↓reduceIte, hc1_p₂]
      simp [Complex.I_sq]
    have hc0_B : (bilharzMainPoly 2 p₂).coeff 0 = 2 := by
      simp only [coeff_bilharzMainPoly, show (0 : ℕ) ≤ 2 by omega, ↓reduceIte, hc0_p₂]
      simp [Complex.I_sq]
    have hc1_C : (bilharzAuxPoly 2 p₂).coeff 1 = 1 := by
      simp only [coeff_bilharzAuxPoly, show (1 : ℕ) ≤ 2 by omega, ↓reduceIte, hc1_p₂]
      simp [Complex.I_sq]
    have hc0_C : (bilharzAuxPoly 2 p₂).coeff 0 = -1 := by
      simp only [coeff_bilharzAuxPoly, show (0 : ℕ) ≤ 2 by omega, ↓reduceIte, hc0_p₂]
      simp [Complex.I_sq]
    refine ⟨p₂, hdeg, hre, him, hnot, ?_, ?_⟩
    · rw [bilharzHurwitzDet_one (by omega), hc2_B, hc1_C, mul_one]
      norm_num
    · rw [bilharzHurwitzDet_def]
      set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
        hurwitzEntry (bilharzMainPoly 2 p₂) (bilharzAuxPoly 2 p₂) 2 i.val j.val
      have hcol0 : ∀ i : Fin 4, i ≠ 0 → M i 0 = 0 := by
        intro i hi
        fin_cases i
        · exact absurd rfl hi
        · simp [M, hurwitzEntry]
        · simp [M, hurwitzEntry]
        · simp [M, hurwitzEntry]
      have hM00 : M 0 0 = 1 := by
        have h : M 0 0 = (bilharzMainPoly 2 p₂).coeff 2 := by simp [M, hurwitzEntry]
        rw [h, hc2_B]
      have hdet_eq : M.det = (M.submatrix Fin.succ Fin.succ).det := by
        rw [Matrix.det_succ_column_zero M, Finset.sum_eq_single 0]
        · rw [hM00, Fin.val_zero, pow_zero, one_mul, one_mul, Fin.succAbove_zero]
        · intro i _ hi; rw [hcol0 i hi, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ (0 : Fin 4)) h
      rw [hdet_eq, Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (Fin.succ 2 : Fin 4) = 3 from rfl]
      have h11 : M 1 1 = 1 := by
        have h : M 1 1 = (bilharzAuxPoly 2 p₂).coeff 1 := by simp [M, hurwitzEntry]
        rw [h, hc1_C]
      have h12 : M 1 2 = -1 := by
        have h : M 1 2 = (bilharzAuxPoly 2 p₂).coeff 0 := by simp [M, hurwitzEntry]
        rw [h, hc0_C]
      have h13 : M 1 3 = 0 := by simp [M, hurwitzEntry]
      have h21 : M 2 1 = 1 := by
        have h : M 2 1 = (bilharzMainPoly 2 p₂).coeff 2 := by simp [M, hurwitzEntry]
        rw [h, hc2_B]
      have h22 : M 2 2 = 1 := by
        have h : M 2 2 = (bilharzMainPoly 2 p₂).coeff 1 := by simp [M, hurwitzEntry]
        rw [h, hc1_B]
      have h23 : M 2 3 = 2 := by
        have h : M 2 3 = (bilharzMainPoly 2 p₂).coeff 0 := by simp [M, hurwitzEntry]
        rw [h, hc0_B]
      have h31 : M 3 1 = 0 := by simp [M, hurwitzEntry]
      have h32 : M 3 2 = 1 := by
        have h : M 3 2 = (bilharzAuxPoly 2 p₂).coeff 1 := by simp [M, hurwitzEntry]
        rw [h, hc1_C]
      have h33 : M 3 3 = -1 := by
        have h : M 3 3 = (bilharzAuxPoly 2 p₂).coeff 0 := by simp [M, hurwitzEntry]
        rw [h, hc0_C]
      rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]
      norm_num

end Witnesses

end Polynomial
