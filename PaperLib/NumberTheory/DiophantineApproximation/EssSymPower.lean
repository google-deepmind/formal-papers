/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssPlaceExt
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.GaussNorm
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Symmetric powers of 2-dimensional twisted height systems

This module defines the `d`-th symmetric power `symMat d B` and adjugate symmetric power
`symAdj d M = symMat d (symAdj2 M)` of `2 × 2` matrices, together with their induced `(d + 1)`-
dimensional twisted height systems `(symAdjForms d L, symWeights d c, Q)` and the determinant /
twisted-delta identity `twistedDelta_symAdj`.
-/

public noncomputable section

open Finset Function Matrix NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

section SymmetricPower

private theorem finset_sum_coeff_eq {R ι : Type*} [CommRing R] (s : Finset ι)
    (g : ι → R[X]) (k : ℕ) : (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k :=
  map_sum (Polynomial.lcoeff R k) g s

/-- The univariate polynomial of degree `≤ d` with coefficients given by `f : Fin (d + 1) → R`. -/
def symToPoly {R : Type*} [CommRing R] (d : ℕ) (f : Fin (d + 1) → R) : R[X] :=
  ∑ j : Fin (d + 1), C (f j) * X ^ j.val

theorem symToPoly_def {R : Type*} [CommRing R] (d : ℕ) (f : Fin (d + 1) → R) :
    symToPoly d f = ∑ j : Fin (d + 1), C (f j) * X ^ j.val := by rfl

@[simp]
theorem symToPoly_zero {R : Type*} [CommRing R] (d : ℕ) :
    symToPoly d (0 : Fin (d + 1) → R) = 0 := by
  simp [symToPoly_def]

theorem coeff_symToPoly {R : Type*} [CommRing R] (d : ℕ) (f : Fin (d + 1) → R) (k : ℕ) :
    (symToPoly d f).coeff k = if h : k < d + 1 then f ⟨k, h⟩ else 0 := by
  simp only [symToPoly_def, finset_sum_coeff_eq, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hne
      have : k ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have : k ≠ j.val := by omega
    simp [this]

theorem natDegree_symToPoly_le {R : Type*} [CommRing R] (d : ℕ) (f : Fin (d + 1) → R) :
    (symToPoly d f).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  have hnot : ¬ k < d + 1 := by omega
  simp [coeff_symToPoly, hnot]

theorem symToPoly_injective {R : Type*} [CommRing R] (d : ℕ) :
    Function.Injective (symToPoly (R := R) d) := by
  intro f g h
  ext j
  have hc := congrArg (fun p : R[X] ↦ p.coeff j.val) h
  simpa [coeff_symToPoly, j.isLt] using hc

theorem symToPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ)
    (f : Fin (d + 1) → R) :
    (symToPoly d f).map φ = symToPoly d (fun j ↦ φ (f j)) := by
  simp [symToPoly_def, Polynomial.map_sum]

/-- Degree-`d` homogenization of `p` evaluated at `(P, Q)`. -/
def symHomogEval {R : Type*} [CommRing R] (d : ℕ) (P Q p : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * P ^ j * Q ^ (d - j)

theorem symHomogEval_def {R : Type*} [CommRing R] (d : ℕ) (P Q p : R[X]) :
    symHomogEval d P Q p = ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * P ^ j * Q ^ (d - j) := by
  rfl

theorem symHomogEval_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (d : ℕ)
    (P Q : R[X]) (g : ι → R[X]) :
    symHomogEval d P Q (∑ i ∈ s, g i) = ∑ i ∈ s, symHomogEval d P Q (g i) := by
  simp only [symHomogEval_def, finset_sum_coeff_eq, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem symHomogEval_C_mul_X_pow_mul {R : Type*} [CommRing R] {d₁ d₂ i : ℕ} (hi : i ≤ d₁)
    (P Q : R[X]) (a : R) {p₂ : R[X]} (hp₂ : p₂.natDegree ≤ d₂) :
    symHomogEval (d₁ + d₂) P Q (C a * X ^ i * p₂) =
      C a * P ^ i * Q ^ (d₁ - i) * symHomogEval d₂ P Q p₂ := by
  rw [symHomogEval_def, symHomogEval_def, Finset.mul_sum]
  have hsub : (Finset.range (d₂ + 1)).image (i + ·) ⊆ Finset.range (d₁ + d₂ + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hcoeff : (C a * X ^ i * p₂).coeff (i + j) = a * p₂.coeff j := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      simp
    rw [hcoeff, map_mul, pow_add, show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, pow_add]
    ring
  · intro k hk hnot
    rw [Finset.mem_range] at hk
    have hcoeff : (C a * X ^ i * p₂).coeff k = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      split_ifs with hki
      · have hgt : d₂ < k - i := by
          by_contra hle
          apply hnot
          exact Finset.mem_image.mpr ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp₂ hgt), mul_zero]
      · simp
    simp [hcoeff]

theorem symHomogEval_mul {R : Type*} [CommRing R] {d₁ d₂ : ℕ} (P Q : R[X]) {p₁ p₂ : R[X]}
    (h₁ : p₁.natDegree ≤ d₁) (h₂ : p₂.natDegree ≤ d₂) :
    symHomogEval (d₁ + d₂) P Q (p₁ * p₂) = symHomogEval d₁ P Q p₁ * symHomogEval d₂ P Q p₂ := by
  have hp₁ : p₁ = ∑ i ∈ Finset.range (d₁ + 1), C (p₁.coeff i) * X ^ i := by
    ext k
    simp only [finset_sum_coeff_eq, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < d₁ + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro i hi
        rw [Finset.mem_range] at hi
        simp [show k ≠ i by omega]
  conv_lhs => rw [hp₁, Finset.sum_mul]
  rw [symHomogEval_sum, symHomogEval_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact symHomogEval_C_mul_X_pow_mul (by omega) P Q (p₁.coeff i) h₂

theorem symHomogEval_prod {R : Type*} [CommRing R] {d : ℕ} (P Q : R[X])
    (g : Fin d → R[X]) (hg : ∀ r, (g r).natDegree ≤ 1) :
    symHomogEval d P Q (∏ r : Fin d, g r) = ∏ r : Fin d, symHomogEval 1 P Q (g r) := by
  induction d with
  | zero => simp [symHomogEval_def]
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hdeg1 : (∏ r : Fin d, g r.castSucc).natDegree ≤ d := by
      refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
      calc ∑ r : Fin d, (g r.castSucc).natDegree
          ≤ ∑ _r : Fin d, 1 := Finset.sum_le_sum fun r _ ↦ hg r.castSucc
        _ = d := by simp
    rw [symHomogEval_mul P Q hdeg1 (hg (Fin.last d)), ih (fun r ↦ g r.castSucc) (fun r ↦ hg _)]

/-- The `d`-th symmetric power matrix of a `2 × 2` matrix `B`. -/
def symMat {R : Type*} [CommRing R] (d : ℕ) (B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦
    ((C (B 0 0) * X + C (B 0 1)) ^ j.val * (C (B 1 0) * X + C (B 1 1)) ^ (d - j.val)).coeff i.val

theorem symMat_def {R : Type*} [CommRing R] (d : ℕ) (B : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin (d + 1)) :
    symMat d B i j =
      ((C (B 0 0) * X + C (B 0 1)) ^ j.val *
        (C (B 1 0) * X + C (B 1 1)) ^ (d - j.val)).coeff i.val := by
  rfl

private theorem natDegree_linear_pow_mul_le {R : Type*} [CommRing R] (a b c e : R)
    {d j : ℕ} (hj : j ≤ d) :
    ((C a * X + C b) ^ j * (C c * X + C e) ^ (d - j)).natDegree ≤ d := by
  have hlin : ∀ u v : R, (C u * X + C v).natDegree ≤ 1 := fun u v ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le u X).trans
      Polynomial.natDegree_X_le) (by simp))
  have h1 : ((C a * X + C b) ^ j).natDegree ≤ j :=
    (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left j (hlin a b))
  have h2 : ((C c * X + C e) ^ (d - j)).natDegree ≤ d - j :=
    (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (d - j) (hlin c e))
  exact (Polynomial.natDegree_mul_le).trans (by omega)

theorem symToPoly_symMat_mulVec {R : Type*} [CommRing R] (d : ℕ)
    (B : Matrix (Fin 2) (Fin 2) R) (f : Fin (d + 1) → R) :
    symToPoly d (symMat d B *ᵥ f) =
      symHomogEval d (C (B 0 0) * X + C (B 0 1)) (C (B 1 0) * X + C (B 1 1)) (symToPoly d f) := by
  ext k
  rw [coeff_symToPoly, symHomogEval_def, finset_sum_coeff_eq]
  have hrhs : ∑ j ∈ Finset.range (d + 1),
      (C ((symToPoly d f).coeff j) * (C (B 0 0) * X + C (B 0 1)) ^ j *
        (C (B 1 0) * X + C (B 1 1)) ^ (d - j)).coeff k =
      ∑ j : Fin (d + 1),
        f j * ((C (B 0 0) * X + C (B 0 1)) ^ j.val *
          (C (B 1 0) * X + C (B 1 1)) ^ (d - j.val)).coeff k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coeff_symToPoly, j.isLt, ↓reduceDIte, mul_assoc, coeff_C_mul]
  rw [hrhs]
  split_ifs with hk
  · simp only [mulVec, dotProduct, symMat_def]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hdeg := natDegree_linear_pow_mul_le (B 0 0) (B 0 1) (B 1 0) (B 1 1)
      (Nat.lt_succ_iff.mp j.isLt)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

@[simp]
theorem symMat_one {R : Type*} [CommRing R] (d : ℕ) :
    symMat d (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  simp only [symMat_def, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, C_1, one_mul,
    C_0, add_zero, zero_mul, zero_add, one_pow, mul_one, coeff_X_pow]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp [hij, hne]

theorem symMat_mul {R : Type*} [CommRing R] (d : ℕ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    symMat d (B₁ * B₂) = symMat d B₂ * symMat d B₁ := by
  suffices hvec : ∀ f : Fin (d + 1) → R,
      symMat d (B₁ * B₂) *ᵥ f = (symMat d B₂ * symMat d B₁) *ᵥ f by
    ext i j
    have := congrFun (hvec (Pi.single j 1)) i
    simpa [mulVec_single] using this
  intro f
  apply symToPoly_injective d
  rw [← mulVec_mulVec, symToPoly_symMat_mulVec, symToPoly_symMat_mulVec, symToPoly_symMat_mulVec]
  set P₁ : R[X] := C (B₁ 0 0) * X + C (B₁ 0 1)
  set Q₁ : R[X] := C (B₁ 1 0) * X + C (B₁ 1 1)
  set P₂ : R[X] := C (B₂ 0 0) * X + C (B₂ 0 1)
  set Q₂ : R[X] := C (B₂ 1 0) * X + C (B₂ 1 1)
  have hP₁ : symHomogEval 1 P₂ Q₂ P₁ = C ((B₁ * B₂) 0 0) * X + C ((B₁ * B₂) 0 1) := by
    simp only [P₁, P₂, Q₂, symHomogEval_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, mul_one]
    simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_C_succ,
      mul_zero, mul_one, zero_add, add_zero, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    ring
  have hQ₁ : symHomogEval 1 P₂ Q₂ Q₁ = C ((B₁ * B₂) 1 0) * X + C ((B₁ * B₂) 1 1) := by
    simp only [Q₁, P₂, Q₂, symHomogEval_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, mul_one]
    simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_C_succ,
      mul_zero, mul_one, zero_add, add_zero, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    ring
  have hlin1 : P₁.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  have hlin2 : Q₁.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  have hpow : ∀ (k : ℕ) (p : R[X]), p.natDegree ≤ 1 →
      symHomogEval k P₂ Q₂ (p ^ k) = (symHomogEval 1 P₂ Q₂ p) ^ k := by
    intro k p hp
    induction k with
    | zero => simp [symHomogEval_def]
    | succ k ihk =>
      rw [pow_succ, pow_succ, symHomogEval_mul P₂ Q₂
        ((Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left k hp)) hp, ihk]
  symm
  rw [show symHomogEval d P₁ Q₁ (symToPoly d f) =
      ∑ j ∈ Finset.range (d + 1), C ((symToPoly d f).coeff j) * P₁ ^ j * Q₁ ^ (d - j) from
    symHomogEval_def _ _ _ _, symHomogEval_sum, symHomogEval_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hdegj : (P₁ ^ j).natDegree ≤ j :=
    (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left j hlin1)
  have hdegdj : (Q₁ ^ (d - j)).natDegree ≤ d - j :=
    (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (d - j) hlin2)
  have hstep : symHomogEval d P₂ Q₂ (C ((symToPoly d f).coeff j) * P₁ ^ j * Q₁ ^ (d - j)) =
      C ((symToPoly d f).coeff j) * (symHomogEval 1 P₂ Q₂ P₁) ^ j *
        (symHomogEval 1 P₂ Q₂ Q₁) ^ (d - j) := by
    have hC : symHomogEval d P₂ Q₂
          (C ((symToPoly d f).coeff j) * (P₁ ^ j * Q₁ ^ (d - j))) =
        C ((symToPoly d f).coeff j) *
          symHomogEval d P₂ Q₂ (P₁ ^ j * Q₁ ^ (d - j)) := by
      simp only [symHomogEval_def, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]
    have hd_eq : j + (d - j) = d := by omega
    have hm := symHomogEval_mul P₂ Q₂ hdegj hdegdj
    rw [hd_eq] at hm
    rw [mul_assoc, hC, hm, hpow j P₁ hlin1, hpow (d - j) Q₁ hlin2]
    ring
  rw [hstep, hP₁, hQ₁]

theorem map_symMat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ)
    (B : Matrix (Fin 2) (Fin 2) R) :
    (symMat d B).map φ = symMat d (B.map φ) := by
  ext i j
  simp only [Matrix.map_apply, symMat_def, ← Polynomial.coeff_map,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]

theorem sum_fin_id_eq (d : ℕ) : ∑ i : Fin (d + 1), i.val = d * (d + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id, mul_comm]
  simp

theorem sum_fin_sub_eq (d : ℕ) : ∑ i : Fin (d + 1), (d - i.val) = d * (d + 1) / 2 := by
  have hadd : ∑ i : Fin (d + 1), i.val + ∑ i : Fin (d + 1), (d - i.val) = d * (d + 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin (d + 1), (i.val + (d - i.val))
        = ∑ _i : Fin (d + 1), d := Finset.sum_congr rfl fun i _ ↦ by omega
      _ = (d + 1) * d := by simp
      _ = d * (d + 1) := mul_comm _ _
  have h1 := sum_fin_id_eq d
  have heven : 2 ∣ d * (d + 1) := Nat.even_mul_succ_self d |>.two_dvd
  omega

private theorem det_symMat_diagonal {F : Type*} [Field F] (d : ℕ) (a b : F) :
    (symMat d (Matrix.of ![![a, 0], ![0, b]])).det = (a * b) ^ (d * (d + 1) / 2) := by
  have hdiag : symMat d (Matrix.of ![![a, 0], ![0, b]]) =
      Matrix.diagonal (fun i : Fin (d + 1) ↦ a ^ i.val * b ^ (d - i.val)) := by
    ext i j
    simp only [symMat_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      C_0, add_zero, zero_mul, zero_add, Matrix.diagonal_apply]
    rw [mul_pow, ← C_pow, ← C_pow, mul_right_comm, ← map_mul, coeff_C_mul, coeff_X_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, sum_fin_id_eq, sum_fin_sub_eq, ← mul_pow]

private theorem det_symMat_upper {F : Type*} [Field F] (d : ℕ) (t : F) :
    (symMat d (Matrix.of ![![1, t], ![0, 1]])).det = 1 := by
  have htri : (symMat d (Matrix.of ![![1, t], ![0, 1]])).BlockTriangular (fun i ↦ i) := by
    intro i j hij
    simp only [symMat_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      C_1, one_mul, C_0, zero_mul, zero_add, one_pow, mul_one]
    have hdeg : ((X + C t) ^ j.val).natDegree ≤ j.val := by simp
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hij)
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [symMat_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    C_1, one_mul, C_0, zero_mul, zero_add, one_pow, mul_one]
  have hmon : ((X + C t) ^ i.val).Monic := (Polynomial.monic_X_add_C t).pow i.val
  have hdeg : ((X + C t) ^ i.val).natDegree = i.val := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  simpa [Polynomial.leadingCoeff, hdeg] using hmon.leadingCoeff

private theorem det_symMat_lower {F : Type*} [Field F] (d : ℕ) (t : F) :
    (symMat d (Matrix.of ![![1, 0], ![t, 1]])).det = 1 := by
  have htri : (symMat d (Matrix.of ![![1, 0], ![t, 1]]))ᵀ.BlockTriangular (fun i ↦ i) := by
    intro i j hij
    have hlt : j.val < i.val := hij
    simp only [Matrix.transpose_apply, symMat_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, C_1, one_mul, C_0, add_zero]
    rw [Polynomial.coeff_X_pow_mul']
    simp [show ¬ i.val ≤ j.val by omega]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, symMat_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, C_1, one_mul, C_0, add_zero]
  rw [Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero]

private theorem det_symMat_swap {F : Type*} [Field F] (d : ℕ) :
    (symMat d (Matrix.of ![![0, 1], ![1, 0]])).det = (-1 : F) ^ (d * (d + 1) / 2) := by
  have hperm : symMat d (Matrix.of ![![0, 1], ![1, 0]]) =
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F).submatrix id Fin.revPerm := by
    ext i j
    simp only [symMat_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      C_0, zero_mul, zero_add, C_1, one_mul, add_zero, one_pow,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.revPerm_apply, coeff_X_pow]
    have heq : i.val = d - j.val ↔ i = j.rev := by
      constructor
      · intro h; ext; simp [Fin.val_rev, h]
      · intro h; rw [h]; simp [Fin.val_rev]
    simp [heq]
  rw [hperm, Matrix.det_permute', Matrix.det_one, mul_one]
  have hdet_v : (Matrix.vandermonde (fun i : Fin (d + 1) ↦ (i.val : ℚ))).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hlt : i < j := Finset.mem_Ioi.mp hj
    have hlt' : i.val < j.val := hlt
    exact sub_ne_zero.mpr (by exact_mod_cast hlt'.ne')
  have hperm_v : ((Matrix.vandermonde (fun i : Fin (d + 1) ↦ (i.val : ℚ))).submatrix
        Fin.revPerm id).det =
      ((Equiv.Perm.sign (Fin.revPerm (n := d + 1)) : ℤ) : ℚ) *
        (Matrix.vandermonde (fun i : Fin (d + 1) ↦ (i.val : ℚ))).det :=
    Matrix.det_permute Fin.revPerm _
  have hsub_v : (Matrix.vandermonde (fun i : Fin (d + 1) ↦ (i.val : ℚ))).submatrix
        Fin.revPerm id =
      Matrix.vandermonde (fun i : Fin (d + 1) ↦ ((Fin.revPerm i : ℕ) : ℚ)) := by
    ext i j; simp [Matrix.vandermonde]
  rw [hsub_v, Matrix.det_vandermonde, Matrix.det_vandermonde] at hperm_v
  have hratio : ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i,
        (((Fin.revPerm j : ℕ) : ℚ) - ((Fin.revPerm i : ℕ) : ℚ)) =
      (-1 : ℚ) ^ (d * (d + 1) / 2) *
        ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, ((j.val : ℚ) - (i.val : ℚ)) := by
    have hterm : ∀ i : Fin (d + 1), ∀ j ∈ Finset.Ioi i,
        (((Fin.revPerm j : ℕ) : ℚ) - ((Fin.revPerm i : ℕ) : ℚ)) =
          (-1 : ℚ) * ((j.val : ℚ) - (i.val : ℚ)) := by
      intro i j _
      simp only [Fin.revPerm_apply, Fin.val_rev, Nat.add_sub_add_right]
      have h1 : ((d - j.val : ℕ) : ℚ) = (d : ℚ) - (j.val : ℚ) :=
          Nat.cast_sub (Nat.lt_succ_iff.mp j.isLt)
      have h2 : ((d - i.val : ℕ) : ℚ) = (d : ℚ) - (i.val : ℚ) :=
          Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)
      linarith
    calc ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i,
            (((Fin.revPerm j : ℕ) : ℚ) - ((Fin.revPerm i : ℕ) : ℚ))
        = ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, ((-1 : ℚ) * ((j.val : ℚ) - (i.val : ℚ))) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ hterm i j hj
      _ = (∏ i : Fin (d + 1), (-1 : ℚ) ^ (Finset.Ioi i).card) *
            ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, ((j.val : ℚ) - (i.val : ℚ)) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (-1 : ℚ) ^ (d * (d + 1) / 2) *
            ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, ((j.val : ℚ) - (i.val : ℚ)) := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 2
          have hci : ∀ i : Fin (d + 1), (Finset.Ioi i).card = d - i.val := fun i ↦ by
            rw [Fin.card_Ioi]; omega
          simp_rw [hci]
          exact sum_fin_sub_eq d
  rw [hratio] at hperm_v
  have hq : ((Equiv.Perm.sign (Fin.revPerm (n := d + 1)) : ℤ) : ℚ) =
      (-1 : ℚ) ^ (d * (d + 1) / 2) :=
    mul_right_cancel₀ (by simpa [Matrix.det_vandermonde] using hdet_v) hperm_v.symm
  have hint : (Equiv.Perm.sign (Fin.revPerm (n := d + 1)) : ℤ) = (-1 : ℤ) ^ (d * (d + 1) / 2) := by
    exact_mod_cast hq
  rw [hint]
  push_cast
  rfl

theorem det_symMat {F : Type*} [Field F] (d : ℕ) (B : Matrix (Fin 2) (Fin 2) F)
    (hB : B.det ≠ 0) :
    (symMat d B).det = B.det ^ (d * (d + 1) / 2) := by
  have hcase : ∀ M : Matrix (Fin 2) (Fin 2) F, M 0 0 ≠ 0 → M.det ≠ 0 →
      (symMat d M).det = M.det ^ (d * (d + 1) / 2) := by
    intro M h00 _
    let L₀ : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, 0], ![M 1 0 / M 0 0, 1]]
    let D₀ : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![M 0 0, 0], ![0, M.det / M 0 0]]
    let U₀ : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, M 0 1 / M 0 0], ![0, 1]]
    have hfac : M = L₀ * D₀ * U₀ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L₀, D₀, U₀, Matrix.mul_apply, Matrix.det_fin_two]
      · field_simp [h00]
      · field_simp [h00]
      · field_simp [h00]; ring
    rw [hfac, symMat_mul, symMat_mul, Matrix.det_mul, Matrix.det_mul, det_symMat_upper,
      det_symMat_lower, det_symMat_diagonal, one_mul, mul_one, mul_div_cancel₀ _ h00, ← hfac]
  by_cases h00 : B 0 0 ≠ 0
  · exact hcase B h00 hB
  · push Not at h00
    let S : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![0, 1], ![1, 0]]
    have hSdet : S.det = -1 := by simp [S, Matrix.det_fin_two]
    have hSB00 : (S * B) 0 0 ≠ 0 := by
      have hB10 : B 1 0 ≠ 0 := by
        intro h10; apply hB; simp [Matrix.det_fin_two, h00, h10]
      simpa [S, Matrix.mul_apply] using hB10
    have hSBdet : (S * B).det ≠ 0 := by rw [Matrix.det_mul, hSdet]; simpa using hB
    have h1 := hcase (S * B) hSB00 hSBdet
    rw [symMat_mul, Matrix.det_mul, det_symMat_swap, Matrix.det_mul, hSdet, mul_pow] at h1
    have hneg_ne : (-1 : F) ^ (d * (d + 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_right_cancel₀ hneg_ne (h1.trans (mul_comm _ _))

/-- The `2 × 2` adjugate matrix `[[M 1 1, -M 0 1], [-M 1 0, M 0 0]]`. -/
def symAdj2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]]

theorem symAdj2_def {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    symAdj2 M = Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]] := by rfl

theorem det_symAdj2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (symAdj2 M).det = M.det := by
  simp [symAdj2_def, Matrix.det_fin_two]; ring

theorem self_mul_symAdj2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * symAdj2 M = M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symAdj2_def, Matrix.mul_apply, Matrix.det_fin_two] <;> ring

theorem map_symAdj2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (symAdj2 M).map φ = symAdj2 (M.map φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symAdj2_def]

/-- The `d`-th symmetric power of the `2 × 2` adjugate matrix. -/
def symAdj {R : Type*} [CommRing R] (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  symMat d (symAdj2 M)

theorem symAdj_def {R : Type*} [CommRing R] (d : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    symAdj d M = symMat d (symAdj2 M) := by rfl

theorem det_symAdj {F : Type*} [Field F] (d : ℕ) (M : Matrix (Fin 2) (Fin 2) F)
    (hM : M.det ≠ 0) :
    (symAdj d M).det = M.det ^ (d * (d + 1) / 2) := by
  rw [symAdj_def, det_symMat d (symAdj2 M) (by rwa [det_symAdj2]), det_symAdj2]

theorem map_symAdj {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (symAdj d M).map φ = symAdj d (M.map φ) := by
  rw [symAdj_def, map_symMat, map_symAdj2, symAdj_def]

theorem symAdj_inv {F : Type*} [Field F] (d : ℕ) (M : Matrix (Fin 2) (Fin 2) F)
    (hM : M.det ≠ 0) :
    (symAdj d M)⁻¹ = symMat d (M.det⁻¹ • M) := by
  have hmul : symAdj d M * symMat d (M.det⁻¹ • M) = 1 := by
    rw [symAdj_def, ← symMat_mul]
    have hprod : (M.det⁻¹ • M) * symAdj2 M = 1 := by
      rw [Matrix.smul_mul, self_mul_symAdj2, smul_smul, inv_mul_cancel₀ hM, one_smul]
    rw [hprod, symMat_one]
  exact Matrix.inv_eq_right_inv hmul

theorem nonarch_symMat_le_one {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (d : ℕ) (B : Matrix (Fin 2) (Fin 2) K)
    (hB : ∀ a b, v (B a b) ≤ 1) (i j : Fin (d + 1)) :
    v (symMat d B i j) ≤ 1 := by
  have hna : IsNonarchimedean v.val := fun a b ↦ v.add_le a b
  have hlin : ∀ u w : K, v u ≤ 1 → v w ≤ 1 →
      (C u * X + C w).gaussNorm v.val 1 ≤ 1 := by
    intro u w hu hw
    by_cases h0 : C u * X + C w = 0
    · simp [h0]
    · obtain ⟨k, hk⟩ := (C u * X + C w).exists_eq_gaussNorm v.val 1
      rw [hk, one_pow, mul_one]
      rcases k with _ | _ | k
      · simp only [coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_add]
        exact hw
      · change v ((C u * X + C w).coeff 1) ≤ 1
        simp only [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero]
        exact hu
      · simp
  have hpow_le : ∀ (p : K[X]) (m : ℕ), p.gaussNorm v.val 1 ≤ 1 →
      (p ^ m).gaussNorm v.val 1 ≤ 1 := by
    intro p m hp
    induction m with
    | zero =>
      rw [pow_zero, show (1 : K[X]) = C 1 by simp, Polynomial.gaussNorm_C]
      simp
    | succ m ihm =>
      rw [pow_succ, Polynomial.gaussNorm_mul hna zero_lt_one]
      exact (mul_le_mul ihm hp (Polynomial.gaussNorm_nonneg v.val p zero_le_one)
        zero_le_one).trans_eq (one_mul 1)
  have hp : ((C (B 0 0) * X + C (B 0 1)) ^ j.val *
      (C (B 1 0) * X + C (B 1 1)) ^ (d - j.val)).gaussNorm v.val 1 ≤ 1 := by
    rw [Polynomial.gaussNorm_mul hna zero_lt_one]
    exact (mul_le_mul
      (hpow_le _ j.val (hlin _ _ (hB 0 0) (hB 0 1)))
      (hpow_le _ (d - j.val) (hlin _ _ (hB 1 0) (hB 1 1)))
      (Polynomial.gaussNorm_nonneg v.val ((C (B 1 0) * X + C (B 1 1)) ^ (d - j.val)) zero_le_one)
      zero_le_one).trans_eq (one_mul 1)
  have hle := Polynomial.le_gaussNorm v.val
    ((C (B 0 0) * X + C (B 0 1)) ^ j.val * (C (B 1 0) * X + C (B 1 1)) ^ (d - j.val))
    zero_le_one i.val
  rw [one_pow, mul_one] at hle
  exact hle.trans hp

/-- The `(d + 1)`-dimensional local linear-form family induced by `symAdj d`. -/
def symAdjForms {K : Type*} [Field K] (d : ℕ)
    (L : Place K → Fin 2 → Fin 2 → K) :
    Place K → Fin (d + 1) → Fin (d + 1) → K :=
  fun v i j ↦ symAdj d (Matrix.of (L v)) i j

theorem symAdjForms_def {K : Type*} [Field K] (d : ℕ)
    (L : Place K → Fin 2 → Fin 2 → K) (v : Place K) (i j : Fin (d + 1)) :
    symAdjForms d L v i j = symAdj d (Matrix.of (L v)) i j := by rfl

/-- The `(d + 1)`-dimensional weight family induced by the `d`-th symmetric power. -/
def symWeights {K : Type*} [Field K] (d : ℕ)
    (c : Place K → Fin 2 → ℝ) :
    Place K → Fin (d + 1) → ℝ :=
  fun v i ↦ ((d - i.val : ℕ) : ℝ) * c v 0 + (i.val : ℝ) * c v 1

theorem symWeights_def {K : Type*} [Field K] (d : ℕ)
    (c : Place K → Fin 2 → ℝ) (v : Place K) (i : Fin (d + 1)) :
    symWeights d c v i = ((d - i.val : ℕ) : ℝ) * c v 0 + (i.val : ℝ) * c v 1 := by rfl

theorem linearIndependent_symAdjForms {K : Type*} [Field K] [NumberField K] (d : ℕ)
    {L : Place K → Fin 2 → Fin 2 → K} (hL : ∀ v, LinearIndependent K (L v)) :
    ∀ v, LinearIndependent K (symAdjForms d L v) := by
  intro v
  have hMv : (Matrix.of (L v)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L v))).mp (hL v))).ne_zero
  have hmat : Matrix.of (symAdjForms d L v) = symAdj d (Matrix.of (L v)) := rfl
  have hunit : IsUnit (Matrix.of (symAdjForms d L v)) := by
    rw [Matrix.isUnit_iff_isUnit_det, hmat, det_symAdj d _ hMv]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hMv)
  exact (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (symAdjForms d L v))).mpr hunit

theorem finite_range_symAdjForms {K : Type*} [Field K] (d : ℕ)
    {L : Place K → Fin 2 → Fin 2 → K} (hLfin : (Set.range L).Finite) :
    (Set.range (symAdjForms d L)).Finite := by
  refine (hLfin.image (fun A : Fin 2 → Fin 2 → K ↦ fun i j ↦ symAdj d (Matrix.of A) i j)).subset ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨L v, ⟨v, rfl⟩, rfl⟩

theorem hasFiniteSupport_symWeights {K : Type*} [Field K] (d : ℕ)
    {c : Place K → Fin 2 → ℝ} (hc : HasFiniteSupport c) :
    HasFiniteSupport (symWeights d c) := by
  refine hc.subset fun v hv hcv ↦ hv ?_
  ext i
  simp [symWeights_def, hcv]

theorem pullbackForms_symAdjForms {K E : Type*} [Field K]
    [Field E] [Algebra K E] (d : ℕ) (L : Place K → Fin 2 → Fin 2 → K) :
    pullbackForms K E (symAdjForms d L) = symAdjForms d (pullbackForms K E L) := by
  ext u i j
  have h := congrFun (congrFun (map_symAdj (algebraMap K E) d
    (Matrix.of (L (placeComap K E u)))) i) j
  have hmat : (Matrix.of (L (placeComap K E u))).map (algebraMap K E) =
      Matrix.of (pullbackForms K E L u) := by
    ext a b
    simp [pullbackForms_def]
  rw [hmat] at h
  simpa [pullbackForms_def, symAdjForms_def] using h

theorem pullbackWeights_symWeights {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (d : ℕ) (c : Place K → Fin 2 → ℝ) :
    pullbackWeights K E (symWeights d c) = symWeights d (pullbackWeights K E c) := by
  ext u i
  simp only [pullbackWeights_def, symWeights_def]
  ring

theorem twistedDelta_symAdj {K : Type*} [Field K] [NumberField K] (d : ℕ)
    {L : Place K → Fin 2 → Fin 2 → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin 2 → ℝ}
    {Q : ℝ} (hQ : 0 < Q) :
    twistedDelta (symAdjForms d L) (symWeights d c) Q =
      twistedDelta L c Q ^ (d * (d + 1) / 2) := by
  have hunit : ∀ v, IsUnit (Matrix.of (L v)) := fun v ↦
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L v))).mp (hL v)
  have hLfin_mat : (Set.range fun v ↦ Matrix.of (L v)).Finite :=
    (hLfin.image Matrix.of).subset fun _ ⟨v, hv⟩ ↦ ⟨L v, ⟨v, rfl⟩, hv⟩
  have hfin_det : HasFiniteMulSupport (fun v : Place K ↦ normAbs v (Matrix.of (L v)).det) :=
    hasFiniteMulSupport_normAbs_det hunit hLfin_mat
  have hdelta : deltaL (fun v ↦ Matrix.of (symAdjForms d L v)) =
      deltaL (fun v ↦ Matrix.of (L v)) ^ (d * (d + 1) / 2) := by
    rw [deltaL_def, deltaL_def, finprod_pow hfin_det]
    refine finprod_congr fun v ↦ ?_
    have hmat : Matrix.of (symAdjForms d L v) = symAdj d (Matrix.of (L v)) := rfl
    have hdet_ne : (Matrix.of (L v)).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (hunit v)).ne_zero
    rw [hmat, det_symAdj d _ hdet_ne, map_pow]
  have hsum_coeff : ∀ v : Place K,
      ∑ i : Fin (d + 1), symWeights d c v i =
        ((d * (d + 1) / 2 : ℕ) : ℝ) * ∑ j : Fin 2, c v j := by
    intro v
    have hsum1 : ∑ i : Fin (d + 1), (i.val : ℝ) = ((d * (d + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast sum_fin_id_eq d
    have hsum2 : ∑ i : Fin (d + 1), ((d - i.val : ℕ) : ℝ) = ((d * (d + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast sum_fin_sub_eq d
    simp only [symWeights_def, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, hsum2,
      Fin.sum_univ_two]
    ring
  rw [twistedDelta_def, twistedDelta_def, hdelta, mul_pow, ← Real.rpow_natCast (Q ^ _),
    ← Real.rpow_mul hQ.le]
  congr 2
  simp_rw [hsum_coeff]
  rw [← mul_finsum]
  ring

end SymmetricPower

end TauCeti
