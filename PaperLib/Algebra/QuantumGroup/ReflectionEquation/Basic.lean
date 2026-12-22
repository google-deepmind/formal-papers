/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basic

/-!
# Drinfeld Hecke $R$-Matrices and Reflection Equation Algebras

This module develops Drinfeld's Hecke $R$-matrix
$$R = \sum_{i < j} (q - q^{-1}) E_{ii} \otimes E_{jj} +
  \sum_{i, j} q^{\delta_{ij}} E_{ij} \otimes E_{ji},$$
the quadratic Reflection Equation $R L_1 R L_1 = L_1 R L_1 R$ for $n \times n$ matrices over an
associative algebra, RTT conjugation covariance $L = T K T^{-1}$, and the universal Reflection
Equation Algebra $\mathcal{A}(R, n)$ as a quotient of the free associative algebra.

## Main declarations

* `ReflectionEquation.drinfeldRMatrix`, `ReflectionEquation.drinfeldRMatrixInv`:
  Drinfeld's Hecke $R$-matrix and its inverse in $\mathrm{End}(V^{\otimes 2})$ over any commutative
  ring $R_0$ and unit $q \in R_0^\times$.
* `ReflectionEquation.drinfeldRMatrix_mul_inv`, `ReflectionEquation.drinfeldRMatrixInv_mul`,
  `ReflectionEquation.drinfeldRMatrix_sq`, `ReflectionEquation.drinfeldRMatrix_braid`:
  invertibility, Hecke quadratic relation $R^2 = (q - q^{-1}) R + I$, and quantum Yang–Baxter
  braid relation $R_{12} R_{23} R_{12} = R_{23} R_{12} R_{23}$.
* `ReflectionEquation.embedRMatrix`, `Matrix.legOne`, `Matrix.legTwo`,
  `Matrix.IsReflectionMatrix`, `Matrix.isReflectionMatrix_iff`, `Matrix.IsReflectionMatrix.map`,
  `Matrix.IsRTTMatrix`, `Matrix.isReflectionMatrix_conj_of_rtt`:
  tensor-leg embeddings $L_1 = L \otimes I$ and $L_2 = I \otimes L$, reflection matrix predicate,
  entrywise characterization, algebra-homomorphism pushforward, and RTT conjugation covariance
  $L = T K T^{-1}$.
* `ReflectionEquation.REAlgebra`, `ReflectionEquation.REAlgebra.gen`,
  `ReflectionEquation.REAlgebra.genMatrix`,
  `ReflectionEquation.REAlgebra.isReflectionMatrix_genMatrix`,
  `ReflectionEquation.REAlgebra.lift`, `ReflectionEquation.REAlgebra.algHom_ext`,
  `ReflectionEquation.REAlgebra.mem_center_of_commute_gen`:
  universal Reflection Equation Algebra, universal mapping property, and generator criterion for
  central elements.

## References

* Dmitry V. Talalaev, *RE-algebras, quasi-determinants and the full Toda system*,
  arXiv:2406.07434 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

private theorem sum_ite_const_zero {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : Prop) [Decidable P] (f : α → M) :
    (∑ x : α, if P then f x else 0) = if P then ∑ x : α, f x else 0 := by
  by_cases h : P <;> simp [h]

namespace ReflectionEquation

private def ind {R₀ : Type*} [CommRing R₀] (P : Prop) [Decidable P] : R₀ := if P then 1 else 0

private theorem ite_eq_mul_ind {R₀ : Type*} [CommRing R₀] (P : Prop) [Decidable P] (a : R₀) :
    (if P then a else 0) = a * ind P := by
  by_cases h : P <;> simp [ind, h]

private theorem ind_and {R₀ : Type*} [CommRing R₀]
    (P Q : Prop) [Decidable P] [Decidable Q] :
    (ind (P ∧ Q) : R₀) = ind P * ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

private theorem diag_q_ind {R₀ : Type*} [CommRing R₀] (q : R₀) (P : Prop) [Decidable P] :
    (if P then q else (1 : R₀)) = (q - 1) * ind P + 1 := by
  by_cases h : P <;> simp [ind, h]

private theorem ind_symm {R₀ : Type*} [CommRing R₀] {α : Type*} [DecidableEq α] (x y : α) :
    (ind (x = y) : R₀) = ind (y = x) := by
  simp only [ind, eq_comm]

private def drinfeldB3 {R₀ : Type*} [CommRing R₀] {n : ℕ} (j₁ j₂ j₃ x y z : Fin n) : R₀ :=
  if x = j₁ ∧ y = j₂ ∧ z = j₃ then 1 else 0

section RMatrix

variable {R₀ : Type*} [CommRing R₀]

/-- Drinfeld's Hecke `R`-matrix on `Fin n × Fin n` over a commutative ring `R₀` at a unit
`q : R₀ˣ`: `(q - q⁻¹) δ_{i₁, j₁} δ_{i₂, j₂} [i₁ < i₂] + q^{δ_{i₁, i₂}} δ_{i₁, j₂} δ_{i₂, j₁}`. -/
def drinfeldRMatrix (q : R₀ˣ) (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) R₀ :=
  Matrix.of fun p r ↦
    (if p.1 = r.1 ∧ p.2 = r.2 ∧ p.1 < p.2 then (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) else 0) +
      (if p.1 = r.2 ∧ p.2 = r.1 then if p.1 = p.2 then (q : R₀) else 1 else 0)

/-- Definitional expansion of `ReflectionEquation.drinfeldRMatrix`. -/
theorem drinfeldRMatrix_def (q : R₀ˣ) (n : ℕ) :
    drinfeldRMatrix q n = Matrix.of fun p r ↦
      (if p.1 = r.1 ∧ p.2 = r.2 ∧ p.1 < p.2 then (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) else 0) +
        (if p.1 = r.2 ∧ p.2 = r.1 then if p.1 = p.2 then (q : R₀) else 1 else 0) :=
  rfl

@[simp, grind =]
theorem drinfeldRMatrix_apply (q : R₀ˣ) (n : ℕ) (i₁ i₂ j₁ j₂ : Fin n) :
    drinfeldRMatrix q n (i₁, i₂) (j₁, j₂) =
      (if i₁ = j₁ ∧ i₂ = j₂ ∧ i₁ < i₂ then (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) else 0) +
        (if i₁ = j₂ ∧ i₂ = j₁ then if i₁ = i₂ then (q : R₀) else 1 else 0) :=
  rfl

/-- Inverse `R⁻¹ = R - (q - q⁻¹) I` of Drinfeld's Hecke `R`-matrix. -/
def drinfeldRMatrixInv (q : R₀ˣ) (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) R₀ :=
  drinfeldRMatrix q n - (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • (1 : Matrix (Fin n × Fin n) _ R₀))

/-- Definitional expansion of `ReflectionEquation.drinfeldRMatrixInv`. -/
theorem drinfeldRMatrixInv_def (q : R₀ˣ) (n : ℕ) :
    drinfeldRMatrixInv q n =
      drinfeldRMatrix q n -
        (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • (1 : Matrix (Fin n × Fin n) _ R₀)) :=
  rfl

@[simp, grind =]
theorem drinfeldRMatrixInv_apply (q : R₀ˣ) (n : ℕ) (i₁ i₂ j₁ j₂ : Fin n) :
    drinfeldRMatrixInv q n (i₁, i₂) (j₁, j₂) =
      (if i₁ = j₁ ∧ i₂ = j₂ ∧ j₁ < j₂ then 0 else
        if i₁ = j₁ ∧ i₂ = j₂ then -((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) else 0) +
        (if i₁ = j₂ ∧ i₂ = j₁ then if i₁ = i₂ then (q : R₀) else 1 else 0) := by
  rw [drinfeldRMatrixInv_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    drinfeldRMatrix_apply]
  rcases eq_or_ne i₁ j₁ with rfl | h1 <;> rcases eq_or_ne i₂ j₂ with rfl | h2
  · by_cases hlt : i₁ < i₂
    · simp [hlt]
    · simp [hlt]; ring
  · simp [h2, Prod.ext_iff]
  · simp [h1, Prod.ext_iff]
  · simp [h1, h2, Prod.ext_iff]

private theorem sum_drinfeldRMatrix_left {A : Type*} [Ring A] [Algebra R₀ A] (q : R₀ˣ) (n : ℕ)
    (i₁ i₂ : Fin n) (f : Fin n → Fin n → A) :
    (∑ k₁ : Fin n, ∑ k₂ : Fin n,
        algebraMap R₀ A (drinfeldRMatrix q n (i₁, i₂) (k₁, k₂)) * f k₁ k₂) =
      (if i₁ < i₂ then algebraMap R₀ A ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * f i₁ i₂ else 0) +
        algebraMap R₀ A (if i₁ = i₂ then (q : R₀) else 1) * f i₂ i₁ := by
  have h1 : (∑ k₁ : Fin n, ∑ k₂ : Fin n,
      algebraMap R₀ A
        (if i₁ = k₁ ∧ i₂ = k₂ ∧ i₁ < i₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) else 0) * f k₁ k₂) =
      if i₁ < i₂ then algebraMap R₀ A ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * f i₁ i₂ else 0 := by
    rw [Finset.sum_eq_single i₁
      (fun k₁ _ hk₁ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by simp [hk₁.symm]) (by simp),
      Finset.sum_eq_single i₂ (fun k₂ _ hk₂ ↦ by simp [hk₂.symm]) (by simp)]
    by_cases hlt : i₁ < i₂ <;> simp [hlt]
  have h2 : (∑ k₁ : Fin n, ∑ k₂ : Fin n,
      algebraMap R₀ A
        (if i₁ = k₂ ∧ i₂ = k₁ then if i₁ = i₂ then (q : R₀) else 1 else 0) * f k₁ k₂) =
      algebraMap R₀ A (if i₁ = i₂ then (q : R₀) else 1) * f i₂ i₁ := by
    rw [Finset.sum_eq_single i₂
      (fun k₁ _ hk₁ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by simp [hk₁.symm]) (by simp),
      Finset.sum_eq_single i₁ (fun k₂ _ hk₂ ↦ by simp [hk₂.symm]) (by simp)]
    simp
  simp_rw [drinfeldRMatrix_apply, map_add, add_mul, Finset.sum_add_distrib, h1, h2]

private theorem sum_drinfeldRMatrix_col {A : Type*} [Ring A] [Algebra R₀ A] (q : R₀ˣ) (n : ℕ)
    (i₁ i₂ y : Fin n) (g : Fin n → A) :
    (∑ k : Fin n, algebraMap R₀ A (drinfeldRMatrix q n (i₁, i₂) (k, y)) * g k) =
      (if i₂ = y ∧ i₁ < i₂ then algebraMap R₀ A ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * g i₁ else 0) +
        (if i₁ = y then algebraMap R₀ A (if i₁ = i₂ then (q : R₀) else 1) * g i₂ else 0) := by
  have h1 : (∑ k : Fin n,
      algebraMap R₀ A
        (if i₁ = k ∧ i₂ = y ∧ i₁ < i₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) else 0) * g k) =
      if i₂ = y ∧ i₁ < i₂ then algebraMap R₀ A ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * g i₁ else 0 := by
    rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases h1 : i₂ = y
    · subst h1; by_cases h2 : i₁ < i₂ <;> simp [h2]
    · simp [h1]
  have h2 : (∑ k : Fin n,
      algebraMap R₀ A
        (if i₁ = y ∧ i₂ = k then if i₁ = i₂ then (q : R₀) else 1 else 0) * g k) =
      if i₁ = y then algebraMap R₀ A (if i₁ = i₂ then (q : R₀) else 1) * g i₂ else 0 := by
    rw [Finset.sum_eq_single i₂ (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases h : i₁ = y <;> simp [h]
  simp_rw [drinfeldRMatrix_apply, map_add, add_mul, Finset.sum_add_distrib, h1, h2]

private theorem sum_drinfeldRMatrix_row {A : Type*} [Ring A] [Algebra R₀ A] (q : R₀ˣ) (n : ℕ)
    (i₁ i₂ x : Fin n) (g : Fin n → A) :
    (∑ k : Fin n, algebraMap R₀ A (drinfeldRMatrix q n (i₁, i₂) (x, k)) * g k) =
      (if i₁ = x ∧ i₁ < i₂ then algebraMap R₀ A ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * g i₂ else 0) +
        (if i₂ = x then algebraMap R₀ A (if i₁ = i₂ then (q : R₀) else 1) * g i₁ else 0) := by
  have h1 : (∑ k : Fin n,
      algebraMap R₀ A
        (if i₁ = x ∧ i₂ = k ∧ i₁ < i₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) else 0) * g k) =
      if i₁ = x ∧ i₁ < i₂ then algebraMap R₀ A ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * g i₂ else 0 := by
    rw [Finset.sum_eq_single i₂ (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases h1 : i₁ = x
    · subst h1; by_cases h2 : i₁ < i₂ <;> simp [h2]
    · simp [h1]
  have h2 : (∑ k : Fin n,
      algebraMap R₀ A
        (if i₁ = k ∧ i₂ = x then if i₁ = i₂ then (q : R₀) else 1 else 0) * g k) =
      if i₂ = x then algebraMap R₀ A (if i₁ = i₂ then (q : R₀) else 1) * g i₁ else 0 := by
    rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases h : i₂ = x <;> simp [h]
  simp_rw [drinfeldRMatrix_apply, map_add, add_mul, Finset.sum_add_distrib, h1, h2]

/-- The Hecke quadratic identity `R * R = (q - q⁻¹) • R + 1` for Drinfeld's `R`-matrix. -/
theorem drinfeldRMatrix_sq (q : R₀ˣ) (n : ℕ) :
    drinfeldRMatrix q n * drinfeldRMatrix q n =
      ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • drinfeldRMatrix q n + 1 := by
  ext p r
  rcases p with ⟨i₁, i₂⟩
  rcases r with ⟨j₁, j₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine (sum_drinfeldRMatrix_left (A := R₀) q n i₁ i₂
    (fun k₁ k₂ ↦ drinfeldRMatrix q n (k₁, k₂) (j₁, j₂))).trans ?_
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, drinfeldRMatrix_apply]
  have hqq : (q : R₀) * (q : R₀) = ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * (q : R₀) + 1 := by
    rw [sub_mul, Units.inv_mul]; ring
  rcases lt_trichotomy i₁ i₂ with hij | rfl | hij
  · have hij_ne : i₁ ≠ i₂ := ne_of_lt hij
    have hij_not : ¬(i₂ < i₁) := not_lt.mpr (le_of_lt hij)
    simp only [hij, hij_ne, hij_not, ↓reduceIte, drinfeldRMatrix_apply]
    rcases eq_or_ne i₁ j₁ with rfl | h1 <;> rcases eq_or_ne i₂ j₂ with rfl | h2
    · simp [hij_ne, hij_ne.symm]
    · simp [h2, Prod.ext_iff]
    · simp [h1, Prod.ext_iff]
    · simp [h1, h2, Prod.ext_iff]
  · simp only [lt_irrefl, ↓reduceIte, drinfeldRMatrix_apply]
    rcases eq_or_ne i₁ j₁ with rfl | h1 <;> rcases eq_or_ne i₁ j₂ with rfl | h2
    · simpa [Prod.ext_iff] using hqq
    · simp [h2, Prod.ext_iff]
    · simp [h1, Prod.ext_iff]
    · simp [h1, h2, Prod.ext_iff]
  · have hij_ne : i₁ ≠ i₂ := ne_of_gt hij
    have hij_not : ¬(i₁ < i₂) := not_lt.mpr (le_of_lt hij)
    simp only [hij, hij_ne, hij_not, ↓reduceIte, drinfeldRMatrix_apply]
    rcases eq_or_ne i₁ j₁ with rfl | h1 <;> rcases eq_or_ne i₂ j₂ with rfl | h2
    · simp [hij_ne, hij_ne.symm]
    · simp [h2, Prod.ext_iff, and_comm]
    · simp [h1, Prod.ext_iff, and_comm]
    · simp [h1, h2, Prod.ext_iff, and_comm]

/-- Right inverse identity `drinfeldRMatrix q n * drinfeldRMatrixInv q n = 1`. -/
theorem drinfeldRMatrix_mul_inv (q : R₀ˣ) (n : ℕ) :
    drinfeldRMatrix q n * drinfeldRMatrixInv q n = 1 := by
  rw [drinfeldRMatrixInv_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, drinfeldRMatrix_sq]
  abel

/-- Left inverse identity `drinfeldRMatrixInv q n * drinfeldRMatrix q n = 1`. -/
theorem drinfeldRMatrixInv_mul (q : R₀ˣ) (n : ℕ) :
    drinfeldRMatrixInv q n * drinfeldRMatrix q n = 1 := by
  rw [drinfeldRMatrixInv_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, drinfeldRMatrix_sq]
  abel

/-- Embedding of a two-tensor operator `M` into tensor factors `(1, 2)` of `V^{\otimes 3}`. -/
def tensorLeg12 {A : Type*} [Ring A] {n : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) A) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) A :=
  Matrix.of fun (i₁, i₂, i₃) (j₁, j₂, j₃) ↦ if i₃ = j₃ then M (i₁, i₂) (j₁, j₂) else 0

/-- Definitional expansion of `ReflectionEquation.tensorLeg12`. -/
theorem tensorLeg12_def {A : Type*} [Ring A] {n : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) A) :
    tensorLeg12 M =
      Matrix.of fun (i₁, i₂, i₃) (j₁, j₂, j₃) ↦ if i₃ = j₃ then M (i₁, i₂) (j₁, j₂) else 0 :=
  rfl

/-- Embedding of a two-tensor operator `M` into tensor factors `(2, 3)` of `V^{\otimes 3}`. -/
def tensorLeg23 {A : Type*} [Ring A] {n : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) A) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) A :=
  Matrix.of fun (i₁, i₂, i₃) (j₁, j₂, j₃) ↦ if i₁ = j₁ then M (i₂, i₃) (j₂, j₃) else 0

/-- Definitional expansion of `ReflectionEquation.tensorLeg23`. -/
theorem tensorLeg23_def {A : Type*} [Ring A] {n : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) A) :
    tensorLeg23 M =
      Matrix.of fun (i₁, i₂, i₃) (j₁, j₂, j₃) ↦ if i₁ = j₁ then M (i₂, i₃) (j₂, j₃) else 0 :=
  rfl

@[simp, grind =]
theorem tensorLeg12_apply {A : Type*} [Ring A] {n : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) A) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin n) :
    tensorLeg12 M (i₁, i₂, i₃) (j₁, j₂, j₃) = if i₃ = j₃ then M (i₁, i₂) (j₁, j₂) else 0 := rfl

@[simp, grind =]
theorem tensorLeg23_apply {A : Type*} [Ring A] {n : ℕ}
    (M : Matrix (Fin n × Fin n) (Fin n × Fin n) A) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin n) :
    tensorLeg23 M (i₁, i₂, i₃) (j₁, j₂, j₃) = if i₁ = j₁ then M (i₂, i₃) (j₂, j₃) else 0 := rfl

private theorem tensorLeg12_mul_tensorLeg23_mul_tensorLeg12_apply {n : ℕ}
    (R : Matrix (Fin n × Fin n) (Fin n × Fin n) R₀) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin n) :
    (tensorLeg12 R * tensorLeg23 R * tensorLeg12 R) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      ∑ k₁ : Fin n, ∑ k₂ : Fin n, R (i₁, i₂) (k₁, k₂) *
        ∑ b₂ : Fin n, R (k₂, i₃) (b₂, j₃) * R (k₁, b₂) (j₁, j₂) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type,
    tensorLeg12_apply, tensorLeg23_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  simp only [sum_ite_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem tensorLeg23_mul_tensorLeg12_mul_tensorLeg23_apply {n : ℕ}
    (R : Matrix (Fin n × Fin n) (Fin n × Fin n) R₀) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin n) :
    (tensorLeg23 R * tensorLeg12 R * tensorLeg23 R) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      ∑ k₂ : Fin n, ∑ k₃ : Fin n, R (i₂, i₃) (k₂, k₃) *
        ∑ b₂ : Fin n, R (i₁, k₂) (j₁, b₂) * R (b₂, k₃) (j₂, j₃) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type,
    tensorLeg12_apply, tensorLeg23_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  simp only [sum_ite_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem braid_quad_id (q : R₀ˣ) :
    ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) + ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 2 * (q : R₀) =
      (q : R₀) ^ 2 * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) := by
  have h := Units.inv_mul q
  calc ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) +
        ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 2 * (q : R₀)
      = ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) *
          (1 + (q : R₀) ^ 2 - ((q⁻¹ : R₀ˣ) : R₀) * (q : R₀)) := by ring
    _ = ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * (1 + (q : R₀) ^ 2 - 1) := by rw [h]
    _ = (q : R₀) ^ 2 * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) := by ring

private theorem drinfeldRMatrix_ind {n : ℕ} (q : R₀ˣ) (x y j₁ j₂ : Fin n) :
    drinfeldRMatrix q n (x, y) (j₁, j₂) =
      (if x < y then (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) else 0) * ind (x = j₁) * ind (y = j₂) +
      (if x = y then (q : R₀) else 1) * ind (y = j₁) * ind (x = j₂) := by
  have hA : (if x = j₁ ∧ y = j₂ ∧ x < y then (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) else 0) =
      (if x < y then (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) else 0) * ind (x = j₁) * ind (y = j₂) := by
    by_cases h1 : x = j₁ <;> by_cases h2 : y = j₂ <;> by_cases hlt : x < y <;>
      simp [ind, h1, h2, hlt]
  have hB : (if x = j₂ ∧ y = j₁ then if x = y then (q : R₀) else 1 else 0) =
      (if x = y then (q : R₀) else 1) * ind (y = j₁) * ind (x = j₂) := by
    by_cases hij : x = y <;> by_cases h1 : y = j₁ <;> by_cases h2 : x = j₂ <;>
      simp [ind, hij, h1, h2]
  rw [drinfeldRMatrix_apply, hA, hB]

private def drinfeldD {n : ℕ} (q : R₀ˣ) (x y : Fin n) : R₀ := if x = y then (q : R₀) else 1

private theorem braid_lhs_expanded (q : R₀ˣ) (n : ℕ) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin n) :
    (tensorLeg12 (drinfeldRMatrix q n) * tensorLeg23 (drinfeldRMatrix q n) *
        tensorLeg12 (drinfeldRMatrix q n)) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      (if i₁ < i₂ ∧ i₂ < i₃ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 3 else 0) *
        drinfeldB3 j₁ j₂ j₃ i₁ i₂ i₃ +
      (if i₁ < i₂ ∧ i₂ < i₃ then
        ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 2 * drinfeldD q i₁ i₂ else 0) *
        drinfeldB3 j₁ j₂ j₃ i₂ i₁ i₃ +
      (if i₁ < i₂ ∧ i₁ < i₃ then
        ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 2 * drinfeldD q i₂ i₃ else 0) *
        drinfeldB3 j₁ j₂ j₃ i₁ i₃ i₂ +
      (if i₁ < i₂ then
        ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * drinfeldD q i₂ i₃ * drinfeldD q i₁ i₃ else 0) *
        drinfeldB3 j₁ j₂ j₃ i₃ i₁ i₂ +
      (if i₂ < i₁ ∧ i₁ < i₃ then
        drinfeldD q i₁ i₂ * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 2 else 0) *
        drinfeldB3 j₁ j₂ j₃ i₂ i₁ i₃ +
      (if i₁ < i₃ then
        drinfeldD q i₁ i₂ * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * drinfeldD q i₂ i₁ else 0) *
        drinfeldB3 j₁ j₂ j₃ i₁ i₂ i₃ +
      (if i₂ < i₃ then
        drinfeldD q i₁ i₂ * drinfeldD q i₁ i₃ * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) else 0) *
        drinfeldB3 j₁ j₂ j₃ i₂ i₃ i₁ +
      (drinfeldD q i₁ i₂ * drinfeldD q i₁ i₃ * drinfeldD q i₂ i₃) *
        drinfeldB3 j₁ j₂ j₃ i₃ i₂ i₁ := by
  rw [tensorLeg12_mul_tensorLeg23_mul_tensorLeg12_apply]
  have hcol : ∀ k₁ k₂ : Fin n,
      (∑ b₂ : Fin n,
          drinfeldRMatrix q n (k₂, i₃) (b₂, j₃) * drinfeldRMatrix q n (k₁, b₂) (j₁, j₂)) =
        (if i₃ = j₃ ∧ k₂ < i₃ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) *
          drinfeldRMatrix q n (k₁, k₂) (j₁, j₂) else 0) +
        (if k₂ = j₃ then (if k₂ = i₃ then (q : R₀) else 1) *
          drinfeldRMatrix q n (k₁, i₃) (j₁, j₂) else 0) :=
    fun k₁ k₂ ↦ by
      simpa using sum_drinfeldRMatrix_col (A := R₀) q n k₂ i₃ j₃
        (fun b₂ ↦ drinfeldRMatrix q n (k₁, b₂) (j₁, j₂))
  simp_rw [hcol]
  have hleft := sum_drinfeldRMatrix_left (A := R₀) q n i₁ i₂ fun k₁ k₂ ↦
    (if i₃ = j₃ ∧ k₂ < i₃ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) *
      drinfeldRMatrix q n (k₁, k₂) (j₁, j₂) else 0) +
    (if k₂ = j₃ then (if k₂ = i₃ then (q : R₀) else 1) *
      drinfeldRMatrix q n (k₁, i₃) (j₁, j₂) else 0)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hleft
  rw [hleft]
  simp only [drinfeldD, drinfeldB3, drinfeldRMatrix_ind q _ _ j₁ j₂]
  simp only [ite_eq_mul_ind, diag_q_ind, ind_symm (R₀ := R₀) i₂ i₁]
  simp only [ind_and]
  by_cases h12 : i₁ < i₂ <;> by_cases h23 : i₂ < i₃ <;> by_cases h13 : i₁ < i₃ <;>
    simp only [ind, h12, h23, h13, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul,
      add_zero, zero_add] <;> ring

private theorem braid_rhs_expanded (q : R₀ˣ) (n : ℕ) (i₁ i₂ i₃ j₁ j₂ j₃ : Fin n) :
    (tensorLeg23 (drinfeldRMatrix q n) * tensorLeg12 (drinfeldRMatrix q n) *
        tensorLeg23 (drinfeldRMatrix q n)) (i₁, i₂, i₃) (j₁, j₂, j₃) =
      (if i₂ < i₃ ∧ i₁ < i₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 3 else 0) *
        drinfeldB3 j₁ j₂ j₃ i₁ i₂ i₃ +
      (if i₂ < i₃ ∧ i₁ < i₂ then
        ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 2 * drinfeldD q i₂ i₃ else 0) *
        drinfeldB3 j₁ j₂ j₃ i₁ i₃ i₂ +
      (if i₂ < i₃ ∧ i₁ < i₃ then
        ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 2 * drinfeldD q i₁ i₂ else 0) *
        drinfeldB3 j₁ j₂ j₃ i₂ i₁ i₃ +
      (if i₂ < i₃ then
        ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * drinfeldD q i₁ i₂ * drinfeldD q i₁ i₃ else 0) *
        drinfeldB3 j₁ j₂ j₃ i₂ i₃ i₁ +
      (if i₃ < i₂ ∧ i₁ < i₃ then
        drinfeldD q i₂ i₃ * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) ^ 2 else 0) *
        drinfeldB3 j₁ j₂ j₃ i₁ i₃ i₂ +
      (if i₁ < i₃ then
        drinfeldD q i₂ i₃ * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * drinfeldD q i₃ i₂ else 0) *
        drinfeldB3 j₁ j₂ j₃ i₁ i₂ i₃ +
      (if i₁ < i₂ then
        drinfeldD q i₂ i₃ * drinfeldD q i₁ i₃ * ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) else 0) *
        drinfeldB3 j₁ j₂ j₃ i₃ i₁ i₂ +
      (drinfeldD q i₂ i₃ * drinfeldD q i₁ i₃ * drinfeldD q i₁ i₂) *
        drinfeldB3 j₁ j₂ j₃ i₃ i₂ i₁ := by
  rw [tensorLeg23_mul_tensorLeg12_mul_tensorLeg23_apply]
  have hrow : ∀ k₂ k₃ : Fin n,
      (∑ b₂ : Fin n,
          drinfeldRMatrix q n (i₁, k₂) (j₁, b₂) * drinfeldRMatrix q n (b₂, k₃) (j₂, j₃)) =
        (if i₁ = j₁ ∧ i₁ < k₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) *
          drinfeldRMatrix q n (k₂, k₃) (j₂, j₃) else 0) +
        (if k₂ = j₁ then (if i₁ = k₂ then (q : R₀) else 1) *
          drinfeldRMatrix q n (i₁, k₃) (j₂, j₃) else 0) :=
    fun k₂ k₃ ↦ by
      simpa using sum_drinfeldRMatrix_row (A := R₀) q n i₁ k₂ j₁
        (fun b₂ ↦ drinfeldRMatrix q n (b₂, k₃) (j₂, j₃))
  simp_rw [hrow]
  have hleft := sum_drinfeldRMatrix_left (A := R₀) q n i₂ i₃ fun k₂ k₃ ↦
    (if i₁ = j₁ ∧ i₁ < k₂ then ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) *
      drinfeldRMatrix q n (k₂, k₃) (j₂, j₃) else 0) +
    (if k₂ = j₁ then (if i₁ = k₂ then (q : R₀) else 1) *
      drinfeldRMatrix q n (i₁, k₃) (j₂, j₃) else 0)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hleft
  rw [hleft]
  simp only [drinfeldD, drinfeldB3, drinfeldRMatrix_ind q _ _ j₂ j₃]
  simp only [ite_eq_mul_ind, diag_q_ind, ind_symm (R₀ := R₀) i₃ i₂]
  simp only [ind_and]
  by_cases h12 : i₁ < i₂ <;> by_cases h23 : i₂ < i₃ <;> by_cases h13 : i₁ < i₃ <;>
    simp only [ind, h12, h23, h13, ↓reduceIte, mul_one, mul_zero, one_mul, zero_mul,
      add_zero, zero_add] <;> ring

private theorem braid_term_213 {n : ℕ} (lam : R₀) (qVal : R₀) (i₁ i₂ i₃ : Fin n) :
    let d : Fin n → Fin n → R₀ := fun x y ↦ if x = y then qVal else 1
    (if i₁ < i₂ ∧ i₂ < i₃ then lam ^ 2 * d i₁ i₂ else 0) +
        (if i₂ < i₁ ∧ i₁ < i₃ then d i₁ i₂ * lam ^ 2 else 0) =
      (if i₂ < i₃ ∧ i₁ < i₃ then lam ^ 2 * d i₁ i₂ else 0) -
        (if i₁ = i₂ ∧ i₁ < i₃ then lam ^ 2 * qVal else 0) := by
  dsimp only
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · have hne : i₁ ≠ i₂ := ne_of_lt h
    have hnot : ¬(i₂ < i₁) := not_lt.mpr (le_of_lt h)
    by_cases h23 : i₂ < i₃
    · have h13 : i₁ < i₃ := lt_trans h h23
      simp [h, hne, hnot, h23, h13]
    · by_cases h13 : i₁ < i₃ <;> simp [h, hne, hnot, h23, h13]
  · by_cases h13 : i₁ < i₃ <;> simp [h13]
  · have hne : i₁ ≠ i₂ := ne_of_gt h
    have hnot : ¬(i₁ < i₂) := not_lt.mpr (le_of_lt h)
    by_cases h13 : i₁ < i₃
    · have h23 : i₂ < i₃ := lt_trans h h13
      simp [h, hne, hnot, h23, h13, mul_comm]
    · by_cases h23 : i₂ < i₃ <;> simp [h, hne, hnot, h23, h13]

private theorem braid_term_132 {n : ℕ} (lam : R₀) (qVal : R₀) (i₁ i₂ i₃ : Fin n) :
    let d : Fin n → Fin n → R₀ := fun x y ↦ if x = y then qVal else 1
    (if i₁ < i₂ ∧ i₁ < i₃ then lam ^ 2 * d i₂ i₃ else 0) =
      (if i₂ < i₃ ∧ i₁ < i₂ then lam ^ 2 * d i₂ i₃ else 0) +
        (if i₃ < i₂ ∧ i₁ < i₃ then d i₂ i₃ * lam ^ 2 else 0) +
        (if i₂ = i₃ ∧ i₁ < i₂ then lam ^ 2 * qVal else 0) := by
  dsimp only
  rcases lt_trichotomy i₂ i₃ with h | rfl | h
  · have hne : i₂ ≠ i₃ := ne_of_lt h
    have hnot : ¬(i₃ < i₂) := not_lt.mpr (le_of_lt h)
    by_cases h12 : i₁ < i₂
    · have h13 : i₁ < i₃ := lt_trans h12 h
      simp [h, hne, hnot, h12, h13]
    · by_cases h13 : i₁ < i₃ <;> simp [h, hne, hnot, h12, h13]
  · by_cases h12 : i₁ < i₂ <;> simp [h12]
  · have hne : i₂ ≠ i₃ := ne_of_gt h
    have hnot : ¬(i₂ < i₃) := not_lt.mpr (le_of_lt h)
    by_cases h13 : i₁ < i₃
    · have h12 : i₁ < i₂ := lt_trans h13 h
      simp [h, hne, hnot, h12, h13, mul_comm]
    · by_cases h12 : i₁ < i₂ <;> simp [h, hne, hnot, h12, h13]

/-- The quantum Yang–Baxter braid relation `R₁₂ R₂₃ R₁₂ = R₂₃ R₁₂ R₂₃` for Drinfeld's Hecke
`R`-matrix over an arbitrary commutative ring `R₀` and matrix size `n`. -/
theorem drinfeldRMatrix_braid (q : R₀ˣ) (n : ℕ) :
    tensorLeg12 (drinfeldRMatrix q n) * tensorLeg23 (drinfeldRMatrix q n) *
        tensorLeg12 (drinfeldRMatrix q n) =
      tensorLeg23 (drinfeldRMatrix q n) * tensorLeg12 (drinfeldRMatrix q n) *
        tensorLeg23 (drinfeldRMatrix q n) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  rw [braid_lhs_expanded, braid_rhs_expanded]
  simp only [drinfeldD, drinfeldB3]
  set lam : R₀ := (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)
  set d : Fin n → Fin n → R₀ := fun x y ↦ if x = y then (q : R₀) else 1
  set b3 : Fin n → Fin n → Fin n → R₀ :=
    fun x y z ↦ if x = j₁ ∧ y = j₂ ∧ z = j₃ then 1 else 0
  have h213 : (if i₁ < i₂ ∧ i₂ < i₃ then lam ^ 2 * d i₁ i₂ else 0) +
      (if i₂ < i₁ ∧ i₁ < i₃ then d i₁ i₂ * lam ^ 2 else 0) =
      (if i₂ < i₃ ∧ i₁ < i₃ then lam ^ 2 * d i₁ i₂ else 0) -
        (if i₁ = i₂ ∧ i₁ < i₃ then lam ^ 2 * (q : R₀) else 0) :=
    braid_term_213 lam (q : R₀) i₁ i₂ i₃
  have h132 : (if i₁ < i₂ ∧ i₁ < i₃ then lam ^ 2 * d i₂ i₃ else 0) =
      (if i₂ < i₃ ∧ i₁ < i₂ then lam ^ 2 * d i₂ i₃ else 0) +
        (if i₃ < i₂ ∧ i₁ < i₃ then d i₂ i₃ * lam ^ 2 else 0) +
        (if i₂ = i₃ ∧ i₁ < i₂ then lam ^ 2 * (q : R₀) else 0) :=
    braid_term_132 lam (q : R₀) i₁ i₂ i₃
  have h123 : (if i₁ < i₃ then d i₁ i₂ * lam * d i₂ i₁ else 0) * b3 i₁ i₂ i₃ -
      (if i₁ = i₂ ∧ i₁ < i₃ then lam ^ 2 * (q : R₀) else 0) * b3 i₂ i₁ i₃ =
      (if i₁ < i₃ then d i₂ i₃ * lam * d i₃ i₂ else 0) * b3 i₁ i₂ i₃ -
        (if i₂ = i₃ ∧ i₁ < i₂ then lam ^ 2 * (q : R₀) else 0) * b3 i₁ i₃ i₂ := by
    by_cases h12 : i₁ = i₂ <;> by_cases h23 : i₂ = i₃
    · subst h12 h23; simp
    · subst h12
      by_cases h13 : i₁ < i₃
      · simp only [h13, h23, Ne.symm h23, ↓reduceIte, true_and, false_and, zero_mul, sub_zero, d]
        have hq : lam + lam ^ 2 * (q : R₀) = (q : R₀) ^ 2 * lam := braid_quad_id q
        calc (q : R₀) * lam * (q : R₀) * b3 i₁ i₁ i₃ - lam ^ 2 * (q : R₀) * b3 i₁ i₁ i₃
            = ((q : R₀) ^ 2 * lam - lam ^ 2 * (q : R₀)) * b3 i₁ i₁ i₃ := by ring
          _ = ((lam + lam ^ 2 * (q : R₀)) - lam ^ 2 * (q : R₀)) * b3 i₁ i₁ i₃ := by rw [hq]
          _ = 1 * lam * 1 * b3 i₁ i₁ i₃ := by ring
      · simp [h13]
    · subst h23
      by_cases h13 : i₁ < i₂
      · simp only [h13, h12, Ne.symm h12, ↓reduceIte, true_and, false_and, zero_mul, sub_zero, d]
        have hq : lam + lam ^ 2 * (q : R₀) = (q : R₀) ^ 2 * lam := braid_quad_id q
        calc 1 * lam * 1 * b3 i₁ i₂ i₂
            = ((lam + lam ^ 2 * (q : R₀)) - lam ^ 2 * (q : R₀)) * b3 i₁ i₂ i₂ := by ring
          _ = ((q : R₀) ^ 2 * lam - lam ^ 2 * (q : R₀)) * b3 i₁ i₂ i₂ := by rw [hq]
          _ = (q : R₀) * lam * (q : R₀) * b3 i₁ i₂ i₂ - lam ^ 2 * (q : R₀) * b3 i₁ i₂ i₂ := by ring
      · simp [h13]
    · simp [d, h12, Ne.symm h12, h23, Ne.symm h23]
  have h213' : (if i₁ < i₂ ∧ i₂ < i₃ then lam ^ 2 * d i₁ i₂ else 0) * b3 i₂ i₁ i₃ +
      (if i₂ < i₁ ∧ i₁ < i₃ then d i₁ i₂ * lam ^ 2 else 0) * b3 i₂ i₁ i₃ =
      (if i₂ < i₃ ∧ i₁ < i₃ then lam ^ 2 * d i₁ i₂ else 0) * b3 i₂ i₁ i₃ -
        (if i₁ = i₂ ∧ i₁ < i₃ then lam ^ 2 * (q : R₀) else 0) * b3 i₂ i₁ i₃ := by
    rw [← add_mul, h213, sub_mul]
  have h132' : (if i₁ < i₂ ∧ i₁ < i₃ then lam ^ 2 * d i₂ i₃ else 0) * b3 i₁ i₃ i₂ =
      (if i₂ < i₃ ∧ i₁ < i₂ then lam ^ 2 * d i₂ i₃ else 0) * b3 i₁ i₃ i₂ +
        (if i₃ < i₂ ∧ i₁ < i₃ then d i₂ i₃ * lam ^ 2 else 0) * b3 i₁ i₃ i₂ +
        (if i₂ = i₃ ∧ i₁ < i₂ then lam ^ 2 * (q : R₀) else 0) * b3 i₁ i₃ i₂ := by
    rw [h132, add_mul, add_mul]
  calc (if i₁ < i₂ ∧ i₂ < i₃ then lam ^ 3 else 0) * b3 i₁ i₂ i₃ +
      (if i₁ < i₂ ∧ i₂ < i₃ then lam ^ 2 * d i₁ i₂ else 0) * b3 i₂ i₁ i₃ +
      (if i₁ < i₂ ∧ i₁ < i₃ then lam ^ 2 * d i₂ i₃ else 0) * b3 i₁ i₃ i₂ +
      (if i₁ < i₂ then lam * d i₂ i₃ * d i₁ i₃ else 0) * b3 i₃ i₁ i₂ +
      (if i₂ < i₁ ∧ i₁ < i₃ then d i₁ i₂ * lam ^ 2 else 0) * b3 i₂ i₁ i₃ +
      (if i₁ < i₃ then d i₁ i₂ * lam * d i₂ i₁ else 0) * b3 i₁ i₂ i₃ +
      (if i₂ < i₃ then d i₁ i₂ * d i₁ i₃ * lam else 0) * b3 i₂ i₃ i₁ +
      (d i₁ i₂ * d i₁ i₃ * d i₂ i₃) * b3 i₃ i₂ i₁
      = (if i₁ < i₂ ∧ i₂ < i₃ then lam ^ 3 else 0) * b3 i₁ i₂ i₃ +
        ((if i₁ < i₂ ∧ i₂ < i₃ then lam ^ 2 * d i₁ i₂ else 0) * b3 i₂ i₁ i₃ +
          (if i₂ < i₁ ∧ i₁ < i₃ then d i₁ i₂ * lam ^ 2 else 0) * b3 i₂ i₁ i₃) +
        (if i₁ < i₂ ∧ i₁ < i₃ then lam ^ 2 * d i₂ i₃ else 0) * b3 i₁ i₃ i₂ +
        (if i₁ < i₂ then lam * d i₂ i₃ * d i₁ i₃ else 0) * b3 i₃ i₁ i₂ +
        (if i₁ < i₃ then d i₁ i₂ * lam * d i₂ i₁ else 0) * b3 i₁ i₂ i₃ +
        (if i₂ < i₃ then d i₁ i₂ * d i₁ i₃ * lam else 0) * b3 i₂ i₃ i₁ +
        (d i₁ i₂ * d i₁ i₃ * d i₂ i₃) * b3 i₃ i₂ i₁ := by ring
    _ = (if i₁ < i₂ ∧ i₂ < i₃ then lam ^ 3 else 0) * b3 i₁ i₂ i₃ +
        ((if i₂ < i₃ ∧ i₁ < i₃ then lam ^ 2 * d i₁ i₂ else 0) * b3 i₂ i₁ i₃ -
          (if i₁ = i₂ ∧ i₁ < i₃ then lam ^ 2 * (q : R₀) else 0) * b3 i₂ i₁ i₃) +
        ((if i₂ < i₃ ∧ i₁ < i₂ then lam ^ 2 * d i₂ i₃ else 0) * b3 i₁ i₃ i₂ +
          (if i₃ < i₂ ∧ i₁ < i₃ then d i₂ i₃ * lam ^ 2 else 0) * b3 i₁ i₃ i₂ +
          (if i₂ = i₃ ∧ i₁ < i₂ then lam ^ 2 * (q : R₀) else 0) * b3 i₁ i₃ i₂) +
        (if i₁ < i₂ then lam * d i₂ i₃ * d i₁ i₃ else 0) * b3 i₃ i₁ i₂ +
        (if i₁ < i₃ then d i₁ i₂ * lam * d i₂ i₁ else 0) * b3 i₁ i₂ i₃ +
        (if i₂ < i₃ then d i₁ i₂ * d i₁ i₃ * lam else 0) * b3 i₂ i₃ i₁ +
        (d i₁ i₂ * d i₁ i₃ * d i₂ i₃) * b3 i₃ i₂ i₁ := by rw [h213', h132']
    _ = (if i₁ < i₂ ∧ i₂ < i₃ then lam ^ 3 else 0) * b3 i₁ i₂ i₃ +
        (if i₂ < i₃ ∧ i₁ < i₃ then lam ^ 2 * d i₁ i₂ else 0) * b3 i₂ i₁ i₃ +
        (if i₂ < i₃ ∧ i₁ < i₂ then lam ^ 2 * d i₂ i₃ else 0) * b3 i₁ i₃ i₂ +
        (if i₃ < i₂ ∧ i₁ < i₃ then d i₂ i₃ * lam ^ 2 else 0) * b3 i₁ i₃ i₂ +
        ((if i₁ < i₃ then d i₁ i₂ * lam * d i₂ i₁ else 0) * b3 i₁ i₂ i₃ -
          (if i₁ = i₂ ∧ i₁ < i₃ then lam ^ 2 * (q : R₀) else 0) * b3 i₂ i₁ i₃) +
        (if i₂ = i₃ ∧ i₁ < i₂ then lam ^ 2 * (q : R₀) else 0) * b3 i₁ i₃ i₂ +
        (if i₁ < i₂ then lam * d i₂ i₃ * d i₁ i₃ else 0) * b3 i₃ i₁ i₂ +
        (if i₂ < i₃ then d i₁ i₂ * d i₁ i₃ * lam else 0) * b3 i₂ i₃ i₁ +
        (d i₁ i₂ * d i₁ i₃ * d i₂ i₃) * b3 i₃ i₂ i₁ := by ring
    _ = (if i₂ < i₃ ∧ i₁ < i₂ then lam ^ 3 else 0) * b3 i₁ i₂ i₃ +
        (if i₂ < i₃ ∧ i₁ < i₂ then lam ^ 2 * d i₂ i₃ else 0) * b3 i₁ i₃ i₂ +
        (if i₂ < i₃ ∧ i₁ < i₃ then lam ^ 2 * d i₁ i₂ else 0) * b3 i₂ i₁ i₃ +
        (if i₂ < i₃ then lam * d i₁ i₂ * d i₁ i₃ else 0) * b3 i₂ i₃ i₁ +
        (if i₃ < i₂ ∧ i₁ < i₃ then d i₂ i₃ * lam ^ 2 else 0) * b3 i₁ i₃ i₂ +
        (if i₁ < i₃ then d i₂ i₃ * lam * d i₃ i₂ else 0) * b3 i₁ i₂ i₃ +
        (if i₁ < i₂ then d i₂ i₃ * d i₁ i₃ * lam else 0) * b3 i₃ i₁ i₂ +
        (d i₂ i₃ * d i₁ i₃ * d i₁ i₂) * b3 i₃ i₂ i₁ := by
          rw [h123]
          simp only [and_comm]
          ring_nf

/-- Embedding of Drinfeld's Hecke `R`-matrix into `Matrix (Fin n × Fin n) (Fin n × Fin n) A`
for any `R₀`-algebra `A`. -/
def embedRMatrix (q : R₀ˣ) (n : ℕ) (A : Type*) [Ring A] [Algebra R₀ A] :
    Matrix (Fin n × Fin n) (Fin n × Fin n) A :=
  (algebraMap R₀ A).mapMatrix (drinfeldRMatrix q n)

/-- Definitional expansion of `ReflectionEquation.embedRMatrix`. -/
theorem embedRMatrix_def (q : R₀ˣ) (n : ℕ) (A : Type*) [Ring A] [Algebra R₀ A] :
    embedRMatrix q n A = (algebraMap R₀ A).mapMatrix (drinfeldRMatrix q n) :=
  rfl

@[simp, grind =]
theorem embedRMatrix_apply (q : R₀ˣ) (n : ℕ) (A : Type*) [Ring A] [Algebra R₀ A]
    (p r : Fin n × Fin n) :
    embedRMatrix q n A p r = algebraMap R₀ A (drinfeldRMatrix q n p r) :=
  rfl

end RMatrix

end ReflectionEquation

namespace Matrix

section TensorLegs

variable {A : Type*} [Ring A] {n : ℕ}

/-- First tensor leg embedding `L₁ = L ⊗ I` in `Matrix (Fin n × Fin n) (Fin n × Fin n) A`. -/
def legOne (L : Matrix (Fin n) (Fin n) A) : Matrix (Fin n × Fin n) (Fin n × Fin n) A :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) ↦ if i₂ = j₂ then L i₁ j₁ else 0

/-- Definitional expansion of `Matrix.legOne`. -/
theorem legOne_def (L : Matrix (Fin n) (Fin n) A) :
    L.legOne = Matrix.of fun (i₁, i₂) (j₁, j₂) ↦ if i₂ = j₂ then L i₁ j₁ else 0 :=
  rfl

@[simp, grind =]
theorem legOne_apply (L : Matrix (Fin n) (Fin n) A) (i₁ i₂ j₁ j₂ : Fin n) :
    L.legOne (i₁, i₂) (j₁, j₂) = if i₂ = j₂ then L i₁ j₁ else 0 :=
  rfl

/-- Second tensor leg embedding `L₂ = I ⊗ L` in `Matrix (Fin n × Fin n) (Fin n × Fin n) A`. -/
def legTwo (L : Matrix (Fin n) (Fin n) A) : Matrix (Fin n × Fin n) (Fin n × Fin n) A :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) ↦ if i₁ = j₁ then L i₂ j₂ else 0

/-- Definitional expansion of `Matrix.legTwo`. -/
theorem legTwo_def (L : Matrix (Fin n) (Fin n) A) :
    L.legTwo = Matrix.of fun (i₁, i₂) (j₁, j₂) ↦ if i₁ = j₁ then L i₂ j₂ else 0 :=
  rfl

@[simp, grind =]
theorem legTwo_apply (L : Matrix (Fin n) (Fin n) A) (i₁ i₂ j₁ j₂ : Fin n) :
    L.legTwo (i₁, i₂) (j₁, j₂) = if i₁ = j₁ then L i₂ j₂ else 0 :=
  rfl

@[simp]
theorem legOne_one : (1 : Matrix (Fin n) (Fin n) A).legOne = 1 := by
  ext p r
  rcases p with ⟨i₁, i₂⟩
  rcases r with ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [Matrix.one_apply, h1, h2, Prod.ext_iff]

@[simp]
theorem legTwo_one : (1 : Matrix (Fin n) (Fin n) A).legTwo = 1 := by
  ext p r
  rcases p with ⟨i₁, i₂⟩
  rcases r with ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [Matrix.one_apply, h1, h2, Prod.ext_iff]

@[simp]
theorem legOne_mul (X Y : Matrix (Fin n) (Fin n) A) : (X * Y).legOne = X.legOne * Y.legOne := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h2 : i₂ = j₂
  · subst h2
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, h2]

@[simp]
theorem legTwo_mul (X Y : Matrix (Fin n) (Fin n) A) : (X * Y).legTwo = X.legTwo * Y.legTwo := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁
  · subst h1
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, h1]

private theorem legOne_mul_legTwo_comm (X Y : Matrix (Fin n) (Fin n) A)
    (h : ∀ i j k l, Commute (X i j) (Y k l)) :
    X.legOne * Y.legTwo = Y.legTwo * X.legOne := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, (h i₁ j₁ i₂ j₂).eq]

end TensorLegs

section ReflectionAndRTT

variable {R₀ : Type*} [CommRing R₀] {A : Type*} [Ring A] [Algebra R₀ A]

/-- A matrix `L : Matrix (Fin n) (Fin n) A` satisfies the quadratic Reflection Equation
`R L₁ R L₁ = L₁ R L₁ R` with respect to Drinfeld's Hecke `R`-matrix at unit `q : R₀ˣ`. -/
def IsReflectionMatrix (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) : Prop :=
  ReflectionEquation.embedRMatrix q n A * L.legOne *
      ReflectionEquation.embedRMatrix q n A * L.legOne =
    L.legOne * ReflectionEquation.embedRMatrix q n A *
      L.legOne * ReflectionEquation.embedRMatrix q n A

/-- Definitional expansion of `Matrix.IsReflectionMatrix`. -/
theorem isReflectionMatrix_def (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) :
    L.IsReflectionMatrix q ↔
      ReflectionEquation.embedRMatrix q n A * L.legOne *
          ReflectionEquation.embedRMatrix q n A * L.legOne =
        L.legOne * ReflectionEquation.embedRMatrix q n A *
          L.legOne * ReflectionEquation.embedRMatrix q n A :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsReflectionMatrix` over an arbitrary associative
`R₀`-algebra `A`. -/
theorem isReflectionMatrix_iff (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) :
    L.IsReflectionMatrix q ↔
      ∀ i₁ i₂ j₁ j₂ : Fin n,
        (ReflectionEquation.embedRMatrix q n A * L.legOne *
            ReflectionEquation.embedRMatrix q n A * L.legOne) (i₁, i₂) (j₁, j₂) =
          (L.legOne * ReflectionEquation.embedRMatrix q n A *
            L.legOne * ReflectionEquation.embedRMatrix q n A) (i₁, i₂) (j₁, j₂) := by
  rw [isReflectionMatrix_def]
  refine ⟨fun h i₁ i₂ j₁ j₂ ↦ congrFun (congrFun h (i₁, i₂)) (j₁, j₂), fun h ↦ ?_⟩
  ext p r
  rcases p with ⟨i₁, i₂⟩
  rcases r with ⟨j₁, j₂⟩
  exact h i₁ i₂ j₁ j₂

private theorem map_embedRMatrix {B : Type*} [Ring B] [Algebra R₀ B]
    (q : R₀ˣ) (n : ℕ) (f : A →ₐ[R₀] B) :
    (ReflectionEquation.embedRMatrix q n A).map f = ReflectionEquation.embedRMatrix q n B := by
  ext p r
  simp

private theorem map_legOne {B : Type*} [Ring B] [Algebra R₀ B]
    {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (f : A →ₐ[R₀] B) :
    L.legOne.map f = (f.toRingHom.mapMatrix L).legOne := by
  ext p r
  rcases p with ⟨i₁, i₂⟩
  rcases r with ⟨j₁, j₂⟩
  by_cases h : i₂ = j₂ <;> simp [h]

private theorem map_re_lhs {B : Type*} [Ring B] [Algebra R₀ B]
    (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (f : A →ₐ[R₀] B) (i₁ i₂ j₁ j₂ : Fin n) :
    f ((ReflectionEquation.embedRMatrix q n A * L.legOne *
        ReflectionEquation.embedRMatrix q n A * L.legOne) (i₁, i₂) (j₁, j₂)) =
      (ReflectionEquation.embedRMatrix q n B * (f.toRingHom.mapMatrix L).legOne *
        ReflectionEquation.embedRMatrix q n B * (f.toRingHom.mapMatrix L).legOne)
        (i₁, i₂) (j₁, j₂) := by
  change (f.toRingHom.mapMatrix
      (ReflectionEquation.embedRMatrix q n A * L.legOne *
        ReflectionEquation.embedRMatrix q n A * L.legOne)) (i₁, i₂) (j₁, j₂) = _
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_embedRMatrix, map_legOne]

private theorem map_re_rhs {B : Type*} [Ring B] [Algebra R₀ B]
    (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (f : A →ₐ[R₀] B) (i₁ i₂ j₁ j₂ : Fin n) :
    f ((L.legOne * ReflectionEquation.embedRMatrix q n A *
        L.legOne * ReflectionEquation.embedRMatrix q n A) (i₁, i₂) (j₁, j₂)) =
      ((f.toRingHom.mapMatrix L).legOne * ReflectionEquation.embedRMatrix q n B *
        (f.toRingHom.mapMatrix L).legOne * ReflectionEquation.embedRMatrix q n B)
        (i₁, i₂) (j₁, j₂) := by
  change (f.toRingHom.mapMatrix
      (L.legOne * ReflectionEquation.embedRMatrix q n A *
        L.legOne * ReflectionEquation.embedRMatrix q n A)) (i₁, i₂) (j₁, j₂) = _
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_embedRMatrix, map_legOne]

/-- Pushforward of `Matrix.IsReflectionMatrix` along an `R₀`-algebra homomorphism
`f : A →ₐ[R₀] B`. -/
theorem IsReflectionMatrix.map {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    {L : Matrix (Fin n) (Fin n) A} (hL : L.IsReflectionMatrix q) (f : A →ₐ[R₀] B) :
    (f.toRingHom.mapMatrix L).IsReflectionMatrix q := by
  rw [isReflectionMatrix_iff]
  intro i₁ i₂ j₁ j₂
  rw [← map_re_lhs q L f i₁ i₂ j₁ j₂, ← map_re_rhs q L f i₁ i₂ j₁ j₂]
  exact congrArg f ((isReflectionMatrix_iff q L).mp hL i₁ i₂ j₁ j₂)

/-- An `n × n` matrix `T` over an `R₀`-algebra `A` satisfies the FRT RTT relation
`R T₁ T₂ = T₁ T₂ R` with respect to Drinfeld's Hecke `R`-matrix at unit `q : R₀ˣ`. -/
def IsRTTMatrix (q : R₀ˣ) {n : ℕ} (T : Matrix (Fin n) (Fin n) A) : Prop :=
  ReflectionEquation.embedRMatrix q n A * T.legOne * T.legTwo =
    T.legOne * T.legTwo * ReflectionEquation.embedRMatrix q n A

/-- Definitional expansion of `Matrix.IsRTTMatrix`. -/
theorem isRTTMatrix_def (q : R₀ˣ) {n : ℕ} (T : Matrix (Fin n) (Fin n) A) :
    T.IsRTTMatrix q ↔
      ReflectionEquation.embedRMatrix q n A * T.legOne * T.legTwo =
        T.legOne * T.legTwo * ReflectionEquation.embedRMatrix q n A :=
  Iff.rfl

/-- Quantum homogeneous space covariance (dressing transformation): if `T` is an invertible RTT
matrix (`R T₁ T₂ = T₁ T₂ R`, `T * TInv = 1`, `TInv * T = 1`) and `K` is a reflection matrix whose
entries commute with all entries of `T` and `TInv`, then `T * K * TInv` is a reflection matrix. -/
theorem isReflectionMatrix_conj_of_rtt (q : R₀ˣ) {n : ℕ}
    (T TInv K : Matrix (Fin n) (Fin n) A)
    (hRTT : T.IsRTTMatrix q) (hT₁ : T * TInv = 1) (hT₂ : TInv * T = 1)
    (hK : K.IsReflectionMatrix q)
    (hKT : ∀ i j k l, Commute (K i j) (T k l))
    (hKTInv : ∀ i j k l, Commute (K i j) (TInv k l)) :
    (T * K * TInv).IsReflectionMatrix q := by
  set R := ReflectionEquation.embedRMatrix q n A
  have hT1_mul : T.legOne * TInv.legOne = 1 := by rw [← legOne_mul, hT₁, legOne_one]
  have hT1_inv : TInv.legOne * T.legOne = 1 := by rw [← legOne_mul, hT₂, legOne_one]
  have hT2_mul : T.legTwo * TInv.legTwo = 1 := by rw [← legTwo_mul, hT₁, legTwo_one]
  have hT2_inv : TInv.legTwo * T.legTwo = 1 := by rw [← legTwo_mul, hT₂, legTwo_one]
  have hK1T2 : K.legOne * T.legTwo = T.legTwo * K.legOne := legOne_mul_legTwo_comm K T hKT
  have hK1T2Inv : K.legOne * TInv.legTwo = TInv.legTwo * K.legOne :=
    legOne_mul_legTwo_comm K TInv hKTInv
  have hT2R : T.legTwo * R = TInv.legOne * R * T.legOne * T.legTwo := by
    calc T.legTwo * R
        = (TInv.legOne * T.legOne) * T.legTwo * R := by rw [hT1_inv, Matrix.one_mul]
      _ = TInv.legOne * (T.legOne * T.legTwo * R) := by simp only [Matrix.mul_assoc]
      _ = TInv.legOne * (R * T.legOne * T.legTwo) := by rw [← hRTT]
      _ = TInv.legOne * R * T.legOne * T.legTwo := by simp only [Matrix.mul_assoc]
  have hT2RT2InvT1Inv : T.legTwo * R * TInv.legTwo * TInv.legOne = TInv.legOne * R := by
    calc T.legTwo * R * TInv.legTwo * TInv.legOne
        = (TInv.legOne * T.legOne) * T.legTwo * R * TInv.legTwo * TInv.legOne := by
          rw [hT1_inv, Matrix.one_mul]
      _ = TInv.legOne * (T.legOne * T.legTwo * R) * TInv.legTwo * TInv.legOne := by
          simp only [Matrix.mul_assoc]
      _ = TInv.legOne * (R * T.legOne * T.legTwo) * TInv.legTwo * TInv.legOne := by
          rw [← hRTT]
      _ = TInv.legOne * R * (T.legOne * (T.legTwo * TInv.legTwo) * TInv.legOne) := by
          simp only [Matrix.mul_assoc]
      _ = TInv.legOne * R := by
          rw [hT2_mul, Matrix.mul_one, hT1_mul, Matrix.mul_one]
  have hLHS : T.legOne * T.legTwo * (R * K.legOne * R * K.legOne) *
      TInv.legTwo * TInv.legOne =
      R * (T * K * TInv).legOne * R * (T * K * TInv).legOne := by
    calc T.legOne * T.legTwo * (R * K.legOne * R * K.legOne) * TInv.legTwo * TInv.legOne
        = (T.legOne * T.legTwo * R) * K.legOne * R * K.legOne * TInv.legTwo * TInv.legOne := by
          simp only [Matrix.mul_assoc]
      _ = (R * T.legOne * T.legTwo) * K.legOne * R * K.legOne * TInv.legTwo * TInv.legOne := by
          rw [← hRTT]
      _ = R * T.legOne * (T.legTwo * K.legOne) * R * K.legOne * TInv.legTwo * TInv.legOne := by
          simp only [Matrix.mul_assoc]
      _ = R * T.legOne * (K.legOne * T.legTwo) * R * K.legOne * TInv.legTwo * TInv.legOne := by
          rw [hK1T2]
      _ = R * T.legOne * K.legOne * (T.legTwo * R) * K.legOne * TInv.legTwo * TInv.legOne := by
          simp only [Matrix.mul_assoc]
      _ = R * T.legOne * K.legOne * (TInv.legOne * R * T.legOne * T.legTwo) *
            K.legOne * TInv.legTwo * TInv.legOne := by
          rw [hT2R]
      _ = R * T.legOne * K.legOne * TInv.legOne * R * T.legOne *
            (T.legTwo * K.legOne) * TInv.legTwo * TInv.legOne := by
          simp only [Matrix.mul_assoc]
      _ = R * T.legOne * K.legOne * TInv.legOne * R * T.legOne *
            (K.legOne * T.legTwo) * TInv.legTwo * TInv.legOne := by
          rw [hK1T2]
      _ = R * T.legOne * K.legOne * TInv.legOne * R * T.legOne * K.legOne *
            (T.legTwo * TInv.legTwo) * TInv.legOne := by
          simp only [Matrix.mul_assoc]
      _ = R * (T * K * TInv).legOne * R * (T * K * TInv).legOne := by
          rw [hT2_mul, Matrix.mul_one]
          simp only [legOne_mul, Matrix.mul_assoc]
  have hRHS : T.legOne * T.legTwo * (K.legOne * R * K.legOne * R) *
      TInv.legTwo * TInv.legOne =
      (T * K * TInv).legOne * R * (T * K * TInv).legOne * R := by
    calc T.legOne * T.legTwo * (K.legOne * R * K.legOne * R) * TInv.legTwo * TInv.legOne
        = T.legOne * (T.legTwo * K.legOne) * R * K.legOne * R * TInv.legTwo * TInv.legOne := by
          simp only [Matrix.mul_assoc]
      _ = T.legOne * (K.legOne * T.legTwo) * R * K.legOne * R * TInv.legTwo * TInv.legOne := by
          rw [hK1T2]
      _ = T.legOne * K.legOne * (T.legTwo * R) * K.legOne * R * TInv.legTwo * TInv.legOne := by
          simp only [Matrix.mul_assoc]
      _ = T.legOne * K.legOne * (TInv.legOne * R * T.legOne * T.legTwo) *
            K.legOne * R * TInv.legTwo * TInv.legOne := by
          rw [hT2R]
      _ = T.legOne * K.legOne * TInv.legOne * R * T.legOne *
            (T.legTwo * K.legOne) * R * TInv.legTwo * TInv.legOne := by
          simp only [Matrix.mul_assoc]
      _ = T.legOne * K.legOne * TInv.legOne * R * T.legOne *
            (K.legOne * T.legTwo) * R * TInv.legTwo * TInv.legOne := by
          rw [hK1T2]
      _ = T.legOne * K.legOne * TInv.legOne * R * T.legOne * K.legOne *
            (T.legTwo * R * TInv.legTwo * TInv.legOne) := by
          simp only [Matrix.mul_assoc]
      _ = (T * K * TInv).legOne * R * (T * K * TInv).legOne * R := by
          rw [hT2RT2InvT1Inv]
          simp only [legOne_mul, Matrix.mul_assoc]
  rw [isReflectionMatrix_def, ← hLHS, ← hRHS, hK]

end ReflectionAndRTT

end Matrix

namespace ReflectionEquation

section UniversalAlgebra

variable {R₀ : Type*} [CommRing R₀]

/-- Defining quadratic Reflection Equation relation `R L₁ R L₁ = L₁ R L₁ R` in the free
associative algebra `FreeAlgebra R₀ (Fin n × Fin n)`. -/
def ReflectionEquationRel (q : R₀ˣ) (n : ℕ) :
    FreeAlgebra R₀ (Fin n × Fin n) → FreeAlgebra R₀ (Fin n × Fin n) → Prop :=
  fun x y ↦ ∃ i₁ i₂ j₁ j₂ : Fin n,
    let L : Matrix (Fin n) (Fin n) (FreeAlgebra R₀ (Fin n × Fin n)) :=
      Matrix.of fun a b ↦ FreeAlgebra.ι R₀ (a, b)
    x = (embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n)) * L.legOne *
          embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n)) * L.legOne) (i₁, i₂) (j₁, j₂) ∧
    y = (L.legOne * embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n)) *
          L.legOne * embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n))) (i₁, i₂) (j₁, j₂)

/-- Definitional expansion of `ReflectionEquation.ReflectionEquationRel`. -/
theorem reflectionEquationRel_def (q : R₀ˣ) (n : ℕ) (x y : FreeAlgebra R₀ (Fin n × Fin n)) :
    ReflectionEquationRel q n x y ↔
      ∃ i₁ i₂ j₁ j₂ : Fin n,
        let L : Matrix (Fin n) (Fin n) (FreeAlgebra R₀ (Fin n × Fin n)) :=
          Matrix.of fun a b ↦ FreeAlgebra.ι R₀ (a, b)
        x = (embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n)) * L.legOne *
              embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n)) * L.legOne) (i₁, i₂) (j₁, j₂) ∧
        y = (L.legOne * embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n)) *
              L.legOne * embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n))) (i₁, i₂) (j₁, j₂) :=
  Iff.rfl

end UniversalAlgebra

/-- The universal Reflection Equation Algebra `𝒜(R, n)` over a commutative ring `R₀` at unit
`q : R₀ˣ`, generated by `n × n` matrix entries `gen q i j` modulo `R L₁ R L₁ = L₁ R L₁ R`. -/
def REAlgebra {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) (n : ℕ) : Type _ :=
  RingQuot (ReflectionEquationRel q n)

namespace REAlgebra

variable {R₀ : Type*} [CommRing R₀]

instance instRing (q : R₀ˣ) (n : ℕ) : Ring (REAlgebra q n) :=
  inferInstanceAs (Ring (RingQuot (ReflectionEquationRel q n)))

instance instAlgebra (q : R₀ˣ) (n : ℕ) : Algebra R₀ (REAlgebra q n) :=
  inferInstanceAs (Algebra R₀ (RingQuot (ReflectionEquationRel q n)))

/-- Canonical `(i, j)`-th generator of `ReflectionEquation.REAlgebra q n`. -/
def gen (q : R₀ˣ) {n : ℕ} (i j : Fin n) : REAlgebra q n :=
  RingQuot.mkAlgHom R₀ (ReflectionEquationRel q n) (FreeAlgebra.ι R₀ (i, j))

/-- Definitional expansion of `ReflectionEquation.REAlgebra.gen`. -/
theorem gen_def (q : R₀ˣ) {n : ℕ} (i j : Fin n) :
    gen q i j = RingQuot.mkAlgHom R₀ (ReflectionEquationRel q n) (FreeAlgebra.ι R₀ (i, j)) :=
  rfl

/-- Generating `n × n` matrix `L = (gen q i j)` of `ReflectionEquation.REAlgebra q n`. -/
def genMatrix (q : R₀ˣ) (n : ℕ) : Matrix (Fin n) (Fin n) (REAlgebra q n) :=
  Matrix.of fun i j ↦ gen q i j

/-- Definitional expansion of `ReflectionEquation.REAlgebra.genMatrix`. -/
theorem genMatrix_def (q : R₀ˣ) (n : ℕ) :
    genMatrix q n = Matrix.of fun i j ↦ gen q i j :=
  rfl

@[simp, grind =]
theorem genMatrix_apply (q : R₀ˣ) (n : ℕ) (i j : Fin n) :
    genMatrix q n i j = gen q i j :=
  rfl

/-- The generating matrix `genMatrix q n` of `ReflectionEquation.REAlgebra q n` satisfies the
quadratic Reflection Equation `R L₁ R L₁ = L₁ R L₁ R`. -/
theorem isReflectionMatrix_genMatrix (q : R₀ˣ) (n : ℕ) :
    (genMatrix q n).IsReflectionMatrix q := by
  let mk : FreeAlgebra R₀ (Fin n × Fin n) →ₐ[R₀] REAlgebra q n :=
    RingQuot.mkAlgHom R₀ (ReflectionEquationRel q n)
  let L₀ : Matrix (Fin n) (Fin n) (FreeAlgebra R₀ (Fin n × Fin n)) :=
    Matrix.of fun a b ↦ FreeAlgebra.ι R₀ (a, b)
  have hgen : genMatrix q n = mk.toRingHom.mapMatrix L₀ := by
    ext i j
    rfl
  rw [Matrix.isReflectionMatrix_iff]
  intro i₁ i₂ j₁ j₂
  rw [hgen, ← Matrix.map_re_lhs q L₀ mk i₁ i₂ j₁ j₂, ← Matrix.map_re_rhs q L₀ mk i₁ i₂ j₁ j₂]
  exact RingQuot.mkAlgHom_rel R₀ (⟨i₁, i₂, j₁, j₂, rfl, rfl⟩ : ReflectionEquationRel q n _ _)

/-- Universal mapping property of `ReflectionEquation.REAlgebra q n`: any matrix `L` over an
`R₀`-algebra `A` satisfying `L.IsReflectionMatrix q` induces a unique `R₀`-algebra homomorphism
`REAlgebra q n →ₐ[R₀] A` sending `gen q i j ↦ L i j`. -/
def lift {A : Type*} [Ring A] [Algebra R₀ A] {q : R₀ˣ} {n : ℕ}
    (L : Matrix (Fin n) (Fin n) A) (hL : L.IsReflectionMatrix q) :
    REAlgebra q n →ₐ[R₀] A :=
  RingQuot.liftAlgHom R₀
    ⟨FreeAlgebra.lift R₀ fun p : Fin n × Fin n ↦ L p.1 p.2, by
      intro x y ⟨i₁, i₂, j₁, j₂, hx, hy⟩
      let f : FreeAlgebra R₀ (Fin n × Fin n) →ₐ[R₀] A :=
        FreeAlgebra.lift R₀ fun p : Fin n × Fin n ↦ L p.1 p.2
      let L₀ : Matrix (Fin n) (Fin n) (FreeAlgebra R₀ (Fin n × Fin n)) :=
        Matrix.of fun a b ↦ FreeAlgebra.ι R₀ (a, b)
      have hmapL : f.toRingHom.mapMatrix L₀ = L := by
        ext a b
        simp [f, L₀]
      rw [hx, hy]
      change f ((embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n)) * L₀.legOne *
            embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n)) * L₀.legOne) (i₁, i₂) (j₁, j₂)) =
        f ((L₀.legOne * embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n)) *
            L₀.legOne * embedRMatrix q n (FreeAlgebra R₀ (Fin n × Fin n))) (i₁, i₂) (j₁, j₂))
      rw [Matrix.map_re_lhs q L₀ f i₁ i₂ j₁ j₂, Matrix.map_re_rhs q L₀ f i₁ i₂ j₁ j₂, hmapL]
      exact (Matrix.isReflectionMatrix_iff q L).mp hL i₁ i₂ j₁ j₂⟩

@[simp, grind =]
theorem lift_gen {A : Type*} [Ring A] [Algebra R₀ A] {q : R₀ˣ} {n : ℕ}
    (L : Matrix (Fin n) (Fin n) A) (hL : L.IsReflectionMatrix q) (i j : Fin n) :
    lift L hL (gen q i j) = L i j := by
  change RingQuot.liftAlgHom R₀ _
    (RingQuot.mkAlgHom R₀ (ReflectionEquationRel q n) (FreeAlgebra.ι R₀ (i, j))) = L i j
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Extensionality for `R₀`-algebra homomorphisms out of `ReflectionEquation.REAlgebra q n`: two
homomorphisms agreeing on all matrix generators `gen q i j` are equal. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra R₀ A] {q : R₀ˣ} {n : ℕ}
    {f g : REAlgebra q n →ₐ[R₀] A}
    (h : ∀ i j : Fin n, f (gen q i j) = g (gen q i j)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨i, j⟩
  exact h i j

/-- An element `z` of `ReflectionEquation.REAlgebra q n` lies in the `R₀`-subalgebra center
whenever `z` commutes with every generator `gen q i j`. -/
theorem mem_center_of_commute_gen (q : R₀ˣ) (n : ℕ) (z : REAlgebra q n)
    (hz : ∀ i j : Fin n, gen q i j * z = z * gen q i j) :
    z ∈ Subalgebra.center R₀ (REAlgebra q n) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  let mk : FreeAlgebra R₀ (Fin n × Fin n) →ₐ[R₀] RingQuot (ReflectionEquationRel q n) :=
    RingQuot.mkAlgHom R₀ (ReflectionEquationRel q n)
  let z0 : RingQuot (ReflectionEquationRel q n) := z
  have hz0 : ∀ p : Fin n × Fin n, z0 * mk (FreeAlgebra.ι R₀ p) = mk (FreeAlgebra.ι R₀ p) * z0 :=
    fun p ↦ (hz p.1 p.2).symm
  have hall : ∀ w : FreeAlgebra R₀ (Fin n × Fin n), z0 * mk w = mk w * z0 := fun w ↦ by
    induction w using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, Algebra.commutes]
    | grade1 p => exact hz0 p
    | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
    | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  obtain ⟨w, hw⟩ := RingQuot.mkAlgHom_surjective R₀ (ReflectionEquationRel q n)
    (x : RingQuot (ReflectionEquationRel q n))
  exact (hw ▸ hall w).symm

end REAlgebra

end ReflectionEquation
