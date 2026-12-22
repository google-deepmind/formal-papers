/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import PaperLib.LinearAlgebra.QuantumInformation.SparseBlockEncoding
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Linear Combination of Unitaries (LCU) and Nested Block Encodings

This module formalizes the Linear Combination of Unitaries (LCU) primitive and its composition
with exact and approximate quantum block encodings on finite-dimensional registers, proved
unconditionally under standard Lean axioms:

1. **Multiplexed select unitary (`PaperLib.QuantumInformation.lcuSelect`)**: block-diagonal
   controlled unitary $\mathrm{SEL}(U) = \sum_{a \in \iota} |a\rangle\langle a| \otimes U_a$ on
   $\iota \times n$, with algebraic linearity, multiplicativity, conjugate-transpose
   compatibility, and unitarity whenever each branch $U_a$ is unitary.
2. **LCU circuit (`PaperLib.QuantumInformation.lcuCircuit`) and state preparation
   (`PaperLib.QuantumInformation.IsLcuStatePrep`)**:
   $\mathrm{LCU}(\mathrm{PREP}, U) = (\mathrm{PREP}^\dagger \otimes I_n)\,\mathrm{SEL}(U)\,
   (\mathrm{PREP} \otimes I_n)$, algebraic laws, unitarity of the combined circuit, exact
   principal ancilla block formula
   $\Pi_{a_0}(\mathrm{LCU}(\mathrm{PREP}, U)) = \sum_{a \in \iota} |\mathrm{PREP}_{a, a_0}|^2 U_a$,
   and the state-preparation predicate `IsLcuStatePrep`.
3. **Exact and nested block encodings**:
   - `PaperLib.QuantumInformation.isUnitaryBlockEncoding_lcu`: an LCU circuit with
     state-preparation unitary $\mathrm{PREP}$ for nonnegative weights $w_j$ summing to $\alpha > 0$
     and unitaries $U_j$ is an $(\alpha, a_0)$-unitary block encoding of
     $\sum_{j \in \iota} w_j U_j$.
   - `PaperLib.QuantumInformation.isUnitaryBlockEncoding_lcuBlockEncodings` and
     `PaperLib.QuantumInformation.isUnitaryBlockEncoding_lcuBlockEncodings_one`: nested LCU of
     $(\beta, a_1)$-unitary block encodings $W_j$ of $A_j$ yields an
     $(\alpha\beta, (a_0, a_1))$-unitary block encoding of $\sum_{j \in \iota} w_j A_j$.
   - `PaperLib.QuantumInformation.isBlockEncoding_lcuBlockEncodings`: nested LCU of
     $(\beta, \varepsilon_j)$-approximate block encodings $W_j$ of $A_j$ yields an
     $(\alpha\beta, \sum_{j \in \iota} w_j \varepsilon_j)$-block encoding of
     $\sum_{j \in \iota} w_j A_j$.
4. **Existence of LCU state-preparation unitaries
   (`PaperLib.QuantumInformation.exists_isLcuStatePrep`)**: explicit real Householder reflection
   constructing $\mathrm{PREP} \in \mathrm{U}(\iota)$ for any nonnegative weights summing to
   $\alpha > 0$.

## Main definitions

- `PaperLib.QuantumInformation.lcuSelect`: multiplexed controlled-unitary selector
  $\sum_{a \in \iota} |a\rangle\langle a| \otimes U_a$.
- `PaperLib.QuantumInformation.lcuCircuit`: LCU prepare-select-unprepare circuit
  $(\mathrm{PREP}^\dagger \otimes I_n)\,\mathrm{SEL}(U)\,(\mathrm{PREP} \otimes I_n)$.
- `PaperLib.QuantumInformation.IsLcuStatePrep`: state-preparation predicate for nonnegative
  weights $w$ summing to $\alpha > 0$ at reference ancilla `anc0`.

## Main results

- `PaperLib.QuantumInformation.lcuSelect_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.lcuCircuit_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.topLeftBlock_lcuCircuit`: unitarity and exact principal ancilla
  block extraction for LCU circuits.
- `PaperLib.QuantumInformation.isUnitaryBlockEncoding_lcu`: exact LCU unitary block-encoding
  theorem.
- `PaperLib.QuantumInformation.isUnitaryBlockEncoding_lcuBlockEncodings`,
  `PaperLib.QuantumInformation.isUnitaryBlockEncoding_lcuBlockEncodings_one`,
  `PaperLib.QuantumInformation.isBlockEncoding_lcuBlockEncodings`: nested LCU composition for exact
  and approximate block encodings.
- `PaperLib.QuantumInformation.exists_isLcuStatePrep`: existence of real-entry LCU
  state-preparation unitaries via Householder reflection.

## References

- A. M. Childs and N. Wiebe, *Hamiltonian simulation using linear combinations of unitary
  operations*, Quantum Inf. Comput. **12** (2012), 901–924, doi:10.26421/qic12.11-12-1.
- D. W. Berry, A. M. Childs, R. Cleve, R. Kothari, and R. D. Somma, *Simulating Hamiltonian
  dynamics with a truncated Taylor series*, Phys. Rev. Lett. **114** (2015), 090502,
  doi:10.1103/physrevlett.114.090502.
- A. Gilyén, Y. Su, G. H. Low, and N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*, Proc. 51st ACM STOC (2019), 193–204,
  doi:10.1145/3313276.3316366.
* Alessandro Andrea Zecchi, Claudio Sanavio, Luca Cappelli, Simona Perotto, Alessandro Roggero,
  et al., *Block encoding of sparse matrices with a periodic diagonal structure*,
  arXiv:2602.10589 (2026) (source licensed under CC BY 4.0).

## Tags

quantum information, linear combination of unitaries, block encoding, Householder reflection
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation

namespace PaperLib
namespace QuantumInformation

/-! ### 1. Multiplexed select unitary and LCU circuit -/

section LcuCircuit

/-- Multiplexed controlled-unitary selector
$\mathrm{SEL}(U) = \sum_{a \in \iota} |a\rangle\langle a| \otimes U_a$ on $\iota \times n$. -/
@[expose] def lcuSelect {ι n : Type*} [DecidableEq ι]
    (U : ι → Matrix n n ℂ) : Matrix (ι × n) (ι × n) ℂ :=
  Matrix.of fun (a₁, i) (a₂, j) ↦ if a₁ = a₂ then U a₁ i j else 0

/-- Definitional matrix representation of `lcuSelect`. -/
lemma lcuSelect_def {ι n : Type*} [DecidableEq ι] (U : ι → Matrix n n ℂ) :
    lcuSelect U = Matrix.of fun (a₁, i) (a₂, j) ↦ if a₁ = a₂ then U a₁ i j else 0 :=
  rfl

/-- Entrywise evaluation of `lcuSelect`. -/
@[simp, grind =]
lemma lcuSelect_apply {ι n : Type*} [DecidableEq ι]
    (U : ι → Matrix n n ℂ) (a₁ a₂ : ι) (i j : n) :
    lcuSelect U (a₁, i) (a₂, j) = if a₁ = a₂ then U a₁ i j else 0 :=
  rfl

/-- Diagonal ancilla-block evaluation of `lcuSelect`. -/
lemma lcuSelect_apply_same {ι n : Type*} [DecidableEq ι]
    (U : ι → Matrix n n ℂ) (a : ι) (i j : n) :
    lcuSelect U (a, i) (a, j) = U a i j := by
  simp only [lcuSelect_apply, ↓reduceIte]

/-- Off-diagonal ancilla-block vanishing of `lcuSelect`. -/
lemma lcuSelect_apply_of_ne {ι n : Type*} [DecidableEq ι]
    (U : ι → Matrix n n ℂ) {a₁ a₂ : ι} (h : a₁ ≠ a₂) (i j : n) :
    lcuSelect U (a₁, i) (a₂, j) = 0 := by
  simp only [lcuSelect_apply, h, ↓reduceIte]

/-- Conjugate transpose of `lcuSelect U` takes the branchwise conjugate transpose. -/
lemma lcuSelect_conjTranspose {ι n : Type*} [DecidableEq ι]
    (U : ι → Matrix n n ℂ) :
    (lcuSelect U)ᴴ = lcuSelect (fun a ↦ (U a)ᴴ) := by
  ext ⟨a₁, i⟩ ⟨a₂, j⟩
  simp only [Matrix.conjTranspose_apply, lcuSelect_apply]
  by_cases h : a₁ = a₂
  · subst h
    simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte, star_zero]

/-- Selecting the zero matrix on every ancilla branch yields the zero matrix. -/
@[simp]
lemma lcuSelect_zero {ι n : Type*} [DecidableEq ι] :
    lcuSelect (fun _ : ι ↦ (0 : Matrix n n ℂ)) = 0 := by
  ext ⟨a₁, i⟩ ⟨a₂, j⟩
  simp only [lcuSelect_apply, Matrix.zero_apply, ite_self]

/-- Selecting the identity matrix on every ancilla branch yields the identity matrix. -/
@[simp]
lemma lcuSelect_one {ι n : Type*} [DecidableEq ι] [DecidableEq n] :
    lcuSelect (fun _ : ι ↦ (1 : Matrix n n ℂ)) = 1 := by
  ext ⟨a₁, i⟩ ⟨a₂, j⟩
  simp only [lcuSelect_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : a₁ = a₂ <;> simp [h]

/-- `lcuSelect` commutes with branchwise matrix addition. -/
lemma lcuSelect_add {ι n : Type*} [DecidableEq ι] (U V : ι → Matrix n n ℂ) :
    lcuSelect (fun a ↦ U a + V a) = lcuSelect U + lcuSelect V := by
  ext ⟨a₁, i⟩ ⟨a₂, j⟩
  simp only [lcuSelect_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `lcuSelect` commutes with branchwise scalar multiplication. -/
lemma lcuSelect_smul {ι n : Type*} [DecidableEq ι] (c : ℂ) (U : ι → Matrix n n ℂ) :
    lcuSelect (fun a ↦ c • U a) = c • lcuSelect U := by
  ext ⟨a₁, i⟩ ⟨a₂, j⟩
  simp only [lcuSelect_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Multiplication of multiplexed select matrices acts branchwise on the ancilla sectors. -/
theorem lcuSelect_mul {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (U V : ι → Matrix n n ℂ) :
    lcuSelect U * lcuSelect V = lcuSelect (fun a ↦ U a * V a) := by
  ext ⟨a₁, i⟩ ⟨a₂, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum :
      (∑ a : ι, ∑ k : n, lcuSelect U (a₁, i) (a, k) * lcuSelect V (a, k) (a₂, j)) =
        ∑ a : ι, if a = a₁ then if a₁ = a₂ then (U a₁ * V a₁) i j else 0 else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a = a₁
    · subst ha
      by_cases h12 : a = a₂
      · subst h12
        simp only [lcuSelect_apply, ↓reduceIte, Matrix.mul_apply]
      · simp only [lcuSelect_apply, ↓reduceIte, h12, mul_zero, Finset.sum_const_zero]
    · simp only [lcuSelect_apply, Ne.symm ha, ↓reduceIte, zero_mul, Finset.sum_const_zero, ha]
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, lcuSelect_apply]

/-- `lcuSelect U` is unitary whenever every branch `U a` is unitary. -/
theorem lcuSelect_mem_unitaryGroup {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {U : ι → Matrix n n ℂ}
    (hU : ∀ a, U a ∈ Matrix.unitaryGroup n ℂ) :
    lcuSelect U ∈ Matrix.unitaryGroup (ι × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, lcuSelect_conjTranspose,
    lcuSelect_mul]
  have hprod : (fun a ↦ U a * (U a)ᴴ) = fun _ ↦ (1 : Matrix n n ℂ) := funext fun a ↦ by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU a)
  rw [hprod, lcuSelect_one]

private lemma kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU hV ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

/-- The Linear Combination of Unitaries (LCU) circuit
$(\mathrm{PREP}^\dagger \otimes I_n)\,\mathrm{SEL}(U)\,(\mathrm{PREP} \otimes I_n)$
on $\iota \times n$. -/
@[expose] def lcuCircuit {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (PREP : Matrix ι ι ℂ) (U : ι → Matrix n n ℂ) : Matrix (ι × n) (ι × n) ℂ :=
  (PREPᴴ ⊗ₖ (1 : Matrix n n ℂ)) * lcuSelect U * (PREP ⊗ₖ (1 : Matrix n n ℂ))

/-- Definitional expansion of `lcuCircuit`. -/
lemma lcuCircuit_def {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (PREP : Matrix ι ι ℂ) (U : ι → Matrix n n ℂ) :
    lcuCircuit PREP U =
      (PREPᴴ ⊗ₖ (1 : Matrix n n ℂ)) * lcuSelect U * (PREP ⊗ₖ (1 : Matrix n n ℂ)) :=
  rfl

/-- Conjugate transpose of `lcuCircuit PREP U` takes the branchwise conjugate transpose. -/
lemma lcuCircuit_conjTranspose {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] (PREP : Matrix ι ι ℂ) (U : ι → Matrix n n ℂ) :
    (lcuCircuit PREP U)ᴴ = lcuCircuit PREP (fun a ↦ (U a)ᴴ) := by
  simp only [lcuCircuit_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, lcuSelect_conjTranspose,
    Matrix.mul_assoc]

/-- The LCU circuit of the all-zero branch family is zero. -/
@[simp]
lemma lcuCircuit_zero {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (PREP : Matrix ι ι ℂ) :
    lcuCircuit PREP (fun _ : ι ↦ (0 : Matrix n n ℂ)) = 0 := by
  simp only [lcuCircuit_def, lcuSelect_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The LCU circuit is additive in the branch family `U`. -/
lemma lcuCircuit_add {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (PREP : Matrix ι ι ℂ) (U V : ι → Matrix n n ℂ) :
    lcuCircuit PREP (fun a ↦ U a + V a) = lcuCircuit PREP U + lcuCircuit PREP V := by
  simp only [lcuCircuit_def, lcuSelect_add, Matrix.mul_add, Matrix.add_mul]

/-- The LCU circuit is homogeneous in the branch family `U`. -/
lemma lcuCircuit_smul {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (PREP : Matrix ι ι ℂ) (c : ℂ) (U : ι → Matrix n n ℂ) :
    lcuCircuit PREP (fun a ↦ c • U a) = c • lcuCircuit PREP U := by
  simp only [lcuCircuit_def, lcuSelect_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The LCU circuit of the identity branch family reduces to `1` whenever `PREP` is unitary. -/
lemma lcuCircuit_one {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {PREP : Matrix ι ι ℂ} (hPREP : PREP ∈ Matrix.unitaryGroup ι ℂ) :
    lcuCircuit PREP (fun _ : ι ↦ (1 : Matrix n n ℂ)) = 1 := by
  have hP : PREPᴴ * PREP = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hPREP
  simp only [lcuCircuit_def, lcuSelect_one, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hP,
    Matrix.one_kronecker_one]

/-- Composing two LCU circuits sharing a unitary state-preparation matrix `PREP` multiplies the
branches pointwise. -/
theorem lcuCircuit_mul {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {PREP : Matrix ι ι ℂ} (hPREP : PREP ∈ Matrix.unitaryGroup ι ℂ) (U V : ι → Matrix n n ℂ) :
    lcuCircuit PREP U * lcuCircuit PREP V = lcuCircuit PREP (fun a ↦ U a * V a) := by
  have hP : PREP * PREPᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hPREP
  have hK :
      (PREP ⊗ₖ (1 : Matrix n n ℂ)) * (PREPᴴ ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hP, Matrix.mul_one, Matrix.one_kronecker_one]
  calc
    lcuCircuit PREP U * lcuCircuit PREP V
        = (PREPᴴ ⊗ₖ (1 : Matrix n n ℂ)) * lcuSelect U *
            ((PREP ⊗ₖ (1 : Matrix n n ℂ)) * (PREPᴴ ⊗ₖ (1 : Matrix n n ℂ))) *
            lcuSelect V * (PREP ⊗ₖ (1 : Matrix n n ℂ)) := by
          simp only [lcuCircuit_def, Matrix.mul_assoc]
    _ = (PREPᴴ ⊗ₖ (1 : Matrix n n ℂ)) * (lcuSelect U * lcuSelect V) *
          (PREP ⊗ₖ (1 : Matrix n n ℂ)) := by
          simp only [hK, Matrix.mul_one, Matrix.mul_assoc]
    _ = lcuCircuit PREP (fun a ↦ U a * V a) := by
          rw [lcuSelect_mul, lcuCircuit_def]

/-- `lcuCircuit PREP U` is unitary whenever `PREP` and every branch `U j` are unitary. -/
theorem lcuCircuit_mem_unitaryGroup {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {PREP : Matrix ι ι ℂ} {U : ι → Matrix n n ℂ}
    (hPREP : PREP ∈ Matrix.unitaryGroup ι ℂ) (hU : ∀ j, U j ∈ Matrix.unitaryGroup n ℂ) :
    lcuCircuit PREP U ∈ Matrix.unitaryGroup (ι × n) ℂ := by
  have hP := kronecker_mem_unitaryGroup hPREP (OneMemClass.one_mem (Matrix.unitaryGroup n ℂ))
  have hPREP_conj : PREPᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    Matrix.star_eq_conjTranspose PREP ▸ Unitary.star_mem hPREP
  have hPh := kronecker_mem_unitaryGroup hPREP_conj (OneMemClass.one_mem (Matrix.unitaryGroup n ℂ))
  exact mul_mem (mul_mem hPh (lcuSelect_mem_unitaryGroup hU)) hP

/-- Exact principal ancilla block of `lcuCircuit PREP U`:
$\Pi_{a_0}(\mathrm{LCU}(\mathrm{PREP}, U)) = \sum_{a \in \iota} |\mathrm{PREP}_{a, a_0}|^2 U_a$. -/
theorem topLeftBlock_lcuCircuit {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] (anc0 : ι) (PREP : Matrix ι ι ℂ) (U : ι → Matrix n n ℂ) :
    topLeftBlock anc0 (lcuCircuit PREP U) =
      ∑ a : ι, (star (PREP a anc0) * PREP a anc0) • U a := by
  ext i j
  simp only [topLeftBlock_apply, lcuCircuit_def, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, lcuSelect_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hinner : ∀ a₂ : ι,
      (∑ a₁ : ι, ∑ k₁ : n,
        star (PREP a₁ anc0) * (if i = k₁ then 1 else 0) *
          (if a₁ = a₂ then U a₁ k₁ j else 0)) =
        star (PREP a₂ anc0) * U a₂ i j := fun a₂ ↦ by
    rw [Finset.sum_eq_single a₂
      (fun a₁ _ ha₁ ↦ by simp only [ha₁, ↓reduceIte, mul_zero, Finset.sum_const_zero])
      (fun ha₂ ↦ False.elim (ha₂ (Finset.mem_univ a₂)))]
    rw [Finset.sum_eq_single i
      (fun k₁ _ hk₁ ↦ by simp only [Ne.symm hk₁, ↓reduceIte, mul_zero, zero_mul])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    simp only [↓reduceIte, mul_one]
  have houter : ∀ a₂ : ι,
      (∑ k₂ : n,
        (∑ a₁ : ι, ∑ k₁ : n,
          star (PREP a₁ anc0) * (if i = k₁ then 1 else 0) *
            (if a₁ = a₂ then U a₁ k₁ k₂ else 0)) *
        (PREP a₂ anc0 * (if k₂ = j then 1 else 0))) =
        star (PREP a₂ anc0) * U a₂ i j * PREP a₂ anc0 := fun a₂ ↦ by
    rw [Finset.sum_eq_single j
      (fun k₂ _ hk₂ ↦ by simp only [hk₂, ↓reduceIte, mul_zero])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    simp only [↓reduceIte, mul_one, hinner a₂]
  simp_rw [houter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

end LcuCircuit

/-! ### 2. LCU state-preparation predicate and exact/nested block encodings -/

section LcuBlockEncoding

/-- `PREP` is an LCU state-preparation unitary for nonnegative weights `w : ι → ℝ` summing to
`α > 0` with reference ancilla state `anc0` if `PREP ∈ U(ι)` maps `|anc0⟩` to
$\sum_{j \in \iota} \sqrt{w_j / \alpha}\,|j\rangle$. -/
@[expose] def IsLcuStatePrep {ι : Type*} [Fintype ι] [DecidableEq ι] (anc0 : ι) (w : ι → ℝ)
    (α : ℝ) (PREP : Matrix ι ι ℂ) : Prop :=
  0 < α ∧ (∀ j, 0 ≤ w j) ∧ (∑ j : ι, w j) = α ∧ PREP ∈ Matrix.unitaryGroup ι ℂ ∧
    ∀ j : ι, PREP j anc0 = (Real.sqrt (w j / α) : ℂ)

/-- Definitional expansion of `IsLcuStatePrep`. -/
lemma isLcuStatePrep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (anc0 : ι) (w : ι → ℝ)
    (α : ℝ) (PREP : Matrix ι ι ℂ) :
    IsLcuStatePrep anc0 w α PREP =
      (0 < α ∧ (∀ j, 0 ≤ w j) ∧ (∑ j : ι, w j) = α ∧ PREP ∈ Matrix.unitaryGroup ι ℂ ∧
        ∀ j : ι, PREP j anc0 = (Real.sqrt (w j / α) : ℂ)) :=
  rfl

/-- Unfolding characterization of `IsLcuStatePrep`. -/
lemma isLcuStatePrep_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (anc0 : ι) (w : ι → ℝ)
    (α : ℝ) (PREP : Matrix ι ι ℂ) :
    IsLcuStatePrep anc0 w α PREP ↔
      0 < α ∧ (∀ j, 0 ≤ w j) ∧ (∑ j : ι, w j) = α ∧ PREP ∈ Matrix.unitaryGroup ι ℂ ∧
        ∀ j : ι, PREP j anc0 = (Real.sqrt (w j / α) : ℂ) :=
  Iff.rfl

/-- Positivity of the weight sum $\alpha > 0$ in `IsLcuStatePrep`. -/
lemma IsLcuStatePrep.pos_alpha {ι : Type*} [Fintype ι] [DecidableEq ι] {anc0 : ι} {w : ι → ℝ}
    {α : ℝ} {PREP : Matrix ι ι ℂ} (h : IsLcuStatePrep anc0 w α PREP) :
    0 < α :=
  h.1

/-- Nonnegativity of every weight $w_j \ge 0$ in `IsLcuStatePrep`. -/
lemma IsLcuStatePrep.nonneg_weight {ι : Type*} [Fintype ι] [DecidableEq ι] {anc0 : ι}
    {w : ι → ℝ} {α : ℝ} {PREP : Matrix ι ι ℂ} (h : IsLcuStatePrep anc0 w α PREP) (j : ι) :
    0 ≤ w j :=
  h.2.1 j

/-- Normalization identity $\sum_{j \in \iota} w_j = \alpha$ in `IsLcuStatePrep`. -/
lemma IsLcuStatePrep.sum_weights {ι : Type*} [Fintype ι] [DecidableEq ι] {anc0 : ι}
    {w : ι → ℝ} {α : ℝ} {PREP : Matrix ι ι ℂ} (h : IsLcuStatePrep anc0 w α PREP) :
    (∑ j : ι, w j) = α :=
  h.2.2.1

/-- Unitarity of `PREP` in `IsLcuStatePrep`. -/
lemma IsLcuStatePrep.mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {anc0 : ι}
    {w : ι → ℝ} {α : ℝ} {PREP : Matrix ι ι ℂ} (h : IsLcuStatePrep anc0 w α PREP) :
    PREP ∈ Matrix.unitaryGroup ι ℂ :=
  h.2.2.2.1

/-- Column-`anc0` amplitude formula $\mathrm{PREP}_{j, a_0} = \sqrt{w_j / \alpha}$. -/
lemma IsLcuStatePrep.col_anc0 {ι : Type*} [Fintype ι] [DecidableEq ι] {anc0 : ι} {w : ι → ℝ}
    {α : ℝ} {PREP : Matrix ι ι ℂ} (h : IsLcuStatePrep anc0 w α PREP) (j : ι) :
    PREP j anc0 = (Real.sqrt (w j / α) : ℂ) :=
  h.2.2.2.2 j

/-- Squared-modulus identity `star (PREP j anc0) * PREP j anc0 = ((w j / α : ℝ) : ℂ)` in
`IsLcuStatePrep`. -/
lemma IsLcuStatePrep.star_mul_col_anc0 {ι : Type*} [Fintype ι] [DecidableEq ι] {anc0 : ι}
    {w : ι → ℝ} {α : ℝ} {PREP : Matrix ι ι ℂ} (h : IsLcuStatePrep anc0 w α PREP) (j : ι) :
    star (PREP j anc0) * PREP j anc0 = ((w j / α : ℝ) : ℂ) := by
  rw [h.col_anc0 j, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (h.nonneg_weight j) h.pos_alpha.le)]

/-- Norm-squared amplitude identity `‖PREP j anc0‖ ^ 2 = w j / α` in `IsLcuStatePrep`. -/
lemma IsLcuStatePrep.norm_sq_col_anc0 {ι : Type*} [Fintype ι] [DecidableEq ι] {anc0 : ι}
    {w : ι → ℝ} {α : ℝ} {PREP : Matrix ι ι ℂ} (h : IsLcuStatePrep anc0 w α PREP) (j : ι) :
    ‖PREP j anc0‖ ^ 2 = w j / α := by
  rw [h.col_anc0 j, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (div_nonneg (h.nonneg_weight j) h.pos_alpha.le)]

private lemma topLeftBlock_sum {ι α β 𝕜 : Type*} [AddCommMonoid 𝕜] (a₀ : α)
    (s : Finset ι) (f : ι → Matrix (α × β) (α × β) 𝕜) :
    topLeftBlock a₀ (∑ j ∈ s, f j) = ∑ j ∈ s, topLeftBlock a₀ (f j) := by
  ext i j
  simp only [topLeftBlock_apply, Matrix.sum_apply]

private lemma topLeftBlock_reindex_prodAssoc_symm {ι κ n 𝕜 : Type*} (anc0 : ι) (anc1 : κ)
    (M : Matrix (ι × (κ × n)) (ι × (κ × n)) 𝕜) :
    topLeftBlock (anc0, anc1)
        (M.reindex (Equiv.prodAssoc ι κ n).symm (Equiv.prodAssoc ι κ n).symm) =
      topLeftBlock anc1 (topLeftBlock anc0 M) := by
  ext i j
  rfl

/-- **LCU unitary block-encoding theorem**: if `PREP` prepares weights `w` summing to `α > 0`
and each `U j` is unitary, then `lcuCircuit PREP U` is an `(α, anc0)`-unitary block encoding of
$\sum_{j \in \iota} w_j U_j$. -/
theorem isUnitaryBlockEncoding_lcu {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {anc0 : ι} {w : ι → ℝ} {α : ℝ}
    {PREP : Matrix ι ι ℂ} {U : ι → Matrix n n ℂ}
    (hPREP : IsLcuStatePrep anc0 w α PREP) (hU : ∀ j, U j ∈ Matrix.unitaryGroup n ℂ) :
    IsUnitaryBlockEncoding (lcuCircuit PREP U) anc0 (∑ j : ι, (w j : ℂ) • U j) α := by
  refine ⟨hPREP.pos_alpha, lcuCircuit_mem_unitaryGroup hPREP.mem_unitaryGroup hU, ?_⟩
  rw [topLeftBlock_lcuCircuit, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hPREP.star_mul_col_anc0 j, div_eq_inv_mul, Complex.ofReal_mul, mul_smul]

/-- **Nested LCU of unitary block encodings**: if `PREP` prepares weights `w` summing to `α > 0`
and each `W j` is a `(β, anc1)`-unitary block encoding of `A j`, then reassociating the two
ancilla registers produces an `(α * β, (anc0, anc1))`-unitary block encoding of
$\sum_{j \in \iota} w_j A_j$. -/
theorem isUnitaryBlockEncoding_lcuBlockEncodings {ι κ n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    {anc0 : ι} {anc1 : κ} {w : ι → ℝ} {α β : ℝ}
    {PREP : Matrix ι ι ℂ} {W : ι → Matrix (κ × n) (κ × n) ℂ} {A : ι → Matrix n n ℂ}
    (hPREP : IsLcuStatePrep anc0 w α PREP)
    (hW : ∀ j, IsUnitaryBlockEncoding (W j) anc1 (A j) β) :
    IsUnitaryBlockEncoding
      ((lcuCircuit PREP W).reindex (Equiv.prodAssoc ι κ n).symm (Equiv.prodAssoc ι κ n).symm)
      (anc0, anc1) (∑ j : ι, (w j : ℂ) • A j) (α * β) := by
  have hβ : 0 < β := (hW anc0).pos_alpha
  have hLCU := isUnitaryBlockEncoding_lcu hPREP (fun j ↦ (hW j).mem_unitaryGroup)
  refine ⟨mul_pos hPREP.pos_alpha hβ,
    (reindex_mem_unitaryGroup_iff (Equiv.prodAssoc ι κ n).symm (lcuCircuit PREP W)).mpr
      hLCU.mem_unitaryGroup, ?_⟩
  rw [topLeftBlock_reindex_prodAssoc_symm, hLCU.topLeftBlock_eq, topLeftBlock_smul,
    topLeftBlock_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [topLeftBlock_smul, (hW j).topLeftBlock_eq, mul_inv, Complex.ofReal_mul, smul_smul, smul_smul,
    smul_smul]
  congr 1
  ring

/-- Specialization of `isUnitaryBlockEncoding_lcuBlockEncodings` to normalized `(1, anc1)`-unitary
block encodings (`β = 1`). -/
theorem isUnitaryBlockEncoding_lcuBlockEncodings_one {ι κ n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    {anc0 : ι} {anc1 : κ} {w : ι → ℝ} {α : ℝ}
    {PREP : Matrix ι ι ℂ} {W : ι → Matrix (κ × n) (κ × n) ℂ} {A : ι → Matrix n n ℂ}
    (hPREP : IsLcuStatePrep anc0 w α PREP)
    (hW : ∀ j, IsUnitaryBlockEncoding (W j) anc1 (A j) 1) :
    IsUnitaryBlockEncoding
      ((lcuCircuit PREP W).reindex (Equiv.prodAssoc ι κ n).symm (Equiv.prodAssoc ι κ n).symm)
      (anc0, anc1) (∑ j : ι, (w j : ℂ) • A j) α := by
  simpa only [mul_one] using isUnitaryBlockEncoding_lcuBlockEncodings hPREP hW

/-- **Nested LCU of approximate block encodings**: if `PREP` prepares weights `w` summing to
`α > 0` and each `W j` is a `(β, ε j)`-block-encoding of `A j` on ancilla `anc1`, then
reassociating the ancilla registers yields an `(α * β, ∑ j, w j * ε j)`-block-encoding of
$\sum_{j \in \iota} w_j A_j$. -/
theorem isBlockEncoding_lcuBlockEncodings {ι κ n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    {anc0 : ι} {anc1 : κ} {w ε : ι → ℝ} {α β : ℝ}
    {PREP : Matrix ι ι ℂ} {W : ι → Matrix (κ × n) (κ × n) ℂ} {A : ι → Matrix n n ℂ}
    (hPREP : IsLcuStatePrep anc0 w α PREP)
    (hW : ∀ j, IsBlockEncoding anc1 β (ε j) (W j) (A j)) :
    IsBlockEncoding (anc0, anc1) (α * β) (∑ j : ι, w j * ε j)
      ((lcuCircuit PREP W).reindex (Equiv.prodAssoc ι κ n).symm (Equiv.prodAssoc ι κ n).symm)
      (∑ j : ι, (w j : ℂ) • A j) := by
  have hW_unpack : ∀ j,
      0 ≤ β ∧ 0 ≤ ε j ∧ W j ∈ Matrix.unitaryGroup (κ × n) ℂ ∧
        ‖A j - (β : ℂ) • topLeftBlock anc1 (W j)‖ ≤ ε j := fun j ↦
    (isBlockEncoding_iff anc1 β (ε j) (W j) (A j)).mp (hW j)
  have hβ : 0 ≤ β := (hW_unpack anc0).1
  have hLCU := isUnitaryBlockEncoding_lcu hPREP (fun j ↦ (hW_unpack j).2.2.1)
  rw [isBlockEncoding_iff]
  refine ⟨mul_nonneg hPREP.pos_alpha.le hβ,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hPREP.nonneg_weight j) (hW_unpack j).2.1,
    (reindex_mem_unitaryGroup_iff (Equiv.prodAssoc ι κ n).symm (lcuCircuit PREP W)).mpr
      hLCU.mem_unitaryGroup, ?_⟩
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPREP.pos_alpha.ne'
  have hblk :
      ((α * β : ℝ) : ℂ) •
          topLeftBlock (anc0, anc1)
            ((lcuCircuit PREP W).reindex (Equiv.prodAssoc ι κ n).symm
              (Equiv.prodAssoc ι κ n).symm) =
        ∑ j : ι, (w j : ℂ) • ((β : ℂ) • topLeftBlock anc1 (W j)) := by
    rw [topLeftBlock_reindex_prodAssoc_symm, hLCU.topLeftBlock_eq, topLeftBlock_smul,
      topLeftBlock_sum, smul_smul, Complex.ofReal_mul, Complex.ofReal_inv,
      mul_comm (α : ℂ) (β : ℂ), mul_assoc, mul_inv_cancel₀ hα_ne, mul_one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [topLeftBlock_smul, smul_smul, smul_smul, mul_comm]
  rw [hblk, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hPREP.nonneg_weight j)]
  exact mul_le_mul_of_nonneg_left (hW_unpack j).2.2.2 (hPREP.nonneg_weight j)

end LcuBlockEncoding

/-! ### 3. Existence of LCU state-preparation unitaries -/

section StatePrep

private def householderVec {ι : Type*} [DecidableEq ι] (anc0 : ι) (u : ι → ℝ) (j : ι) : ℝ :=
  u j + if j = anc0 then 1 else 0

private noncomputable def householderReflectionMatrix {ι : Type*} [DecidableEq ι] (anc0 : ι)
    (u : ι → ℝ) : Matrix ι ι ℝ :=
  let v := householderVec anc0 u
  let denom := 1 + u anc0
  Matrix.of fun i j ↦ (v i * v j) / denom - if i = j then 1 else 0

private lemma sum_householderVec_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (anc0 : ι)
    {u : ι → ℝ} (hsum_u : ∑ j : ι, u j ^ 2 = 1) :
    ∑ j : ι, householderVec anc0 u j ^ 2 = 2 * (1 + u anc0) := by
  have hterm : ∀ j : ι,
      householderVec anc0 u j ^ 2 =
        u j ^ 2 + 2 * u j * (if j = anc0 then 1 else 0) + (if j = anc0 then 1 else 0) :=
    fun j ↦ by
      dsimp only [householderVec]
      split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hmid : (∑ j : ι, 2 * u j * (if j = anc0 then (1 : ℝ) else 0)) = 2 * u anc0 := by
    rw [Finset.sum_eq_single anc0]
    · simp only [↓reduceIte, mul_one]
    · intro j _ hj
      simp only [hj, ↓reduceIte, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ anc0))
  rw [hsum_u, hmid]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma householderReflectionMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (anc0 : ι) {u : ι → ℝ} (hu : 0 ≤ u anc0) (hsum_u : ∑ j : ι, u j ^ 2 = 1) :
    householderReflectionMatrix anc0 u * householderReflectionMatrix anc0 u = 1 := by
  let v : ι → ℝ := householderVec anc0 u
  let denom : ℝ := 1 + u anc0
  have hdenom_pos : 0 < denom := by dsimp only [denom]; linarith
  have hdenom_ne : denom ≠ 0 := hdenom_pos.ne'
  have hsum_v : ∑ j : ι, v j ^ 2 = 2 * denom := sum_householderVec_sq anc0 hsum_u
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hexpand : ∀ j : ι,
      householderReflectionMatrix anc0 u i j * householderReflectionMatrix anc0 u j k =
        (v i * v k / denom ^ 2) * v j ^ 2 -
        (v i / denom) * (v j * if j = k then 1 else 0) -
        (v k / denom) * ((if i = j then 1 else 0) * v j) +
        (if i = j then 1 else 0) * (if j = k then 1 else 0) := fun j ↦ by
    change (v i * v j / denom - if i = j then 1 else 0) *
      (v j * v k / denom - if j = k then 1 else 0) = _
    by_cases hij : i = j <;> by_cases hjk : j = k
    · subst hij hjk; simp only [↓reduceIte]; ring_nf
    · subst hij; simp only [↓reduceIte, hjk, mul_zero, sub_zero]; ring_nf
    · subst hjk; simp only [hij, ↓reduceIte, mul_zero, zero_mul, sub_zero]; ring_nf
    · simp only [hij, ↓reduceIte, hjk, sub_zero, mul_zero]; ring_nf
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (∑ j : ι, v j * if j = k then (1 : ℝ) else 0) = v k := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one]
    · intro j _ hj; simp only [hj, ↓reduceIte, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
  have h2 : (∑ j : ι, (if i = j then (1 : ℝ) else 0) * v j) = v i := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
    · intro j _ hj; simp only [Ne.symm hj, ↓reduceIte, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  have h3 :
      (∑ j : ι, (if i = j then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
        if i = k then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
    · intro j _ hj; simp only [Ne.symm hj, ↓reduceIte, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  rw [hsum_v, h1, h2, h3]
  have hcancel :
      v i * v k / denom ^ 2 * (2 * denom) - v i / denom * v k - v k / denom * v i = 0 := by
    field_simp
    ring
  linarith

private lemma householderReflectionMatrix_col {ι : Type*} [DecidableEq ι] (anc0 : ι)
    {u : ι → ℝ} (hu : 0 ≤ u anc0) (j : ι) :
    householderReflectionMatrix anc0 u j anc0 = u j := by
  have hdenom_ne : (1 + u anc0 : ℝ) ≠ 0 := by linarith
  have hv_anc0 : householderVec anc0 u anc0 = 1 + u anc0 := by
    simp only [householderVec, ↓reduceIte, add_comm]
  simp only [householderReflectionMatrix, Matrix.of_apply, hv_anc0,
    mul_div_cancel_right₀ _ hdenom_ne]
  dsimp only [householderVec]
  ring

/-- **Existence of LCU state-preparation unitaries**: for any finite index set `ι`, reference
ancilla `anc0 : ι`, and nonnegative weights `w : ι → ℝ` summing to `α > 0`, there exists a
unitary `PREP ∈ U(ι)` satisfying `IsLcuStatePrep anc0 w α PREP` (constructed explicitly as a
real symmetric Householder reflection mapping `|anc0⟩` to $\sum_j \sqrt{w_j / \alpha}\,|j\rangle$).
-/
theorem exists_isLcuStatePrep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (anc0 : ι) (w : ι → ℝ) (α : ℝ) (hα : 0 < α) (hw : ∀ j, 0 ≤ w j)
    (hsum : (∑ j : ι, w j) = α) :
    ∃ PREP : Matrix ι ι ℂ, IsLcuStatePrep anc0 w α PREP := by
  -- Step 1: Form the target unit amplitude vector `u j = √(w j / α)` and real Householder matrix.
  let u : ι → ℝ := fun j ↦ Real.sqrt (w j / α)
  let Q : Matrix ι ι ℝ := householderReflectionMatrix anc0 u
  have hu_anc0 : 0 ≤ u anc0 := Real.sqrt_nonneg _
  have hsum_u_sq : ∑ j : ι, u j ^ 2 = 1 := by
    have hu_sq : ∀ j, u j ^ 2 = w j / α := fun j ↦ Real.sq_sqrt (div_nonneg (hw j) hα.le)
    simp_rw [hu_sq, ← Finset.sum_div, hsum, div_self hα.ne']
  -- Step 2: Embed the real symmetric involution `Q` into `U(ι)`.
  have hQ_mul_self : Q * Q = 1 := householderReflectionMatrix_mul_self anc0 hu_anc0 hsum_u_sq
  refine ⟨Q.map Complex.ofReal, hα, hw, hsum, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hconj : (Q.map Complex.ofReal)ᴴ = Q.map Complex.ofReal := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal, Q, householderReflectionMatrix, Matrix.of_apply, mul_comm, eq_comm]
    rw [hconj]
    ext i j
    have hij : (Q * Q) i j = (1 : Matrix ι ι ℝ) i j := congrFun (congrFun hQ_mul_self i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum] at hij ⊢
    rw [hij]
    split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]
  -- Step 3: Verify the `anc0` column amplitudes `PREP j anc0 = √(w j / α)`.
  · intro j
    simp only [Matrix.map_apply, Q, householderReflectionMatrix_col anc0 hu_anc0 j, u]

end StatePrep

end QuantumInformation
end PaperLib
