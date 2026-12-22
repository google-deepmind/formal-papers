/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Multi-Qubit Pauli Basis and Normalized Hilbert–Schmidt Inner Product

This module develops the normalized Hilbert–Schmidt inner product on finite-dimensional complex
matrix algebras $\mathrm{Mat}_{\iota \times \iota}(\mathbb{C})$, establishes the trace,
Hermiticity, involutivity, Lie-algebra membership, and Hilbert–Schmidt orthonormality of the
$n$-qubit unphased Pauli matrices $P_{x, z} = \bigotimes_{j=0}^{n-1} P_{x_j, z_j}$, and constructs
the resulting $\mathbb{C}$-vector space basis `pauliNBasis n` of
`Matrix (Fin n → Bool) (Fin n → Bool) ℂ`, together with Pauli expansion coefficients, uniqueness,
Parseval identity, Hermitian/skew-Hermitian characterizations, Pauli support, and concrete one- and
two-qubit witnesses.

## Main declarations

- `QuantumInformation.normalizedHSInner`, `QuantumInformation.normalizedHSInner_def`,
  `QuantumInformation.normalizedHSInner_conj_symm`,
  `QuantumInformation.normalizedHSInner_unitary_conj`,
  `QuantumInformation.normalizedHSInner_self_re_nonneg`,
  `QuantumInformation.normalizedHSInner_self_eq_zero_iff`,
  `QuantumInformation.normalizedHSInner_eq_div_two_pow`: normalized Hilbert–Schmidt inner product
  $\langle A, B \rangle_{\mathrm{HS}} = |\iota|^{-1} \mathrm{tr}(A^{\dagger} B)$ and its
  sesquilinearity, unitary conjugation invariance, and positivity properties.
- `QuantumInformation.trace_pauliBitMat`, `QuantumInformation.trace_pauliNMat`,
  `QuantumInformation.pauliNMat_zero_isHermitian`, `QuantumInformation.pauliNMat_zero_mul_self`,
  `QuantumInformation.trace_pauliNMat_conjTranspose_mul`,
  `QuantumInformation.normalizedHSInner_pauliNMat`,
  `QuantumInformation.I_smul_pauliNMat_mem_u`, `QuantumInformation.neg_I_smul_pauliNMat_mem_u`,
  `QuantumInformation.I_smul_pauliNMat_mem_su`, `QuantumInformation.neg_I_smul_pauliNMat_mem_su`:
  trace, Hermiticity, involution, Hilbert–Schmidt orthonormality, and $\mathfrak{u}(2^n)$ /
  $\mathfrak{su}(2^n)$ membership of $n$-qubit Pauli matrices.
- `QuantumInformation.pauliNCoeff`, `QuantumInformation.pauliNCoeff_def`,
  `QuantumInformation.pauliNCoeff_pauliNMat`, `QuantumInformation.pauliNCoeff_conjTranspose`,
  `QuantumInformation.pauliNCoeff_conj_of_isHermitian`,
  `QuantumInformation.pauliNCoeff_re_eq_zero_of_mem_u`,
  `QuantumInformation.linearIndependent_pauliNMat`, `QuantumInformation.pauliNBasis`,
  `QuantumInformation.pauliNBasis_apply`, `QuantumInformation.pauliNBasis_repr_apply`,
  `QuantumInformation.eq_sum_pauliNCoeff`, `QuantumInformation.pauliNCoeff_unique`,
  `QuantumInformation.normalizedHSInner_eq_sum_pauliNCoeff`,
  `QuantumInformation.isHermitian_iff_forall_pauliNCoeff_im_eq_zero`,
  `QuantumInformation.mem_u_iff_forall_pauliNCoeff_re_eq_zero`: Pauli coefficients, linear
  independence, `Module.Basis` construction, expansion, uniqueness, Parseval identity, and reality
  characterizations for Hermitian and skew-Hermitian matrices.
- `QuantumInformation.pauliNSupport`, `QuantumInformation.mem_pauliNSupport_iff`,
  `QuantumInformation.pauliNSupport_eq_repr_support`, `QuantumInformation.pauliNSupport_zero`,
  `QuantumInformation.pauliNSupport_eq_empty_iff`, `QuantumInformation.pauliNSupport_pauliNMat`,
  `QuantumInformation.pauliNSupport_smul_ne_zero`, `QuantumInformation.pauliNSupport_add_subset`,
  `QuantumInformation.pauliNSupport_conjTranspose`, `QuantumInformation.eq_sum_pauliNSupport`:
  finite Pauli support and restricted Pauli expansion, with concrete one- and two-qubit witnesses.

## References

* Sarah Chehade, Andrew Vlasic, Rebekah Herrman, Rick Mukherjee, *Pauli Supported Invariants for
  Periodic Graphs-Derived Hamiltonians*, arXiv:2609.14209 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix MatrixGroups

namespace QuantumInformation

/-! ### Normalized Hilbert–Schmidt inner product -/

section NormalizedHSInner

variable {ι : Type*} [Fintype ι]

/-- Normalized Hilbert–Schmidt inner product $|\iota|^{-1} \mathrm{tr}(A^{\dagger} B)$ on complex
matrices indexed by a finite type `ι` (conjugate-linear in the first argument and linear in the
second). -/
noncomputable def normalizedHSInner (A B : Matrix ι ι ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * (Aᴴ * B).trace

/-- Definitional formula for `normalizedHSInner`. -/
theorem normalizedHSInner_def (A B : Matrix ι ι ℂ) :
    normalizedHSInner A B = (Fintype.card ι : ℂ)⁻¹ * (Aᴴ * B).trace := by
  rfl

@[simp, grind =]
theorem normalizedHSInner_zero_left (B : Matrix ι ι ℂ) :
    normalizedHSInner 0 B = 0 := by
  simp [normalizedHSInner_def]

@[simp, grind =]
theorem normalizedHSInner_zero_right (A : Matrix ι ι ℂ) :
    normalizedHSInner A 0 = 0 := by
  simp [normalizedHSInner_def]

/-- Additivity of `normalizedHSInner` in the left argument. -/
theorem normalizedHSInner_add_left (A₁ A₂ B : Matrix ι ι ℂ) :
    normalizedHSInner (A₁ + A₂) B = normalizedHSInner A₁ B + normalizedHSInner A₂ B := by
  simp [normalizedHSInner_def, add_mul, mul_add]

/-- Additivity of `normalizedHSInner` in the right argument. -/
theorem normalizedHSInner_add_right (A B₁ B₂ : Matrix ι ι ℂ) :
    normalizedHSInner A (B₁ + B₂) = normalizedHSInner A B₁ + normalizedHSInner A B₂ := by
  simp [normalizedHSInner_def, mul_add]

@[simp, grind =]
theorem normalizedHSInner_neg_left (A B : Matrix ι ι ℂ) :
    normalizedHSInner (-A) B = -normalizedHSInner A B := by
  simp [normalizedHSInner_def]

@[simp, grind =]
theorem normalizedHSInner_neg_right (A B : Matrix ι ι ℂ) :
    normalizedHSInner A (-B) = -normalizedHSInner A B := by
  simp [normalizedHSInner_def]

/-- Subtractivity of `normalizedHSInner` in the left argument. -/
theorem normalizedHSInner_sub_left (A₁ A₂ B : Matrix ι ι ℂ) :
    normalizedHSInner (A₁ - A₂) B = normalizedHSInner A₁ B - normalizedHSInner A₂ B := by
  simp [sub_eq_add_neg, normalizedHSInner_add_left]

/-- Subtractivity of `normalizedHSInner` in the right argument. -/
theorem normalizedHSInner_sub_right (A B₁ B₂ : Matrix ι ι ℂ) :
    normalizedHSInner A (B₁ - B₂) = normalizedHSInner A B₁ - normalizedHSInner A B₂ := by
  simp [sub_eq_add_neg, normalizedHSInner_add_right]

/-- Conjugate-linearity of `normalizedHSInner` in the left argument. -/
@[simp, grind =]
theorem normalizedHSInner_smul_left (c : ℂ) (A B : Matrix ι ι ℂ) :
    normalizedHSInner (c • A) B = star c * normalizedHSInner A B := by
  simp only [normalizedHSInner_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- Linearity of `normalizedHSInner` in the right argument. -/
@[simp, grind =]
theorem normalizedHSInner_smul_right (c : ℂ) (A B : Matrix ι ι ℂ) :
    normalizedHSInner A (c • B) = c * normalizedHSInner A B := by
  simp only [normalizedHSInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Finite-sum additivity of `normalizedHSInner` in the left argument. -/
theorem normalizedHSInner_sum_left {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (B : Matrix ι ι ℂ) :
    normalizedHSInner (∑ i ∈ s, f i) B = ∑ i ∈ s, normalizedHSInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, normalizedHSInner_add_left, ih]

/-- Finite-sum additivity of `normalizedHSInner` in the right argument. -/
theorem normalizedHSInner_sum_right {κ : Type*} (s : Finset κ) (A : Matrix ι ι ℂ)
    (f : κ → Matrix ι ι ℂ) :
    normalizedHSInner A (∑ i ∈ s, f i) = ∑ i ∈ s, normalizedHSInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, normalizedHSInner_add_right, ih]

/-- Conjugate symmetry of the normalized Hilbert–Schmidt inner product. -/
theorem normalizedHSInner_conj_symm (A B : Matrix ι ι ℂ) :
    star (normalizedHSInner A B) = normalizedHSInner B A := by
  rw [normalizedHSInner_def, normalizedHSInner_def, star_mul', star_inv₀, star_natCast,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Unitary conjugation invariance of the normalized Hilbert–Schmidt inner product. -/
theorem normalizedHSInner_unitary_conj [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    normalizedHSInner (U * A * Uᴴ) (U * B * Uᴴ) = normalizedHSInner A B := by
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  rw [normalizedHSInner_def, normalizedHSInner_def]
  congr 1
  calc
    ((U * A * Uᴴ)ᴴ * (U * B * Uᴴ)).trace
      = (U * (Aᴴ * ((Uᴴ * U) * B)) * Uᴴ).trace := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (U * (Aᴴ * B) * Uᴴ).trace := by rw [hU', Matrix.one_mul]
    _ = ((Uᴴ * U) * (Aᴴ * B)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (Aᴴ * B).trace := by rw [hU', Matrix.one_mul]

/-- The real part of `normalizedHSInner A A` is nonnegative for every matrix `A`. -/
theorem normalizedHSInner_self_re_nonneg (A : Matrix ι ι ℂ) :
    0 ≤ (normalizedHSInner A A).re := by
  rw [normalizedHSInner_def]
  have hreal : ((Fintype.card ι : ℂ)⁻¹ * (Aᴴ * A).trace).re =
      (Fintype.card ι : ℝ)⁻¹ * (Aᴴ * A).trace.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hreal]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simpa [LieAlgebra.Unitary.traceBilinForm_apply] using
      LieAlgebra.Unitary.traceBilinForm_self_nonneg A)

/-- Definiteness of `normalizedHSInner`: `normalizedHSInner A A = 0` if and only if `A = 0`. -/
theorem normalizedHSInner_self_eq_zero_iff (A : Matrix ι ι ℂ) :
    normalizedHSInner A A = 0 ↔ A = 0 := by
  refine ⟨fun hA ↦ ?_, fun h ↦ by rw [h, normalizedHSInner_zero_left]⟩
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim A 0
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    have hcard : (Fintype.card ι : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [normalizedHSInner_def, mul_eq_zero] at hA
    have hre : LieAlgebra.Unitary.traceBilinForm ι A A = 0 := by
      rw [LieAlgebra.Unitary.traceBilinForm_apply, hA.resolve_left hcard, Complex.zero_re]
    exact (LieAlgebra.Unitary.traceBilinForm_self_eq_zero_iff A).mp hre

/-- Explicit formula for `normalizedHSInner` on $n$-qubit matrices indexed by `Fin n → Bool`. -/
theorem normalizedHSInner_eq_div_two_pow {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normalizedHSInner A B = ((2 ^ n : ℂ)⁻¹) * (Aᴴ * B).trace := by
  rw [normalizedHSInner_def]
  congr 2
  simp [Fintype.card_pi]

end NormalizedHSInner

/-! ### Trace, orthonormality, and unitary Lie algebra membership of $n$-qubit Pauli matrices -/

section PauliTraceOrthonormality

lemma trace_pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z).trace =
      if x = (fun _ ↦ false) ∧ z = (fun _ ↦ false) then pauliPhase k * (2 ^ n : ℂ) else 0 := by
  have htrace :
      (pauliNMat k x z).trace =
        pauliPhase k * ∏ i : Fin n, (pauliBitMat (x i) (z i)).trace := by
    simp only [Matrix.trace, Matrix.diag, pauliNMat_def]
    rw [← Finset.mul_sum, ← Fintype.prod_sum fun i b ↦
      pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Fintype.sum_equiv finTwoEquiv.symm
      (fun b ↦ pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b))
      (fun b' ↦ pauliBitMat (x i) (z i) b' b') (fun _ ↦ rfl)
  rw [htrace]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hex : ∃ i : Fin n, ¬ (x i = false ∧ z i = false) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ j : Fin n, (pauliBitMat (x j) (z j)).trace) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hx : x i <;> cases hz : z i
      · exact absurd ⟨hx, hz⟩ hi
      · simp [Matrix.trace, Fin.sum_univ_two]
      · simp [Matrix.trace, Fin.sum_univ_two]
      · simp [Matrix.trace, Fin.sum_univ_two]
    rw [hprod, mul_zero]

/-- Every unphased $n$-qubit Pauli matrix `pauliNMat 0 x z` is Hermitian. -/
lemma pauliNMat_zero_isHermitian {n : ℕ} (x z : Fin n → Bool) :
    (pauliNMat 0 x z).IsHermitian := by
  change (pauliNMat 0 x z)ᴴ = pauliNMat 0 x z
  rw [pauliNMat_conjTranspose, neg_zero]

private lemma xor_fun_eq_false_iff {n : ℕ} (u v : Fin n → Bool) :
    (fun i ↦ xor (u i) (v i)) = (fun _ ↦ false) ↔ u = v := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; funext i; exact Bool.xor_self _⟩
  have hi := congrFun h i
  cases hu : u i <;> cases hv : v i <;> simp_all

/-- Hilbert–Schmidt trace orthogonality of unphased $n$-qubit Pauli matrices. -/
lemma trace_pauliNMat_conjTranspose_mul {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    ((pauliNMat 0 x₁ z₁)ᴴ * pauliNMat 0 x₂ z₂).trace =
      if x₁ = x₂ ∧ z₁ = z₂ then (2 ^ n : ℂ) else 0 := by
  rw [pauliNMat_conjTranspose, neg_zero, pauliNMat_mul, trace_pauliNMat]
  simp only [xor_fun_eq_false_iff]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hz : ∀ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₁ i) (z₁ i) = 0 := fun i ↦
      pauliMulPhase_self _ _
    simp_rw [hz, Finset.sum_const_zero, add_zero, pauliPhase_zero, one_mul]
  · rfl

/-- Orthonormality of unphased $n$-qubit Pauli matrices under the normalized Hilbert–Schmidt inner
product. -/
@[simp]
theorem normalizedHSInner_pauliNMat {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    normalizedHSInner (pauliNMat 0 x₁ z₁) (pauliNMat 0 x₂ z₂) =
      if x₁ = x₂ ∧ z₁ = z₂ then 1 else 0 := by
  rw [normalizedHSInner_eq_div_two_pow, trace_pauliNMat_conjTranspose_mul]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  · exact mul_zero _

/-- Multiplying any unphased $n$-qubit Pauli matrix by $i$ yields a skew-Hermitian matrix in
$\mathfrak{u}(2^n)$. -/
lemma I_smul_pauliNMat_mem_u {n : ℕ} (x z : Fin n → Bool) :
    Complex.I • pauliNMat 0 x z ∈ LieAlgebra.Unitary.u (Fin n → Bool) := by
  rw [LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_smul, (pauliNMat_zero_isHermitian x z).eq,
    Complex.star_def, Complex.conj_I, neg_smul]

/-- Multiplying any unphased $n$-qubit Pauli matrix by $-i$ yields a skew-Hermitian matrix in
$\mathfrak{u}(2^n)$. -/
lemma neg_I_smul_pauliNMat_mem_u {n : ℕ} (x z : Fin n → Bool) :
    (-Complex.I) • pauliNMat 0 x z ∈ LieAlgebra.Unitary.u (Fin n → Bool) := by
  rw [LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_smul, (pauliNMat_zero_isHermitian x z).eq,
    Complex.star_def, map_neg, Complex.conj_I, neg_neg, neg_smul, neg_neg]

/-- Multiplying any non-identity unphased $n$-qubit Pauli matrix by $i$ yields a traceless
skew-Hermitian matrix in $\mathfrak{su}(2^n)$. -/
lemma I_smul_pauliNMat_mem_su {n : ℕ} {x z : Fin n → Bool}
    (hne : ¬ (x = (fun _ ↦ false) ∧ z = (fun _ ↦ false))) :
    Complex.I • pauliNMat 0 x z ∈ LieAlgebra.Unitary.su (Fin n → Bool) := by
  rw [LieAlgebra.Unitary.mem_su_iff_mem_u_and_trace_eq_zero]
  refine ⟨I_smul_pauliNMat_mem_u x z, ?_⟩
  rw [Matrix.trace_smul, smul_eq_mul, trace_pauliNMat,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, mul_zero]

/-- Multiplying any non-identity unphased $n$-qubit Pauli matrix by $-i$ yields a traceless
skew-Hermitian matrix in $\mathfrak{su}(2^n)$. -/
lemma neg_I_smul_pauliNMat_mem_su {n : ℕ} {x z : Fin n → Bool}
    (hne : ¬ (x = (fun _ ↦ false) ∧ z = (fun _ ↦ false))) :
    (-Complex.I) • pauliNMat 0 x z ∈ LieAlgebra.Unitary.su (Fin n → Bool) := by
  rw [LieAlgebra.Unitary.mem_su_iff_mem_u_and_trace_eq_zero]
  refine ⟨neg_I_smul_pauliNMat_mem_u x z, ?_⟩
  rw [Matrix.trace_smul, smul_eq_mul, trace_pauliNMat,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, mul_zero]

end PauliTraceOrthonormality

/-! ### Pauli coefficients, `Module.Basis`, expansion, and support -/

section PauliExpansion

/-- Pauli expansion coefficient $\langle P_{x, z}, A \rangle_{\mathrm{HS}}$ of an $n$-qubit matrix
`A` along the unphased Pauli matrix `pauliNMat 0 x z`. -/
noncomputable def pauliNCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) : ℂ :=
  normalizedHSInner (pauliNMat 0 x z) A

/-- Definitional formula for `pauliNCoeff`. -/
theorem pauliNCoeff_def {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff A x z = normalizedHSInner (pauliNMat 0 x z) A := by
  rfl

@[simp, grind =]
lemma pauliNCoeff_zero {n : ℕ} (x z : Fin n → Bool) :
    pauliNCoeff (n := n) 0 x z = 0 := by
  rw [pauliNCoeff_def, normalizedHSInner_zero_right]

@[simp, grind =]
lemma pauliNCoeff_add {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff (A + B) x z = pauliNCoeff A x z + pauliNCoeff B x z := by
  rw [pauliNCoeff_def, normalizedHSInner_add_right, pauliNCoeff_def, pauliNCoeff_def]

@[simp, grind =]
lemma pauliNCoeff_neg {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff (-A) x z = -pauliNCoeff A x z := by
  rw [pauliNCoeff_def, normalizedHSInner_neg_right, pauliNCoeff_def]

@[simp, grind =]
lemma pauliNCoeff_sub {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff (A - B) x z = pauliNCoeff A x z - pauliNCoeff B x z := by
  rw [pauliNCoeff_def, normalizedHSInner_sub_right, pauliNCoeff_def, pauliNCoeff_def]

@[simp, grind =]
lemma pauliNCoeff_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff (c • A) x z = c * pauliNCoeff A x z := by
  rw [pauliNCoeff_def, normalizedHSInner_smul_right, pauliNCoeff_def]

/-- Finite-sum additivity of `pauliNCoeff`. -/
lemma pauliNCoeff_sum {n : ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x z : Fin n → Bool) :
    pauliNCoeff (∑ i ∈ s, f i) x z = ∑ i ∈ s, pauliNCoeff (f i) x z := by
  rw [pauliNCoeff_def, normalizedHSInner_sum_right]
  rfl

@[simp, grind =]
lemma pauliNCoeff_pauliNMat {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNCoeff (pauliNMat 0 x₁ z₁) x₂ z₂ = if x₁ = x₂ ∧ z₁ = z₂ then 1 else 0 := by
  rw [pauliNCoeff_def, normalizedHSInner_pauliNMat]
  by_cases h : x₁ = x₂ ∧ z₁ = z₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (x₂ = x₁ ∧ z₂ = z₁) := fun ⟨hx, hz⟩ ↦ h ⟨hx.symm, hz.symm⟩
    simp [h, h']

/-- Taking the conjugate transpose of `A` conjugates every Pauli expansion coefficient. -/
lemma pauliNCoeff_conjTranspose {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff Aᴴ x z = star (pauliNCoeff A x z) := by
  rw [pauliNCoeff_def, pauliNCoeff_def, normalizedHSInner_conj_symm, normalizedHSInner_def,
    normalizedHSInner_def]
  congr 1
  rw [(pauliNMat_zero_isHermitian x z).eq, Matrix.trace_mul_comm]

/-- Every Pauli coefficient of a Hermitian matrix is real (has zero imaginary part). -/
lemma pauliNCoeff_conj_of_isHermitian {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : A.IsHermitian) (x z : Fin n → Bool) :
    (pauliNCoeff A x z).im = 0 := by
  have hstar : star (pauliNCoeff A x z) = pauliNCoeff A x z := by
    rw [← pauliNCoeff_conjTranspose, hA.eq]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Every Pauli coefficient of a skew-Hermitian matrix in $\mathfrak{u}(2^n)$ is purely imaginary
(has zero real part). -/
lemma pauliNCoeff_re_eq_zero_of_mem_u {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : A ∈ LieAlgebra.Unitary.u (Fin n → Bool)) (x z : Fin n → Bool) :
    (pauliNCoeff A x z).re = 0 := by
  have hstar : star (pauliNCoeff A x z) = -pauliNCoeff A x z := by
    rw [← pauliNCoeff_conjTranspose, LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hA,
      pauliNCoeff_neg]
  have hre := congrArg Complex.re hstar
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

private lemma sum_pauliNCoeff_smul_pauliNMat {n : ℕ}
    (c : (Fin n → Bool) × (Fin n → Bool) → ℂ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (∑ q : (Fin n → Bool) × (Fin n → Bool),
      pauliNCoeff (c q • pauliNMat 0 q.1 q.2) p.1 p.2) = c p := by
  have hcongr :
      (∑ q : (Fin n → Bool) × (Fin n → Bool),
        pauliNCoeff (c q • pauliNMat 0 q.1 q.2) p.1 p.2) =
        ∑ q : (Fin n → Bool) × (Fin n → Bool), if q = p then c q else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pauliNCoeff_smul, pauliNCoeff_pauliNMat]
    simp only [← Prod.ext_iff]
    split_ifs <;> simp
  rw [hcongr]
  simp

/-- The $4^n$ unphased $n$-qubit Pauli matrices are $\mathbb{C}$-linearly independent. -/
theorem linearIndependent_pauliNMat (n : ℕ) :
    LinearIndependent ℂ
      (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ pauliNMat 0 p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have hcoeff := congrArg (fun M ↦ pauliNCoeff M q.1 q.2) hg
  rw [pauliNCoeff_sum, pauliNCoeff_zero, sum_pauliNCoeff_smul_pauliNMat] at hcoeff
  exact hcoeff

private lemma card_pauliIndex_eq_finrank (n : ℕ) :
    Fintype.card ((Fin n → Bool) × (Fin n → Bool)) =
      Module.finrank ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]

/-- The $\mathbb{C}$-vector space basis of $n$-qubit matrices
`Matrix (Fin n → Bool) (Fin n → Bool) ℂ` consisting of the $4^n$ unphased Pauli matrices
`pauliNMat 0 p.1 p.2`. -/
noncomputable def pauliNBasis (n : ℕ) :
    Module.Basis ((Fin n → Bool) × (Fin n → Bool)) ℂ
      (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliNMat n)
    (card_pauliIndex_eq_finrank n)

@[simp, grind =]
theorem pauliNBasis_apply (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    pauliNBasis n p = pauliNMat 0 p.1 p.2 := by
  change (basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliNMat n)
    (card_pauliIndex_eq_finrank n)) p = pauliNMat 0 p.1 p.2
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The coordinates of any matrix `A` in `pauliNBasis n` are its Pauli coefficients
`pauliNCoeff A p.1 p.2`. -/
@[simp, grind =]
theorem pauliNBasis_repr_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    (pauliNBasis n).repr A p = pauliNCoeff A p.1 p.2 := by
  have hrepr := congrArg (fun M ↦ pauliNCoeff M p.1 p.2) ((pauliNBasis n).sum_repr A)
  rw [pauliNCoeff_sum] at hrepr
  simp_rw [pauliNBasis_apply] at hrepr
  rw [sum_pauliNCoeff_smul_pauliNMat] at hrepr
  exact hrepr

/-- Pauli expansion of an arbitrary $n$-qubit complex matrix. -/
theorem eq_sum_pauliNCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ p : (Fin n → Bool) × (Fin n → Bool),
      pauliNCoeff A p.1 p.2 • pauliNMat 0 p.1 p.2 := by
  simpa only [pauliNBasis_repr_apply, pauliNBasis_apply] using ((pauliNBasis n).sum_repr A).symm

/-- Uniqueness of Pauli expansion coefficients. -/
theorem pauliNCoeff_unique {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (c : (Fin n → Bool) × (Fin n → Bool) → ℂ)
    (hA : A = ∑ p, c p • pauliNMat 0 p.1 p.2)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    c p = pauliNCoeff A p.1 p.2 := by
  rw [hA, pauliNCoeff_sum, sum_pauliNCoeff_smul_pauliNMat]

/-- Parseval identity for the normalized Hilbert–Schmidt inner product in the Pauli basis. -/
theorem normalizedHSInner_eq_sum_pauliNCoeff {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normalizedHSInner A B =
      ∑ p : (Fin n → Bool) × (Fin n → Bool),
        star (pauliNCoeff A p.1 p.2) * pauliNCoeff B p.1 p.2 := by
  conv_lhs => rw [eq_sum_pauliNCoeff A]
  rw [normalizedHSInner_sum_left]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [normalizedHSInner_smul_left, ← pauliNCoeff_def]

/-- A complex $n$-qubit matrix is Hermitian if and only if all its Pauli coefficients are real. -/
theorem isHermitian_iff_forall_pauliNCoeff_im_eq_zero {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A.IsHermitian ↔ ∀ x z : Fin n → Bool, (pauliNCoeff A x z).im = 0 := by
  refine ⟨fun hA x z ↦ pauliNCoeff_conj_of_isHermitian hA x z, fun him ↦ ?_⟩
  change Aᴴ = A
  conv_lhs => rw [eq_sum_pauliNCoeff A]
  conv_rhs => rw [eq_sum_pauliNCoeff A]
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (pauliNMat_zero_isHermitian p.1 p.2).eq]
  congr 1
  exact Complex.ext (by simp) (by simp [him p.1 p.2])

/-- A complex $n$-qubit matrix lies in $\mathfrak{u}(2^n)$ if and only if all its Pauli
coefficients are purely imaginary. -/
theorem mem_u_iff_forall_pauliNCoeff_re_eq_zero {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A ∈ LieAlgebra.Unitary.u (Fin n → Bool) ↔ ∀ x z : Fin n → Bool, (pauliNCoeff A x z).re = 0 := by
  refine ⟨fun hA x z ↦ pauliNCoeff_re_eq_zero_of_mem_u hA x z, fun hre ↦ ?_⟩
  rw [LieAlgebra.Unitary.mem_u]
  conv_lhs => rw [eq_sum_pauliNCoeff A]
  conv_rhs => rw [eq_sum_pauliNCoeff A]
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (pauliNMat_zero_isHermitian p.1 p.2).eq, ← neg_smul]
  congr 1
  exact Complex.ext (by simp [hre p.1 p.2]) (by simp)

/-- The finite set of Pauli indices `(x, z)` at which an $n$-qubit matrix `A` has nonzero Pauli
expansion coefficient. -/
noncomputable def pauliNSupport {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.filter fun p ↦ pauliNCoeff A p.1 p.2 ≠ 0

@[simp, grind =]
lemma mem_pauliNSupport_iff {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {p : (Fin n → Bool) × (Fin n → Bool)} :
    p ∈ pauliNSupport A ↔ pauliNCoeff A p.1 p.2 ≠ 0 := by
  rw [pauliNSupport, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ p, h⟩⟩

/-- `pauliNSupport A` coincides with the `Finsupp.support` of `A` in `pauliNBasis n`. -/
lemma pauliNSupport_eq_repr_support {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliNSupport A = ((pauliNBasis n).repr A).support := by
  ext p
  simp

@[simp, grind =]
lemma pauliNSupport_zero {n : ℕ} :
    pauliNSupport (n := n) 0 = ∅ := by
  ext p
  simp

/-- The Pauli support of `A` is empty if and only if `A = 0`. -/
lemma pauliNSupport_eq_empty_iff {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    pauliNSupport A = ∅ ↔ A = 0 := by
  rw [pauliNSupport_eq_repr_support, Finsupp.support_eq_empty, map_eq_zero_iff _
    (pauliNBasis n).repr.injective]

@[simp, grind =]
lemma pauliNSupport_pauliNMat {n : ℕ} (x z : Fin n → Bool) :
    pauliNSupport (pauliNMat 0 x z) = {(x, z)} := by
  ext p
  rw [mem_pauliNSupport_iff, pauliNCoeff_pauliNMat, Finset.mem_singleton]
  by_cases hp : p = (x, z)
  · subst hp; simp
  · have hne : ¬ (x = p.1 ∧ z = p.2) := fun h ↦ hp (Prod.ext h.1.symm h.2.symm)
    simp [hp, hne]

/-- Scaling by a nonzero complex scalar preserves the Pauli support. -/
lemma pauliNSupport_smul_ne_zero {n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliNSupport (c • A) = pauliNSupport A := by
  ext p
  simp [hc]

/-- The Pauli support of a sum is contained in the union of the Pauli supports of its summands. -/
lemma pauliNSupport_add_subset {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliNSupport (A + B) ⊆ pauliNSupport A ∪ pauliNSupport B := by
  intro p hp
  rw [mem_pauliNSupport_iff, pauliNCoeff_add] at hp
  rw [Finset.mem_union, mem_pauliNSupport_iff, mem_pauliNSupport_iff]
  by_contra h
  push Not at h
  exact hp (by rw [h.1, h.2, add_zero])

/-- Taking the conjugate transpose preserves the Pauli support. -/
@[simp]
lemma pauliNSupport_conjTranspose {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliNSupport Aᴴ = pauliNSupport A := by
  ext p
  rw [mem_pauliNSupport_iff, mem_pauliNSupport_iff, pauliNCoeff_conjTranspose, star_ne_zero]

/-- Pauli expansion of `A` restricted to its finite Pauli support `pauliNSupport A`. -/
lemma eq_sum_pauliNSupport {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ p ∈ pauliNSupport A, pauliNCoeff A p.1 p.2 • pauliNMat 0 p.1 p.2 := by
  conv_lhs => rw [eq_sum_pauliNCoeff A]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  rw [mem_pauliNSupport_iff, not_not] at hp
  rw [hp, zero_smul]

end PauliExpansion

/-! ### Concrete one- and two-qubit witnesses -/

section Witnesses

private lemma pauliNSupport_two_term {n : ℕ} {p₁ p₂ : (Fin n → Bool) × (Fin n → Bool)}
    (hne : p₁ ≠ p₂) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    pauliNSupport (c₁ • pauliNMat 0 p₁.1 p₁.2 + c₂ • pauliNMat 0 p₂.1 p₂.2) = {p₁, p₂} := by
  ext p
  rw [mem_pauliNSupport_iff, pauliNCoeff_add, pauliNCoeff_smul, pauliNCoeff_smul,
    pauliNCoeff_pauliNMat, pauliNCoeff_pauliNMat, Finset.mem_insert, Finset.mem_singleton]
  simp only [← Prod.ext_iff]
  by_cases hp1 : p = p₁
  · subst hp1; simp [hne.symm, hc₁]
  · by_cases hp2 : p = p₂
    · subst hp2; simp [hne, hc₂]
    · simp [hp1, hp2, Ne.symm hp1, Ne.symm hp2]

/-- Non-degenerate one-qubit witness: the Hermitian combination $X + 2 Z$ has Pauli support
$\{(X), (Z)\}$. -/
theorem pauliNSupport_oneQubit_XZ_sum :
    pauliNSupport
      (pauliNMat (n := 1) 0 (fun _ ↦ true) (fun _ ↦ false) +
        (2 : ℂ) • pauliNMat (n := 1) 0 (fun _ ↦ false) (fun _ ↦ true)) =
      {((fun _ ↦ true), (fun _ ↦ false)), ((fun _ ↦ false), (fun _ ↦ true))} := by
  have hne : ((fun _ : Fin 1 ↦ true), (fun _ : Fin 1 ↦ false)) ≠
      ((fun _ : Fin 1 ↦ false), (fun _ : Fin 1 ↦ true)) := by
    intro h; have h1 := congrFun (congrArg Prod.fst h) 0; simp at h1
  simpa using pauliNSupport_two_term (n := 1) hne (c₁ := 1) (c₂ := 2) one_ne_zero (by norm_num)

/-- The one-qubit Pauli combination $X + 2 Z$ has Pauli support of cardinality $2$. -/
theorem card_pauliNSupport_oneQubit_XZ_sum :
    (pauliNSupport
      (pauliNMat (n := 1) 0 (fun _ ↦ true) (fun _ ↦ false) +
        (2 : ℂ) • pauliNMat (n := 1) 0 (fun _ ↦ false) (fun _ ↦ true))).card = 2 := by
  rw [pauliNSupport_oneQubit_XZ_sum, Finset.card_pair]
  intro h; have h1 := congrFun (congrArg Prod.fst h) 0; simp at h1

/-- The one-qubit Pauli combination $X + 2 Z$ is Hermitian. -/
theorem isHermitian_oneQubit_XZ_sum :
    (pauliNMat (n := 1) 0 (fun _ ↦ true) (fun _ ↦ false) +
      (2 : ℂ) • pauliNMat (n := 1) 0 (fun _ ↦ false) (fun _ ↦ true)).IsHermitian := by
  rw [isHermitian_iff_forall_pauliNCoeff_im_eq_zero]
  intro x z
  rw [pauliNCoeff_add, pauliNCoeff_smul, pauliNCoeff_pauliNMat, pauliNCoeff_pauliNMat]
  split_ifs <;> simp

/-- Non-degenerate two-qubit witness: the complex combination $X \otimes Z + i (Y \otimes I)$ has
exact two-element Pauli support. -/
theorem pauliNSupport_twoQubit_mixed_sum :
    pauliNSupport
      (pauliNMat (n := 2) 0 ![true, false] ![false, true] +
        Complex.I • pauliNMat (n := 2) 0 ![true, false] ![true, false]) =
      {(![true, false], ![false, true]), (![true, false], ![true, false])} := by
  have hne : ((![true, false] : Fin 2 → Bool), (![false, true] : Fin 2 → Bool)) ≠
      (![true, false], ![true, false]) := by
    intro h; have h1 := congrFun (congrArg Prod.snd h) 0; simp at h1
  simpa using pauliNSupport_two_term (n := 2) hne (c₁ := 1) (c₂ := Complex.I)
    one_ne_zero Complex.I_ne_zero

/-- The two-qubit combination $X \otimes Z + i (Y \otimes I)$ has Pauli support of cardinality $2$.
-/
theorem card_pauliNSupport_twoQubit_mixed_sum :
    (pauliNSupport
      (pauliNMat (n := 2) 0 ![true, false] ![false, true] +
        Complex.I • pauliNMat (n := 2) 0 ![true, false] ![true, false])).card = 2 := by
  rw [pauliNSupport_twoQubit_mixed_sum, Finset.card_pair]
  intro h; have h1 := congrFun (congrArg Prod.snd h) 0; simp at h1

/-- The two-qubit combination $X \otimes Z + i (Y \otimes I)$ is not Hermitian, witnessing the
sharpness of the real-Pauli-coefficient criterion. -/
theorem not_isHermitian_twoQubit_mixed_sum :
    ¬ (pauliNMat (n := 2) 0 ![true, false] ![false, true] +
        Complex.I • pauliNMat (n := 2) 0 ![true, false] ![true, false]).IsHermitian := by
  intro hH
  have him := pauliNCoeff_conj_of_isHermitian hH ![true, false] ![true, false]
  rw [pauliNCoeff_add, pauliNCoeff_smul, pauliNCoeff_pauliNMat, pauliNCoeff_pauliNMat] at him
  have hne : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := by
    intro h; have h0 := congrFun h 0; simp at h0
  simp [hne] at him

end Witnesses

end QuantumInformation
