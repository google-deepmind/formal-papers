module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumState
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# The Pauli Group, Projective Unitary Group, and Symplectic Structure

This module develops the multi-qubit Pauli operator algebra, Hilbert--Schmidt trace orthogonality
and basis expansion, $\mathbb{F}_2$-symplectic commutation dichotomy, transpose sign rule, center
of the unitary group, and the $Z$--$X$ splitting of the projective Pauli group on `n` qubits under
standard Lean axioms:

1. Bitwise XOR `pauliXor` on `Fin 4` and the single-qubit Pauli cocycle `pauliCocycle` governing
   `pauliSingleMat` and `pauliStringMat` multiplication.
2. Trace orthogonality `trace_pauliStringMat_mul`, $\mathbb{C}$-linear independence
   `linearIndependent_pauliStringMat`, `pauliBasis`, and Hilbert--Schmidt expansion
   `pauli_hs_expansion`.
3. Symplectic equivalences `pauliSymplecticEquiv1` and `pauliSymplecticEquiv`, the standard
   symplectic form `pauliSymplecticForm`, the commutation sign rule
   `pauliStringMat_mul_comm_symplectic`, and the transpose sign rule `pauliStringMat_transpose`.
4. Characterization of the center `Subgroup.center (Matrix.unitaryGroup I ℂ)` as unimodular
   scalar multiples of the identity (`mem_center_unitaryGroup_iff`).
5. The $n$-qubit Pauli group `pauliGroup n`, projective unitary group `ProjectiveUnitary n`,
   quotient Pauli group `quotientPauliGroup n`, cardinality formulas (`4 ^ (n + 1)` and
   `4 ^ n`), symplectic group isomorphism `quotientPauliMulEquiv n`, and $Z$--$X$ direct-product
   splitting (`quotientPauliZSubgroup n` and `quotientPauliXSubgroup n`).

## Main definitions

- `PaperLib.QuantumInformation.pauliXor`, `PaperLib.QuantumInformation.pauliCocycle`,
  `PaperLib.QuantumInformation.pauliBasis`, `PaperLib.QuantumInformation.pauliSymplecticEquiv1`,
  `PaperLib.QuantumInformation.pauliSymplecticEquiv`,
  `PaperLib.QuantumInformation.pauliSymplecticForm`, `PaperLib.QuantumInformation.pauliYCount`.
- `PaperLib.QuantumInformation.pauliStringUnitary`, `PaperLib.QuantumInformation.pauliGroup`,
  `PaperLib.QuantumInformation.ProjectiveUnitary`,
  `PaperLib.QuantumInformation.projectiveUnitaryMk`,
  `PaperLib.QuantumInformation.quotientPauliGroup`, `PaperLib.QuantumInformation.pauliZSubgroup`,
  `PaperLib.QuantumInformation.pauliXSubgroup`,
  `PaperLib.QuantumInformation.quotientPauliZSubgroup`,
  `PaperLib.QuantumInformation.quotientPauliXSubgroup`.

## Main results

- `PaperLib.QuantumInformation.pauliStringMat_mul`,
  `PaperLib.QuantumInformation.trace_pauliStringMat_mul`,
  `PaperLib.QuantumInformation.linearIndependent_pauliStringMat`,
  `PaperLib.QuantumInformation.pauli_hs_expansion`,
  `PaperLib.QuantumInformation.pauliStringMat_mul_comm_symplectic`,
  `PaperLib.QuantumInformation.pauliStringMat_transpose`.
- `PaperLib.QuantumInformation.mem_center_unitaryGroup_iff`,
  `PaperLib.QuantumInformation.natCard_pauliGroup`,
  `PaperLib.QuantumInformation.natCard_quotientPauliGroup`,
  `PaperLib.QuantumInformation.quotientPauliMulEquiv`,
  `PaperLib.QuantumInformation.quotientPauliZSubgroup_sup_quotientPauliXSubgroup`,
  `PaperLib.QuantumInformation.quotientPauliZSubgroup_inf_quotientPauliXSubgroup`.

## References

- D. Gottesman, *Stabilizer Codes and Quantum Error Correction*, Ph.D. thesis, California Institute
  of Technology, 1997 (`arXiv:quant-ph/9705052`).
- A. R. Calderbank, E. M. Rains, P. W. Shor, and N. J. A. Sloane, *Quantum Error Correction and
  Orthogonal Geometry*, Physical Review Letters 78 (1997), 405--408,
  doi:10.1103/PhysRevLett.78.405.
-/

public section

open scoped ComplexOrder Kronecker Matrix

namespace PaperLib
namespace QuantumInformation

section PauliMultiplication

/-- Bitwise XOR on `Fin 4`, corresponding to componentwise addition on
$\{0, 1\}^2 \cong \{0, 1, 2, 3\}$. -/
def pauliXor (a b : Fin 4) : Fin 4 :=
  match a, b with
  | 0, b => b
  | a, 0 => a
  | 1, 2 => 3
  | 2, 1 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | 3, 1 => 2
  | 1, 3 => 2
  | _, _ => 0

/-- Definitional expansion of `pauliXor`. -/
lemma pauliXor_def (a b : Fin 4) :
    pauliXor a b =
      match a, b with
      | 0, b => b
      | a, 0 => a
      | 1, 2 => 3
      | 2, 1 => 3
      | 2, 3 => 1
      | 3, 2 => 1
      | 3, 1 => 2
      | 1, 3 => 2
      | _, _ => 0 := by rfl

@[simp, grind =] lemma pauliXor_zero_left (a : Fin 4) : pauliXor 0 a = a := by fin_cases a <;> rfl

@[simp, grind =] lemma pauliXor_zero_right (a : Fin 4) : pauliXor a 0 = a := by fin_cases a <;> rfl

@[simp, grind =] lemma pauliXor_self (a : Fin 4) : pauliXor a a = 0 := by fin_cases a <;> rfl

@[simp, grind =] lemma pauliXor_one_two : pauliXor 1 2 = 3 := by rfl

@[simp, grind =] lemma pauliXor_two_one : pauliXor 2 1 = 3 := by rfl

@[simp, grind =] lemma pauliXor_two_three : pauliXor 2 3 = 1 := by rfl

@[simp, grind =] lemma pauliXor_three_two : pauliXor 3 2 = 1 := by rfl

@[simp, grind =] lemma pauliXor_three_one : pauliXor 3 1 = 2 := by rfl

@[simp, grind =] lemma pauliXor_one_three : pauliXor 1 3 = 2 := by rfl

/-- `pauliXor` is commutative. -/
lemma pauliXor_comm (a b : Fin 4) : pauliXor a b = pauliXor b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- `pauliXor` is associative. -/
lemma pauliXor_assoc (a b c : Fin 4) :
    pauliXor (pauliXor a b) c = pauliXor a (pauliXor b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- `pauliXor a b = 0` if and only if `a = b`. -/
@[simp]
lemma pauliXor_eq_zero_iff (a b : Fin 4) : pauliXor a b = 0 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Left cancellation for `pauliXor`. -/
@[simp]
lemma pauliXor_self_cancel_left (a b : Fin 4) : pauliXor a (pauliXor a b) = b := by
  rw [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]

/-- Right cancellation for `pauliXor`. -/
@[simp]
lemma pauliXor_self_cancel_right (a b : Fin 4) : pauliXor (pauliXor a b) b = a := by
  rw [pauliXor_assoc, pauliXor_self, pauliXor_zero_right]

/-- Single-qubit Pauli multiplication cocycle $\alpha : \{0, 1, 2, 3\}^2 \to \{1, i, -i\}$ such that
`pauliSingleMat a * pauliSingleMat b = pauliCocycle a b • pauliSingleMat (pauliXor a b)`. -/
noncomputable def pauliCocycle (a b : Fin 4) : ℂ :=
  match a, b with
  | 1, 2 => Complex.I
  | 2, 3 => Complex.I
  | 3, 1 => Complex.I
  | 2, 1 => -Complex.I
  | 3, 2 => -Complex.I
  | 1, 3 => -Complex.I
  | _, _ => 1

/-- Definitional expansion of `pauliCocycle`. -/
lemma pauliCocycle_def (a b : Fin 4) :
    pauliCocycle a b =
      match a, b with
      | 1, 2 => Complex.I
      | 2, 3 => Complex.I
      | 3, 1 => Complex.I
      | 2, 1 => -Complex.I
      | 3, 2 => -Complex.I
      | 1, 3 => -Complex.I
      | _, _ => 1 := by rfl

@[simp, grind =] lemma pauliCocycle_zero_left (a : Fin 4) : pauliCocycle 0 a = 1 := by
  fin_cases a <;> rfl

@[simp, grind =] lemma pauliCocycle_zero_right (a : Fin 4) : pauliCocycle a 0 = 1 := by
  fin_cases a <;> rfl

@[simp, grind =] lemma pauliCocycle_self (a : Fin 4) : pauliCocycle a a = 1 := by
  fin_cases a <;> rfl

@[simp, grind =] lemma pauliCocycle_one_two : pauliCocycle 1 2 = Complex.I := by rfl

@[simp, grind =] lemma pauliCocycle_two_one : pauliCocycle 2 1 = -Complex.I := by rfl

@[simp, grind =] lemma pauliCocycle_two_three : pauliCocycle 2 3 = Complex.I := by rfl

@[simp, grind =] lemma pauliCocycle_three_two : pauliCocycle 3 2 = -Complex.I := by rfl

@[simp, grind =] lemma pauliCocycle_three_one : pauliCocycle 3 1 = Complex.I := by rfl

@[simp, grind =] lemma pauliCocycle_one_three : pauliCocycle 1 3 = -Complex.I := by rfl

/-- Every value of `pauliCocycle` lies in $\{1, -1, i, -i\}$. -/
theorem pauliCocycle_mem_fourthRoots (a b : Fin 4) :
    pauliCocycle a b ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  fin_cases a <;> fin_cases b <;> simp [pauliCocycle_def]

/-- Every value of `pauliCocycle` is a fourth root of unity. -/
theorem pauliCocycle_pow_four (a b : Fin 4) : pauliCocycle a b ^ 4 = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliCocycle_def, pow_succ, Complex.I_mul_I]

/-- Single-qubit Pauli multiplication table:
`pauliSingleMat a * pauliSingleMat b = pauliCocycle a b • pauliSingleMat (pauliXor a b)`. -/
theorem pauliSingleMat_mul (a b : Fin 4) :
    pauliSingleMat a * pauliSingleMat b = pauliCocycle a b • pauliSingleMat (pauliXor a b) := by
  fin_cases a <;> fin_cases b <;> ext x y <;> cases x <;> cases y <;>
    simp [Matrix.mul_apply, pauliCocycle_def, pauliXor_def]

/-- Multi-qubit Pauli string multiplication table:
`pauliStringMat u * pauliStringMat v` equals `(∏ j, pauliCocycle (u j) (v j))` times
`pauliStringMat (fun j ↦ pauliXor (u j) (v j))`. -/
theorem pauliStringMat_mul {n : ℕ} (u v : Fin n → Fin 4) :
    pauliStringMat u * pauliStringMat v =
      (∏ j, pauliCocycle (u j) (v j)) • pauliStringMat (fun j ↦ pauliXor (u j) (v j)) := by
  ext x y
  simp only [pauliStringMat_def, piKronecker_mul, Matrix.smul_apply,
    piKronecker_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [pauliSingleMat_mul, Matrix.smul_apply, smul_eq_mul]

private lemma one_mem_pauliPhaseSet : (1 : ℂ) ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  simp

private lemma mul_mem_pauliPhaseSet {c₁ c₂ : ℂ}
    (hc₁ : c₁ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ))
    (hc₂ : c₂ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) :
    c₁ * c₂ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁ hc₂ ⊢
  rcases hc₁ with rfl | rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl | rfl <;>
    simp

private lemma star_mem_pauliPhaseSet {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) :
    star c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl <;> simp

private lemma pow_four_eq_one_of_mem_pauliPhaseSet {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) : c ^ 4 = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [pow_succ, Complex.I_mul_I]

private lemma norm_eq_one_of_mem_pauliPhaseSet {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) : ‖c‖ = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp

/-- The product of single-qubit Pauli cocycles lies in $\{1, -1, i, -i\}$. -/
theorem prod_pauliCocycle_mem {n : ℕ} (u v : Fin n → Fin 4) :
    (∏ j, pauliCocycle (u j) (v j)) ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  classical
  refine Finset.prod_induction (fun j ↦ pauliCocycle (u j) (v j))
    (fun c ↦ c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ))
    (fun _ _ ha hb ↦ mul_mem_pauliPhaseSet ha hb) one_mem_pauliPhaseSet fun j _ ↦ ?_
  exact pauliCocycle_mem_fourthRoots (u j) (v j)

/-- The product of single-qubit Pauli cocycles is a fourth root of unity. -/
theorem prod_pauliCocycle_pow_four {n : ℕ} (u v : Fin n → Fin 4) :
    (∏ j, pauliCocycle (u j) (v j)) ^ 4 = 1 :=
  pow_four_eq_one_of_mem_pauliPhaseSet (prod_pauliCocycle_mem u v)

end PauliMultiplication

section PauliTraceAndBasis

lemma trace_pauliSingleMat_zero : (pauliSingleMat 0).trace = 2 := by
  simp [Matrix.trace]

@[simp] lemma trace_pauliSingleMat_one : (pauliSingleMat 1).trace = 0 := by
  simp [Matrix.trace]

@[simp] lemma trace_pauliSingleMat_two : (pauliSingleMat 2).trace = 0 := by
  simp [Matrix.trace]

@[simp] lemma trace_pauliSingleMat_three : (pauliSingleMat 3).trace = 0 := by
  simp [Matrix.trace]

/-- Trace of a single-qubit Pauli matrix: `2` for `0` and `0` otherwise. -/
theorem trace_pauliSingleMat (a : Fin 4) :
    (pauliSingleMat a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp

/-- Trace orthogonality for single-qubit Pauli matrices:
`(pauliSingleMat a * pauliSingleMat b).trace = if a = b then 2 else 0`. -/
theorem trace_pauliSingleMat_mul (a b : Fin 4) :
    (pauliSingleMat a * pauliSingleMat b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliSingleMat_mul]

/-- Trace of a multi-qubit Pauli string: `2 ^ n` when `u = 0` and `0` otherwise. -/
theorem trace_pauliStringMat {n : ℕ} (u : Fin n → Fin 4) :
    (pauliStringMat u).trace = if u = 0 then (2 : ℂ) ^ n else 0 := by
  rw [pauliStringMat_def, trace_piKronecker]
  simp_rw [trace_pauliSingleMat]
  by_cases hu : u = 0
  · subst hu; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    simp only [Pi.zero_apply] at hj
    simp only [hu, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Hilbert--Schmidt trace orthogonality of multi-qubit Pauli strings:
`(pauliStringMat u * pauliStringMat v).trace = if u = v then (2 : ℂ) ^ n else 0`. -/
theorem trace_pauliStringMat_mul {n : ℕ} (u v : Fin n → Fin 4) :
    (pauliStringMat u * pauliStringMat v).trace = if u = v then (2 : ℂ) ^ n else 0 := by
  rw [pauliStringMat_mul, Matrix.trace_smul, trace_pauliStringMat]
  by_cases huv : u = v
  · subst huv
    simp [show (fun j : Fin n ↦ (0 : Fin 4)) = 0 from rfl]
  · have hne : (fun j ↦ pauliXor (u j) (v j)) ≠ 0 := fun h ↦ huv <| funext fun j ↦ by
      have hj := congrFun h j
      exact (pauliXor_eq_zero_iff (u j) (v j)).mp hj
    simp [huv, hne]

/-- The $4^n$ multi-qubit Pauli strings `{pauliStringMat u}` are $\mathbb{C}$-linearly
independent. -/
theorem linearIndependent_pauliStringMat (n : ℕ) :
    LinearIndependent ℂ (pauliStringMat (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc v
  have htr : (pauliStringMat v * ∑ u, c u • pauliStringMat u).trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  rw [Finset.mul_sum, Matrix.trace_sum] at htr
  have hsum : (∑ u : Fin n → Fin 4, c u * (if v = u then (2 : ℂ) ^ n else 0)) = 0 := by
    simpa [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliStringMat_mul] using htr
  rw [Finset.sum_eq_single v] at hsum
  · simp only [↓reduceIte, mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq,
      false_and, or_false] at hsum
    exact hsum
  · intro u _ huv
    simp [Ne.symm huv]
  · intro hmem; exact absurd (Finset.mem_univ v) hmem

/-- The $4^n$ Pauli strings form a $\mathbb{C}$-vector-space basis of
`Matrix (Fin n → Bool) (Fin n → Bool) ℂ`. -/
noncomputable def pauliBasis (n : ℕ) :
    Module.Basis (Fin n → Fin 4) ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliStringMat n) <| by
    rw [Fintype.card_fun, Fintype.card_fin, Module.finrank_matrix, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, ← pow_add, ← two_mul, mul_comm, pow_mul]
    norm_num

/-- Evaluating `pauliBasis n` at `u` returns `pauliStringMat u`. -/
@[simp]
lemma pauliBasis_apply (n : ℕ) (u : Fin n → Fin 4) :
    pauliBasis n u = pauliStringMat u := by
  rw [pauliBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Hilbert--Schmidt Pauli expansion of any $n$-qubit matrix `M`:
`M = ((2 : ℂ)⁻¹ ^ n) • ∑ u, (pauliStringMat u * M).trace • pauliStringMat u`. -/
theorem pauli_hs_expansion {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    M = ((2 : ℂ)⁻¹ ^ n) • ∑ u : Fin n → Fin 4, (pauliStringMat u * M).trace • pauliStringMat u := by
  have hexp : ∑ u : Fin n → Fin 4, (pauliBasis n).repr M u • pauliStringMat u = M := by
    simpa only [pauliBasis_apply] using (pauliBasis n).sum_repr M
  have hcoeff (v : Fin n → Fin 4) :
      (pauliBasis n).repr M v = ((2 : ℂ)⁻¹ ^ n) * (pauliStringMat v * M).trace := by
    have htr : (pauliStringMat v * M).trace =
        (pauliStringMat v * ∑ u, (pauliBasis n).repr M u • pauliStringMat u).trace := by
      nth_rw 1 [← hexp]
    rw [Finset.mul_sum, Matrix.trace_sum] at htr
    have hsum : (pauliStringMat v * M).trace =
        ∑ u : Fin n → Fin 4, (pauliBasis n).repr M u * (if v = u then (2 : ℂ) ^ n else 0) := by
      simpa [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliStringMat_mul] using htr
    rw [Finset.sum_eq_single v] at hsum
    · simp only [↓reduceIte] at hsum
      have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      rw [hsum, inv_pow, mul_comm _ ((2 : ℂ) ^ n), inv_mul_cancel_left₀ h2]
    · intro u _ huv; simp [Ne.symm huv]
    · intro hmem; exact absurd (Finset.mem_univ v) hmem
  calc
    M = ∑ u : Fin n → Fin 4, (pauliBasis n).repr M u • pauliStringMat u := hexp.symm
    _ = ∑ u : Fin n → Fin 4, (((2 : ℂ)⁻¹ ^ n) * (pauliStringMat u * M).trace) •
          pauliStringMat u := by
      refine Finset.sum_congr rfl fun u _ ↦ by rw [hcoeff u]
    _ = ((2 : ℂ)⁻¹ ^ n) • ∑ u : Fin n → Fin 4,
          (pauliStringMat u * M).trace • pauliStringMat u := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by rw [smul_smul]

/-- Uniqueness of the Hilbert--Schmidt Pauli expansion coefficients. -/
theorem pauli_hs_expansion_unique {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (c : (Fin n → Fin 4) → ℂ) (hM : M = ∑ u, c u • pauliStringMat u) (u : Fin n → Fin 4) :
    c u = ((2 : ℂ)⁻¹ ^ n) * (pauliStringMat u * M).trace := by
  have htr : (pauliStringMat u * M).trace = (2 : ℂ) ^ n * c u := by
    rw [hM, Finset.mul_sum, Matrix.trace_sum]
    have hsum : (∑ w : Fin n → Fin 4, c w * (if u = w then (2 : ℂ) ^ n else 0)) =
        (2 : ℂ) ^ n * c u := by
      rw [Finset.sum_eq_single u]
      · simp [mul_comm]
      · intro w _ huw; simp [Ne.symm huw]
      · intro hmem; exact absurd (Finset.mem_univ u) hmem
    simpa [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pauliStringMat_mul] using hsum
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [htr, inv_pow, inv_mul_cancel_left₀ h2]

end PauliTraceAndBasis

section PauliSymplecticAndTranspose

/-- Single-qubit symplectic bijection `Fin 4 ≃ ZMod 2 × ZMod 2` sending
`0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (1, 1)`, `3 ↦ (0, 1)`. -/
@[expose]
def pauliSymplecticEquiv1 : Fin 4 ≃ (ZMod 2 × ZMod 2) where
  toFun
    | 0 => (0, 0)
    | 1 => (1, 0)
    | 2 => (1, 1)
    | 3 => (0, 1)
  invFun
    | (0, 0) => 0
    | (1, 0) => 1
    | (1, 1) => 2
    | (0, 1) => 3
  left_inv a := by fin_cases a <;> rfl
  right_inv p := by rcases p with ⟨x, z⟩; fin_cases x <;> fin_cases z <;> rfl

@[simp, grind =] lemma pauliSymplecticEquiv1_zero : pauliSymplecticEquiv1 0 = (0, 0) := by rfl

@[simp, grind =] lemma pauliSymplecticEquiv1_one : pauliSymplecticEquiv1 1 = (1, 0) := by rfl

@[simp, grind =] lemma pauliSymplecticEquiv1_two : pauliSymplecticEquiv1 2 = (1, 1) := by rfl

@[simp, grind =] lemma pauliSymplecticEquiv1_three : pauliSymplecticEquiv1 3 = (0, 1) := by rfl

@[simp, grind =] lemma pauliSymplecticEquiv1_symm_zero_zero :
    pauliSymplecticEquiv1.symm (0, 0) = 0 := by rfl

@[simp, grind =] lemma pauliSymplecticEquiv1_symm_one_zero :
    pauliSymplecticEquiv1.symm (1, 0) = 1 := by rfl

@[simp, grind =] lemma pauliSymplecticEquiv1_symm_one_one :
    pauliSymplecticEquiv1.symm (1, 1) = 2 := by rfl

@[simp, grind =] lemma pauliSymplecticEquiv1_symm_zero_one :
    pauliSymplecticEquiv1.symm (0, 1) = 3 := by rfl

/-- `pauliSymplecticEquiv1` turns `pauliXor` into addition in `ZMod 2 × ZMod 2`. -/
lemma pauliSymplecticEquiv1_pauliXor (a b : Fin 4) :
    pauliSymplecticEquiv1 (pauliXor a b) = pauliSymplecticEquiv1 a + pauliSymplecticEquiv1 b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Multi-qubit symplectic bijection `(Fin n → Fin 4) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2)`. -/
@[expose]
def pauliSymplecticEquiv (n : ℕ) : (Fin n → Fin 4) ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) where
  toFun u := (fun j ↦ (pauliSymplecticEquiv1 (u j)).1, fun j ↦ (pauliSymplecticEquiv1 (u j)).2)
  invFun p := fun j ↦ pauliSymplecticEquiv1.symm (p.1 j, p.2 j)
  left_inv u := by ext j; simp
  right_inv p := by ext j <;> simp

/-- Definitional expansion of `pauliSymplecticEquiv`. -/
lemma pauliSymplecticEquiv_def (n : ℕ) :
    pauliSymplecticEquiv n =
      { toFun := fun u ↦
          (fun j ↦ (pauliSymplecticEquiv1 (u j)).1, fun j ↦ (pauliSymplecticEquiv1 (u j)).2)
        invFun := fun p ↦ fun j ↦ pauliSymplecticEquiv1.symm (p.1 j, p.2 j)
        left_inv := fun u ↦ by ext j; simp
        right_inv := fun p ↦ by ext j <;> simp } := by rfl

@[simp, grind =]
lemma pauliSymplecticEquiv_apply_fst (n : ℕ) (u : Fin n → Fin 4) :
    (pauliSymplecticEquiv n u).1 = fun j ↦ (pauliSymplecticEquiv1 (u j)).1 := by rfl

@[simp, grind =]
lemma pauliSymplecticEquiv_apply_snd (n : ℕ) (u : Fin n → Fin 4) :
    (pauliSymplecticEquiv n u).2 = fun j ↦ (pauliSymplecticEquiv1 (u j)).2 := by rfl

@[simp, grind =]
lemma pauliSymplecticEquiv_symm_apply (n : ℕ) (p : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (pauliSymplecticEquiv n).symm p = fun j ↦ pauliSymplecticEquiv1.symm (p.1 j, p.2 j) := by rfl

/-- `pauliSymplecticEquiv n` turns coordinatewise `pauliXor` into addition in
`(Fin n → ZMod 2) × (Fin n → ZMod 2)`. -/
theorem pauliSymplecticEquiv_pauliXor {n : ℕ} (u v : Fin n → Fin 4) :
    pauliSymplecticEquiv n (fun j ↦ pauliXor (u j) (v j)) =
      pauliSymplecticEquiv n u + pauliSymplecticEquiv n v := by
  ext j <;> simp [pauliSymplecticEquiv1_pauliXor]

/-- Standard $\mathbb{F}_2$-symplectic bilinear form on `(Fin n → ZMod 2) × (Fin n → ZMod 2)`:
$\langle (\mathbf{x}, \mathbf{z}), (\mathbf{x}', \mathbf{z}') \rangle_{\mathrm{sp}} =
\sum_{j=0}^{n-1} (x_j z'_j + z_j x'_j)$. -/
def pauliSymplecticForm {n : ℕ} (p q : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ZMod 2 :=
  ∑ j, (p.1 j * q.2 j + p.2 j * q.1 j)

/-- Definitional expansion of `pauliSymplecticForm`. -/
lemma pauliSymplecticForm_def {n : ℕ} (p q : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSymplecticForm p q = ∑ j, (p.1 j * q.2 j + p.2 j * q.1 j) := by rfl

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The symplectic form is alternating: `pauliSymplecticForm p p = 0`. -/
@[simp]
lemma pauliSymplecticForm_self {n : ℕ} (p : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSymplecticForm p p = 0 := by
  rw [pauliSymplecticForm_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (p.1 j) with h1 | h1 <;>
    rcases zmod_two_eq_zero_or_one (p.2 j) with h2 | h2 <;>
    rw [h1, h2] <;> decide

/-- The symplectic form is symmetric in characteristic `2`. -/
lemma pauliSymplecticForm_comm {n : ℕ} (p q : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliSymplecticForm p q = pauliSymplecticForm q p := by
  rw [pauliSymplecticForm_def, pauliSymplecticForm_def]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma pauliSingleMat_mul_comm_symplectic (a b : Fin 4) :
    pauliSingleMat a * pauliSingleMat b =
      ((-1 : ℂ) ^
        ((pauliSymplecticEquiv1 a).1 * (pauliSymplecticEquiv1 b).2 +
          (pauliSymplecticEquiv1 a).2 * (pauliSymplecticEquiv1 b).1).val) •
        (pauliSingleMat b * pauliSingleMat a) := by
  have h11 : (1 + 1 : ZMod 2).val = 0 := by decide
  fin_cases a <;> fin_cases b <;> ext x y <;> cases x <;> cases y <;>
    simp [Matrix.mul_apply, pauliSymplecticEquiv1, ZMod.val_one, h11]

private lemma neg_one_pow_zmod_two_add (x y : ZMod 2) :
    ((-1 : ℂ) ^ (x + y).val) = ((-1 : ℂ) ^ x.val) * ((-1 : ℂ) ^ y.val) := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;>
    simp [ZMod.val_one, show (1 + 1 : ZMod 2).val = 0 by decide]

private lemma neg_one_pow_zmod_two_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ((-1 : ℂ) ^ (∑ j ∈ s, f j).val) = ∏ j ∈ s, ((-1 : ℂ) ^ (f j).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, neg_one_pow_zmod_two_add, ih, Finset.prod_insert ha]

/-- Symplectic commutation identity for multi-qubit Pauli strings:
`pauliStringMat u * pauliStringMat v = (-1) ^ ⟨φ(u), φ(v)⟩ * (pauliStringMat v * pauliStringMat u)`.
-/
theorem pauliStringMat_mul_comm_symplectic {n : ℕ} (u v : Fin n → Fin 4) :
    pauliStringMat u * pauliStringMat v =
      ((-1 : ℂ) ^
        (pauliSymplecticForm (pauliSymplecticEquiv n u) (pauliSymplecticEquiv n v)).val) •
        (pauliStringMat v * pauliStringMat u) := by
  rw [pauliSymplecticForm_def, pauliSymplecticEquiv_apply_fst, pauliSymplecticEquiv_apply_snd,
    pauliSymplecticEquiv_apply_fst, pauliSymplecticEquiv_apply_snd, neg_one_pow_zmod_two_sum]
  ext x y
  rw [pauliStringMat_def, pauliStringMat_def, piKronecker_mul, Matrix.smul_apply,
    piKronecker_mul, piKronecker_apply, piKronecker_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pauliSingleMat_mul_comm_symplectic (u j) (v j), Matrix.smul_apply, smul_eq_mul]

/-- Commutation dichotomy: any two multi-qubit Pauli strings either commute or anticommute. -/
theorem pauliStringMat_mul_comm_or_anticomm {n : ℕ} (u v : Fin n → Fin 4) :
    pauliStringMat u * pauliStringMat v = pauliStringMat v * pauliStringMat u ∨
      pauliStringMat u * pauliStringMat v = -(pauliStringMat v * pauliStringMat u) := by
  rw [pauliStringMat_mul_comm_symplectic u v]
  have hs := zmod_two_eq_zero_or_one
    (pauliSymplecticForm (pauliSymplecticEquiv n u) (pauliSymplecticEquiv n v))
  rcases hs with h | h <;> rw [h]
  · left; simp
  · right; simp [ZMod.val_one]

/-- Number of Pauli-$Y$ (`2`) factors in a Pauli string `u : Fin n → Fin 4`. -/
def pauliYCount {n : ℕ} (u : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun j ↦ u j = 2).card

/-- Definitional expansion of `pauliYCount`. -/
lemma pauliYCount_def {n : ℕ} (u : Fin n → Fin 4) :
    pauliYCount u = (Finset.univ.filter fun j ↦ u j = 2).card := by rfl

private lemma pauliSingleMat_transpose (a : Fin 4) :
    (pauliSingleMat a)ᵀ = ((-1 : ℂ) ^ (if a = 2 then 1 else 0)) • pauliSingleMat a := by
  fin_cases a <;> ext x y <;> cases x <;> cases y <;> simp

/-- Transpose sign rule for multi-qubit Pauli strings:
`(pauliStringMat u)ᵀ = ((-1 : ℂ) ^ pauliYCount u) • pauliStringMat u`. -/
theorem pauliStringMat_transpose {n : ℕ} (u : Fin n → Fin 4) :
    (pauliStringMat u)ᵀ = ((-1 : ℂ) ^ pauliYCount u) • pauliStringMat u := by
  have hcount : pauliYCount u = ∑ j : Fin n, if u j = 2 then 1 else 0 := by
    rw [pauliYCount_def, Finset.card_filter]
  rw [hcount, ← Finset.prod_pow_eq_pow_sum]
  ext x y
  rw [Matrix.transpose_apply, pauliStringMat_apply, Matrix.smul_apply, pauliStringMat_apply,
    smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 := congrFun₂ (pauliSingleMat_transpose (u j)) (x j) (y j)
  simpa [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using h1

end PauliSymplecticAndTranspose

section UnitaryGroupCenter

private noncomputable def diagReflectMat {I : Type*} [DecidableEq I] (i : I) : Matrix I I ℂ :=
  Matrix.diagonal fun k ↦ if k = i then (-1 : ℂ) else 1

private lemma diagReflectMat_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    diagReflectMat i ∈ Matrix.unitaryGroup I ℂ := by
  rw [diagReflectMat, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;> ext k <;> by_cases hk : k = i <;> simp [hk]

private noncomputable def swapPermMat {I : Type*} [DecidableEq I] (i j : I) : Matrix I I ℂ :=
  Matrix.of fun a b ↦ if a = Equiv.swap i j b then 1 else 0

private lemma swapPermMat_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I] (i j : I) :
    swapPermMat i j ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Equiv.swap i j a)]
  · have h1 : swapPermMat i j a (Equiv.swap i j a) = 1 := by simp [swapPermMat]
    have h2 : (swapPermMat i j)ᴴ (Equiv.swap i j a) b =
        if a = b then 1 else 0 := by
      rw [Matrix.conjTranspose_apply]
      simp only [swapPermMat, Matrix.of_apply, Equiv.swap_apply_self, eq_comm]
      split_ifs <;> simp
    rw [h1, h2, one_mul]
  · intro k _ hk
    have h0 : swapPermMat i j a k = 0 := by
      simp only [swapPermMat, Matrix.of_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Equiv.swap_apply_eq_iff.mp h.symm) hk
    rw [h0, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma swapPermMat_mul_apply {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (M : Matrix I I ℂ) (a b : I) :
    (swapPermMat i j * M) a b = M (Equiv.swap i j a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i j a)]
  · simp [swapPermMat]
  · intro k _ hk
    have h0 : swapPermMat i j a k = 0 := by
      simp only [swapPermMat, Matrix.of_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Equiv.swap_apply_eq_iff.mp h.symm) hk
    rw [h0, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma mul_swapPermMat_apply {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (M : Matrix I I ℂ) (a b : I) :
    (M * swapPermMat i j) a b = M a (Equiv.swap i j b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i j b)]
  · simp [swapPermMat]
  · intro k _ hk
    have h0 : swapPermMat i j k b = 0 := by
      simp only [swapPermMat, Matrix.of_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
    rw [h0, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Center of the unitary group $\mathrm{U}(I)$ over $\mathbb{C}$, parameterized by `Circle`. -/
theorem mem_center_unitaryGroup_iff {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) :
    U ∈ Subgroup.center (Matrix.unitaryGroup I ℂ) ↔
      ∃ ζ : Circle, U.val = (ζ : ℂ) • (1 : Matrix I I ℂ) := by
  constructor
  · intro hU
    rw [Subgroup.mem_center_iff] at hU
    by_cases hI : Nonempty I
    · obtain ⟨i₀⟩ := hI
      have hdiag : ∀ j i : I, j ≠ i → U.val j i = 0 := by
        intro j i hji
        let D : Matrix.unitaryGroup I ℂ := ⟨diagReflectMat i, diagReflectMat_mem_unitaryGroup i⟩
        have hcomm : D.val * U.val = U.val * D.val := congrArg Subtype.val (hU D)
        have hentry := congrFun₂ hcomm j i
        simp only [D, diagReflectMat, Matrix.diagonal_mul, Matrix.mul_diagonal, eq_false hji,
          ↓reduceIte, one_mul, mul_neg, mul_one] at hentry
        exact mul_left_cancel₀ (two_ne_zero (α := ℂ)) (by linear_combination hentry)
      have hconst : ∀ i j : I, U.val i i = U.val j j := by
        intro i j
        by_cases hij : i = j
        · subst hij; rfl
        · let P : Matrix.unitaryGroup I ℂ := ⟨swapPermMat i j, swapPermMat_mem_unitaryGroup i j⟩
          have hcomm : P.val * U.val = U.val * P.val := congrArg Subtype.val (hU P)
          have hentry := congrFun₂ hcomm i j
          rw [swapPermMat_mul_apply, mul_swapPermMat_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right] at hentry
          exact hentry.symm
      have hmat : U.val = (U.val i₀ i₀) • (1 : Matrix I I ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
            hconst i i₀]
        · simp only [Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte, smul_zero,
            hdiag i j hij]
      have hunit : ‖U.val i₀ i₀‖ = 1 := by
        have hu := U.property
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hmat,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm, mul_one] at hu
        have h00 := congrFun₂ hu i₀ i₀
        simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
          RCLike.star_def, Complex.mul_conj, Complex.ofReal_eq_one,
          Complex.normSq_eq_norm_sq] at h00
        nlinarith [norm_nonneg (U.val i₀ i₀)]
      exact ⟨⟨U.val i₀ i₀, mem_sphere_zero_iff_norm.mpr hunit⟩, hmat⟩
    · have hemp : IsEmpty I := not_nonempty_iff.mp hI
      refine ⟨1, ?_⟩
      ext i; exact (hemp.false i).elim
  · rintro ⟨ζ, hζ⟩
    rw [Subgroup.mem_center_iff]
    intro V
    ext i j
    change (V.val * U.val) i j = (U.val * V.val) i j
    rw [hζ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]

/-- Center of the unitary group $\mathrm{U}(I)$ over $\mathbb{C}$, parameterized by scalars
$\zeta \in \mathbb{C}$ with $\|\zeta\| = 1$. -/
theorem mem_center_unitaryGroup_iff_norm {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) :
    U ∈ Subgroup.center (Matrix.unitaryGroup I ℂ) ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ U.val = ζ • (1 : Matrix I I ℂ) := by
  rw [mem_center_unitaryGroup_iff]
  constructor
  · rintro ⟨ζ, hζ⟩; exact ⟨(ζ : ℂ), mem_sphere_zero_iff_norm.mp ζ.property, hζ⟩
  · rintro ⟨ζ, hnorm, hζ⟩; exact ⟨⟨ζ, mem_sphere_zero_iff_norm.mpr hnorm⟩, hζ⟩

end UnitaryGroupCenter

section PauliAndProjectivePauliGroups

/-- A multi-qubit Pauli string `pauliStringMat u` bundled as an element of
`Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose]
noncomputable def pauliStringUnitary {n : ℕ} (u : Fin n → Fin 4) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliStringMat u, pauliStringMat_mem_unitaryGroup u⟩

/-- Definitional expansion of `pauliStringUnitary`. -/
lemma pauliStringUnitary_def {n : ℕ} (u : Fin n → Fin 4) :
    pauliStringUnitary u = ⟨pauliStringMat u, pauliStringMat_mem_unitaryGroup u⟩ := by rfl

@[simp, grind =]
lemma coe_pauliStringUnitary {n : ℕ} (u : Fin n → Fin 4) :
    (pauliStringUnitary u).val = pauliStringMat u := by rfl

/-- The $n$-qubit Pauli group $\hat{\mathcal{P}}_n \le \mathrm{U}(2^n)$, consisting of unitary
operators of the form $c\,\sigma_{\mathbf{u}}$ with $c \in \{1, -1, i, -i\}$ and
$\mathbf{u} \in \{0, 1, 2, 3\}^n$. -/
@[expose] noncomputable def pauliGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n →
  Bool) ℂ) where
  carrier :=
    {U | ∃ (c : ℂ) (u : Fin n → Fin 4),
      c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) ∧ U.val = c • pauliStringMat u}
  one_mem' := ⟨1, 0, by simp, by simp⟩
  mul_mem' := by
    rintro U V ⟨c₁, u, hc₁, hU⟩ ⟨c₂, v, hc₂, hV⟩
    refine ⟨c₁ * c₂ * ∏ j, pauliCocycle (u j) (v j), fun j ↦ pauliXor (u j) (v j),
      mul_mem_pauliPhaseSet (mul_mem_pauliPhaseSet hc₁ hc₂) (prod_pauliCocycle_mem u v), ?_⟩
    change U.val * V.val = _
    rw [hU, hV, Matrix.smul_mul, Matrix.mul_smul, pauliStringMat_mul, smul_smul, smul_smul,
      mul_assoc]
  inv_mem' := by
    rintro U ⟨c, u, hc, hU⟩
    refine ⟨star c, u, star_mem_pauliPhaseSet hc, ?_⟩
    have hinv : (U⁻¹).val = (U.val)ᴴ := by
      change star U.val = (U.val)ᴴ
      rw [Matrix.star_eq_conjTranspose]
    rw [hinv, hU, Matrix.conjTranspose_smul, pauliStringMat_conjTranspose]

/-- Membership characterization for `pauliGroup n`. -/
theorem mem_pauliGroup_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ pauliGroup n ↔
      ∃ (c : ℂ) (u : Fin n → Fin 4),
        c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) ∧ U.val = c • pauliStringMat u := by
  rfl

/-- Every Pauli string unitary `pauliStringUnitary u` belongs to `pauliGroup n`. -/
theorem pauliStringUnitary_mem_pauliGroup {n : ℕ} (u : Fin n → Fin 4) :
    pauliStringUnitary u ∈ pauliGroup n :=
  ⟨1, u, by simp, by simp⟩

/-- The $n$-qubit projective unitary group
$\mathrm{PU}(2^n) = \mathrm{U}(2^n) / Z(\mathrm{U}(2^n))$. -/
abbrev ProjectiveUnitary (n : ℕ) : Type :=
  Matrix.unitaryGroup (Fin n → Bool) ℂ ⧸
    Subgroup.center (Matrix.unitaryGroup (Fin n → Bool) ℂ)

/-- Canonical quotient homomorphism $\pi : \mathrm{U}(2^n) \to \mathrm{PU}(2^n)$. -/
@[expose]
def projectiveUnitaryMk (n : ℕ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ →* ProjectiveUnitary n :=
  QuotientGroup.mk' _

/-- Definitional expansion of `projectiveUnitaryMk`. -/
lemma projectiveUnitaryMk_def (n : ℕ) :
    projectiveUnitaryMk n = QuotientGroup.mk' _ := by rfl

/-- The quotient (projective) Pauli group $\mathcal{P}_n = \pi(\hat{\mathcal{P}}_n) \le
\mathrm{PU}(2^n)$. -/
@[expose] noncomputable def quotientPauliGroup (n : ℕ) : Subgroup (ProjectiveUnitary n) :=
  (pauliGroup n).map (projectiveUnitaryMk n)

/-- Definitional expansion of `quotientPauliGroup`. -/
lemma quotientPauliGroup_def (n : ℕ) :
    quotientPauliGroup n = (pauliGroup n).map (projectiveUnitaryMk n) := by rfl

/-- Pauli-$Z$ string indexed by a bit vector `z : Fin n → ZMod 2` (`0 ↦ 0`, `1 ↦ 3`). -/
@[expose]
def pauliZString {n : ℕ} (z : Fin n → ZMod 2) : Fin n → Fin 4 :=
  fun j ↦ if z j = 0 then 0 else 3

/-- Pauli-$X$ string indexed by a bit vector `x : Fin n → ZMod 2` (`0 ↦ 0`, `1 ↦ 1`). -/
@[expose]
def pauliXString {n : ℕ} (x : Fin n → ZMod 2) : Fin n → Fin 4 :=
  fun j ↦ if x j = 0 then 0 else 1

private lemma pauliZString_add {n : ℕ} (z₁ z₂ : Fin n → ZMod 2) :
    pauliZString (z₁ + z₂) = fun j ↦ pauliXor (pauliZString z₁ j) (pauliZString z₂ j) := by
  ext j
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_eq_zero_or_one (z₁ j) with h1 | h1 <;>
    rcases zmod_two_eq_zero_or_one (z₂ j) with h2 | h2 <;>
    simp [pauliZString, pauliXor, h1, h2, h11]

private lemma pauliXString_add {n : ℕ} (x₁ x₂ : Fin n → ZMod 2) :
    pauliXString (x₁ + x₂) = fun j ↦ pauliXor (pauliXString x₁ j) (pauliXString x₂ j) := by
  ext j
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_eq_zero_or_one (x₁ j) with h1 | h1 <;>
    rcases zmod_two_eq_zero_or_one (x₂ j) with h2 | h2 <;>
    simp [pauliXString, pauliXor, h1, h2, h11]

private lemma pauliStringMat_pauliZString_add {n : ℕ} (z₁ z₂ : Fin n → ZMod 2) :
    pauliStringMat (pauliZString (z₁ + z₂)) =
      pauliStringMat (pauliZString z₁) * pauliStringMat (pauliZString z₂) := by
  rw [pauliStringMat_mul, ← pauliZString_add]
  have hprod : (∏ j, pauliCocycle (pauliZString z₁ j) (pauliZString z₂ j)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rcases zmod_two_eq_zero_or_one (z₁ j) with h1 | h1 <;>
      rcases zmod_two_eq_zero_or_one (z₂ j) with h2 | h2 <;>
      simp [pauliZString, pauliCocycle, h1, h2]
  rw [hprod, one_smul]

private lemma pauliStringMat_pauliXString_add {n : ℕ} (x₁ x₂ : Fin n → ZMod 2) :
    pauliStringMat (pauliXString (x₁ + x₂)) =
      pauliStringMat (pauliXString x₁) * pauliStringMat (pauliXString x₂) := by
  rw [pauliStringMat_mul, ← pauliXString_add]
  have hprod : (∏ j, pauliCocycle (pauliXString x₁ j) (pauliXString x₂ j)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rcases zmod_two_eq_zero_or_one (x₁ j) with h1 | h1 <;>
      rcases zmod_two_eq_zero_or_one (x₂ j) with h2 | h2 <;>
      simp [pauliXString, pauliCocycle, h1, h2]
  rw [hprod, one_smul]

/-- The $Z$-type operator $Z(\mathbf{z}) \in \hat{\mathcal{P}}_n$ associated with
`z : Fin n → ZMod 2`. -/
@[expose]
noncomputable def pauliZUnitary {n : ℕ} (z : Fin n → ZMod 2) : pauliGroup n :=
  ⟨pauliStringUnitary (pauliZString z), pauliStringUnitary_mem_pauliGroup _⟩

/-- The $X$-type operator $X(\mathbf{x}) \in \hat{\mathcal{P}}_n$ associated with
`x : Fin n → ZMod 2`. -/
@[expose]
noncomputable def pauliXUnitary {n : ℕ} (x : Fin n → ZMod 2) : pauliGroup n :=
  ⟨pauliStringUnitary (pauliXString x), pauliStringUnitary_mem_pauliGroup _⟩

lemma pauliZUnitary_zero (n : ℕ) : pauliZUnitary (0 : Fin n → ZMod 2) = 1 := by
  ext x y
  have h0 : pauliZString (0 : Fin n → ZMod 2) = 0 := by ext j; simp [pauliZString]
  change pauliStringMat (pauliZString 0) x y = (1 : Matrix _ _ ℂ) x y
  rw [h0, pauliStringMat_zero]

lemma pauliZUnitary_add {n : ℕ} (z₁ z₂ : Fin n → ZMod 2) :
    pauliZUnitary (z₁ + z₂) = pauliZUnitary z₁ * pauliZUnitary z₂ := by
  ext x y
  change pauliStringMat (pauliZString (z₁ + z₂)) x y =
    (pauliStringMat (pauliZString z₁) * pauliStringMat (pauliZString z₂)) x y
  rw [pauliStringMat_pauliZString_add]

lemma pauliZUnitary_neg {n : ℕ} (z : Fin n → ZMod 2) :
    pauliZUnitary (-z) = (pauliZUnitary z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pauliZUnitary_add, neg_add_cancel, pauliZUnitary_zero]

lemma pauliXUnitary_zero (n : ℕ) : pauliXUnitary (0 : Fin n → ZMod 2) = 1 := by
  ext x y
  have h0 : pauliXString (0 : Fin n → ZMod 2) = 0 := by ext j; simp [pauliXString]
  change pauliStringMat (pauliXString 0) x y = (1 : Matrix _ _ ℂ) x y
  rw [h0, pauliStringMat_zero]

lemma pauliXUnitary_add {n : ℕ} (x₁ x₂ : Fin n → ZMod 2) :
    pauliXUnitary (x₁ + x₂) = pauliXUnitary x₁ * pauliXUnitary x₂ := by
  ext a b
  change pauliStringMat (pauliXString (x₁ + x₂)) a b =
    (pauliStringMat (pauliXString x₁) * pauliStringMat (pauliXString x₂)) a b
  rw [pauliStringMat_pauliXString_add]

lemma pauliXUnitary_neg {n : ℕ} (x : Fin n → ZMod 2) :
    pauliXUnitary (-x) = (pauliXUnitary x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pauliXUnitary_add, neg_add_cancel, pauliXUnitary_zero]

/-- The $Z$-type subgroup $\hat{\mathcal{P}}_Z \le \hat{\mathcal{P}}_n$. -/
@[expose]
noncomputable def pauliZSubgroup (n : ℕ) : Subgroup (pauliGroup n) where
  carrier := {P | ∃ z : Fin n → ZMod 2, P = pauliZUnitary z}
  one_mem' := ⟨0, (pauliZUnitary_zero n).symm⟩
  mul_mem' := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    exact ⟨z₁ + z₂, (pauliZUnitary_add z₁ z₂).symm⟩
  inv_mem' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨-z, (pauliZUnitary_neg z).symm⟩

/-- The $X$-type subgroup $\hat{\mathcal{P}}_X \le \hat{\mathcal{P}}_n$. -/
@[expose]
noncomputable def pauliXSubgroup (n : ℕ) : Subgroup (pauliGroup n) where
  carrier := {P | ∃ x : Fin n → ZMod 2, P = pauliXUnitary x}
  one_mem' := ⟨0, (pauliXUnitary_zero n).symm⟩
  mul_mem' := by
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    exact ⟨x₁ + x₂, (pauliXUnitary_add x₁ x₂).symm⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, (pauliXUnitary_neg x).symm⟩

/-- Restriction of `projectiveUnitaryMk n` mapping `pauliGroup n` into `quotientPauliGroup n`. -/
@[expose]
noncomputable def pauliGroupToQuotient (n : ℕ) : pauliGroup n →* quotientPauliGroup n :=
  (projectiveUnitaryMk n).subgroupMap (pauliGroup n)

/-- The projective $Z$-type subgroup $\mathcal{P}_Z = \pi(\hat{\mathcal{P}}_Z) \le
\mathcal{P}_n$. -/
@[expose]
noncomputable def quotientPauliZSubgroup (n : ℕ) : Subgroup (quotientPauliGroup n) :=
  (pauliZSubgroup n).map (pauliGroupToQuotient n)

/-- The projective $X$-type subgroup $\mathcal{P}_X = \pi(\hat{\mathcal{P}}_X) \le
\mathcal{P}_n$. -/
@[expose]
noncomputable def quotientPauliXSubgroup (n : ℕ) : Subgroup (quotientPauliGroup n) :=
  (pauliXSubgroup n).map (pauliGroupToQuotient n)

private lemma card_pauliPhaseSet :
    Nat.card ({1, -1, Complex.I, -Complex.I} : Set ℂ) = 4 := by
  classical
  have h1 : (1 : ℂ) ∉ ({-1, Complex.I, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    refine ⟨by norm_num, ?_, ?_⟩
    · intro h; simpa using congrArg Complex.re h
    · intro h; simpa using congrArg Complex.re h
  have h2 : (-1 : ℂ) ∉ ({Complex.I, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    refine ⟨?_, ?_⟩
    · intro h; simpa using congrArg Complex.re h
    · intro h; simpa using congrArg Complex.re h
  have h3 : (Complex.I : ℂ) ∉ ({-Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_singleton]
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  have hset : ({1, -1, Complex.I, -Complex.I} : Set ℂ) =
      ↑({(1 : ℂ), -1, Complex.I, -Complex.I} : Finset ℂ) := by
    ext z; simp
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem h1,
    Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3, Finset.card_singleton]

private noncomputable def pauliGroupParamToFun (n : ℕ)
    (p : ({1, -1, Complex.I, -Complex.I} : Set ℂ) × (Fin n → Fin 4)) : pauliGroup n :=
  ⟨⟨p.1.val • pauliStringMat p.2, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      pauliStringMat_conjTranspose, smul_mul_smul_comm, pauliStringMat_mul_self]
    have hnorm := norm_eq_one_of_mem_pauliPhaseSet p.1.property
    have hmul : p.1.val * star p.1.val = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    rw [hmul, one_smul]⟩,
    ⟨p.1.val, p.2, p.1.property, rfl⟩⟩

private noncomputable def pauliGroupParamEquiv (n : ℕ) :
    ({1, -1, Complex.I, -Complex.I} : Set ℂ) × (Fin n → Fin 4) ≃ pauliGroup n where
  toFun := pauliGroupParamToFun n
  invFun P :=
    ⟨⟨Classical.choose P.property, (Classical.choose_spec (Classical.choose_spec P.property)).1⟩,
      Classical.choose (Classical.choose_spec P.property)⟩
  left_inv p := by
    rcases p with ⟨⟨c, hc⟩, u⟩
    set P := pauliGroupParamToFun n (⟨c, hc⟩, u)
    set c' := Classical.choose P.property
    set u' := Classical.choose (Classical.choose_spec P.property)
    have hspec := (Classical.choose_spec (Classical.choose_spec P.property)).2
    have heq : c' • pauliStringMat u' = c • pauliStringMat u := hspec.symm
    have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_pauliStringMat n)
      (fun w ↦ (if w = u' then c' else 0) - (if w = u then c else 0)) <| by
        simp only [sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        exact sub_eq_zero.mpr heq
    have hu_eq : u' = u := by
      by_contra hne
      have h0 := hlin u'
      simp only [↓reduceIte, hne, sub_zero] at h0
      have hnorm : ‖c'‖ = 1 :=
        norm_eq_one_of_mem_pauliPhaseSet (Classical.choose_spec
            (Classical.choose_spec P.property)).1
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hc_eq : c' = c := by
      have h0 := hlin u
      simp only [hu_eq, ↓reduceIte, sub_eq_zero] at h0
      exact h0
    apply Prod.ext
    · exact Subtype.ext hc_eq
    · exact hu_eq
  right_inv P := by
    ext x y
    exact (Classical.choose_spec (Classical.choose_spec P.property)).2.symm ▸ rfl

/-- The $n$-qubit Pauli group $\hat{\mathcal{P}}_n$ has cardinality $4^{n+1}$. -/
theorem natCard_pauliGroup (n : ℕ) : Nat.card (pauliGroup n) = 4 ^ (n + 1) := by
  rw [← Nat.card_congr (pauliGroupParamEquiv n), Nat.card_prod, card_pauliPhaseSet]
  simp [Nat.card_eq_fintype_card, pow_succ']

private lemma scalar_mem_center_unitaryGroup {n : ℕ} {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) :
    (⟨c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, smul_mul_smul_comm, mul_one]
      have hnorm := norm_eq_one_of_mem_pauliPhaseSet hc
      have hmul : c * star c = 1 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
          Complex.ofReal_one]
      rw [hmul, one_smul]⟩ : Matrix.unitaryGroup (Fin n → Bool) ℂ) ∈
      Subgroup.center (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  (mem_center_unitaryGroup_iff_norm _).mpr ⟨c, norm_eq_one_of_mem_pauliPhaseSet hc, rfl⟩

private lemma projectiveUnitaryMk_smul_pauliStringUnitary {n : ℕ} {c : ℂ}
    (hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ)) (u : Fin n → Fin 4)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (hU : U.val = c • pauliStringMat u) :
    projectiveUnitaryMk n U = projectiveUnitaryMk n (pauliStringUnitary u) := by
  rw [projectiveUnitaryMk_def, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  have hmem := scalar_mem_center_unitaryGroup (n := n) (star_mem_pauliPhaseSet hc)
  convert hmem using 1
  ext x y
  have hinv : (U⁻¹).val = star c • pauliStringMat u := by
    change star U.val = star c • pauliStringMat u
    rw [Matrix.star_eq_conjTranspose, hU, Matrix.conjTranspose_smul, pauliStringMat_conjTranspose]
  change ((U⁻¹).val * (pauliStringUnitary u).val) x y = (star c • (1 : Matrix _ _ ℂ)) x y
  rw [hinv, coe_pauliStringUnitary, Matrix.smul_mul, pauliStringMat_mul_self]

/-- Canonical bijection `(Fin n → Fin 4) ≃ quotientPauliGroup n` sending `u` to the projective
image $\pi(\sigma_{\mathbf{u}})$. -/
@[expose]
noncomputable def quotientPauliEquiv (n : ℕ) : (Fin n → Fin 4) ≃ quotientPauliGroup n where
  toFun u :=
    ⟨projectiveUnitaryMk n (pauliStringUnitary u),
      Subgroup.mem_map_of_mem _ (pauliStringUnitary_mem_pauliGroup u)⟩
  invFun q := Classical.choose (Classical.choose_spec (Classical.choose_spec q.property).1)
  left_inv u := by
    set q : quotientPauliGroup n :=
      ⟨projectiveUnitaryMk n (pauliStringUnitary u),
        Subgroup.mem_map_of_mem _ (pauliStringUnitary_mem_pauliGroup u)⟩
    set P := Classical.choose q.property
    have hP_mem : P ∈ pauliGroup n := (Classical.choose_spec q.property).1
    have hP_mk : projectiveUnitaryMk n P = q.val := (Classical.choose_spec q.property).2
    set c := Classical.choose hP_mem
    set v := Classical.choose (Classical.choose_spec hP_mem)
    have hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) :=
      (Classical.choose_spec (Classical.choose_spec hP_mem)).1
    have hP_eq : P.val = c • pauliStringMat v :=
      (Classical.choose_spec (Classical.choose_spec hP_mem)).2
    have hmk : projectiveUnitaryMk n (pauliStringUnitary v) =
        projectiveUnitaryMk n (pauliStringUnitary u) := by
      rw [← projectiveUnitaryMk_smul_pauliStringUnitary hc v P hP_eq, hP_mk]
    rw [projectiveUnitaryMk_def, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq] at hmk
    obtain ⟨ζ, hζ_norm, hζ_eq⟩ := (mem_center_unitaryGroup_iff_norm _).mp hmk
    have hmul : pauliStringMat v * pauliStringMat u = ζ • 1 := by
      have hinv : ((pauliStringUnitary v)⁻¹).val = pauliStringMat v := by
        change star (pauliStringUnitary v).val = pauliStringMat v
        rw [Matrix.star_eq_conjTranspose, coe_pauliStringUnitary, pauliStringMat_conjTranspose]
      calc
        pauliStringMat v * pauliStringMat u =
            ((pauliStringUnitary v)⁻¹).val * (pauliStringUnitary u).val := by
          rw [hinv, coe_pauliStringUnitary]
        _ = ((pauliStringUnitary v)⁻¹ * pauliStringUnitary u).val := rfl
        _ = ζ • 1 := hζ_eq
    have htr := congrArg Matrix.trace hmul
    rw [trace_pauliStringMat_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul] at htr
    by_cases hvu : v = u
    · exact hvu
    · simp only [hvu, ↓reduceIte, zero_eq_mul, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq,
        false_and, or_false] at htr
      rw [htr, norm_zero] at hζ_norm
      exact absurd hζ_norm zero_ne_one
  right_inv q := by
    set P := Classical.choose q.property
    have hP_mem : P ∈ pauliGroup n := (Classical.choose_spec q.property).1
    have hP_mk : projectiveUnitaryMk n P = q.val := (Classical.choose_spec q.property).2
    set c := Classical.choose hP_mem
    set v := Classical.choose (Classical.choose_spec hP_mem)
    have hc : c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) :=
      (Classical.choose_spec (Classical.choose_spec hP_mem)).1
    have hP_eq : P.val = c • pauliStringMat v :=
      (Classical.choose_spec (Classical.choose_spec hP_mem)).2
    ext
    exact (projectiveUnitaryMk_smul_pauliStringUnitary hc v P hP_eq).symm.trans hP_mk

/-- Evaluating `quotientPauliEquiv n` at `u`. -/
@[simp]
lemma quotientPauliEquiv_apply (n : ℕ) (u : Fin n → Fin 4) :
    (quotientPauliEquiv n u).val = projectiveUnitaryMk n (pauliStringUnitary u) := by rfl

/-- `quotientPauliEquiv n` turns coordinatewise `pauliXor` into multiplication in
`quotientPauliGroup n`. -/
theorem quotientPauliEquiv_pauliXor {n : ℕ} (u v : Fin n → Fin 4) :
    quotientPauliEquiv n (fun j ↦ pauliXor (u j) (v j)) =
      quotientPauliEquiv n u * quotientPauliEquiv n v := by
  ext
  change projectiveUnitaryMk n (pauliStringUnitary (fun j ↦ pauliXor (u j) (v j))) =
    projectiveUnitaryMk n (pauliStringUnitary u) * projectiveUnitaryMk n (pauliStringUnitary v)
  rw [← map_mul]
  symm
  exact projectiveUnitaryMk_smul_pauliStringUnitary (prod_pauliCocycle_mem u v)
    (fun j ↦ pauliXor (u j) (v j)) (pauliStringUnitary u * pauliStringUnitary v)
    (pauliStringMat_mul u v)

/-- The quotient Pauli group $\mathcal{P}_n$ is commutative. -/
theorem isMulCommutative_quotientPauliGroup (n : ℕ) :
    IsMulCommutative (quotientPauliGroup n) where
  is_comm := ⟨fun a b ↦ by
    obtain ⟨u, rfl⟩ := (quotientPauliEquiv n).surjective a
    obtain ⟨v, rfl⟩ := (quotientPauliEquiv n).surjective b
    rw [← quotientPauliEquiv_pauliXor, ← quotientPauliEquiv_pauliXor]
    congr 1; funext j; exact pauliXor_comm (u j) (v j)⟩

/-- Explicit commutativity of multiplication in `quotientPauliGroup n`. -/
theorem quotientPauliGroup_mul_comm {n : ℕ} (a b : quotientPauliGroup n) : a * b = b * a :=
  (isMulCommutative_quotientPauliGroup n).is_comm.comm a b

/-- The quotient Pauli group $\mathcal{P}_n$ has cardinality $4^n$. -/
theorem natCard_quotientPauliGroup (n : ℕ) : Nat.card (quotientPauliGroup n) = 4 ^ n := by
  rw [← Nat.card_congr (quotientPauliEquiv n)]
  simp [Nat.card_eq_fintype_card]

/-- Canonical group isomorphism
`Multiplicative ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃* quotientPauliGroup n`
sending `(x, z)` to $\pi(\sigma_{\varphi^{-1}(x, z)}) = \pi(X(\mathbf{x}) Z(\mathbf{z}))$. -/
@[expose]
noncomputable def quotientPauliMulEquiv (n : ℕ) :
    Multiplicative ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃* quotientPauliGroup n where
  toEquiv := Multiplicative.toAdd.trans ((pauliSymplecticEquiv n).symm.trans (quotientPauliEquiv n))
  map_mul' p q := by
    change quotientPauliEquiv n ((pauliSymplecticEquiv n).symm (p.toAdd + q.toAdd)) =
      quotientPauliEquiv n ((pauliSymplecticEquiv n).symm p.toAdd) *
        quotientPauliEquiv n ((pauliSymplecticEquiv n).symm q.toAdd)
    have hsymm : (pauliSymplecticEquiv n).symm (p.toAdd + q.toAdd) =
        fun j ↦ pauliXor ((pauliSymplecticEquiv n).symm p.toAdd j)
          ((pauliSymplecticEquiv n).symm q.toAdd j) := by
      apply (pauliSymplecticEquiv n).injective
      rw [(pauliSymplecticEquiv n).apply_symm_apply, pauliSymplecticEquiv_pauliXor,
        (pauliSymplecticEquiv n).apply_symm_apply, (pauliSymplecticEquiv n).apply_symm_apply]
    rw [hsymm, quotientPauliEquiv_pauliXor]

private def pauliXZCocycle1 (x z : ZMod 2) : ℂ :=
  if x = 1 ∧ z = 1 then -Complex.I else 1

private lemma pauliXZCocycle1_mem (x z : ZMod 2) :
    pauliXZCocycle1 x z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one z with rfl | rfl <;>
    simp [pauliXZCocycle1]

private lemma pauliSingleMat_xz_mul (x z : ZMod 2) :
    pauliSingleMat (if x = 0 then 0 else 1) * pauliSingleMat (if z = 0 then 0 else 3) =
      pauliXZCocycle1 x z • pauliSingleMat (pauliSymplecticEquiv1.symm (x, z)) := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one z with rfl | rfl <;>
    simp [pauliSingleMat_mul, pauliXZCocycle1]

/-- Projective formula for `quotientPauliMulEquiv n`:
`(quotientPauliMulEquiv n (Multiplicative.ofAdd (x, z))).1` equals
`projectiveUnitaryMk n (pauliStringUnitary (pauliXString x) * pauliStringUnitary (pauliZString z))`.
-/
theorem quotientPauliMulEquiv_apply (n : ℕ) (x z : Fin n → ZMod 2) :
    (quotientPauliMulEquiv n (Multiplicative.ofAdd (x, z))).val =
      projectiveUnitaryMk n
        (pauliStringUnitary (pauliXString x) * pauliStringUnitary (pauliZString z)) := by
  have hc :
      (∏ j, pauliXZCocycle1 (x j) (z j)) ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
    classical
    exact Finset.prod_induction (fun j ↦ pauliXZCocycle1 (x j) (z j))
      (fun c ↦ c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ))
      (fun _ _ ha hb ↦ mul_mem_pauliPhaseSet ha hb) one_mem_pauliPhaseSet
      fun j _ ↦ pauliXZCocycle1_mem (x j) (z j)
  symm
  refine projectiveUnitaryMk_smul_pauliStringUnitary hc ((pauliSymplecticEquiv n).symm (x, z))
    (pauliStringUnitary (pauliXString x) * pauliStringUnitary (pauliZString z)) ?_
  ext a b
  change (pauliStringMat (pauliXString x) * pauliStringMat (pauliZString z)) a b =
    ((∏ j, pauliXZCocycle1 (x j) (z j)) •
      pauliStringMat ((pauliSymplecticEquiv n).symm (x, z))) a b
  simp only [pauliStringMat_def, piKronecker_mul, Matrix.smul_apply,
    piKronecker_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj := congrFun₂ (pauliSingleMat_xz_mul (x j) (z j)) (a j) (b j)
  simpa [pauliXString, pauliZString, Matrix.smul_apply, smul_eq_mul] using hj

private lemma pauliStringUnitary_zero (n : ℕ) :
    pauliStringUnitary (0 : Fin n → Fin 4) = 1 := by
  ext a b
  change pauliStringMat 0 a b = (1 : Matrix _ _ ℂ) a b
  rw [pauliStringMat_zero]

private lemma mem_quotientPauliZSubgroup_iff {n : ℕ} (q : quotientPauliGroup n) :
    q ∈ quotientPauliZSubgroup n ↔
      ∃ z : Fin n → ZMod 2, q = quotientPauliMulEquiv n (Multiplicative.ofAdd (0, z)) := by
  rw [quotientPauliZSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨P, ⟨z, rfl⟩, rfl⟩
    refine ⟨z, ?_⟩
    ext
    have hX : pauliXString (0 : Fin n → ZMod 2) = 0 := by ext j; simp [pauliXString]
    rw [quotientPauliMulEquiv_apply, hX, pauliStringUnitary_zero, one_mul]
    rfl
  · rintro ⟨z, rfl⟩
    refine ⟨pauliZUnitary z, ⟨z, rfl⟩, ?_⟩
    ext
    have hX : pauliXString (0 : Fin n → ZMod 2) = 0 := by ext j; simp [pauliXString]
    rw [quotientPauliMulEquiv_apply, hX, pauliStringUnitary_zero, one_mul]
    rfl

private lemma mem_quotientPauliXSubgroup_iff {n : ℕ} (q : quotientPauliGroup n) :
    q ∈ quotientPauliXSubgroup n ↔
      ∃ x : Fin n → ZMod 2, q = quotientPauliMulEquiv n (Multiplicative.ofAdd (x, 0)) := by
  rw [quotientPauliXSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨P, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    ext
    have hZ : pauliZString (0 : Fin n → ZMod 2) = 0 := by ext j; simp [pauliZString]
    rw [quotientPauliMulEquiv_apply, hZ, pauliStringUnitary_zero, mul_one]
    rfl
  · rintro ⟨x, rfl⟩
    refine ⟨pauliXUnitary x, ⟨x, rfl⟩, ?_⟩
    ext
    have hZ : pauliZString (0 : Fin n → ZMod 2) = 0 := by ext j; simp [pauliZString]
    rw [quotientPauliMulEquiv_apply, hZ, pauliStringUnitary_zero, mul_one]
    rfl

private noncomputable def quotientPauliZEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃ quotientPauliZSubgroup n where
  toFun z := ⟨quotientPauliMulEquiv n (Multiplicative.ofAdd (0, z)),
    (mem_quotientPauliZSubgroup_iff _).mpr ⟨z, rfl⟩⟩
  invFun q := Classical.choose ((mem_quotientPauliZSubgroup_iff q.val).mp q.property)
  left_inv z := by
    have hspec := Classical.choose_spec
      ((mem_quotientPauliZSubgroup_iff (quotientPauliMulEquiv n (Multiplicative.ofAdd (0, z)))).mp
        ((mem_quotientPauliZSubgroup_iff _).mpr ⟨z, rfl⟩))
    have hinj := (quotientPauliMulEquiv n).injective hspec.symm
    exact congrArg (fun p : Multiplicative ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ↦ p.toAdd.2) hinj
  right_inv q := by
    ext
    exact congrArg Subtype.val
      (Classical.choose_spec ((mem_quotientPauliZSubgroup_iff q.val).mp q.property)).symm

private noncomputable def quotientPauliXEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃ quotientPauliXSubgroup n where
  toFun x := ⟨quotientPauliMulEquiv n (Multiplicative.ofAdd (x, 0)),
    (mem_quotientPauliXSubgroup_iff _).mpr ⟨x, rfl⟩⟩
  invFun q := Classical.choose ((mem_quotientPauliXSubgroup_iff q.val).mp q.property)
  left_inv x := by
    have hspec := Classical.choose_spec
      ((mem_quotientPauliXSubgroup_iff (quotientPauliMulEquiv n (Multiplicative.ofAdd (x, 0)))).mp
        ((mem_quotientPauliXSubgroup_iff _).mpr ⟨x, rfl⟩))
    have hinj := (quotientPauliMulEquiv n).injective hspec.symm
    exact congrArg (fun p : Multiplicative ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ↦ p.toAdd.1) hinj
  right_inv q := by
    ext
    exact congrArg Subtype.val
      (Classical.choose_spec ((mem_quotientPauliXSubgroup_iff q.val).mp q.property)).symm

/-- The projective $Z$-type subgroup $\mathcal{P}_Z$ has cardinality $2^n$. -/
theorem natCard_quotientPauliZSubgroup (n : ℕ) :
    Nat.card (quotientPauliZSubgroup n) = 2 ^ n := by
  rw [← Nat.card_congr (quotientPauliZEquiv n), Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- The projective $X$-type subgroup $\mathcal{P}_X$ has cardinality $2^n$. -/
theorem natCard_quotientPauliXSubgroup (n : ℕ) :
    Nat.card (quotientPauliXSubgroup n) = 2 ^ n := by
  rw [← Nat.card_congr (quotientPauliXEquiv n), Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- $\mathcal{P}_Z$ and $\mathcal{P}_X$ generate the full projective Pauli group $\mathcal{P}_n$.
-/
theorem quotientPauliZSubgroup_sup_quotientPauliXSubgroup (n : ℕ) :
    quotientPauliZSubgroup n ⊔ quotientPauliXSubgroup n = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨p, rfl⟩ := (quotientPauliMulEquiv n).surjective q
  rcases hxz : p.toAdd with ⟨x, z⟩
  have hp : p = Multiplicative.ofAdd (0, z) * Multiplicative.ofAdd (x, 0) := by
    apply Multiplicative.toAdd.injective
    simp [hxz]
  rw [hp, map_mul]
  exact Subgroup.mul_mem_sup
    ((mem_quotientPauliZSubgroup_iff _).mpr ⟨z, rfl⟩)
    ((mem_quotientPauliXSubgroup_iff _).mpr ⟨x, rfl⟩)

/-- $\mathcal{P}_Z$ and $\mathcal{P}_X$ have trivial intersection in $\mathcal{P}_n$. -/
theorem quotientPauliZSubgroup_inf_quotientPauliXSubgroup (n : ℕ) :
    quotientPauliZSubgroup n ⊓ quotientPauliXSubgroup n = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  rw [Subgroup.mem_inf, mem_quotientPauliZSubgroup_iff, mem_quotientPauliXSubgroup_iff] at hq
  obtain ⟨⟨z, hz⟩, ⟨x, hx⟩⟩ := hq
  have hinj := (quotientPauliMulEquiv n).injective (hz.symm.trans hx)
  have hxz : ((0 : Fin n → ZMod 2), z) = (x, 0) :=
    congrArg Multiplicative.toAdd hinj
  have hz0 : z = 0 := congrArg Prod.snd hxz
  rw [Subgroup.mem_bot, hz, hz0]
  exact map_one (quotientPauliMulEquiv n)

end PauliAndProjectivePauliGroups

end QuantumInformation
end PaperLib
