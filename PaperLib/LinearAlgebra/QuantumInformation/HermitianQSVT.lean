module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumSignalProcessing
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.Order

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hermitian Quantum Singular Value Transformation (QSVT)

This module lifts single-qubit Quantum Signal Processing (`exists_qspCircuitMatrix_eq_iff`) to
multi-qubit Hermitian block-encodings under standard Lean axioms, without assuming the ambient
unitary $U_A$ is Hermitian:

1. **Ancilla-zero controlled phase rotations and open-control CNOT decomposition**:
   `qsvtOpenControlNot` ($C_\Pi X$) and `qsvtControlledRot` ($CR_\phi$), with group-homomorphism
   laws, unitarity, and the gate synthesis identity `qsvtControlledRot_eq_cnot_conj` expressing
   $CR_\phi = (C_\Pi X)(e^{-i\phi Z} \otimes I_{2^{m+n}})(C_\Pi X)$.
2. **Alternating $U_A / U_A^\dagger$ QSVT circuits**: `qsvtCoreCircuit` alternating
   $I_2 \otimes U_A$ and $I_2 \otimes U_A^\dagger$ from right to left across signal-processing
   steps, its reduction `qsvtCoreCircuit_eq_qsvtSymmetricCoreCircuit_of_isHermitian` to
   `qsvtSymmetricCoreCircuit` when $U_A$ is self-adjoint, and the Hadamard-sandwiched circuit
   `qsvtHermitianCircuit` with composite-register unitarity
   (`qsvtHermitianCircuit_mem_unitaryGroup`).
3. **Two-dimensional qubitized invariant subspace and eigenvalue transformation**:
   `qsvtHermitian_eigenvec`, `qsvtHermitian_exists_poly`, `qsvtHermitian_exists_realPoly`, and
   `qsvtHermitian_exists_realPoly_of_bound`, proving polynomial transformations on every eigenspace
   of any Hermitian matrix $A$ encoded in the $|0^m\rangle\langle 0^m|$ block of an arbitrary
   unitary $U_A$.
4. **Matrix-level continuous functional calculus block-encoding**:
   `qsvtHermitianCircuit_block_eq_cfc`, `qsvtHermitian_exists_poly_cfc`,
   `qsvtHermitian_exists_realPoly_cfc`, `qsvtHermitian_exists_realPoly_cfc_of_bound`, and the
   specializations `qsvtHermitian_exists_chebyshev_two_cfc` and
   `qsvtHermitian_exists_half_const_degree_two_cfc`, identifying the $(|0\rangle|0^m\rangle)$-block
   of `qsvtHermitianCircuit` with `cfc (fun x ↦ f.eval x) A`.

## Main declarations

- `QuantumInformation.qsvtOpenControlNot`, `QuantumInformation.qsvtControlledRot`,
  `QuantumInformation.qsvtControlledRot_eq_cnot_conj`.
- `QuantumInformation.qsvtCoreCircuit`, `QuantumInformation.qsvtSymmetricCoreCircuit`,
  `QuantumInformation.qsvtHermitianCircuit`,
  `QuantumInformation.qsvtHermitianCircuit_mem_unitaryGroup`.
- `QuantumInformation.qsvtHermitian_eigenvec`, `QuantumInformation.qsvtHermitian_exists_poly`,
  `QuantumInformation.qsvtHermitian_exists_realPoly`,
  `QuantumInformation.qsvtHermitian_exists_realPoly_of_bound`.
- `QuantumInformation.qsvtHermitianCircuit_block_eq_cfc`,
  `QuantumInformation.qsvtHermitian_exists_poly_cfc`,
  `QuantumInformation.qsvtHermitian_exists_realPoly_cfc`,
  `QuantumInformation.qsvtHermitian_exists_realPoly_cfc_of_bound`,
  `QuantumInformation.qsvtHermitian_exists_chebyshev_two_cfc`,
  `QuantumInformation.qsvtHermitian_exists_half_const_degree_two_cfc`.

## References

* Diyi Liu, Weijie Du, Lin Lin, James P. Vary, Chao Yang, *An Efficient Quantum Circuit for
  Block Encoding a Pairing Hamiltonian*, arXiv:2402.11205 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Kronecker ComplexConjugate

namespace QuantumInformation

/-! ### 1. Ancilla-zero controlled phase rotations and open-control CNOT synthesis -/

section ControlledPhaseRotation

private def blockDiagBool {γ : Type*} [DecidableEq γ] (F : γ → Matrix Bool Bool ℂ) :
    Matrix (Bool × γ) (Bool × γ) ℂ :=
  Matrix.of fun (s₁, x₁) (s₂, x₂) ↦ if x₁ = x₂ then F x₁ s₁ s₂ else 0

@[simp]
private lemma blockDiagBool_apply {γ : Type*} [DecidableEq γ] (F : γ → Matrix Bool Bool ℂ)
    (s₁ s₂ : Bool) (x₁ x₂ : γ) :
    blockDiagBool F (s₁, x₁) (s₂, x₂) = if x₁ = x₂ then F x₁ s₁ s₂ else 0 :=
  rfl

private lemma blockDiagBool_mul {γ : Type*} [Fintype γ] [DecidableEq γ]
    (F G : γ → Matrix Bool Bool ℂ) :
    blockDiagBool F * blockDiagBool G = blockDiagBool fun x ↦ F x * G x := by
  ext ⟨s₁, x₁⟩ ⟨s₂, x₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hx : x₁ = x₂
  · subst hx
    have hrow : ∀ s : Bool,
        (∑ y : γ, blockDiagBool F (s₁, x₁) (s, y) * blockDiagBool G (s, y) (s₂, x₁)) =
          F x₁ s₁ s * G x₁ s s₂ := fun s ↦ by
      rw [Finset.sum_eq_single x₁ (fun y _ hy ↦ by simp [hy.symm]) (by simp)]
      simp
    simp_rw [hrow]
    simp [Matrix.mul_apply]
  · simp only [blockDiagBool_apply, hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : x₁ = y
    · subst hy; simp [hx]
    · simp [hy]

private lemma blockDiagBool_conjTranspose {γ : Type*} [DecidableEq γ]
    (F : γ → Matrix Bool Bool ℂ) :
    (blockDiagBool F)ᴴ = blockDiagBool fun x ↦ (F x)ᴴ := by
  ext ⟨s₁, x₁⟩ ⟨s₂, x₂⟩
  by_cases hx : x₁ = x₂
  · subst hx; simp
  · simp [hx, Ne.symm hx]

private lemma blockDiagBool_one {γ : Type*} [DecidableEq γ] :
    blockDiagBool (fun _ : γ ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext ⟨s₁, x₁⟩ ⟨s₂, x₂⟩
  by_cases hx : x₁ = x₂ <;> simp [hx, Matrix.one_apply]

/-- Open-control CNOT gate $C_\Pi X$ on `Bool × ((Fin m → Bool) × (Fin n → Bool))`: flips the
`Bool` signal qubit via `pauliXBool` when the $m$-qubit block-encoding ancilla register equals
$|0^m\rangle$ (`fun _ ↦ false`), and acts as the identity otherwise. -/
def qsvtOpenControlNot (m n : ℕ) :
    Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
  (controlledNot fun x : (Fin m → Bool) × (Fin n → Bool) ↦
      x.1 = fun _ : Fin m ↦ false).reindex
    (Equiv.prodComm _ _) (Equiv.prodComm _ _)

/-- Definitional expansion of `qsvtOpenControlNot`. -/
lemma qsvtOpenControlNot_def (m n : ℕ) :
    qsvtOpenControlNot m n =
      (controlledNot fun x : (Fin m → Bool) × (Fin n → Bool) ↦
          x.1 = fun _ : Fin m ↦ false).reindex
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
  rfl

/-- Entrywise evaluation of `qsvtOpenControlNot`. -/
@[simp, grind =]
lemma qsvtOpenControlNot_apply (m n : ℕ)
    (s₁ s₂ : Bool) (a₁ a₂ : Fin m → Bool) (j₁ j₂ : Fin n → Bool) :
    qsvtOpenControlNot m n (s₁, a₁, j₁) (s₂, a₂, j₂) =
      if a₁ = a₂ ∧ j₁ = j₂ then
        (if a₁ = (fun _ : Fin m ↦ false) then pauliXBool s₁ s₂
         else (1 : Matrix Bool Bool ℂ) s₁ s₂)
      else 0 := by
  simp [qsvtOpenControlNot_def, controlledNot_def, Prod.ext_iff]

private lemma qsvtOpenControlNot_eq_blockDiag (m n : ℕ) :
    qsvtOpenControlNot m n =
      blockDiagBool fun x : (Fin m → Bool) × (Fin n → Bool) ↦
        if x.1 = (fun _ : Fin m ↦ false) then pauliXBool else 1 := by
  ext ⟨s₁, a₁, j₁⟩ ⟨s₂, a₂, j₂⟩
  simp only [qsvtOpenControlNot_apply, blockDiagBool_apply, Prod.mk.injEq]
  split_ifs <;> rfl

/-- The ancilla-zero open-control CNOT gate `qsvtOpenControlNot m n` is Hermitian. -/
theorem qsvtOpenControlNot_isHermitian (m n : ℕ) :
    (qsvtOpenControlNot m n).IsHermitian := by
  rw [Matrix.IsHermitian, qsvtOpenControlNot_eq_blockDiag, blockDiagBool_conjTranspose]
  congr 1; funext x; split_ifs
  · ext a b; cases a <;> cases b <;> simp
  · exact Matrix.isHermitian_one

/-- `qsvtOpenControlNot m n` is an involution: $(C_\Pi X)^2 = I$. -/
@[simp]
theorem qsvtOpenControlNot_mul_self (m n : ℕ) :
    qsvtOpenControlNot m n * qsvtOpenControlNot m n = 1 := by
  rw [qsvtOpenControlNot_eq_blockDiag, blockDiagBool_mul, ← blockDiagBool_one]
  congr 1; funext x; split_ifs <;> simp

/-- `qsvtOpenControlNot m n` belongs to `Matrix.unitaryGroup`. -/
theorem qsvtOpenControlNot_mem_unitaryGroup (m n : ℕ) :
    qsvtOpenControlNot m n ∈
      Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ := by
  rw [qsvtOpenControlNot_def, reindex_mem_unitaryGroup_iff]
  exact controlledNot_mem_unitaryGroup _

/-- Controlled phase rotation $CR_\phi$ on `Bool × ((Fin m → Bool) × (Fin n → Bool))`:
applies $e^{i\phi Z}$ on the signal qubit when the $m$-qubit block-encoding ancilla register is
$|0^m\rangle$, and $e^{-i\phi Z}$ on the signal qubit when the ancilla register is orthogonal to
$|0^m\rangle$. -/
noncomputable def qsvtControlledRot (m n : ℕ) (φ : ℝ) :
    Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
  Matrix.of fun (s₁, a₁, j₁) (s₂, a₂, j₂) ↦
    if a₁ = a₂ ∧ j₁ = j₂ then
      (if a₁ = (fun _ : Fin m ↦ false) then phaseZBool φ s₁ s₂ else phaseZBool (-φ) s₁ s₂)
    else 0

/-- Definitional expansion of `qsvtControlledRot`. -/
lemma qsvtControlledRot_def (m n : ℕ) (φ : ℝ) :
    qsvtControlledRot m n φ =
      Matrix.of fun (s₁, a₁, j₁) (s₂, a₂, j₂) ↦
        if a₁ = a₂ ∧ j₁ = j₂ then
          (if a₁ = (fun _ : Fin m ↦ false) then phaseZBool φ s₁ s₂ else phaseZBool (-φ) s₁ s₂)
        else 0 := by
  rfl

/-- Entrywise evaluation of `qsvtControlledRot`. -/
@[simp, grind =]
lemma qsvtControlledRot_apply (m n : ℕ) (φ : ℝ)
    (s₁ s₂ : Bool) (a₁ a₂ : Fin m → Bool) (j₁ j₂ : Fin n → Bool) :
    qsvtControlledRot m n φ (s₁, a₁, j₁) (s₂, a₂, j₂) =
      if a₁ = a₂ ∧ j₁ = j₂ then
        (if a₁ = (fun _ : Fin m ↦ false) then phaseZBool φ s₁ s₂ else phaseZBool (-φ) s₁ s₂)
      else 0 := by
  rfl

private lemma qsvtControlledRot_eq_blockDiag (m n : ℕ) (φ : ℝ) :
    qsvtControlledRot m n φ =
      blockDiagBool fun x : (Fin m → Bool) × (Fin n → Bool) ↦
        if x.1 = (fun _ : Fin m ↦ false) then phaseZBool φ else phaseZBool (-φ) := by
  ext ⟨s₁, a₁, j₁⟩ ⟨s₂, a₂, j₂⟩
  simp only [qsvtControlledRot_apply, blockDiagBool_apply, Prod.mk.injEq]
  split_ifs <;> rfl

/-- At zero phase angle, `qsvtControlledRot m n 0` is the identity matrix. -/
@[simp]
theorem qsvtControlledRot_zero (m n : ℕ) :
    qsvtControlledRot m n 0 = 1 := by
  rw [qsvtControlledRot_eq_blockDiag, ← blockDiagBool_one]
  congr 1; funext x
  have hp0 : phaseZBool 0 = 1 := by ext a b; cases a <;> cases b <;> simp
  simp [hp0]

/-- Conjugate transpose of `qsvtControlledRot m n φ` negates the rotation angle `φ`. -/
@[simp]
theorem qsvtControlledRot_conjTranspose (m n : ℕ) (φ : ℝ) :
    (qsvtControlledRot m n φ)ᴴ = qsvtControlledRot m n (-φ) := by
  have hp_adj : ∀ θ : ℝ, (phaseZBool θ)ᴴ = phaseZBool (-θ) := fun θ ↦ by
    ext a b; cases a <;> cases b <;> simp [← Complex.exp_conj]
  rw [qsvtControlledRot_eq_blockDiag, qsvtControlledRot_eq_blockDiag, blockDiagBool_conjTranspose]
  congr 1; funext x; split_ifs <;> simp [hp_adj]

/-- Composition law $CR_{\phi_1} CR_{\phi_2} = CR_{\phi_1 + \phi_2}$ for `qsvtControlledRot`. -/
theorem qsvtControlledRot_mul (m n : ℕ) (φ₁ φ₂ : ℝ) :
    qsvtControlledRot m n φ₁ * qsvtControlledRot m n φ₂ =
      qsvtControlledRot m n (φ₁ + φ₂) := by
  rw [qsvtControlledRot_eq_blockDiag, qsvtControlledRot_eq_blockDiag,
    qsvtControlledRot_eq_blockDiag, blockDiagBool_mul]
  congr 1; funext x; split_ifs
  · exact phaseZBool_mul_phaseZBool φ₁ φ₂
  · rw [phaseZBool_mul_phaseZBool]; congr 1; ring

/-- **Gate-level decomposition of `qsvtControlledRot`**: conjugating the single-qubit $Z$-phase
rotation $e^{-i\phi Z} \otimes I_{2^{m+n}}$ by the ancilla-zero open-control CNOT gate
`qsvtOpenControlNot m n` yields `qsvtControlledRot m n φ`. -/
theorem qsvtControlledRot_eq_cnot_conj (m n : ℕ) (φ : ℝ) :
    qsvtControlledRot m n φ =
      qsvtOpenControlNot m n *
        (phaseZBool (-φ) ⊗ₖ
          (1 : Matrix ((Fin m → Bool) × (Fin n → Bool))
            ((Fin m → Bool) × (Fin n → Bool)) ℂ)) *
        qsvtOpenControlNot m n := by
  have hkron :
      (phaseZBool (-φ) ⊗ₖ
        (1 : Matrix ((Fin m → Bool) × (Fin n → Bool))
          ((Fin m → Bool) × (Fin n → Bool)) ℂ)) =
        blockDiagBool fun _ ↦ phaseZBool (-φ) := by
    ext ⟨s₁, x₁⟩ ⟨s₂, x₂⟩
    by_cases hx : x₁ = x₂ <;> simp [hx]
  have hxconj : pauliXBool * phaseZBool (-φ) * pauliXBool = phaseZBool φ := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
  rw [qsvtControlledRot_eq_blockDiag, qsvtOpenControlNot_eq_blockDiag, hkron,
    blockDiagBool_mul, blockDiagBool_mul]
  congr 1; funext x; split_ifs
  · exact hxconj.symm
  · simp

/-- `qsvtControlledRot m n φ` belongs to `Matrix.unitaryGroup` on `1 + m + n` qubits. -/
theorem qsvtControlledRot_mem_unitaryGroup (m n : ℕ) (φ : ℝ) :
    qsvtControlledRot m n φ ∈
      Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    qsvtControlledRot_conjTranspose, qsvtControlledRot_mul, add_neg_cancel,
    qsvtControlledRot_zero]

end ControlledPhaseRotation

/-! ### 2. Alternating $U_A / U_A^\dagger$ QSVT circuit and unitarity -/

section AlternatingCircuit

/-- Alternating QSVT core sequence $W_\Phi(U_A)$ on `Bool × ((Fin m → Bool) × (Fin n → Bool))`:
applies alternating `qsvtControlledRot` and block-encoding steps where the right-to-left unitary
calls alternate $I_2 \otimes U_A$, $I_2 \otimes U_A^\dagger$, $I_2 \otimes U_A$, $\dots$ so that
the first unitary acting on an input vector is $I_2 \otimes U_A$. -/
noncomputable def qsvtCoreCircuit (m n : ℕ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    {d : ℕ} → (Fin (d + 1) → ℝ) →
      Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
        (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ
  | 0, Φ => qsvtControlledRot m n (Φ 0)
  | d + 1, Φ =>
    qsvtCoreCircuit m n U_Aᴴ (fun j : Fin (d + 1) ↦ Φ j.castSucc) *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_A) *
      qsvtControlledRot m n (Φ (Fin.last (d + 1)))

/-- Base-case unfolding equation for `qsvtCoreCircuit` at degree `0`. -/
@[simp]
lemma qsvtCoreCircuit_zero (m n : ℕ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin 1 → ℝ) :
    qsvtCoreCircuit m n U_A Φ = qsvtControlledRot m n (Φ 0) := by
  rfl

/-- Step unfolding equation for `qsvtCoreCircuit` at degree `d + 1`. -/
lemma qsvtCoreCircuit_succ {d : ℕ} (m n : ℕ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 2) → ℝ) :
    qsvtCoreCircuit m n U_A Φ =
      qsvtCoreCircuit m n U_Aᴴ (fun j : Fin (d + 1) ↦ Φ j.castSucc) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_A) *
        qsvtControlledRot m n (Φ (Fin.last (d + 1))) := by
  rfl

/-- Explicit two-step recurrence for `qsvtCoreCircuit` exhibiting the right-to-left alternation
$(I_2 \otimes U_A^\dagger) \, CR_{\phi_{d+1}} \, (I_2 \otimes U_A) \, CR_{\phi_{d+2}}$. -/
theorem qsvtCoreCircuit_succ_succ {d : ℕ} (m n : ℕ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 3) → ℝ) :
    qsvtCoreCircuit m n U_A Φ =
      qsvtCoreCircuit m n U_A (fun j : Fin (d + 1) ↦ Φ j.castSucc.castSucc) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_Aᴴ) *
        qsvtControlledRot m n (Φ (Fin.last (d + 1)).castSucc) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_A) *
        qsvtControlledRot m n (Φ (Fin.last (d + 2))) := by
  rw [qsvtCoreCircuit_succ, qsvtCoreCircuit_succ, Matrix.conjTranspose_conjTranspose]

/-- Constant-$U_A$ QSVT core sequence for self-adjoint block-encodings ($U_A^\dagger = U_A$),
applying $I_2 \otimes U_A$ at every step without conjugate transposition. -/
noncomputable def qsvtSymmetricCoreCircuit (m n : ℕ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    {d : ℕ} → (Fin (d + 1) → ℝ) →
      Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
        (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ
  | 0, Φ => qsvtControlledRot m n (Φ 0)
  | d + 1, Φ =>
    qsvtSymmetricCoreCircuit m n U_A (fun j : Fin (d + 1) ↦ Φ j.castSucc) *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_A) *
      qsvtControlledRot m n (Φ (Fin.last (d + 1)))

/-- Base-case unfolding equation for `qsvtSymmetricCoreCircuit` at degree `0`. -/
@[simp]
lemma qsvtSymmetricCoreCircuit_zero (m n : ℕ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin 1 → ℝ) :
    qsvtSymmetricCoreCircuit m n U_A Φ = qsvtControlledRot m n (Φ 0) := by
  rfl

/-- Step unfolding equation for `qsvtSymmetricCoreCircuit` at degree `d + 1`. -/
lemma qsvtSymmetricCoreCircuit_succ {d : ℕ} (m n : ℕ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 2) → ℝ) :
    qsvtSymmetricCoreCircuit m n U_A Φ =
      qsvtSymmetricCoreCircuit m n U_A (fun j : Fin (d + 1) ↦ Φ j.castSucc) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_A) *
        qsvtControlledRot m n (Φ (Fin.last (d + 1))) := by
  rfl

/-- When $U_A$ is Hermitian, the step recurrence of `qsvtCoreCircuit` uses $U_A$ itself. -/
theorem qsvtCoreCircuit_succ_of_isHermitian {d : ℕ} (m n : ℕ)
    {U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    (hU : U_A.IsHermitian) (Φ : Fin (d + 2) → ℝ) :
    qsvtCoreCircuit m n U_A Φ =
      qsvtCoreCircuit m n U_A (fun j : Fin (d + 1) ↦ Φ j.castSucc) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_A) *
        qsvtControlledRot m n (Φ (Fin.last (d + 1))) := by
  rw [qsvtCoreCircuit_succ, hU.eq]

/-- When $U_A$ is Hermitian, the alternating circuit `qsvtCoreCircuit` coincides with the
constant-$U_A$ circuit `qsvtSymmetricCoreCircuit`. -/
theorem qsvtCoreCircuit_eq_qsvtSymmetricCoreCircuit_of_isHermitian {d : ℕ} (m n : ℕ)
    {U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    (hU : U_A.IsHermitian) (Φ : Fin (d + 1) → ℝ) :
    qsvtCoreCircuit m n U_A Φ = qsvtSymmetricCoreCircuit m n U_A Φ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [qsvtCoreCircuit_succ_of_isHermitian m n hU, qsvtSymmetricCoreCircuit_succ, ih]

/-- Full Hadamard-sandwiched Hermitian QSVT circuit
$U_{\mathrm{QSVT}}(\Phi) = (H \otimes I_{2^{m+n}}) \, W_\Phi(U_A) \, (H \otimes I_{2^{m+n}})$ on
`Bool × ((Fin m → Bool) × (Fin n → Bool))`. -/
noncomputable def qsvtHermitianCircuit {d : ℕ} (m n : ℕ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
  (hadamardBool ⊗ₖ (1 : Matrix ((Fin m → Bool) × (Fin n → Bool))
    ((Fin m → Bool) × (Fin n → Bool)) ℂ)) *
  qsvtCoreCircuit m n U_A Φ *
  (hadamardBool ⊗ₖ (1 : Matrix ((Fin m → Bool) × (Fin n → Bool))
    ((Fin m → Bool) × (Fin n → Bool)) ℂ))

/-- Definitional expansion of `qsvtHermitianCircuit`. -/
lemma qsvtHermitianCircuit_def {d : ℕ} (m n : ℕ)
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    qsvtHermitianCircuit m n U_A Φ =
      (hadamardBool ⊗ₖ (1 : Matrix ((Fin m → Bool) × (Fin n → Bool))
        ((Fin m → Bool) × (Fin n → Bool)) ℂ)) *
      qsvtCoreCircuit m n U_A Φ *
      (hadamardBool ⊗ₖ (1 : Matrix ((Fin m → Bool) × (Fin n → Bool))
        ((Fin m → Bool) × (Fin n → Bool)) ℂ)) := by
  rfl

private lemma kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A ∈ Matrix.unitaryGroup α ℂ) (hB : B ∈ Matrix.unitaryGroup β ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA hB ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB,
    Matrix.one_kronecker_one]

/-- Whenever $U_A$ is unitary, the alternating core circuit `qsvtCoreCircuit m n U_A Φ` is
unitary on `1 + m + n` qubits. -/
theorem qsvtCoreCircuit_mem_unitaryGroup {d : ℕ} (m n : ℕ)
    {U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    (hU : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    qsvtCoreCircuit m n U_A Φ ∈
      Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ := by
  induction d generalizing U_A with
  | zero => exact qsvtControlledRot_mem_unitaryGroup m n (Φ 0)
  | succ d ih =>
    have hUstar : U_Aᴴ ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hU
    rw [qsvtCoreCircuit_succ]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (ih hUstar _)
        (kronecker_mem_unitaryGroup (Submonoid.one_mem _) hU))
      (qsvtControlledRot_mem_unitaryGroup m n (Φ (Fin.last (d + 1))))

/-- Whenever $U_A$ is unitary, `qsvtHermitianCircuit m n U_A Φ` is unitary on `1 + m + n`
qubits. -/
theorem qsvtHermitianCircuit_mem_unitaryGroup {d : ℕ} (m n : ℕ)
    {U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    (hU : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    qsvtHermitianCircuit m n U_A Φ ∈
      Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ := by
  have hH : (hadamardBool ⊗ₖ (1 : Matrix ((Fin m → Bool) × (Fin n → Bool))
      ((Fin m → Bool) × (Fin n → Bool)) ℂ)) ∈
      Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
    kronecker_mem_unitaryGroup hadamardBool_mem_unitaryGroup (Submonoid.one_mem _)
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hH (qsvtCoreCircuit_mem_unitaryGroup m n hU Φ)) hH

end AlternatingCircuit

/-! ### 3. Two-dimensional qubitized invariant subspace and eigenvalue transformation -/

section QSVTHermitianEigenvec

/-- Any matrix $A$ block-encoded in the $|0^m\rangle\langle 0^m|$ sector of a Hermitian matrix
$U_A$ is itself Hermitian. -/
theorem isHermitian_of_blockEncoding_isHermitian {m n : ℕ}
    {U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    (hU_herm : U_A.IsHermitian)
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k) :
    A.IsHermitian := by
  ext j k
  rw [Matrix.conjTranspose_apply, ← hBE k j, ← Matrix.conjTranspose_apply, hU_herm.eq, hBE j k]

private def qsvtSignalLift (s : Bool) {α : Type*} (w : α → ℂ) : Bool × α → ℂ :=
  fun (b, x) ↦ if b = s then w x else 0

@[simp]
private lemma qsvtSignalLift_apply (s : Bool) {α : Type*} (w : α → ℂ) (b : Bool) (x : α) :
    qsvtSignalLift s w (b, x) = if b = s then w x else 0 :=
  rfl

private lemma qsvtControlledRot_mulVec_lift (m n : ℕ) (φ : ℝ) (s : Bool)
    (w : (Fin m → Bool) × (Fin n → Bool) → ℂ) (sgn : ℂ)
    (hw : ∀ a j, w (a, j) ≠ 0 →
      (if s = false then
         if a = (fun _ : Fin m ↦ false) then Complex.exp (Complex.I * φ)
         else Complex.exp (-Complex.I * φ)
       else
         if a = (fun _ : Fin m ↦ false) then Complex.exp (-Complex.I * φ)
         else Complex.exp (Complex.I * φ)) = sgn) :
    qsvtControlledRot m n φ *ᵥ qsvtSignalLift s w = sgn • qsvtSignalLift s w := by
  ext ⟨b, a, j⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single (a, j)]
    · simp only [qsvtControlledRot_apply, and_self, ↓reduceIte, qsvtSignalLift_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hbs : b = s
      · subst hbs
        by_cases hw0 : w (a, j) = 0
        · simp [hw0]
        · have hsgn := hw a j hw0
          cases b <;> by_cases ha : a = (fun _ : Fin m ↦ false) <;>
            simp [ha, phaseZBool_apply] at hsgn ⊢ <;> simp [hsgn]
      · simp [hbs]
    · rintro ⟨a', j'⟩ _ haj
      by_cases h : a = a' ∧ j = j'
      · exact absurd (Prod.ext h.1.symm h.2.symm) haj
      · simp [h]
    · simp
  · intro b' _ hb
    refine Finset.sum_eq_zero fun ⟨a', j'⟩ _ ↦ ?_
    by_cases ha : a = a' ∧ j = j'
    · rcases ha with ⟨rfl, rfl⟩
      cases b <;> cases b' <;> simp at hb ⊢
    · simp [ha]
  · simp

private lemma kronecker_one_mulVec_lift {β : Type*} [Fintype β]
    (M : Matrix β β ℂ) (s : Bool) (w : β → ℂ) :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ M) *ᵥ qsvtSignalLift s w =
      qsvtSignalLift s (M *ᵥ w) := by
  ext ⟨b, x⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte, one_mul,
      qsvtSignalLift_apply, Matrix.mulVec, dotProduct]
    split_ifs <;> simp
  · intro b' _ hb
    exact Finset.sum_eq_zero fun y _ ↦ by simp [hb.symm]
  · simp

private lemma hadamard_kronecker_one_mulVec_lift {β : Type*} [Fintype β] [DecidableEq β]
    (w₀ w₁ : β → ℂ) :
    (hadamardBool ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ
        (qsvtSignalLift false w₀ + qsvtSignalLift true w₁) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (qsvtSignalLift false (w₀ + w₁) + qsvtSignalLift true (w₀ - w₁)) := by
  ext ⟨b, x⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
  have hsum : ∀ s : Bool,
      (∑ y : β, (hadamardBool ⊗ₖ (1 : Matrix β β ℂ)) (b, x) (s, y) *
        (qsvtSignalLift false w₀ + qsvtSignalLift true w₁) (s, y)) =
        hadamardBool b s * (if s = false then w₀ x else w₁ x) := fun s ↦ by
    rw [Finset.sum_eq_single x]
    · simp only [Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte, mul_one,
        Pi.add_apply, qsvtSignalLift_apply]
      cases s <;> simp
    · intro y _ hy
      simp [hy.symm]
    · simp
  rw [hsum false, hsum true]
  cases b <;> simp [qsvtSignalLift_apply] <;> ring

private lemma qsvtSingleStep_mulVec_lift {m n : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (v₀ w₁ w₂ : (Fin m → Bool) × (Fin n → Bool) → ℂ)
    (hv₀_supp : ∀ a j, v₀ (a, j) ≠ 0 → a = fun _ : Fin m ↦ false)
    (hw₂_supp : ∀ a j, w₂ (a, j) ≠ 0 → a ≠ fun _ : Fin m ↦ false)
    {t : ℝ}
    (hU₀ : U_A *ᵥ v₀ = (t : ℂ) • v₀ + (Real.sqrt (1 - t ^ 2) : ℂ) • w₁)
    (hU₂ : U_A *ᵥ w₂ = (Real.sqrt (1 - t ^ 2) : ℂ) • v₀ - (t : ℂ) • w₁)
    (φ : ℝ) (b : Bool) (c₀ c₁ : ℂ) :
    let s : ℂ := (Real.sqrt (1 - t ^ 2) : ℂ)
    let e₀ : ℂ := if b = false then Complex.exp (Complex.I * φ) else Complex.exp (-Complex.I * φ)
    let e₁ : ℂ := if b = false then Complex.exp (-Complex.I * φ) else Complex.exp (Complex.I * φ)
    (((1 : Matrix Bool Bool ℂ) ⊗ₖ U_A) * qsvtControlledRot m n φ) *ᵥ
        (c₀ • qsvtSignalLift b v₀ + c₁ • qsvtSignalLift b w₂) =
      ((t : ℂ) * e₀ * c₀ + s * e₁ * c₁) • qsvtSignalLift b v₀ +
      (s * e₀ * c₀ - (t : ℂ) * e₁ * c₁) • qsvtSignalLift b w₁ := by
  intro s e₀ e₁
  have hrot0 : qsvtControlledRot m n φ *ᵥ qsvtSignalLift b v₀ = e₀ • qsvtSignalLift b v₀ :=
    qsvtControlledRot_mulVec_lift m n φ b v₀ e₀ fun a j h ↦ by
      cases b <;> simp [e₀, hv₀_supp a j h]
  have hrot1 : qsvtControlledRot m n φ *ᵥ qsvtSignalLift b w₂ = e₁ • qsvtSignalLift b w₂ :=
    qsvtControlledRot_mulVec_lift m n φ b w₂ e₁ fun a j h ↦ by
      cases b <;> simp [e₁, hw₂_supp a j h]
  have hu0 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_A) *ᵥ qsvtSignalLift b v₀ =
      (t : ℂ) • qsvtSignalLift b v₀ + s • qsvtSignalLift b w₁ := by
    rw [kronecker_one_mulVec_lift, hU₀]
    ext ⟨b', x⟩; by_cases hb : b' = b <;> simp [hb, s]
  have hu1 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ U_A) *ᵥ qsvtSignalLift b w₂ =
      s • qsvtSignalLift b v₀ - (t : ℂ) • qsvtSignalLift b w₁ := by
    rw [kronecker_one_mulVec_lift, hU₂]
    ext ⟨b', x⟩; by_cases hb : b' = b <;> simp [hb, s]
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hrot0, hrot1, hu0, hu1]
  ext ⟨b', x⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma qsvtCoreCircuit_mulVec_qspPolyPair {m n : ℕ}
    (v₀ : (Fin m → Bool) × (Fin n → Bool) → ℂ)
    (hv₀_supp : ∀ a j, v₀ (a, j) ≠ 0 → a = fun _ : Fin m ↦ false)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∀ (d : ℕ)
      (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
      (w₁ w₂ : (Fin m → Bool) × (Fin n → Bool) → ℂ),
      (∀ a j, w₁ (a, j) ≠ 0 → a ≠ fun _ : Fin m ↦ false) →
      (∀ a j, w₂ (a, j) ≠ 0 → a ≠ fun _ : Fin m ↦ false) →
      U_A *ᵥ v₀ = (t : ℂ) • v₀ + (Real.sqrt (1 - t ^ 2) : ℂ) • w₁ →
      U_A *ᵥ w₂ = (Real.sqrt (1 - t ^ 2) : ℂ) • v₀ - (t : ℂ) • w₁ →
      U_Aᴴ *ᵥ v₀ = (t : ℂ) • v₀ + (Real.sqrt (1 - t ^ 2) : ℂ) • w₂ →
      U_Aᴴ *ᵥ w₁ = (Real.sqrt (1 - t ^ 2) : ℂ) • v₀ - (t : ℂ) • w₂ →
      ∀ (Φ : Fin (d + 1) → ℝ) (c₀ c₁ : ℂ),
        let pq := qspPolyPair Φ
        let s : ℂ := (Real.sqrt (1 - t ^ 2) : ℂ)
        let wOut := if d % 2 = 0 then w₂ else w₁
        (qsvtCoreCircuit m n U_A Φ *ᵥ
            (c₀ • qsvtSignalLift false v₀ + c₁ • qsvtSignalLift false w₂) =
          (Complex.I ^ d * (pq.1.eval (t : ℂ) * c₀ - pq.2.eval (t : ℂ) * s * c₁)) •
            qsvtSignalLift false v₀ +
          (Complex.I ^ d * ((polyConj pq.2).eval (t : ℂ) * s * c₀ +
              (polyConj pq.1).eval (t : ℂ) * c₁)) •
            qsvtSignalLift false wOut) ∧
        (qsvtCoreCircuit m n U_A Φ *ᵥ
            (c₀ • qsvtSignalLift true v₀ + c₁ • qsvtSignalLift true w₂) =
          ((-Complex.I) ^ d * ((polyConj pq.1).eval (t : ℂ) * c₀ -
              (polyConj pq.2).eval (t : ℂ) * s * c₁)) •
            qsvtSignalLift true v₀ +
          ((-Complex.I) ^ d * (pq.2.eval (t : ℂ) * s * c₀ + pq.1.eval (t : ℂ) * c₁)) •
            qsvtSignalLift true wOut) := by
  intro d
  induction d with
  | zero =>
    intro U_A _ w₂ _ hw₂_supp _ _ _ _ Φ c₀ c₁
    dsimp only
    rw [qsvtCoreCircuit_zero]
    have h00 := qsvtControlledRot_mulVec_lift m n (Φ 0) false v₀
      (Complex.exp (Complex.I * Φ 0)) fun a j h ↦ by simp [hv₀_supp a j h]
    have h01 := qsvtControlledRot_mulVec_lift m n (Φ 0) false w₂
      (Complex.exp (-Complex.I * Φ 0)) fun a j h ↦ by simp [hw₂_supp a j h]
    have h10 := qsvtControlledRot_mulVec_lift m n (Φ 0) true v₀
      (Complex.exp (-Complex.I * Φ 0)) fun a j h ↦ by simp [hv₀_supp a j h]
    have h11 := qsvtControlledRot_mulVec_lift m n (Φ 0) true w₂
      (Complex.exp (Complex.I * Φ 0)) fun a j h ↦ by simp [hw₂_supp a j h]
    constructor
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h00, h01,
        smul_smul, smul_smul]
      simp [qspPolyPair_zero, ← Complex.exp_conj, mul_comm]
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h10, h11,
        smul_smul, smul_smul]
      simp [qspPolyPair_zero, ← Complex.exp_conj, mul_comm]
  | succ d ih =>
    intro U_A w₁ w₂ hw₁_supp hw₂_supp hU₀ hU₂ hUstar₀ hUstar₁ Φ c₀ c₁
    let Φ' : Fin (d + 1) → ℝ := fun j ↦ Φ j.castSucc
    let φ : ℝ := Φ (Fin.last (d + 1))
    let p : Polynomial ℂ := (qspPolyPair Φ').1
    let q : Polynomial ℂ := (qspPolyPair Φ').2
    let s : ℂ := (Real.sqrt (1 - t ^ 2) : ℂ)
    have hsqrt : s ^ 2 = 1 - (t : ℂ) ^ 2 := by
      have hnonneg : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht]
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]; push_cast; ring
    have hp'_eval : (qspPolyPair Φ).1.eval (t : ℂ) =
        (-Complex.I * Complex.exp (Complex.I * φ)) * ((t : ℂ) * p.eval (t : ℂ)) +
          (Complex.I * Complex.exp (Complex.I * φ)) * ((1 - (t : ℂ) ^ 2) * q.eval (t : ℂ)) := by
      rw [qspPolyPair_succ]
      simp only [Φ', φ, p, q, Polynomial.smul_eq_C_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
    have hq'_eval : (qspPolyPair Φ).2.eval (t : ℂ) =
        (Complex.I * Complex.exp (-Complex.I * φ)) * p.eval (t : ℂ) +
          (Complex.I * Complex.exp (-Complex.I * φ)) * ((t : ℂ) * q.eval (t : ℂ)) := by
      rw [qspPolyPair_succ]
      simp only [Φ', φ, p, q, Polynomial.smul_eq_C_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hexp_pos : star (Complex.exp (Complex.I * φ)) = Complex.exp (-Complex.I * φ) := by
      simp [← Complex.exp_conj]
    have hexp_neg : star (Complex.exp (-Complex.I * φ)) = Complex.exp (Complex.I * φ) := by
      simp [← Complex.exp_conj]
    have hp'_I : Complex.I * (qspPolyPair Φ).1.eval (t : ℂ) =
        Complex.exp (Complex.I * φ) * ((t : ℂ) * p.eval (t : ℂ) - s ^ 2 * q.eval (t : ℂ)) := by
      rw [hp'_eval, ← hsqrt]
      linear_combination
        (Complex.exp (Complex.I * φ) * (-(t : ℂ) * p.eval (t : ℂ) + s ^ 2 * q.eval (t : ℂ))) *
          Complex.I_sq
    have hq'_I : Complex.I * (qspPolyPair Φ).2.eval (t : ℂ) =
        -Complex.exp (-Complex.I * φ) * (p.eval (t : ℂ) + (t : ℂ) * q.eval (t : ℂ)) := by
      rw [hq'_eval]
      linear_combination
        (Complex.exp (-Complex.I * φ) * (p.eval (t : ℂ) + (t : ℂ) * q.eval (t : ℂ))) *
          Complex.I_sq
    have hI_star : star Complex.I = -Complex.I := by simp
    have ht_star : star (t : ℂ) = (t : ℂ) := by simp
    have hs_star : star s = s := by simp [s]
    have hcp'_nI : (-Complex.I) * (polyConj (qspPolyPair Φ).1).eval (t : ℂ) =
        Complex.exp (-Complex.I * φ) *
          ((t : ℂ) * (polyConj p).eval (t : ℂ) - s ^ 2 * (polyConj q).eval (t : ℂ)) := by
      rw [polyConj_eval_ofReal, hp'_eval, ← hsqrt]
      simp only [star_add, star_mul, star_neg, star_pow, hexp_pos, hI_star, ht_star, hs_star,
        ← polyConj_eval_ofReal]
      linear_combination
        (Complex.exp (-Complex.I * φ) *
          (-(t : ℂ) * (polyConj p).eval (t : ℂ) + s ^ 2 * (polyConj q).eval (t : ℂ))) *
          Complex.I_sq
    have hcq'_nI : (-Complex.I) * (polyConj (qspPolyPair Φ).2).eval (t : ℂ) =
        -Complex.exp (Complex.I * φ) *
          ((polyConj p).eval (t : ℂ) + (t : ℂ) * (polyConj q).eval (t : ℂ)) := by
      rw [polyConj_eval_ofReal, hq'_eval]
      simp only [star_add, star_mul, hexp_neg, hI_star, ht_star, ← polyConj_eval_ofReal]
      linear_combination
        (Complex.exp (Complex.I * φ) *
          ((polyConj p).eval (t : ℂ) + (t : ℂ) * (polyConj q).eval (t : ℂ))) *
          Complex.I_sq
    have hwOut : (if d % 2 = 0 then w₁ else w₂) = (if (d + 1) % 2 = 0 then w₂ else w₁) := by
      split_ifs <;> first | rfl | omega
    have hU₀' : (U_Aᴴ)ᴴ *ᵥ v₀ = (t : ℂ) • v₀ + (Real.sqrt (1 - t ^ 2) : ℂ) • w₁ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hU₀
    have hU₂' : (U_Aᴴ)ᴴ *ᵥ w₂ = (Real.sqrt (1 - t ^ 2) : ℂ) • v₀ - (t : ℂ) • w₁ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hU₂
    have hstep0 := qsvtSingleStep_mulVec_lift U_A v₀ w₁ w₂ hv₀_supp hw₂_supp hU₀ hU₂ φ false c₀ c₁
    have hstep1 := qsvtSingleStep_mulVec_lift U_A v₀ w₁ w₂ hv₀_supp hw₂_supp hU₀ hU₂ φ true c₀ c₁
    simp only [↓reduceIte, Bool.true_eq_false] at hstep0 hstep1
    dsimp only
    constructor
    · rw [qsvtCoreCircuit_succ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hstep0]
      obtain ⟨ih0, _⟩ := ih U_Aᴴ w₂ w₁ hw₂_supp hw₁_supp hUstar₀ hUstar₁ hU₀' hU₂' Φ' _ _
      rw [ih0, hwOut]
      congr 1 <;> congr 1
      · linear_combination (Complex.I ^ d * c₀) * (-hp'_I) +
          (Complex.I ^ d * s * c₁) * hq'_I
      · linear_combination (Complex.I ^ d * s * c₀) * hcq'_nI +
          (Complex.I ^ d * c₁) * hcp'_nI
    · rw [qsvtCoreCircuit_succ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hstep1]
      obtain ⟨_, ih1⟩ := ih U_Aᴴ w₂ w₁ hw₂_supp hw₁_supp hUstar₀ hUstar₁ hU₀' hU₂' Φ' _ _
      rw [ih1, hwOut]
      congr 1 <;> congr 1
      · linear_combination ((-Complex.I) ^ d * c₀) * (-hcp'_nI) +
          ((-Complex.I) ^ d * s * c₁) * hcq'_nI
      · linear_combination ((-Complex.I) ^ d * s * c₀) * hq'_I +
          ((-Complex.I) ^ d * c₁) * hp'_I

private lemma blockEncoding_mulVec_decomp {m n : ℕ}
    (U : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hBE : ∀ j k : Fin n → Bool,
      U (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    {t : ℝ} {ψ : (Fin n → Bool) → ℂ} (hψ : A *ᵥ ψ = (t : ℂ) • ψ) :
    let v₀ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      fun (a, j) ↦ if a = (fun _ : Fin m ↦ false) then ψ j else 0
    let r : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      fun (a, j) ↦ if a = (fun _ : Fin m ↦ false) then 0 else (U *ᵥ v₀) (a, j)
    U *ᵥ v₀ = (t : ℂ) • v₀ + r := by
  intro v₀ r
  ext ⟨a, j⟩
  by_cases ha : a = fun _ : Fin m ↦ false
  · subst ha
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₀, r, ↓reduceIte, add_zero]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Finset.sum_eq_single (fun _ : Fin m ↦ false)]
    · have hAj : (A *ᵥ ψ) j = (t : ℂ) * ψ j := congrFun hψ j
      rw [← hAj, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [↓reduceIte, hBE j k]
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases h' : a' = fun _ : Fin m ↦ false
        · exact absurd h' ha'
        · simp [h']
    · simp
  · simp [v₀, r, ha]

private lemma unitary_blockEncoding_residual_pyth {m n : ℕ}
    (U : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hBE : ∀ j k : Fin n → Bool,
      U (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    {t : ℝ} {ψ : (Fin n → Bool) → ℂ} (hψ : A *ᵥ ψ = (t : ℂ) • ψ) (hψ0 : ψ ≠ 0) :
    let v₀ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      fun (a, j) ↦ if a = (fun _ : Fin m ↦ false) then ψ j else 0
    let r : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      fun (a, j) ↦ if a = (fun _ : Fin m ↦ false) then 0 else (U *ᵥ v₀) (a, j)
    |t| ≤ 1 ∧ star r ⬝ᵥ r = ((1 - t ^ 2 : ℝ) : ℂ) * (star v₀ ⬝ᵥ v₀) := by
  intro v₀ r
  have hU₀_r : U *ᵥ v₀ = (t : ℂ) • v₀ + r := blockEncoding_mulVec_decomp U A hBE hψ
  have hUstarU : Uᴴ * U = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp hU_unit
    rwa [Matrix.star_eq_conjTranspose] at hu
  have hnorm_U : star (U *ᵥ v₀) ⬝ᵥ (U *ᵥ v₀) = star v₀ ⬝ᵥ v₀ := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hUstarU, Matrix.one_mulVec]
  have hvr : star v₀ ⬝ᵥ r = 0 := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases ha : a = fun _ : Fin m ↦ false <;> simp [v₀, r, ha]
  have hrv : star r ⬝ᵥ v₀ = 0 := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases ha : a = fun _ : Fin m ↦ false <;> simp [v₀, r, ha]
  have hpyth : star r ⬝ᵥ r = ((1 - t ^ 2 : ℝ) : ℂ) * (star v₀ ⬝ᵥ v₀) := by
    have hexp : star ((t : ℂ) • v₀ + r) ⬝ᵥ ((t : ℂ) • v₀ + r) =
        ((t ^ 2 : ℝ) : ℂ) * (star v₀ ⬝ᵥ v₀) + star r ⬝ᵥ r := by
      simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
        dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, hvr, hrv,
        smul_eq_mul, add_zero]
      push_cast; ring
    rw [← hU₀_r, hnorm_U] at hexp
    push_cast at hexp ⊢
    linear_combination -hexp
  have hv₀_pos : 0 < (star v₀ ⬝ᵥ v₀).re := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hψ0
    have hns : ∀ x, 0 ≤ (star v₀ x * v₀ x).re := fun x ↦ by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    rw [dotProduct, Complex.re_sum]
    have hj₀_pos : 0 < (star v₀ (fun _ : Fin m ↦ false, j₀) *
        v₀ (fun _ : Fin m ↦ false, j₀)).re := by
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simpa [v₀] using Complex.normSq_pos.mpr hj₀
    exact Finset.sum_pos' (fun x _ ↦ hns x) ⟨_, Finset.mem_univ _, hj₀_pos⟩
  have hr_nonneg : 0 ≤ (star r ⬝ᵥ r).re := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have h1t2_nonneg : 0 ≤ 1 - t ^ 2 := by
    have hre := congrArg Complex.re hpyth
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    nlinarith
  exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)), hpyth⟩

/-- Any real eigenvalue $t \in \mathbb{R}$ of a matrix $A$ block-encoded in the
$|0^m\rangle\langle 0^m|$ block of a unitary matrix $U_A$ satisfies $|t| \le 1$. -/
theorem abs_eigenvalue_le_one_of_unitary_blockEncoding {m n : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    {t : ℝ} {ψ : (Fin n → Bool) → ℂ} (hψ : A *ᵥ ψ = (t : ℂ) • ψ) (hψ0 : ψ ≠ 0) :
    |t| ≤ 1 :=
  (unitary_blockEncoding_residual_pyth U_A hU_unit A hBE hψ hψ0).1

private lemma inv_smul_residual_step {α : Type*} [Fintype α] [DecidableEq α]
    {U V : Matrix α α ℂ} (hUV : U * V = 1) {v₀ r₁ r₂ : α → ℂ} {t s : ℝ}
    (hs_ne : (s : ℂ) ≠ 0) (hs2 : (s : ℂ) * (s : ℂ) = 1 - (t : ℂ) ^ 2)
    (hU₀ : U *ᵥ v₀ = (t : ℂ) • v₀ + r₁) (hV₀ : V *ᵥ v₀ = (t : ℂ) • v₀ + r₂) :
    U *ᵥ ((s⁻¹ : ℂ) • r₂) = (s : ℂ) • v₀ - (t : ℂ) • ((s⁻¹ : ℂ) • r₁) := by
  have hss1 : (s : ℂ) * (s⁻¹ : ℂ) = 1 := mul_inv_cancel₀ hs_ne
  have hss1' : (s⁻¹ : ℂ) * (s : ℂ) = 1 := inv_mul_cancel₀ hs_ne
  have hscaled : (s : ℂ) • (U *ᵥ ((s⁻¹ : ℂ) • r₂)) =
      (s : ℂ) • ((s : ℂ) • v₀ - (t : ℂ) • ((s⁻¹ : ℂ) • r₁)) := by
    calc
      (s : ℂ) • (U *ᵥ ((s⁻¹ : ℂ) • r₂))
          = ((s : ℂ) * (s⁻¹ : ℂ)) • (U *ᵥ r₂) := by rw [Matrix.mulVec_smul, smul_smul]
      _ = U *ᵥ (V *ᵥ v₀ - (t : ℂ) • v₀) := by rw [hss1, one_smul, hV₀]; simp
      _ = (U * V) *ᵥ v₀ - (t : ℂ) • (U *ᵥ v₀) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = v₀ - (t : ℂ) • ((t : ℂ) • v₀ + r₁) := by rw [hUV, Matrix.one_mulVec, hU₀]
      _ = (s : ℂ) • ((s : ℂ) • v₀ - (t : ℂ) • ((s⁻¹ : ℂ) • r₁)) := by
            ext x
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination (v₀ x) * (-hs2) + (r₁ x * (t : ℂ)) * hss1
  calc
    U *ᵥ ((s⁻¹ : ℂ) • r₂)
        = (s⁻¹ : ℂ) • ((s : ℂ) • (U *ᵥ ((s⁻¹ : ℂ) • r₂))) := by
            rw [smul_smul, hss1', one_smul]
    _ = (s⁻¹ : ℂ) • ((s : ℂ) • ((s : ℂ) • v₀ - (t : ℂ) • ((s⁻¹ : ℂ) • r₁))) := by rw [hscaled]
    _ = (s : ℂ) • v₀ - (t : ℂ) • ((s⁻¹ : ℂ) • r₁) := by rw [smul_smul, hss1', one_smul]

private lemma qsvtHermitian_complement_pair {m n : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    {t : ℝ} {ψ : (Fin n → Bool) → ℂ} (hψ : A *ᵥ ψ = (t : ℂ) • ψ) (hψ0 : ψ ≠ 0) :
    let v₀ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      fun (a, j) ↦ if a = (fun _ : Fin m ↦ false) then ψ j else 0
    let s : ℂ := (Real.sqrt (1 - t ^ 2) : ℂ)
    |t| ≤ 1 ∧ ∃ w₁ w₂ : (Fin m → Bool) × (Fin n → Bool) → ℂ,
      (∀ a j, w₁ (a, j) ≠ 0 → a ≠ fun _ : Fin m ↦ false) ∧
      (∀ a j, w₂ (a, j) ≠ 0 → a ≠ fun _ : Fin m ↦ false) ∧
      (U_A *ᵥ v₀ = (t : ℂ) • v₀ + s • w₁) ∧
      (U_A *ᵥ w₂ = s • v₀ - (t : ℂ) • w₁) ∧
      (U_Aᴴ *ᵥ v₀ = (t : ℂ) • v₀ + s • w₂) ∧
      (U_Aᴴ *ᵥ w₁ = s • v₀ - (t : ℂ) • w₂) := by
  intro v₀ sC
  have hBE_adj : ∀ j k : Fin n → Bool,
      U_Aᴴ (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k := fun j k ↦ by
    rw [Matrix.conjTranspose_apply, hBE k j, ← Matrix.conjTranspose_apply, hA_herm.eq]
  have hUstar_unit : U_Aᴴ ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU_unit
  let r₁ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
    fun (a, j) ↦ if a = (fun _ : Fin m ↦ false) then 0 else (U_A *ᵥ v₀) (a, j)
  let r₂ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
    fun (a, j) ↦ if a = (fun _ : Fin m ↦ false) then 0 else (U_Aᴴ *ᵥ v₀) (a, j)
  have hr₁_supp : ∀ a j, r₁ (a, j) ≠ 0 → a ≠ fun _ : Fin m ↦ false :=
    fun a j h ha ↦ h (by simp [r₁, ha])
  have hr₂_supp : ∀ a j, r₂ (a, j) ≠ 0 → a ≠ fun _ : Fin m ↦ false :=
    fun a j h ha ↦ h (by simp [r₂, ha])
  have hU₀_r₁ : U_A *ᵥ v₀ = (t : ℂ) • v₀ + r₁ := blockEncoding_mulVec_decomp U_A A hBE hψ
  have hUstar₀_r₂ : U_Aᴴ *ᵥ v₀ = (t : ℂ) • v₀ + r₂ :=
    blockEncoding_mulVec_decomp U_Aᴴ A hBE_adj hψ
  obtain ⟨ht, hpyth₁⟩ := unitary_blockEncoding_residual_pyth U_A hU_unit A hBE hψ hψ0
  obtain ⟨_, hpyth₂⟩ := unitary_blockEncoding_residual_pyth U_Aᴴ hUstar_unit A hBE_adj hψ hψ0
  have h1t2_nonneg : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht]
  refine ⟨ht, ?_⟩
  by_cases hs0 : Real.sqrt (1 - t ^ 2) = 0
  · have h1t0 : 1 - t ^ 2 = 0 := (Real.sqrt_eq_zero h1t2_nonneg).mp hs0
    have hzero_of_pyth : ∀ r : (Fin m → Bool) × (Fin n → Bool) → ℂ,
        star r ⬝ᵥ r = ((1 - t ^ 2 : ℝ) : ℂ) * (star v₀ ⬝ᵥ v₀) → r = 0 := fun r hp ↦ by
      have hre := congrArg Complex.re hp
      rw [dotProduct, Complex.re_sum, h1t0, Complex.ofReal_zero, zero_mul, Complex.zero_re] at hre
      have hsum0 : (∑ x, Complex.normSq (r x)) = 0 := by
        rw [← hre]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      ext x
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ Complex.normSq_nonneg (r y))).mp
          hsum0 x (Finset.mem_univ x))
    refine ⟨0, 0, fun _ _ h ↦ absurd rfl h, fun _ _ h ↦ absurd rfl h, ?_, ?_, ?_, ?_⟩
    · simp [hU₀_r₁, hzero_of_pyth r₁ hpyth₁, sC, hs0]
    · simp [sC, hs0]
    · simp [hUstar₀_r₂, hzero_of_pyth r₂ hpyth₂, sC, hs0]
    · simp [sC, hs0]
  · let s : ℝ := Real.sqrt (1 - t ^ 2)
    have hs_ne : (s : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)).ne'
    have hs2 : (s : ℂ) * (s : ℂ) = 1 - (t : ℂ) ^ 2 := by
      have hC := congrArg Complex.ofReal (Real.mul_self_sqrt h1t2_nonneg)
      push_cast at hC; exact hC
    have hUUstar : U_A * U_Aᴴ = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff.mp hU_unit
      rwa [Matrix.star_eq_conjTranspose] at hu
    have hUstarU : U_Aᴴ * U_A = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff'.mp hU_unit
      rwa [Matrix.star_eq_conjTranspose] at hu
    refine ⟨(s⁻¹ : ℂ) • r₁, (s⁻¹ : ℂ) • r₂,
      fun a j h ↦ hr₁_supp a j fun h0 ↦ h (by simp [h0]),
      fun a j h ↦ hr₂_supp a j fun h0 ↦ h (by simp [h0]), ?_, ?_, ?_, ?_⟩
    · change U_A *ᵥ v₀ = (t : ℂ) • v₀ + (s : ℂ) • ((s⁻¹ : ℂ) • r₁)
      rw [hU₀_r₁, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    · exact inv_smul_residual_step hUUstar hs_ne hs2 hU₀_r₁ hUstar₀_r₂
    · change U_Aᴴ *ᵥ v₀ = (t : ℂ) • v₀ + (s : ℂ) • ((s⁻¹ : ℂ) • r₂)
      rw [hUstar₀_r₂, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    · exact inv_smul_residual_step hUstarU hs_ne hs2 hUstar₀_r₂ hU₀_r₁

/-- **Hermitian QSVT Eigenvalue Transformation**:
Given an arbitrary unitary $(1, m)$-block-encoding $U_A$ of a Hermitian $n$-qubit matrix $A$ and
an eigenpair $A \psi = t \psi$ ($t \in \mathbb{R}$), the Hadamard-sandwiched alternating QSVT
circuit `qsvtHermitianCircuit m n U_A Φ` prepares $\mathrm{Re}\bigl(i^d p_\Phi(t)\bigr) \psi$
in the ancilla-zero block $|0\rangle |0^m\rangle$, without requiring $U_A$ itself to be
Hermitian. -/
theorem qsvtHermitian_eigenvec {m n d : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    (Φ : Fin (d + 1) → ℝ)
    {t : ℝ} {ψ : (Fin n → Bool) → ℂ}
    (hψ : A *ᵥ ψ = (t : ℂ) • ψ) (j : Fin n → Bool) :
    (qsvtHermitianCircuit m n U_A Φ *ᵥ
      fun (s, a, k) ↦ if s = false ∧ a = (fun _ : Fin m ↦ false) then ψ k else 0)
      (false, fun _ : Fin m ↦ false, j) =
    (((Complex.I ^ d * (qspPolyPair Φ).1.eval (t : ℂ)).re : ℝ) : ℂ) * ψ j := by
  by_cases hψ0 : ψ = 0
  · subst hψ0
    have hzero :
        (fun x : Bool × ((Fin m → Bool) × (Fin n → Bool)) ↦
          if x.1 = false ∧ x.2.1 = (fun _ : Fin m ↦ false) then
            (0 : (Fin n → Bool) → ℂ) x.2.2
          else 0) = 0 := by ext ⟨s, a, k⟩; simp
    change (qsvtHermitianCircuit m n U_A Φ *ᵥ
      fun x : Bool × ((Fin m → Bool) × (Fin n → Bool)) ↦
        if x.1 = false ∧ x.2.1 = (fun _ : Fin m ↦ false) then
          (0 : (Fin n → Bool) → ℂ) x.2.2
        else 0) (false, fun _ : Fin m ↦ false, j) = _
    rw [hzero, Matrix.mulVec_zero]; simp
  · let v₀ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      fun (a, k) ↦ if a = (fun _ : Fin m ↦ false) then ψ k else 0
    have hv₀_supp : ∀ a k, v₀ (a, k) ≠ 0 → a = fun _ : Fin m ↦ false := fun a k h ↦ by
      by_contra ha; exact h (by simp [v₀, ha])
    obtain ⟨ht, w₁, w₂, hw₁_supp, hw₂_supp, hU₀, hU₂, hUstar₀, hUstar₁⟩ :=
      qsvtHermitian_complement_pair U_A hU_unit A hA_herm hBE hψ hψ0
    have hin :
        (fun (s, a, k) ↦ if s = false ∧ a = (fun _ : Fin m ↦ false) then ψ k else 0) =
          qsvtSignalLift false v₀ + qsvtSignalLift true 0 := by
      ext ⟨s, a, k⟩; cases s <;> simp [qsvtSignalLift, v₀]
    rw [hin, qsvtHermitianCircuit_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hadamard_kronecker_one_mulVec_lift, add_zero, sub_zero,
      Matrix.mulVec_smul, Matrix.mulVec_add]
    obtain ⟨hcore0, hcore1⟩ :=
      qsvtCoreCircuit_mulVec_qspPolyPair v₀ hv₀_supp ht d U_A w₁ w₂ hw₁_supp hw₂_supp
        hU₀ hU₂ hUstar₀ hUstar₁ Φ 1 0
    simp only [one_smul, zero_smul, add_zero, mul_one, mul_zero, sub_zero] at hcore0 hcore1
    let p := (qspPolyPair Φ).1
    let q := (qspPolyPair Φ).2
    let sC : ℂ := (Real.sqrt (1 - t ^ 2) : ℂ)
    let wOut := if d % 2 = 0 then w₂ else w₁
    let u₀ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      (Complex.I ^ d * p.eval (t : ℂ)) • v₀ +
        (Complex.I ^ d * (polyConj q).eval (t : ℂ) * sC) • wOut
    let u₁ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      ((-Complex.I) ^ d * (polyConj p).eval (t : ℂ)) • v₀ +
        ((-Complex.I) ^ d * q.eval (t : ℂ) * sC) • wOut
    have hsum :
        qsvtCoreCircuit m n U_A Φ *ᵥ qsvtSignalLift false v₀ +
          qsvtCoreCircuit m n U_A Φ *ᵥ qsvtSignalLift true v₀ =
        qsvtSignalLift false u₀ + qsvtSignalLift true u₁ := by
      rw [hcore0, hcore1]
      ext ⟨b, x⟩
      cases b <;>
        simp only [qsvtSignalLift_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₀, u₁, wOut, sC, p, q, add_zero] <;> ring
    rw [hsum, Matrix.mulVec_smul, hadamard_kronecker_one_mulVec_lift, smul_smul]
    have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hwOut0 : wOut (fun _ : Fin m ↦ false, j) = 0 := by
      dsimp only [wOut]
      split_ifs
      · by_contra h; exact hw₂_supp _ j h rfl
      · by_contra h; exact hw₁_supp _ j h rfl
    have hv₀j : v₀ (fun _ : Fin m ↦ false, j) = ψ j := by simp [v₀]
    have hstar : (-Complex.I) ^ d * (polyConj p).eval (t : ℂ) =
        star (Complex.I ^ d * p.eval (t : ℂ)) := by
      simp only [polyConj_eval_ofReal, star_mul, star_pow, Complex.star_def, Complex.conj_I,
        mul_comm]
    have hre : (2 : ℂ)⁻¹ * (Complex.I ^ d * p.eval (t : ℂ) +
        star (Complex.I ^ d * p.eval (t : ℂ))) =
        (((Complex.I ^ d * p.eval (t : ℂ)).re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]; push_cast; ring
    rw [hsqrt2]
    simp only [Pi.smul_apply, Pi.add_apply, qsvtSignalLift_apply, Bool.false_eq_true, ↓reduceIte,
      smul_eq_mul, u₀, u₁, hwOut0, mul_zero, add_zero, hv₀j, hstar]
    linear_combination (ψ j) * hre

/-- **Hermitian QSVT Polynomial Realization**:
For any degree-$d$ QSP polynomial pair `(p, q)` satisfying $|p(t)|^2 + (1 - t^2)|q(t)|^2 = 1$
for all $t \in [-1, 1]$ and any unitary $(1, m)$-block-encoding $U_A$ of a Hermitian matrix $A$,
there exists a phase sequence $\Phi \in \mathbb{R}^{d+1}$ whose alternating QSVT circuit maps
every eigenstate $|\psi\rangle$ of $A$ with eigenvalue $t$ to
$\mathrm{Re}\bigl(i^d p(t)\bigr)|\psi\rangle$ in the ancilla-zero block. -/
theorem qsvtHermitian_exists_poly {m n d : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    (p q : Polynomial ℂ) (hpdeg : p.natDegree ≤ d) (hq0 : d = 0 → q = 0)
    (hqdeg : 0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1))
    (hppar : HasParity p d)
    (hnorm : ∀ t : ℝ, |t| ≤ 1 →
      ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ {t : ℝ} {ψ : (Fin n → Bool) → ℂ},
      A *ᵥ ψ = (t : ℂ) • ψ →
      ∀ j : Fin n → Bool,
        (qsvtHermitianCircuit m n U_A Φ *ᵥ
          fun (s, a, k) ↦
            if s = false ∧ a = (fun _ : Fin m ↦ false) then ψ k else 0)
          (false, fun _ : Fin m ↦ false, j) =
        (((Complex.I ^ d * p.eval (t : ℂ)).re : ℝ) : ℂ) * ψ j := by
  obtain ⟨Φ, hΦ⟩ := (exists_qspCircuitMatrix_eq_iff d p q).mpr ⟨hpdeg, hq0, hqdeg, hppar, hnorm⟩
  refine ⟨Φ, fun {t} {ψ} hψ j ↦ ?_⟩
  rw [qsvtHermitian_eigenvec U_A hU_unit A hA_herm hBE Φ hψ j]
  by_cases hψ0 : ψ = 0
  · simp [hψ0]
  · have ht : |t| ≤ 1 := abs_eigenvalue_le_one_of_unitary_blockEncoding U_A hU_unit A hBE hψ hψ0
    have hp_eq : (qspPolyPair Φ).1.eval (t : ℂ) = p.eval (t : ℂ) := by
      have h1 := congrFun (congrFun (hΦ t ht) false) false
      have h2 := congrFun (congrFun
        (qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ ht) false) false
      simpa using h2.symm.trans h1
    rw [hp_eq]

private lemma eval_map_ofReal_complex (g : Polynomial ℝ) (t : ℝ) :
    (g.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((g.eval t : ℝ) : ℂ) := by
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Complex.ofReal_add, hp₁, hp₂]
  | monomial k a => simp [Complex.coe_algebraMap]

/-- **Hermitian QSVT Real-Polynomial Realization**:
For any real polynomial $f \in \mathbb{R}[X]$ of degree $\le d$ and parity $d \bmod 2$
with a complementary polynomial $q \in \mathbb{C}[X]$ satisfying
$f(t)^2 + (1 - t^2)|q(t)|^2 = 1$ on $[-1, 1]$ and any unitary $(1, m)$-block-encoding $U_A$ of a
Hermitian matrix $A$, there exists $\Phi \in \mathbb{R}^{d+1}$ whose alternating QSVT circuit
maps every eigenstate $|\psi\rangle$ of $A$ with eigenvalue $t$ to $f(t)|\psi\rangle$ in the
ancilla-zero block. -/
theorem qsvtHermitian_exists_realPoly {m n d : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    (f : Polynomial ℝ) (hf_deg : f.natDegree ≤ d)
    (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hq_exists : ∃ q : Polynomial ℂ,
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) ∧
      (∀ t : ℝ, |t| ≤ 1 →
        f.eval t ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1)) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ {t : ℝ} {ψ : (Fin n → Bool) → ℂ},
      A *ᵥ ψ = (t : ℂ) • ψ →
      ∀ j : Fin n → Bool,
        (qsvtHermitianCircuit m n U_A Φ *ᵥ
          fun (s, a, k) ↦
            if s = false ∧ a = (fun _ : Fin m ↦ false) then ψ k else 0)
          (false, fun _ : Fin m ↦ false, j) =
        ((f.eval t : ℝ) : ℂ) * ψ j := by
  obtain ⟨q, hq0, hqdeg, hnorm_q⟩ := hq_exists
  let p : Polynomial ℂ := ((-Complex.I) ^ d) • (f.map (algebraMap ℝ ℂ))
  have hpdeg : p.natDegree ≤ d :=
    (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_map_le).trans hf_deg)
  have hppar : HasParity p d := hasParity_smul _ hf_par
  have hp_eval : ∀ t : ℝ, p.eval (t : ℂ) = (-Complex.I) ^ d * ((f.eval t : ℝ) : ℂ) := fun t ↦ by
    dsimp only [p]
    rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      eval_map_ofReal_complex]
  have hnorm_p : ∀ t : ℝ, |t| ≤ 1 →
      ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1 := fun t ht ↦ by
    have hp_norm : ‖p.eval (t : ℂ)‖ = |f.eval t| := by
      rw [hp_eval, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hp_norm, sq_abs]
    exact hnorm_q t ht
  obtain ⟨Φ, hΦ⟩ :=
    qsvtHermitian_exists_poly U_A hU_unit A hA_herm hBE p q hpdeg hq0 hqdeg hppar hnorm_p
  refine ⟨Φ, fun {t} {ψ} hψ j ↦ ?_⟩
  have hId : Complex.I ^ d * p.eval (t : ℂ) = ((f.eval t : ℝ) : ℂ) := by
    have hI2 : Complex.I * (-Complex.I) = (1 : ℂ) := by ring_nf; simp
    calc
      Complex.I ^ d * p.eval (t : ℂ)
          = (Complex.I * (-Complex.I)) ^ d * ((f.eval t : ℝ) : ℂ) := by rw [hp_eval]; ring
      _ = ((f.eval t : ℝ) : ℂ) := by rw [hI2, one_pow, one_mul]
  simpa [hId] using hΦ hψ j

/-- **Hermitian QSVT Real-Polynomial Realization without Complementary Hypothesis
(Gilyén–Su–Low–Wiebe 2019, Corollary 10)**:
For any real polynomial $f \in \mathbb{R}[X]$ of degree $\le d$, parity $d \bmod 2$, and
$|f(t)| \le 1$ on $[-1, 1]$, and any unitary $(1, m)$-block-encoding $U_A$ of a Hermitian matrix
$A$, there exists $\Phi \in \mathbb{R}^{d+1}$ whose alternating QSVT circuit maps every
eigenstate $|\psi\rangle$ of $A$ with eigenvalue $t$ to $f(t)|\psi\rangle$ in the
ancilla-zero block. -/
theorem qsvtHermitian_exists_realPoly_of_bound {m n d : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    (f : Polynomial ℝ) (hf_deg : f.natDegree ≤ d)
    (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hf_bound : ∀ t : ℝ, |t| ≤ 1 → |f.eval t| ≤ 1) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ {t : ℝ} {ψ : (Fin n → Bool) → ℂ},
      A *ᵥ ψ = (t : ℂ) • ψ →
      ∀ j : Fin n → Bool,
        (qsvtHermitianCircuit m n U_A Φ *ᵥ
          fun (s, a, k) ↦
            if s = false ∧ a = (fun _ : Fin m ↦ false) then ψ k else 0)
          (false, fun _ : Fin m ↦ false, j) =
        ((f.eval t : ℝ) : ℂ) * ψ j := by
  obtain ⟨p, q, hpdeg, hq0, hqdeg, hppar, hnorm, hre⟩ :=
    exists_qspPolyPair_of_realPoly d f hf_deg hf_par hf_bound
  obtain ⟨Φ, hΦ⟩ :=
    qsvtHermitian_exists_poly U_A hU_unit A hA_herm hBE p q hpdeg hq0 hqdeg hppar hnorm
  exact ⟨Φ, fun hψ j ↦ by simpa only [hre] using hΦ hψ j⟩

end QSVTHermitianEigenvec

/-! ### 4. Matrix-level continuous functional calculus block-encoding -/

section ContinuousFunctionalCalculus

private lemma qsvtBlockMatrix_eq_cfc {m n : ℕ}
    (W : Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (g : ℝ → ℝ)
    (heig : ∀ {t : ℝ} {ψ : (Fin n → Bool) → ℂ},
      A *ᵥ ψ = (t : ℂ) • ψ →
      ∀ i : Fin n → Bool,
        (W *ᵥ fun (s, a, k) ↦
          if s = false ∧ a = (fun _ : Fin m ↦ false) then ψ k else 0)
          (false, fun _ : Fin m ↦ false, i) = ((g t : ℝ) : ℂ) * ψ i) :
    (Matrix.of fun i j : Fin n → Bool ↦
      W (false, fun _ : Fin m ↦ false, i) (false, fun _ : Fin m ↦ false, j)) = cfc g A := by
  let B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.of fun i j ↦ W (false, fun _ : Fin m ↦ false, i) (false, fun _ : Fin m ↦ false, j)
  have hB_mulVec : ∀ ψ : (Fin n → Bool) → ℂ, ∀ i : Fin n → Bool,
      (B *ᵥ ψ) i =
        (W *ᵥ fun (s, a, k) ↦
          if s = false ∧ a = (fun _ : Fin m ↦ false) then ψ k else 0)
          (false, fun _ : Fin m ↦ false, i) := fun ψ i ↦ by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Finset.sum_eq_single false (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb])
        (by simp),
      Fintype.sum_prod_type,
      Finset.sum_eq_single (fun _ : Fin m ↦ false)
        (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha]) (by simp)]
    simp [B]
  have hLin : B.toEuclideanLin = (cfc g A).toEuclideanLin := by
    refine hA_herm.eigenvectorBasis.toBasis.ext fun k ↦ ?_
    have hAk : A *ᵥ (hA_herm.eigenvectorBasis k).ofLp =
        ((hA_herm.eigenvalues k : ℝ) : ℂ) • (hA_herm.eigenvectorBasis k).ofLp := by
      ext i
      simpa using congrFun (hA_herm.mulVec_eigenvectorBasis k) i
    have hBk : B *ᵥ (hA_herm.eigenvectorBasis k).ofLp =
        ((g (hA_herm.eigenvalues k) : ℝ) : ℂ) • (hA_herm.eigenvectorBasis k).ofLp := by
      ext i
      rw [hB_mulVec, heig hAk i, Pi.smul_apply, smul_eq_mul]
    have hcfc_k := hA_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul g
      (hA_herm.toEuclideanLin_eigenvectorBasis k)
    ext i
    simp [Matrix.toLpLin_apply, hBk, hcfc_k]
  exact (Matrix.toLpLin 2 2).injective hLin

/-- **Matrix-Level Hermitian QSVT Functional Calculus Formula**:
For every phase vector $\Phi \in \mathbb{R}^{d+1}$ and unitary $(1, m)$-block-encoding $U_A$ of a
Hermitian matrix $A$, the $|0\rangle|0^m\rangle$ block of `qsvtHermitianCircuit m n U_A Φ` equals
the continuous functional calculus matrix
`cfc (fun x ↦ (Complex.I ^ d * (qspPolyPair Φ).1.eval (x : ℂ)).re) A`. -/
theorem qsvtHermitianCircuit_block_eq_cfc {m n d : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    (Φ : Fin (d + 1) → ℝ) (i j : Fin n → Bool) :
    qsvtHermitianCircuit m n U_A Φ
        (false, fun _ : Fin m ↦ false, i) (false, fun _ : Fin m ↦ false, j) =
      cfc (fun x : ℝ ↦ (Complex.I ^ d * (qspPolyPair Φ).1.eval (x : ℂ)).re) A i j := by
  have hmat := qsvtBlockMatrix_eq_cfc (qsvtHermitianCircuit m n U_A Φ) A hA_herm
    (fun x : ℝ ↦ (Complex.I ^ d * (qspPolyPair Φ).1.eval (x : ℂ)).re)
    (fun hψ k ↦ qsvtHermitian_eigenvec U_A hU_unit A hA_herm hBE Φ hψ k)
  exact congrFun (congrFun hmat i) j

/-- **Matrix-Level Hermitian QSVT Complex Polynomial Realization**:
For any QSP polynomial pair `(p, q)` of degree $d$ and unitary $(1, m)$-block-encoding $U_A$ of a
Hermitian matrix $A$, there exists $\Phi \in \mathbb{R}^{d+1}$ whose Hadamard-sandwiched QSVT
circuit block-encodes `cfc (fun x ↦ (Complex.I ^ d * p.eval (x : ℂ)).re) A` in its
$|0\rangle|0^m\rangle$ sector. -/
theorem qsvtHermitian_exists_poly_cfc {m n d : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    (p q : Polynomial ℂ) (hpdeg : p.natDegree ≤ d) (hq0 : d = 0 → q = 0)
    (hqdeg : 0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1))
    (hppar : HasParity p d)
    (hnorm : ∀ t : ℝ, |t| ≤ 1 →
      ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ i j : Fin n → Bool,
      qsvtHermitianCircuit m n U_A Φ
          (false, fun _ : Fin m ↦ false, i) (false, fun _ : Fin m ↦ false, j) =
        cfc (fun x : ℝ ↦ (Complex.I ^ d * p.eval (x : ℂ)).re) A i j := by
  obtain ⟨Φ, hΦ⟩ :=
    qsvtHermitian_exists_poly U_A hU_unit A hA_herm hBE p q hpdeg hq0 hqdeg hppar hnorm
  refine ⟨Φ, fun i j ↦ ?_⟩
  have hmat := qsvtBlockMatrix_eq_cfc (qsvtHermitianCircuit m n U_A Φ) A hA_herm
    (fun x : ℝ ↦ (Complex.I ^ d * p.eval (x : ℂ)).re) (fun hψ k ↦ hΦ hψ k)
  exact congrFun (congrFun hmat i) j

/-- **Matrix-Level Hermitian QSVT Real-Polynomial Continuous Functional Calculus Realization**:
For any real polynomial $f \in \mathbb{R}[X]$ of degree $\le d$ and parity $d \bmod 2$ admitting
a complementary polynomial $q \in \mathbb{C}[X]$ with $f(t)^2 + (1 - t^2)|q(t)|^2 = 1$ on
$[-1, 1]$, and any unitary $(1, m)$-block-encoding $U_A$ of a Hermitian matrix $A$, there exists
$\Phi \in \mathbb{R}^{d+1}$ such that the $|0\rangle|0^m\rangle$ block of
`qsvtHermitianCircuit m n U_A Φ` equals `cfc (fun x ↦ f.eval x) A`. -/
theorem qsvtHermitian_exists_realPoly_cfc {m n d : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    (f : Polynomial ℝ) (hf_deg : f.natDegree ≤ d)
    (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hq_exists : ∃ q : Polynomial ℂ,
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) ∧
      (∀ t : ℝ, |t| ≤ 1 →
        f.eval t ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1)) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ i j : Fin n → Bool,
      qsvtHermitianCircuit m n U_A Φ
          (false, fun _ : Fin m ↦ false, i) (false, fun _ : Fin m ↦ false, j) =
        cfc (fun x : ℝ ↦ f.eval x) A i j := by
  obtain ⟨Φ, hΦ⟩ :=
    qsvtHermitian_exists_realPoly U_A hU_unit A hA_herm hBE f hf_deg hf_par hq_exists
  refine ⟨Φ, fun i j ↦ ?_⟩
  have hmat := qsvtBlockMatrix_eq_cfc (qsvtHermitianCircuit m n U_A Φ) A hA_herm
    (fun x : ℝ ↦ f.eval x) (fun hψ k ↦ hΦ hψ k)
  exact congrFun (congrFun hmat i) j

/-- **Matrix-Level Hermitian QSVT Real-Polynomial CFC Realization without Complementary Hypothesis
(Gilyén–Su–Low–Wiebe 2019, Corollary 10)**:
For any real polynomial $f \in \mathbb{R}[X]$ of degree $\le d$, parity $d \bmod 2$, and
$|f(t)| \le 1$ on $[-1, 1]$, and any unitary $(1, m)$-block-encoding $U_A$ of a Hermitian matrix
$A$, there exists $\Phi \in \mathbb{R}^{d+1}$ such that the $|0\rangle|0^m\rangle$ block of
`qsvtHermitianCircuit m n U_A Φ` equals `cfc (fun x ↦ f.eval x) A`. -/
theorem qsvtHermitian_exists_realPoly_cfc_of_bound {m n d : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k)
    (f : Polynomial ℝ) (hf_deg : f.natDegree ≤ d)
    (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hf_bound : ∀ t : ℝ, |t| ≤ 1 → |f.eval t| ≤ 1) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ i j : Fin n → Bool,
      qsvtHermitianCircuit m n U_A Φ
          (false, fun _ : Fin m ↦ false, i) (false, fun _ : Fin m ↦ false, j) =
        cfc (fun x : ℝ ↦ f.eval x) A i j := by
  obtain ⟨Φ, hΦ⟩ :=
    qsvtHermitian_exists_realPoly_of_bound U_A hU_unit A hA_herm hBE f hf_deg hf_par hf_bound
  refine ⟨Φ, fun i j ↦ ?_⟩
  have hmat := qsvtBlockMatrix_eq_cfc (qsvtHermitianCircuit m n U_A Φ) A hA_herm
    (fun x : ℝ ↦ f.eval x) (fun hψ k ↦ hΦ hψ k)
  exact congrFun (congrFun hmat i) j

/-- **Degree-$2$ Chebyshev QSVT Realization ($T_2(x) = 2x^2 - 1$)**:
For any unitary $(1, m)$-block-encoding $U_A$ of a Hermitian matrix $A$, there exists a phase
sequence $\Phi \in \mathbb{R}^3$ whose alternating QSVT circuit block-encodes
`cfc (fun x ↦ 2 * x ^ 2 - 1) A` in its $|0\rangle|0^m\rangle$ sector. -/
theorem qsvtHermitian_exists_chebyshev_two_cfc {m n : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k) :
    ∃ Φ : Fin 3 → ℝ, ∀ i j : Fin n → Bool,
      qsvtHermitianCircuit m n U_A Φ
          (false, fun _ : Fin m ↦ false, i) (false, fun _ : Fin m ↦ false, j) =
        cfc (fun x : ℝ ↦ 2 * x ^ 2 - 1) A i j := by
  let f : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 2 - 1
  have hf_deg : f.natDegree ≤ 2 := by dsimp only [f]; compute_degree!
  have hf_map : f.map (algebraMap ℝ ℂ) = Polynomial.C 2 * Polynomial.X ^ 2 - 1 := by simp [f]
  have hc0 : HasParity (1 : Polynomial ℂ) 0 := by simpa using hasParity_C 1 (k := 0) rfl
  have hc2 : HasParity (1 : Polynomial ℂ) 2 := by simpa using hasParity_C 1 (k := 2) rfl
  have hf_par : HasParity (f.map (algebraMap ℝ ℂ)) 2 := by
    rw [hf_map]
    have h1 : HasParity (Polynomial.X ^ 2 : Polynomial ℂ) 2 := by
      simpa only [sq, mul_one] using hasParity_X_mul (hasParity_X_mul hc0)
    exact hasParity_sub (by simpa only [Polynomial.smul_eq_C_mul] using hasParity_smul (2 : ℂ) h1)
      hc2
  have hq_exists : ∃ q : Polynomial ℂ,
      ((2 : ℕ) = 0 → q = 0) ∧
      (0 < (2 : ℕ) → q.natDegree ≤ 2 - 1 ∧ HasParity q (2 - 1)) ∧
      (∀ t : ℝ, |t| ≤ 1 →
        f.eval t ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) := by
    refine ⟨Polynomial.C 2 * Polynomial.X, fun h ↦ absurd h (by omega), fun _ ↦ ⟨?_, ?_⟩, ?_⟩
    · compute_degree!
    · have hX : HasParity (Polynomial.X : Polynomial ℂ) 1 := by simpa using hasParity_X_mul hc0
      simpa only [Polynomial.smul_eq_C_mul] using hasParity_smul (2 : ℂ) hX
    · intro t _
      have hf_ev : f.eval t = 2 * t ^ 2 - 1 := by simp [f]
      have hq_ev : ‖(Polynomial.C (2 : ℂ) * Polynomial.X).eval (t : ℂ)‖ = 2 * |t| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      rw [hf_ev, hq_ev, mul_pow, sq_abs]
      ring
  obtain ⟨Φ, hΦ⟩ :=
    qsvtHermitian_exists_realPoly_cfc (d := 2) U_A hU_unit A hA_herm hBE f hf_deg hf_par
      hq_exists
  refine ⟨Φ, fun i j ↦ ?_⟩
  have hfev : (fun x : ℝ ↦ f.eval x) = fun x : ℝ ↦ 2 * x ^ 2 - 1 := by ext x; simp [f]
  simpa [hfev] using hΦ i j

/-- **Half-Identity Degree-$2$ QSVT Realization via Bound-Only Existence**:
For any unitary $(1, m)$-block-encoding $U_A$ of a Hermitian matrix $A$, there exists a phase
sequence $\Phi \in \mathbb{R}^3$ whose alternating QSVT circuit block-encodes
`cfc (fun _ ↦ (1 / 2 : ℝ)) A` in its $|0\rangle|0^m\rangle$ sector, deduced from
`qsvtHermitian_exists_realPoly_cfc_of_bound` without specifying a complementary polynomial. -/
theorem qsvtHermitian_exists_half_const_degree_two_cfc {m n : ℕ}
    (U_A : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hU_unit : U_A ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA_herm : A.IsHermitian)
    (hBE : ∀ j k : Fin n → Bool,
      U_A (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k) :
    ∃ Φ : Fin 3 → ℝ, ∀ i j : Fin n → Bool,
      qsvtHermitianCircuit m n U_A Φ
          (false, fun _ : Fin m ↦ false, i) (false, fun _ : Fin m ↦ false, j) =
        cfc (fun _ : ℝ ↦ (1 / 2 : ℝ)) A i j := by
  let f : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ)
  have hf_deg : f.natDegree ≤ 2 := by dsimp only [f]; compute_degree!
  have hf_par : HasParity (f.map (algebraMap ℝ ℂ)) 2 := by
    dsimp only [f]; rw [Polynomial.map_C]; exact hasParity_C _ rfl
  have hf_bound : ∀ t : ℝ, |t| ≤ 1 → |f.eval t| ≤ 1 := fun t _ ↦ by
    dsimp only [f]; rw [Polynomial.eval_C]; norm_num
  obtain ⟨Φ, hΦ⟩ := qsvtHermitian_exists_realPoly_cfc_of_bound (d := 2) U_A hU_unit A hA_herm
    hBE f hf_deg hf_par hf_bound
  refine ⟨Φ, fun i j ↦ ?_⟩
  have hev : (fun x : ℝ ↦ f.eval x) = fun _ : ℝ ↦ (1 / 2 : ℝ) := by ext x; simp [f]
  simpa only [hev] using hΦ i j

end ContinuousFunctionalCalculus

end QuantumInformation
