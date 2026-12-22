module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Single-Qubit Pauli Operators, Depolarizing and Dephasing Channels, and Bell States

This module develops finite-dimensional qubit quantum channel infrastructure on `Matrix (Fin 2)
(Fin 2) ℂ` and `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` over `ℂ`:

1. Single-qubit Pauli matrices `Matrix.pauliMatI`, `Matrix.pauliMatX`, `Matrix.pauliMatY`,
   `Matrix.pauliMatZ`, their involutory, Hermitian, and trace identities, and the exact Pauli twirl
   identity `Matrix.pauli_twirl_eq_trace_smul_one`.
2. Single-qubit depolarizing channels (`Matrix.qubitDepolarizingChannel`,
   `Matrix.qubitDepolarizingChannelReal`) and dephasing channels (`Matrix.dephasingChannel`,
   `Matrix.dephasingChannelReal`), Kraus sum representations (`Matrix.qubitDepolarizingKraus`),
   trace preservation, positive-semidefiniteness and density-matrix preservation, and exact
   semigroup composition and commutation laws.
3. Two-qubit tensor-product linear channels (`Matrix.twoQubitProdChannel`) acting on Kronecker
   products, composition, trace preservation, closed-form formulas for two-qubit depolarizing
   (`Matrix.twoQubitDepolarizing`, `Matrix.twoQubitDepolarizingReal`) and two-qubit dephasing
   (`Matrix.twoQubitDephasing`, `Matrix.twoQubitDephasingReal`), and density-matrix preservation.
4. The four Bell kets (`Matrix.bellKetPhiPlus`, `Matrix.bellKetPhiMinus`, `Matrix.bellKetPsiPlus`,
   `Matrix.bellKetPsiMinus`) and rank-one Bell density matrices (`Matrix.bellStatePhiPlus`,
   `Matrix.bellStatePhiMinus`, `Matrix.bellStatePsiPlus`, `Matrix.bellStatePsiMinus`), partial
   traces, overlap traces, exact closure of the Bell-diagonal family
   (`Matrix.bellDiagonalPsiState`, `Matrix.bellDiagonalPsiStateReal`), Bell fidelity contraction
   (`Matrix.re_trace_bellStatePsiPlus_mul_bellDiagonalPsiStateReal`), and positive and negative
   witnesses (`Matrix.exists_bellDiagonalPsiStateReal_witnesses`).

## Main declarations

- `Matrix.pauliMatI`, `Matrix.pauliMatX`, `Matrix.pauliMatY`, `Matrix.pauliMatZ`,
  `Matrix.pauliMatX_eq_tauCeti_pauli`, `Matrix.pauliMatY_eq_tauCeti_pauli`,
  `Matrix.pauliMatZ_eq_tauCeti_pauli`, `Matrix.pauli_twirl_eq_trace_smul_one`.
- `Matrix.qubitDepolarizingChannel`, `Matrix.qubitDepolarizingChannelReal`,
  `Matrix.qubitDepolarizingKraus`, `Matrix.dephasingChannel`, `Matrix.dephasingChannelReal`,
  `Matrix.IsDensityMatrix.qubitDepolarizingChannelReal`,
  `Matrix.IsDensityMatrix.dephasingChannelReal`,
  `Matrix.qubitDepolarizingChannel_comm_dephasingChannel`, `Matrix.qubitDepolarizingChannel_comp`,
  `Matrix.dephasingChannel_comp`.
- `Matrix.twoQubitProdChannel`, `Matrix.twoQubitProdChannel_kronecker`,
  `Matrix.twoQubitProdChannel_comp`, `Matrix.trace_twoQubitProdChannel`,
  `Matrix.qubitDepolarizingChannelLM`, `Matrix.dephasingChannelLM`, `Matrix.twoQubitDepolarizing`,
  `Matrix.twoQubitDepolarizingReal`, `Matrix.twoQubitDephasing`, `Matrix.twoQubitDephasingReal`,
  `Matrix.twoQubitDepolarizing_apply`, `Matrix.twoQubitDephasing_apply`,
  `Matrix.twoQubitProdChannel_depolarizing_comp_dephasing`,
  `Matrix.IsDensityMatrix.twoQubitDepolarizingReal`,
  `Matrix.IsDensityMatrix.twoQubitDephasingReal`.
- `Matrix.bellKetPhiPlus`, `Matrix.bellKetPhiMinus`, `Matrix.bellKetPsiPlus`,
  `Matrix.bellKetPsiMinus`, `Matrix.bellStatePhiPlus`, `Matrix.bellStatePhiMinus`,
  `Matrix.bellStatePsiPlus`, `Matrix.bellStatePsiMinus`, `Matrix.bellDiagonalPsiState`,
  `Matrix.bellDiagonalPsiStateReal`, `Matrix.twoQubitDephasing_bellStatePsiPlus`,
  `Matrix.twoQubitDepolarizing_bellStatePsiPlus`, `Matrix.twoQubitDephasing_bellDiagonalPsiState`,
  `Matrix.twoQubitDepolarizing_bellDiagonalPsiState`,
  `Matrix.isDensityMatrix_bellDiagonalPsiStateReal`,
  `Matrix.re_trace_bellStatePsiPlus_mul_bellDiagonalPsiStateReal`,
  `Matrix.exists_bellDiagonalPsiStateReal_witnesses`.

## References

* Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou, Cory Nunn, *On the Swapping
  Capacity of a Quantum Repeater*, arXiv:2608.11429 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker MatrixOrder

namespace Matrix

private lemma ofReal_smul_matrix {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    (r : ℂ) • M = r • M :=
  algebraMap_smul ℂ r M

/-! ### Section 1: Single-Qubit Pauli Operators and the Pauli Twirl Identity -/

section PauliOperators

/-- The single-qubit identity Pauli operator `I₂` on `Fin 2` over `ℂ`. -/
def pauliMatI : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Definitional expansion of `Matrix.pauliMatI`. -/
theorem pauliMatI_def : pauliMatI = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Entrywise formula for `Matrix.pauliMatI`. -/
@[simp]
theorem pauliMatI_apply (i j : Fin 2) : pauliMatI i j = if i = j then 1 else 0 := by
  simp [pauliMatI_def, Matrix.one_apply]

/-- Conjugate transpose of `Matrix.pauliMatI`. -/
@[simp]
theorem pauliMatI_conjTranspose : pauliMatIᴴ = pauliMatI := by
  simp [pauliMatI_def]

/-- `Matrix.pauliMatI` is Hermitian. -/
theorem isHermitian_pauliI : pauliMatI.IsHermitian := pauliMatI_conjTranspose

/-- Squaring `Matrix.pauliMatI` gives the identity matrix `1`. -/
@[simp]
theorem pauliMatI_mul_pauliI : pauliMatI * pauliMatI = 1 := by
  simp [pauliMatI_def]

/-- Trace of `Matrix.pauliMatI` equals `2`. -/
@[simp]
theorem trace_pauliI : pauliMatI.trace = 2 := by
  simp [pauliMatI_def]

/-- The single-qubit Pauli-X bit-flip operator on `Fin 2` over `ℂ`, defined via `TauCeti.pauli`. -/
def pauliMatX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single 0 1)

/-- Bridge to `TauCeti.pauli`: `Matrix.pauliMatX` equals `TauCeti.pauli (Pi.single 0 1)`. -/
theorem pauliMatX_eq_tauCeti_pauli : pauliMatX = TauCeti.pauli (Pi.single 0 1) := by rfl

/-- Entrywise formula for `Matrix.pauliMatX`. -/
@[simp]
theorem pauliMatX_apply (i j : Fin 2) : pauliMatX i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliMatX_eq_tauCeti_pauli, TauCeti.pauli_apply]

/-- `Matrix.pauliMatX` squares to the identity matrix `1`. -/
@[simp]
theorem pauliMatX_mul_pauliX : pauliMatX * pauliMatX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `Matrix.pauliMatX` is self-adjoint (`pauliMatXᴴ = pauliMatX`). -/
@[simp]
theorem pauliMatX_conjTranspose : pauliMatXᴴ = pauliMatX := by
  rw [pauliMatX_eq_tauCeti_pauli]
  exact TauCeti.isHermitian_pauli (Pi.single 0 1)

/-- `Matrix.pauliMatX` is Hermitian. -/
theorem isHermitian_pauliX : pauliMatX.IsHermitian := pauliMatX_conjTranspose

/-- Trace of `Matrix.pauliMatX` equals `0`. -/
@[simp]
theorem trace_pauliX : pauliMatX.trace = 0 := by
  rw [pauliMatX_eq_tauCeti_pauli]
  exact TauCeti.trace_pauli (Pi.single 0 1)

/-- The single-qubit Pauli-Y operator on `Fin 2` over `ℂ`, defined via `TauCeti.pauli`. -/
def pauliMatY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single 1 1)

/-- Bridge to `TauCeti.pauli`: `Matrix.pauliMatY` equals `TauCeti.pauli (Pi.single 1 1)`. -/
theorem pauliMatY_eq_tauCeti_pauli : pauliMatY = TauCeti.pauli (Pi.single 1 1) := by rfl

/-- Entrywise formula for `Matrix.pauliMatY`. -/
@[simp]
theorem pauliMatY_apply (i j : Fin 2) :
    pauliMatY i j = if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧
      j = 0 then Complex.I else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliMatY_eq_tauCeti_pauli, TauCeti.pauli_apply]

/-- `Matrix.pauliMatY` squares to the identity matrix `1`. -/
@[simp]
theorem pauliMatY_mul_pauliY : pauliMatY * pauliMatY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `Matrix.pauliMatY` is self-adjoint (`pauliMatYᴴ = pauliMatY`). -/
@[simp]
theorem pauliMatY_conjTranspose : pauliMatYᴴ = pauliMatY := by
  rw [pauliMatY_eq_tauCeti_pauli]
  exact TauCeti.isHermitian_pauli (Pi.single 1 1)

/-- `Matrix.pauliMatY` is Hermitian. -/
theorem isHermitian_pauliY : pauliMatY.IsHermitian := pauliMatY_conjTranspose

/-- Trace of `Matrix.pauliMatY` equals `0`. -/
@[simp]
theorem trace_pauliY : pauliMatY.trace = 0 := by
  rw [pauliMatY_eq_tauCeti_pauli]
  exact TauCeti.trace_pauli (Pi.single 1 1)

/-- The single-qubit Pauli-Z phase-flip operator on `Fin 2` over `ℂ`, defined via
`TauCeti.pauli`. -/
def pauliMatZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single 2 1)

/-- Bridge to `TauCeti.pauli`: `Matrix.pauliMatZ` equals `TauCeti.pauli (Pi.single 2 1)`. -/
theorem pauliMatZ_eq_tauCeti_pauli : pauliMatZ = TauCeti.pauli (Pi.single 2 1) := by rfl

/-- Entrywise formula for `Matrix.pauliMatZ`. -/
@[simp]
theorem pauliMatZ_apply (i j : Fin 2) :
    pauliMatZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliMatZ_eq_tauCeti_pauli, TauCeti.pauli_apply]

/-- `Matrix.pauliMatZ` squares to the identity matrix `1`. -/
@[simp]
theorem pauliMatZ_mul_pauliZ : pauliMatZ * pauliMatZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `Matrix.pauliMatZ` is self-adjoint (`pauliMatZᴴ = pauliMatZ`). -/
@[simp]
theorem pauliMatZ_conjTranspose : pauliMatZᴴ = pauliMatZ := by
  rw [pauliMatZ_eq_tauCeti_pauli]
  exact TauCeti.isHermitian_pauli (Pi.single 2 1)

/-- `Matrix.pauliMatZ` is Hermitian. -/
theorem isHermitian_pauliZ : pauliMatZ.IsHermitian := pauliMatZ_conjTranspose

/-- Trace of `Matrix.pauliMatZ` equals `0`. -/
@[simp]
theorem trace_pauliZ : pauliMatZ.trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- **Exact single-qubit Pauli twirl identity**: averaging conjugation by `{I₂, X, Y, Z}` over
any `2 × 2` complex matrix `ρ` projects onto `(ρ.trace / 2) • 1`. -/
theorem pauli_twirl_eq_trace_smul_one (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 / 4 : ℂ) •
        (ρ + pauliMatX * ρ * pauliMatX + pauliMatY * ρ * pauliMatY + pauliMatZ * ρ * pauliMatZ) =
      (ρ.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace] <;>
    ring_nf <;> simp <;> ring

end PauliOperators

/-! ### Section 2: Single-Qubit Depolarizing and Dephasing Channels -/

section SingleQubitChannels

/-- The single-qubit depolarizing map `ρ ↦ v • ρ + ((1 - v) * ρ.trace / 2) • 1` on `2 × 2`
complex matrices with complex parameter `v`. -/
def qubitDepolarizingChannel (v : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  v • ρ + ((1 - v) * ρ.trace / 2) • 1

/-- Definitional expansion of `Matrix.qubitDepolarizingChannel`. -/
theorem qubitDepolarizingChannel_def (v : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingChannel v ρ = v • ρ + ((1 - v) * ρ.trace / 2) • 1 := by rfl

/-- Real-parameter single-qubit depolarizing channel `ρ ↦ qubitDepolarizingChannel (v : ℂ) ρ`. -/
def qubitDepolarizingChannelReal (v : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2)
    (Fin 2) ℂ :=
  qubitDepolarizingChannel (v : ℂ) ρ

/-- Definitional expansion of `Matrix.qubitDepolarizingChannelReal`. -/
theorem qubitDepolarizingChannelReal_def (v : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingChannelReal v ρ = qubitDepolarizingChannel (v : ℂ) ρ := by rfl

/-- `Matrix.qubitDepolarizingChannel` preserves the matrix trace for every `v : ℂ`. -/
@[simp]
theorem trace_depolarizingChannel (v : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitDepolarizingChannel v ρ).trace = ρ.trace := by
  rw [qubitDepolarizingChannel_def, trace_add, trace_smul, trace_smul, trace_one]
  simp only [smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- `Matrix.qubitDepolarizingChannelReal` preserves the matrix trace for every `v : ℝ`. -/
@[simp]
theorem trace_depolarizingChannelReal (v : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitDepolarizingChannelReal v ρ).trace = ρ.trace :=
  trace_depolarizingChannel (v : ℂ) ρ

/-- Additivity of `Matrix.qubitDepolarizingChannel` in the input matrix `ρ`. -/
theorem qubitDepolarizingChannel_add (v : ℂ) (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingChannel v (ρ₁ + ρ₂) =
      qubitDepolarizingChannel v ρ₁ + qubitDepolarizingChannel v ρ₂ := by
  simp only [qubitDepolarizingChannel_def, trace_add, smul_add, mul_add, add_div, add_smul]
  abel

/-- `ℂ`-homogeneity of `Matrix.qubitDepolarizingChannel` in the input matrix `ρ`. -/
theorem qubitDepolarizingChannel_smul (v c : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingChannel v (c • ρ) = c • qubitDepolarizingChannel v ρ := by
  simp only [qubitDepolarizingChannel_def, trace_smul, smul_eq_mul, smul_add, smul_smul]
  ring_nf

/-- Pauli-sum expansion of `Matrix.qubitDepolarizingChannel`:
`qubitDepolarizingChannel v ρ = ((1 + 3 * v) / 4) • ρ + ((1 - v) / 4) • (X ρ X + Y ρ Y + Z ρ Z)`. -/
theorem qubitDepolarizingChannel_eq_pauli_sum (v : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingChannel v ρ =
      ((1 + 3 * v) / 4) • ρ +
        ((1 - v) / 4) • (pauliMatX * ρ * pauliMatX + pauliMatY * ρ * pauliMatY +
          pauliMatZ * ρ * pauliMatZ) := by
  have htwirl := congr_fun₂ (pauli_twirl_eq_trace_smul_one ρ)
  rw [qubitDepolarizingChannel_def]
  ext i j
  have hij := htwirl i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  calc
    v * ρ i j + (1 - v) * ρ.trace / 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      = v * ρ i j + (1 - v) * (ρ.trace / 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by ring
    _ = v * ρ i j + (1 - v) * ((1 / 4 : ℂ) * (ρ i j + (pauliMatX * ρ * pauliMatX) i j +
          (pauliMatY * ρ * pauliMatY) i j + (pauliMatZ * ρ * pauliMatZ) i j)) := by rw [← hij]
    _ = ((1 + 3 * v) / 4) * ρ i j + ((1 - v) / 4) *
          ((pauliMatX * ρ * pauliMatX) i j + (pauliMatY * ρ * pauliMatY) i j +
            (pauliMatZ * ρ * pauliMatZ) i j) := by ring

/-- The four Kraus operators of the single-qubit depolarizing channel for real parameter
`v ∈ [-1/3, 1]`. -/
def qubitDepolarizingKraus (v : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (Real.sqrt ((1 + 3 * v) / 4) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 1 => (Real.sqrt ((1 - v) / 4) : ℂ) • pauliMatX
  | 2 => (Real.sqrt ((1 - v) / 4) : ℂ) • pauliMatY
  | 3 => (Real.sqrt ((1 - v) / 4) : ℂ) • pauliMatZ

/-- Definitional expansion of `Matrix.qubitDepolarizingKraus`. -/
theorem qubitDepolarizingKraus_def (v : ℝ) :
    qubitDepolarizingKraus v =
      ![(Real.sqrt ((1 + 3 * v) / 4) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        (Real.sqrt ((1 - v) / 4) : ℂ) • pauliMatX,
        (Real.sqrt ((1 - v) / 4) : ℂ) • pauliMatY,
        (Real.sqrt ((1 - v) / 4) : ℂ) • pauliMatZ] := by
  ext k i j
  fin_cases k <;> rfl

/-- Completeness relation `∑ k, K_kᴴ * K_k = 1` for `Matrix.qubitDepolarizingKraus v` when
`v ∈ Set.Icc (-1 / 3 : ℝ) 1`. -/
theorem sum_conjTranspose_mul_depolarizingKraus {v : ℝ} (hv : v ∈ Set.Icc (-1 / 3 : ℝ) 1) :
    ∑ k : Fin 4, (qubitDepolarizingKraus v k)ᴴ * qubitDepolarizingKraus v k = 1 := by
  have h1 : 0 ≤ (1 + 3 * v) / 4 := by linarith [hv.1]
  have h2 : 0 ≤ (1 - v) / 4 := by linarith [hv.2]
  have hs1 : (Real.sqrt ((1 + 3 * v) / 4) : ℂ) * (Real.sqrt ((1 + 3 * v) / 4) : ℂ) =
      (((1 + 3 * v) / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1]
  have hs2 : (Real.sqrt ((1 - v) / 4) : ℂ) * (Real.sqrt ((1 - v) / 4) : ℂ) =
      (((1 - v) / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2]
  simp only [Fin.sum_univ_four, qubitDepolarizingKraus, conjTranspose_smul, conjTranspose_one,
    pauliMatX_conjTranspose, pauliMatY_conjTranspose, pauliMatZ_conjTranspose, Complex.star_def,
    Complex.conj_ofReal, smul_mul_smul_comm, hs1, hs2, Matrix.one_mul, pauliMatX_mul_pauliX,
    pauliMatY_mul_pauliY, pauliMatZ_mul_pauliZ]
  rw [← add_smul, ← add_smul, ← add_smul]
  have hsum : (((1 + 3 * v) / 4 : ℝ) : ℂ) + (((1 - v) / 4 : ℝ) : ℂ) +
      (((1 - v) / 4 : ℝ) : ℂ) + (((1 - v) / 4 : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  rw [hsum, one_smul]

/-- Explicit Kraus operator-sum representation of `Matrix.qubitDepolarizingChannelReal v ρ` for
`v ∈ Set.Icc (-1 / 3 : ℝ) 1`. -/
theorem qubitDepolarizingChannelReal_eq_kraus {v : ℝ} (hv : v ∈ Set.Icc (-1 / 3 : ℝ) 1)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingChannelReal v ρ =
      ∑ k : Fin 4, qubitDepolarizingKraus v k * ρ * (qubitDepolarizingKraus v k)ᴴ := by
  have h1 : 0 ≤ (1 + 3 * v) / 4 := by linarith [hv.1]
  have h2 : 0 ≤ (1 - v) / 4 := by linarith [hv.2]
  have hs1 : (Real.sqrt ((1 + 3 * v) / 4) : ℂ) * (Real.sqrt ((1 + 3 * v) / 4) : ℂ) =
      ((1 + 3 * (v : ℂ)) / 4) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1]
    push_cast
    ring
  have hs2 : (Real.sqrt ((1 - v) / 4) : ℂ) * (Real.sqrt ((1 - v) / 4) : ℂ) =
      ((1 - (v : ℂ)) / 4) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2]
    push_cast
    ring
  simp only [Fin.sum_univ_four, qubitDepolarizingKraus, conjTranspose_smul, conjTranspose_one,
    pauliMatX_conjTranspose, pauliMatY_conjTranspose, pauliMatZ_conjTranspose, Complex.star_def,
    Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, hs1, hs2,
    Matrix.one_mul, Matrix.mul_one]
  rw [qubitDepolarizingChannelReal_def, qubitDepolarizingChannel_eq_pauli_sum]
  simp only [smul_add, add_assoc]

/-- `Matrix.qubitDepolarizingChannelReal v` preserves positive semidefiniteness for
`v ∈ Set.Icc (-1 / 3 : ℝ) 1`. -/
theorem PosSemidef.qubitDepolarizingChannelReal_of_mem_Icc {v : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hv : v ∈ Set.Icc (-1 / 3 : ℝ) 1) :
    (qubitDepolarizingChannelReal v ρ).PosSemidef := by
  rw [qubitDepolarizingChannelReal_eq_kraus hv]
  exact posSemidef_sum Finset.univ fun k _ ↦
    hρ.mul_mul_conjTranspose_same (qubitDepolarizingKraus v k)

/-- `Matrix.qubitDepolarizingChannelReal v` preserves positive semidefiniteness for
`v ∈ Set.Icc (0 : ℝ) 1`. -/
theorem PosSemidef.qubitDepolarizingChannelReal {v : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (qubitDepolarizingChannelReal v ρ).PosSemidef :=
  hρ.qubitDepolarizingChannelReal_of_mem_Icc ⟨by linarith [hv.1], hv.2⟩

/-- `Matrix.qubitDepolarizingChannelReal v` preserves density matrices for
`v ∈ Set.Icc (0 : ℝ) 1`. -/
theorem IsDensityMatrix.qubitDepolarizingChannelReal {v : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (qubitDepolarizingChannelReal v ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.qubitDepolarizingChannelReal hv,
      (trace_depolarizingChannelReal v ρ).trans hρ.trace⟩

/-- The single-qubit dephasing map
`ρ ↦ ((1 + w) / 2) • ρ +
  ((1 - w) / 2) • (pauliMatZ * ρ * pauliMatZ)` on `2 × 2` complex matrices. -/
def dephasingChannel (w : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 + w) / 2) • ρ + ((1 - w) / 2) • (pauliMatZ * ρ * pauliMatZ)

/-- Definitional expansion of `Matrix.dephasingChannel`. -/
theorem dephasingChannel_def (w : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasingChannel w ρ = ((1 + w) / 2) • ρ + ((1 - w) / 2) • (pauliMatZ * ρ * pauliMatZ) := by rfl

/-- Real-parameter single-qubit dephasing channel `ρ ↦ dephasingChannel (w : ℂ) ρ`. -/
def dephasingChannelReal (w : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dephasingChannel (w : ℂ) ρ

/-- Definitional expansion of `Matrix.dephasingChannelReal`. -/
theorem dephasingChannelReal_def (w : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasingChannelReal w ρ = dephasingChannel (w : ℂ) ρ := by rfl

/-- `Matrix.dephasingChannel` preserves the matrix trace for every `w : ℂ`. -/
@[simp]
theorem trace_dephasingChannel (w : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (dephasingChannel w ρ).trace = ρ.trace := by
  rw [dephasingChannel_def, trace_add, trace_smul, trace_smul,
    trace_mul_cycle pauliMatZ ρ pauliMatZ, pauliMatZ_mul_pauliZ, Matrix.one_mul]
  simp only [smul_eq_mul]
  ring

/-- `Matrix.dephasingChannelReal` preserves the matrix trace for every `w : ℝ`. -/
@[simp]
theorem trace_dephasingChannelReal (w : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (dephasingChannelReal w ρ).trace = ρ.trace :=
  trace_dephasingChannel (w : ℂ) ρ

/-- Additivity of `Matrix.dephasingChannel` in the input matrix `ρ`. -/
theorem dephasingChannel_add (w : ℂ) (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasingChannel w (ρ₁ + ρ₂) = dephasingChannel w ρ₁ + dephasingChannel w ρ₂ := by
  simp only [dephasingChannel_def, Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

/-- `ℂ`-homogeneity of `Matrix.dephasingChannel` in the input matrix `ρ`. -/
theorem dephasingChannel_smul (w c : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasingChannel w (c • ρ) = c • dephasingChannel w ρ := by
  simp only [dephasingChannel_def, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
  ring_nf

/-- `Matrix.dephasingChannelReal w` preserves positive semidefiniteness for
`w ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem PosSemidef.dephasingChannelReal {w : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    (dephasingChannelReal w ρ).PosSemidef := by
  rw [dephasingChannelReal_def, dephasingChannel_def]
  have hp : 0 ≤ (1 + w) / 2 := by linarith [hw.1]
  have hm : 0 ≤ (1 - w) / 2 := by linarith [hw.2]
  have c1 : ((1 + (w : ℂ)) / 2) = (((1 + w) / 2 : ℝ) : ℂ) := by push_cast; ring
  have c2 : ((1 - (w : ℂ)) / 2) = (((1 - w) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2, ofReal_smul_matrix, ofReal_smul_matrix]
  have hZ : (pauliMatZ * ρ * pauliMatZ).PosSemidef := by
    simpa only [pauliMatZ_conjTranspose] using hρ.mul_mul_conjTranspose_same pauliMatZ
  exact (hρ.smul hp).add (hZ.smul hm)

/-- `Matrix.dephasingChannelReal w` preserves density matrices for `w ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem IsDensityMatrix.dephasingChannelReal {w : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    (dephasingChannelReal w ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.dephasingChannelReal hw, (trace_dephasingChannelReal w ρ).trans hρ.trace⟩

/-- Single-qubit depolarizing and dephasing channels commute on all `2 × 2` complex matrices. -/
theorem qubitDepolarizingChannel_comm_dephasingChannel (v w : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingChannel v (dephasingChannel w ρ) =
      dephasingChannel w (qubitDepolarizingChannel v ρ) := by
  rw [qubitDepolarizingChannel_def, trace_dephasingChannel, dephasingChannel_def,
    dephasingChannel_def, qubitDepolarizingChannel_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    pauliMatZ_mul_pauliZ]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Semigroup composition law for `Matrix.qubitDepolarizingChannel`:
`qubitDepolarizingChannel v₁ (qubitDepolarizingChannel v₂ ρ) =
  qubitDepolarizingChannel (v₁ * v₂) ρ`. -/
theorem qubitDepolarizingChannel_comp (v₁ v₂ : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingChannel v₁ (qubitDepolarizingChannel v₂ ρ) =
      qubitDepolarizingChannel (v₁ * v₂) ρ := by
  rw [qubitDepolarizingChannel_def, trace_depolarizingChannel, qubitDepolarizingChannel_def,
    qubitDepolarizingChannel_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Semigroup composition law for `Matrix.dephasingChannel`:
`dephasingChannel w₁ (dephasingChannel w₂ ρ) = dephasingChannel (w₁ * w₂) ρ`. -/
theorem dephasingChannel_comp (w₁ w₂ : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasingChannel w₁ (dephasingChannel w₂ ρ) = dephasingChannel (w₁ * w₂) ρ := by
  have hZZ : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, pauliMatZ * (pauliMatZ * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, pauliMatZ_mul_pauliZ, Matrix.one_mul]
  rw [dephasingChannel_def, dephasingChannel_def, dephasingChannel_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, hZZ, pauliMatZ_mul_pauliZ, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end SingleQubitChannels

/-! ### Section 3: Two-Qubit Tensor-Product Channels -/

section TwoQubitChannels

/-- The single-qubit depolarizing channel `Matrix.qubitDepolarizingChannel v` bundled as a
`ℂ`-linear endomorphism of `Matrix (Fin 2) (Fin 2) ℂ`. -/
def qubitDepolarizingChannelLM (v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2)
    (Fin 2) ℂ where
  toFun := qubitDepolarizingChannel v
  map_add' := qubitDepolarizingChannel_add v
  map_smul' := qubitDepolarizingChannel_smul v

/-- Definitional expansion of `Matrix.qubitDepolarizingChannelLM`. -/
theorem qubitDepolarizingChannelLM_def (v : ℂ) :
    qubitDepolarizingChannelLM v =
      { toFun := qubitDepolarizingChannel v
        map_add' := qubitDepolarizingChannel_add v
        map_smul' := qubitDepolarizingChannel_smul v } := by rfl

/-- Evaluating `Matrix.qubitDepolarizingChannelLM v` on `ρ` yields
`qubitDepolarizingChannel v ρ`. -/
@[simp]
theorem qubitDepolarizingChannelLM_apply (v : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDepolarizingChannelLM v ρ = qubitDepolarizingChannel v ρ := by rfl

/-- The single-qubit dephasing channel `Matrix.dephasingChannel w` bundled as a `ℂ`-linear
endomorphism of `Matrix (Fin 2) (Fin 2) ℂ`. -/
def dephasingChannelLM (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := dephasingChannel w
  map_add' := dephasingChannel_add w
  map_smul' := dephasingChannel_smul w

/-- Definitional expansion of `Matrix.dephasingChannelLM`. -/
theorem dephasingChannelLM_def (w : ℂ) :
    dephasingChannelLM w =
      { toFun := dephasingChannel w
        map_add' := dephasingChannel_add w
        map_smul' := dephasingChannel_smul w } := by rfl

/-- Evaluating `Matrix.dephasingChannelLM w` on `ρ` yields `dephasingChannel w ρ`. -/
@[simp]
theorem dephasingChannelLM_apply (w : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasingChannelLM w ρ = dephasingChannel w ρ := by rfl

/-- Canonical tensor-product action `Φ₁ ⊗ Φ₂` of two `ℂ`-linear single-qubit superoperators
`Φ₁, Φ₂` on two-qubit matrices `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`. -/
def twoQubitProdChannel
    (Φ₁ Φ₂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun ρ := Matrix.of fun i j ↦
    Φ₁ (Matrix.of fun a b ↦ Φ₂ (Matrix.of fun c d ↦ ρ (a, c) (b, d)) i.2 j.2) i.1 j.1
  map_add' ρ σ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change Φ₁ (Matrix.of fun a b ↦ Φ₂ ((Matrix.of fun c d ↦ ρ (a, c) (b, d)) +
      (Matrix.of fun c d ↦ σ (a, c) (b, d))) i₂ j₂) i₁ j₁ = _
    simp_rw [Φ₂.map_add]
    change Φ₁ ((Matrix.of fun a b ↦ Φ₂ (Matrix.of fun c d ↦ ρ (a, c) (b, d)) i₂ j₂) +
      (Matrix.of fun a b ↦ Φ₂ (Matrix.of fun c d ↦ σ (a, c) (b, d)) i₂ j₂)) i₁ j₁ = _
    rw [Φ₁.map_add]
    rfl
  map_smul' c ρ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change Φ₁ (Matrix.of fun a b ↦ Φ₂ (c • (Matrix.of fun x y ↦ ρ (a, x) (b, y))) i₂ j₂) i₁ j₁ =
      _
    simp_rw [Φ₂.map_smul]
    change Φ₁ (c • (Matrix.of fun a b ↦ Φ₂ (Matrix.of fun x y ↦ ρ (a, x) (b, y)) i₂ j₂)) i₁ j₁ =
      _
    rw [Φ₁.map_smul]
    rfl

/-- Entrywise evaluation of `Matrix.twoQubitProdChannel Φ₁ Φ₂ ρ` at `((i₁, i₂), (j₁, j₂))`. -/
@[simp]
theorem twoQubitProdChannel_apply
    (Φ₁ Φ₂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i₁ i₂ j₁ j₂ : Fin 2) :
    twoQubitProdChannel Φ₁ Φ₂ ρ (i₁, i₂) (j₁, j₂) =
      Φ₁ (Matrix.of fun a b ↦ Φ₂ (Matrix.of fun c d ↦ ρ (a, c) (b, d)) i₂ j₂) i₁ j₁ := by
  rfl

/-- `Matrix.twoQubitProdChannel Φ₁ Φ₂` acts factorwise on Kronecker products `A ⊗ₖ B`. -/
@[simp]
theorem twoQubitProdChannel_kronecker
    (Φ₁ Φ₂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitProdChannel Φ₁ Φ₂ (A ⊗ₖ B) = Φ₁ A ⊗ₖ Φ₂ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hinner : ∀ a b : Fin 2,
      (Matrix.of fun c d ↦ (A ⊗ₖ B) (a, c) (b, d)) = A a b • B := by
    intro a b; ext c d; simp
  have houter :
      (Matrix.of fun a b ↦ Φ₂ (Matrix.of fun c d ↦ (A ⊗ₖ B) (a, c) (b, d)) i₂ j₂) =
        Φ₂ B i₂ j₂ • A := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, hinner a b, Φ₂.map_smul, smul_eq_mul, mul_comm]
  rw [twoQubitProdChannel_apply, houter, Φ₁.map_smul]
  simp [mul_comm]

private lemma eq_sum_kronecker_single (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ρ = ∑ i₁ : Fin 2, ∑ j₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
      ρ (i₁, i₂) (j₁, j₂) •
        (Matrix.single i₁ j₁ (1 : ℂ) ⊗ₖ Matrix.single i₂ j₂ (1 : ℂ)) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp

/-- Functorial composition of two-qubit product channels:
`twoQubitProdChannel (Φ₁ ∘ₗ Ψ₁) (Φ₂ ∘ₗ Ψ₂) =
twoQubitProdChannel Φ₁ Φ₂ ∘ₗ twoQubitProdChannel Ψ₁ Ψ₂`. -/
theorem twoQubitProdChannel_comp
    (Φ₁ Ψ₁ Φ₂ Ψ₂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitProdChannel (Φ₁ ∘ₗ Ψ₁) (Φ₂ ∘ₗ Ψ₂) =
      twoQubitProdChannel Φ₁ Φ₂ ∘ₗ twoQubitProdChannel Ψ₁ Ψ₂ := by
  apply LinearMap.ext
  intro ρ
  conv_lhs => rw [eq_sum_kronecker_single ρ]
  conv_rhs => rw [eq_sum_kronecker_single ρ]
  simp only [map_sum, map_smul, LinearMap.comp_apply, twoQubitProdChannel_kronecker]

/-- `Matrix.twoQubitProdChannel Φ₁ Φ₂` preserves the matrix trace whenever both `Φ₁` and `Φ₂`
preserve the matrix trace. -/
theorem trace_twoQubitProdChannel
    {Φ₁ Φ₂ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : ∀ X, (Φ₁ X).trace = X.trace) (h₂ : ∀ Y, (Φ₂ Y).trace = Y.trace)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (twoQubitProdChannel Φ₁ Φ₂ ρ).trace = ρ.trace := by
  conv_lhs => rw [eq_sum_kronecker_single ρ]
  conv_rhs => rw [eq_sum_kronecker_single ρ]
  simp only [map_sum, map_smul, twoQubitProdChannel_kronecker, trace_sum, trace_smul,
    trace_kronecker, h₁, h₂]

/-- Independent two-qubit depolarizing channel
`qubitDepolarizingChannelLM v₁ ⊗ qubitDepolarizingChannelLM v₂` with complex parameters
`v₁, v₂`. -/
def twoQubitDepolarizing (v₁ v₂ : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitProdChannel (qubitDepolarizingChannelLM v₁) (qubitDepolarizingChannelLM v₂)

/-- Definitional expansion of `Matrix.twoQubitDepolarizing`. -/
theorem twoQubitDepolarizing_def (v₁ v₂ : ℂ) :
    twoQubitDepolarizing v₁ v₂ =
      twoQubitProdChannel (qubitDepolarizingChannelLM v₁) (qubitDepolarizingChannelLM v₂) := by rfl

/-- Real-parameter independent two-qubit depolarizing channel. -/
def twoQubitDepolarizingReal (v₁ v₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitDepolarizing (v₁ : ℂ) (v₂ : ℂ)

/-- Definitional expansion of `Matrix.twoQubitDepolarizingReal`. -/
theorem twoQubitDepolarizingReal_def (v₁ v₂ : ℝ) :
    twoQubitDepolarizingReal v₁ v₂ = twoQubitDepolarizing (v₁ : ℂ) (v₂ : ℂ) := by rfl

/-- Evaluating `Matrix.twoQubitDepolarizingReal v₁ v₂` at `ρ`. -/
@[simp]
theorem twoQubitDepolarizingReal_apply (v₁ v₂ : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitDepolarizingReal v₁ v₂ ρ = twoQubitDepolarizing (v₁ : ℂ) (v₂ : ℂ) ρ := by rfl

/-- Independent two-qubit dephasing channel `dephasingChannelLM w₁ ⊗ dephasingChannelLM w₂`
with complex parameters `w₁, w₂`. -/
def twoQubitDephasing (w₁ w₂ : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitProdChannel (dephasingChannelLM w₁) (dephasingChannelLM w₂)

/-- Definitional expansion of `Matrix.twoQubitDephasing`. -/
theorem twoQubitDephasing_def (w₁ w₂ : ℂ) :
    twoQubitDephasing w₁ w₂ =
      twoQubitProdChannel (dephasingChannelLM w₁) (dephasingChannelLM w₂) := by rfl

/-- Real-parameter independent two-qubit dephasing channel. -/
def twoQubitDephasingReal (w₁ w₂ : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitDephasing (w₁ : ℂ) (w₂ : ℂ)

/-- Definitional expansion of `Matrix.twoQubitDephasingReal`. -/
theorem twoQubitDephasingReal_def (w₁ w₂ : ℝ) :
    twoQubitDephasingReal w₁ w₂ = twoQubitDephasing (w₁ : ℂ) (w₂ : ℂ) := by rfl

/-- Evaluating `Matrix.twoQubitDephasingReal w₁ w₂` at `ρ`. -/
@[simp]
theorem twoQubitDephasingReal_apply (w₁ w₂ : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitDephasingReal w₁ w₂ ρ = twoQubitDephasing (w₁ : ℂ) (w₂ : ℂ) ρ := by rfl

/-- `Matrix.twoQubitDepolarizing` preserves the matrix trace. -/
@[simp]
theorem trace_twoQubitDepolarizing (v₁ v₂ : ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (twoQubitDepolarizing v₁ v₂ ρ).trace = ρ.trace :=
  trace_twoQubitProdChannel (trace_depolarizingChannel v₁) (trace_depolarizingChannel v₂) ρ

/-- `Matrix.twoQubitDepolarizingReal` preserves the matrix trace. -/
theorem trace_twoQubitDepolarizingReal (v₁ v₂ : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (twoQubitDepolarizingReal v₁ v₂ ρ).trace = ρ.trace :=
  trace_twoQubitDepolarizing (v₁ : ℂ) (v₂ : ℂ) ρ

/-- `Matrix.twoQubitDephasing` preserves the matrix trace. -/
@[simp]
theorem trace_twoQubitDephasing (w₁ w₂ : ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (twoQubitDephasing w₁ w₂ ρ).trace = ρ.trace :=
  trace_twoQubitProdChannel (trace_dephasingChannel w₁) (trace_dephasingChannel w₂) ρ

/-- `Matrix.twoQubitDephasingReal` preserves the matrix trace. -/
theorem trace_twoQubitDephasingReal (w₁ w₂ : ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (twoQubitDephasingReal w₁ w₂ ρ).trace = ρ.trace :=
  trace_twoQubitDephasing (w₁ : ℂ) (w₂ : ℂ) ρ

/-- Closed-form partial-trace expansion of `Matrix.twoQubitDepolarizing v₁ v₂ ρ`:
`twoQubitDepolarizing v₁ v₂ ρ = (v₁ * v₂) • ρ + (v₁ * (1 - v₂) / 2) • (ρ.partialTraceRight ⊗ₖ 1) +
((1 - v₁) * v₂ / 2) • (1 ⊗ₖ ρ.partialTraceLeft) + ((1 - v₁) * (1 - v₂) * ρ.trace / 4) • 1`. -/
theorem twoQubitDepolarizing_apply (v₁ v₂ : ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitDepolarizing v₁ v₂ ρ =
      (v₁ * v₂) • ρ +
      (v₁ * (1 - v₂) / 2) • (ρ.partialTraceRight ⊗ₖ 1) +
      ((1 - v₁) * v₂ / 2) • (1 ⊗ₖ ρ.partialTraceLeft) +
      ((1 - v₁) * (1 - v₂) * ρ.trace / 4) • 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [twoQubitDepolarizing_def, twoQubitProdChannel_apply]
  simp only [qubitDepolarizingChannelLM_apply, qubitDepolarizingChannel_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, kronecker_apply,
    partialTraceRight_apply, partialTraceLeft_apply, Matrix.trace, Fintype.sum_prod_type,
    smul_eq_mul]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Fin.sum_univ_two] <;> ring

/-- Closed-form Pauli-Z conjugation expansion of `Matrix.twoQubitDephasing w₁ w₂ ρ` in terms of
`1 ⊗ₖ 1`, `1 ⊗ₖ pauliMatZ`, `pauliMatZ ⊗ₖ 1`, and `pauliMatZ ⊗ₖ pauliMatZ`. -/
theorem twoQubitDephasing_apply (w₁ w₂ : ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitDephasing w₁ w₂ ρ =
      ((1 + w₁) * (1 + w₂) / 4) • ((1 ⊗ₖ 1) * ρ * (1 ⊗ₖ 1)) +
      ((1 + w₁) * (1 - w₂) / 4) • ((1 ⊗ₖ pauliMatZ) * ρ * (1 ⊗ₖ pauliMatZ)) +
      ((1 - w₁) * (1 + w₂) / 4) • ((pauliMatZ ⊗ₖ 1) * ρ * (pauliMatZ ⊗ₖ 1)) +
      ((1 - w₁) * (1 - w₂) / 4) • ((pauliMatZ ⊗ₖ pauliMatZ) * ρ * (pauliMatZ ⊗ₖ pauliMatZ)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [twoQubitDephasing_def, twoQubitProdChannel_apply]
  simp only [dephasingChannelLM_apply, dephasingChannel_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type, smul_eq_mul]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.one_apply] <;> ring

/-- Composition of single-qubit depolarizing and dephasing maps inside `Matrix.twoQubitProdChannel`
factors as `twoQubitDepolarizing v₁ v₂ (twoQubitDephasing w₁ w₂ ρ)`. -/
theorem twoQubitProdChannel_depolarizing_comp_dephasing (v₁ v₂ w₁ w₂ : ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    twoQubitProdChannel
        (qubitDepolarizingChannelLM v₁ ∘ₗ dephasingChannelLM w₁)
        (qubitDepolarizingChannelLM v₂ ∘ₗ dephasingChannelLM w₂) ρ =
      twoQubitDepolarizing v₁ v₂ (twoQubitDephasing w₁ w₂ ρ) := by
  rw [twoQubitProdChannel_comp, LinearMap.comp_apply, twoQubitDepolarizing_def,
    twoQubitDephasing_def]

/-- `Matrix.twoQubitDepolarizingReal v₁ v₂` preserves positive semidefiniteness for
`v₁, v₂ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem PosSemidef.twoQubitDepolarizingReal {v₁ v₂ : ℝ}
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) :
    (twoQubitDepolarizingReal v₁ v₂ ρ).PosSemidef := by
  rw [twoQubitDepolarizingReal_apply, twoQubitDepolarizing_apply]
  have h12 : 0 ≤ v₁ * v₂ := mul_nonneg hv₁.1 hv₂.1
  have h1n2 : 0 ≤ v₁ * (1 - v₂) / 2 :=
    div_nonneg (mul_nonneg hv₁.1 (sub_nonneg.mpr hv₂.2)) (by norm_num)
  have hn12 : 0 ≤ (1 - v₁) * v₂ / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hv₁.2) hv₂.1) (by norm_num)
  have hn1n2 : 0 ≤ (1 - v₁) * (1 - v₂) / 4 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hv₁.2) (sub_nonneg.mpr hv₂.2)) (by norm_num)
  let t : ℝ := ρ.trace.re
  have htr_nonneg : 0 ≤ t := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  have htr_eq : ρ.trace = (t : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
  have h4 : 0 ≤ (1 - v₁) * (1 - v₂) * t / 4 := by
    rw [show (1 - v₁) * (1 - v₂) * t / 4 = ((1 - v₁) * (1 - v₂) / 4) * t by ring]
    exact mul_nonneg hn1n2 htr_nonneg
  have c1 : ((v₁ : ℂ) * (v₂ : ℂ)) = ((v₁ * v₂ : ℝ) : ℂ) := by push_cast; ring
  have c2 : ((v₁ : ℂ) * (1 - (v₂ : ℂ)) / 2) = ((v₁ * (1 - v₂) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have c3 : ((1 - (v₁ : ℂ)) * (v₂ : ℂ) / 2) = (((1 - v₁) * v₂ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have c4 : ((1 - (v₁ : ℂ)) * (1 - (v₂ : ℂ)) * ρ.trace / 4) =
      (((1 - v₁) * (1 - v₂) * t / 4 : ℝ) : ℂ) := by
    rw [htr_eq]
    push_cast
    ring
  rw [c1, c2, c3, c4, ofReal_smul_matrix, ofReal_smul_matrix, ofReal_smul_matrix,
    ofReal_smul_matrix]
  have hp2 : ((v₁ * (1 - v₂) / 2) •
      (ρ.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).PosSemidef :=
    (hρ.partialTraceRight.kronecker PosSemidef.one).smul h1n2
  have hp3 : (((1 - v₁) * v₂ / 2) •
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ρ.partialTraceLeft)).PosSemidef :=
    (PosSemidef.one.kronecker hρ.partialTraceLeft).smul hn12
  exact (((hρ.smul h12).add hp2).add hp3).add (PosSemidef.one.smul h4)

/-- `Matrix.twoQubitDepolarizingReal v₁ v₂` preserves density matrices for
`v₁, v₂ ∈ Set.Icc (0 : ℝ) 1`. -/
theorem IsDensityMatrix.twoQubitDepolarizingReal {v₁ v₂ : ℝ}
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1) :
    (twoQubitDepolarizingReal v₁ v₂ ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.twoQubitDepolarizingReal hv₁ hv₂,
    (trace_twoQubitDepolarizingReal v₁ v₂ ρ).trans hρ.trace⟩

/-- `Matrix.twoQubitDephasingReal w₁ w₂` preserves positive semidefiniteness for
`w₁, w₂ ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem PosSemidef.twoQubitDephasingReal {w₁ w₂ : ℝ}
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hw₁ : w₁ ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    (twoQubitDephasingReal w₁ w₂ ρ).PosSemidef := by
  rw [twoQubitDephasingReal_apply, twoQubitDephasing_apply]
  have h1p : 0 ≤ 1 + w₁ := by linarith [hw₁.1]
  have h1m : 0 ≤ 1 - w₁ := by linarith [hw₁.2]
  have h2p : 0 ≤ 1 + w₂ := by linarith [hw₂.1]
  have h2m : 0 ≤ 1 - w₂ := by linarith [hw₂.2]
  have a1 : 0 ≤ (1 + w₁) * (1 + w₂) / 4 := div_nonneg (mul_nonneg h1p h2p) (by norm_num)
  have a2 : 0 ≤ (1 + w₁) * (1 - w₂) / 4 := div_nonneg (mul_nonneg h1p h2m) (by norm_num)
  have a3 : 0 ≤ (1 - w₁) * (1 + w₂) / 4 := div_nonneg (mul_nonneg h1m h2p) (by norm_num)
  have a4 : 0 ≤ (1 - w₁) * (1 - w₂) / 4 := div_nonneg (mul_nonneg h1m h2m) (by norm_num)
  have c1 : ((1 + (w₁ : ℂ)) * (1 + (w₂ : ℂ)) / 4) =
      (((1 + w₁) * (1 + w₂) / 4 : ℝ) : ℂ) := by push_cast; ring
  have c2 : ((1 + (w₁ : ℂ)) * (1 - (w₂ : ℂ)) / 4) =
      (((1 + w₁) * (1 - w₂) / 4 : ℝ) : ℂ) := by push_cast; ring
  have c3 : ((1 - (w₁ : ℂ)) * (1 + (w₂ : ℂ)) / 4) =
      (((1 - w₁) * (1 + w₂) / 4 : ℝ) : ℂ) := by push_cast; ring
  have c4 : ((1 - (w₁ : ℂ)) * (1 - (w₂ : ℂ)) / 4) =
      (((1 - w₁) * (1 - w₂) / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2, c3, c4, ofReal_smul_matrix, ofReal_smul_matrix, ofReal_smul_matrix,
    ofReal_smul_matrix]
  have hII : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have hIZ : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatZ)ᴴ =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatZ := by
    rw [conjTranspose_kronecker, conjTranspose_one, pauliMatZ_conjTranspose]
  have hZI : (pauliMatZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      pauliMatZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [conjTranspose_kronecker, pauliMatZ_conjTranspose, conjTranspose_one]
  have hZZ : (pauliMatZ ⊗ₖ pauliMatZ)ᴴ = pauliMatZ ⊗ₖ pauliMatZ := by
    rw [conjTranspose_kronecker, pauliMatZ_conjTranspose]
  have m1 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) * ρ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1)).PosSemidef := by
    nth_rw 2 [← hII]; exact hρ.mul_mul_conjTranspose_same _
  have m2 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatZ) * ρ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatZ)).PosSemidef := by
    nth_rw 2 [← hIZ]; exact hρ.mul_mul_conjTranspose_same _
  have m3 : ((pauliMatZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
      (pauliMatZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).PosSemidef := by
    nth_rw 2 [← hZI]; exact hρ.mul_mul_conjTranspose_same _
  have m4 : ((pauliMatZ ⊗ₖ pauliMatZ) * ρ * (pauliMatZ ⊗ₖ pauliMatZ)).PosSemidef := by
    nth_rw 2 [← hZZ]; exact hρ.mul_mul_conjTranspose_same _
  exact (((m1.smul a1).add (m2.smul a2)).add (m3.smul a3)).add (m4.smul a4)

/-- `Matrix.twoQubitDephasingReal w₁ w₂` preserves density matrices for
`w₁, w₂ ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem IsDensityMatrix.twoQubitDephasingReal {w₁ w₂ : ℝ}
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hw₁ : w₁ ∈ Set.Icc (-1 : ℝ) 1) (hw₂ : w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    (twoQubitDephasingReal w₁ w₂ ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.twoQubitDephasingReal hw₁ hw₂,
    (trace_twoQubitDephasingReal w₁ w₂ ρ).trans hρ.trace⟩

end TwoQubitChannels

/-! ### Section 4: Bell States, Bell-Diagonal Closure, and Fidelity -/

section BellStates

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← mul_inv, hsq, one_div]

private lemma posSemidef_vecMulVec_star {m : Type*} [Finite m] (ket : m → ℂ) :
    (Matrix.vecMulVec ket (star ket)).PosSemidef := by
  have := Fintype.ofFinite m
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [Matrix.vecMulVec, mul_comm]
  · have hquad : star x ⬝ᵥ (Matrix.vecMulVec ket (star ket) *ᵥ x) =
        star (∑ j : m, star (ket j) * x j) * (∑ j : m, star (ket j) * x j) := by
      simp only [dotProduct, mulVec, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul, star_star]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad]
    exact star_mul_self_nonneg _

/-- The symmetric triplet Bell ket `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` on `Fin 2 × Fin 2`. -/
def bellKetPhiPlus : Fin 2 × Fin 2 → ℂ := fun p ↦
  if p.1 = p.2 then ((Real.sqrt 2 : ℂ)⁻¹) else 0

/-- Definitional expansion of `Matrix.bellKetPhiPlus`. -/
theorem bellKetPhiPlus_def :
    bellKetPhiPlus = fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
  rfl

/-- Evaluation of `Matrix.bellKetPhiPlus` at `(i₁, i₂)`. -/
@[simp]
theorem bellKetPhiPlus_apply (i₁ i₂ : Fin 2) :
    bellKetPhiPlus (i₁, i₂) = if i₁ = i₂ then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by rfl

/-- The phase-flipped Bell ket `|Φ⁻⟩ = (|00⟩ - |11⟩) / √2` on `Fin 2 × Fin 2`. -/
def bellKetPhiMinus : Fin 2 × Fin 2 → ℂ := fun p ↦
  if p = (0, 0) then ((Real.sqrt 2 : ℂ)⁻¹)
  else if p = (1, 1) then -((Real.sqrt 2 : ℂ)⁻¹)
  else 0

/-- Definitional expansion of `Matrix.bellKetPhiMinus`. -/
theorem bellKetPhiMinus_def :
    bellKetPhiMinus = fun p : Fin 2 × Fin 2 ↦
      if p = (0, 0) then ((Real.sqrt 2 : ℂ)⁻¹)
      else if p = (1, 1) then -((Real.sqrt 2 : ℂ)⁻¹)
      else 0 := by rfl

/-- Evaluation of `Matrix.bellKetPhiMinus` at `(i₁, i₂)`. -/
@[simp]
theorem bellKetPhiMinus_apply (i₁ i₂ : Fin 2) :
    bellKetPhiMinus (i₁, i₂) =
      if (i₁, i₂) = (0, 0) then ((Real.sqrt 2 : ℂ)⁻¹)
      else if (i₁, i₂) = (1, 1) then -((Real.sqrt 2 : ℂ)⁻¹)
      else 0 := by rfl

/-- The symmetric spin-flip Bell ket `|Ψ⁺⟩ = (|01⟩ + |10⟩) / √2` on `Fin 2 × Fin 2`. -/
def bellKetPsiPlus : Fin 2 × Fin 2 → ℂ := fun p ↦
  if p.1 ≠ p.2 then ((Real.sqrt 2 : ℂ)⁻¹) else 0

/-- Definitional expansion of `Matrix.bellKetPsiPlus`. -/
theorem bellKetPsiPlus_def :
    bellKetPsiPlus = fun p : Fin 2 × Fin 2 ↦ if p.1 ≠ p.2 then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
  rfl

/-- Evaluation of `Matrix.bellKetPsiPlus` at `(i₁, i₂)`. -/
@[simp]
theorem bellKetPsiPlus_apply (i₁ i₂ : Fin 2) :
    bellKetPsiPlus (i₁, i₂) = if i₁ ≠ i₂ then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by rfl

/-- The antisymmetric singlet Bell ket `|Ψ⁻⟩ = (|01⟩ - |10⟩) / √2` on `Fin 2 × Fin 2`. -/
def bellKetPsiMinus : Fin 2 × Fin 2 → ℂ := fun p ↦
  if p = (0, 1) then ((Real.sqrt 2 : ℂ)⁻¹)
  else if p = (1, 0) then -((Real.sqrt 2 : ℂ)⁻¹)
  else 0

/-- Definitional expansion of `Matrix.bellKetPsiMinus`. -/
theorem bellKetPsiMinus_def :
    bellKetPsiMinus = fun p : Fin 2 × Fin 2 ↦
      if p = (0, 1) then ((Real.sqrt 2 : ℂ)⁻¹)
      else if p = (1, 0) then -((Real.sqrt 2 : ℂ)⁻¹)
      else 0 := by rfl

/-- Evaluation of `Matrix.bellKetPsiMinus` at `(i₁, i₂)`. -/
@[simp]
theorem bellKetPsiMinus_apply (i₁ i₂ : Fin 2) :
    bellKetPsiMinus (i₁, i₂) =
      if (i₁, i₂) = (0, 1) then ((Real.sqrt 2 : ℂ)⁻¹)
      else if (i₁, i₂) = (1, 0) then -((Real.sqrt 2 : ℂ)⁻¹)
      else 0 := by rfl

/-- The rank-one Bell density matrix `|Φ⁺⟩⟨Φ⁺|`. -/
def bellStatePhiPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec bellKetPhiPlus (star bellKetPhiPlus)

/-- Definitional expansion of `Matrix.bellStatePhiPlus`. -/
theorem bellStatePhiPlus_def :
    bellStatePhiPlus = Matrix.vecMulVec bellKetPhiPlus (star bellKetPhiPlus) := by rfl

/-- The rank-one Bell density matrix `|Φ⁻⟩⟨Φ⁻|`. -/
def bellStatePhiMinus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec bellKetPhiMinus (star bellKetPhiMinus)

/-- Definitional expansion of `Matrix.bellStatePhiMinus`. -/
theorem bellStatePhiMinus_def :
    bellStatePhiMinus = Matrix.vecMulVec bellKetPhiMinus (star bellKetPhiMinus) := by rfl

/-- The rank-one Bell density matrix `|Ψ⁺⟩⟨Ψ⁺|`. -/
def bellStatePsiPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec bellKetPsiPlus (star bellKetPsiPlus)

/-- Definitional expansion of `Matrix.bellStatePsiPlus`. -/
theorem bellStatePsiPlus_def :
    bellStatePsiPlus = Matrix.vecMulVec bellKetPsiPlus (star bellKetPsiPlus) := by rfl

/-- The rank-one Bell density matrix `|Ψ⁻⟩⟨Ψ⁻|`. -/
def bellStatePsiMinus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec bellKetPsiMinus (star bellKetPsiMinus)

/-- Definitional expansion of `Matrix.bellStatePsiMinus`. -/
theorem bellStatePsiMinus_def :
    bellStatePsiMinus = Matrix.vecMulVec bellKetPsiMinus (star bellKetPsiMinus) := by rfl

/-- Entrywise formula for `Matrix.bellStatePhiPlus`. -/
@[simp]
theorem bellStatePhiPlus_apply (i j : Fin 2 × Fin 2) :
    bellStatePhiPlus i j = if i.1 = i.2 ∧ j.1 = j.2 then (1 / 2 : ℂ) else 0 := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [bellStatePhiPlus_def, Matrix.vecMulVec, Complex.conj_ofReal, inv_sqrt_two_mul_self]

/-- Entrywise formula for `Matrix.bellStatePhiMinus`. -/
@[simp]
theorem bellStatePhiMinus_apply (i j : Fin 2 × Fin 2) :
    bellStatePhiMinus i j =
      if i = j ∧ i.1 = i.2 then (1 / 2 : ℂ)
      else if i.1 = i.2 ∧ j.1 = j.2 ∧ i ≠ j then -(1 / 2 : ℂ)
      else 0 := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [bellStatePhiMinus_def, Matrix.vecMulVec, Complex.conj_ofReal, inv_sqrt_two_mul_self]

/-- Entrywise formula for `Matrix.bellStatePsiPlus`. -/
@[simp]
theorem bellStatePsiPlus_apply (i j : Fin 2 × Fin 2) :
    bellStatePsiPlus i j = if i.1 ≠ i.2 ∧ j.1 ≠ j.2 then (1 / 2 : ℂ) else 0 := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [bellStatePsiPlus_def, Matrix.vecMulVec, Complex.conj_ofReal, inv_sqrt_two_mul_self]

/-- Entrywise formula for `Matrix.bellStatePsiMinus`. -/
@[simp]
theorem bellStatePsiMinus_apply (i j : Fin 2 × Fin 2) :
    bellStatePsiMinus i j =
      if i = j ∧ i.1 ≠ i.2 then (1 / 2 : ℂ)
      else if i.1 ≠ i.2 ∧ j.1 ≠ j.2 ∧ i ≠ j then -(1 / 2 : ℂ)
      else 0 := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [bellStatePsiMinus_def, Matrix.vecMulVec, Complex.conj_ofReal, inv_sqrt_two_mul_self]

/-- Positive semidefiniteness of `Matrix.bellStatePhiPlus`. -/
theorem posSemidef_bellStatePhiPlus : bellStatePhiPlus.PosSemidef :=
  posSemidef_vecMulVec_star bellKetPhiPlus

/-- Positive semidefiniteness of `Matrix.bellStatePhiMinus`. -/
theorem posSemidef_bellStatePhiMinus : bellStatePhiMinus.PosSemidef :=
  posSemidef_vecMulVec_star bellKetPhiMinus

/-- Positive semidefiniteness of `Matrix.bellStatePsiPlus`. -/
theorem posSemidef_bellStatePsiPlus : bellStatePsiPlus.PosSemidef :=
  posSemidef_vecMulVec_star bellKetPsiPlus

/-- Positive semidefiniteness of `Matrix.bellStatePsiMinus`. -/
theorem posSemidef_bellStatePsiMinus : bellStatePsiMinus.PosSemidef :=
  posSemidef_vecMulVec_star bellKetPsiMinus

/-- Unit trace of `Matrix.bellStatePhiPlus`. -/
@[simp]
theorem trace_bellStatePhiPlus : bellStatePhiPlus.trace = 1 := by
  simp [Matrix.trace, Fintype.sum_prod_type]

/-- Unit trace of `Matrix.bellStatePhiMinus`. -/
@[simp]
theorem trace_bellStatePhiMinus : bellStatePhiMinus.trace = 1 := by
  simp [Matrix.trace, Fintype.sum_prod_type]

/-- Unit trace of `Matrix.bellStatePsiPlus`. -/
@[simp]
theorem trace_bellStatePsiPlus : bellStatePsiPlus.trace = 1 := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- Unit trace of `Matrix.bellStatePsiMinus`. -/
@[simp]
theorem trace_bellStatePsiMinus : bellStatePsiMinus.trace = 1 := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- `Matrix.bellStatePhiPlus` is a two-qubit density matrix. -/
theorem isDensityMatrix_bellStatePhiPlus : bellStatePhiPlus.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_bellStatePhiPlus, trace_bellStatePhiPlus⟩

/-- `Matrix.bellStatePhiMinus` is a two-qubit density matrix. -/
theorem isDensityMatrix_bellStatePhiMinus : bellStatePhiMinus.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_bellStatePhiMinus, trace_bellStatePhiMinus⟩

/-- `Matrix.bellStatePsiPlus` is a two-qubit density matrix. -/
theorem isDensityMatrix_bellStatePsiPlus : bellStatePsiPlus.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_bellStatePsiPlus, trace_bellStatePsiPlus⟩

/-- `Matrix.bellStatePsiMinus` is a two-qubit density matrix. -/
theorem isDensityMatrix_bellStatePsiMinus : bellStatePsiMinus.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_bellStatePsiMinus, trace_bellStatePsiMinus⟩

/-- Partial trace over the first subsystem of `Matrix.bellStatePsiPlus` is `(1 / 2 : ℂ) • 1`. -/
@[simp]
theorem partialTraceLeft_bellStatePsiPlus :
    bellStatePsiPlus.partialTraceLeft = (1 / 2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [partialTraceLeft_apply, Fin.sum_univ_two]

/-- Partial trace over the second subsystem of `Matrix.bellStatePsiPlus` is `(1 / 2 : ℂ) • 1`. -/
@[simp]
theorem partialTraceRight_bellStatePsiPlus :
    bellStatePsiPlus.partialTraceRight = (1 / 2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [partialTraceRight_apply, Fin.sum_univ_two]

/-- Partial trace over the first subsystem of `Matrix.bellStatePsiMinus` is `(1 / 2 : ℂ) • 1`. -/
@[simp]
theorem partialTraceLeft_bellStatePsiMinus :
    bellStatePsiMinus.partialTraceLeft = (1 / 2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [partialTraceLeft_apply, Fin.sum_univ_two]

/-- Partial trace over the second subsystem of `Matrix.bellStatePsiMinus` is `(1 / 2 : ℂ) • 1`. -/
@[simp]
theorem partialTraceRight_bellStatePsiMinus :
    bellStatePsiMinus.partialTraceRight = (1 / 2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [partialTraceRight_apply, Fin.sum_univ_two]

/-- Self-overlap trace `(bellStatePsiPlus * bellStatePsiPlus).trace = 1`. -/
@[simp]
theorem trace_bellStatePsiPlus_mul_self :
    (bellStatePsiPlus * bellStatePsiPlus).trace = 1 := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  norm_num

/-- Orthogonal Bell overlap trace `(bellStatePsiPlus * bellStatePsiMinus).trace = 0`. -/
@[simp]
theorem trace_bellStatePsiPlus_mul_bellStatePsiMinus :
    (bellStatePsiPlus * bellStatePsiMinus).trace = 0 := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

/-- Orthogonal Bell overlap trace `(bellStatePsiMinus * bellStatePsiPlus).trace = 0`. -/
@[simp]
theorem trace_bellStatePsiMinus_mul_bellStatePsiPlus :
    (bellStatePsiMinus * bellStatePsiPlus).trace = 0 := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

/-- Self-overlap trace `(bellStatePsiMinus * bellStatePsiMinus).trace = 1`. -/
@[simp]
theorem trace_bellStatePsiMinus_mul_self :
    (bellStatePsiMinus * bellStatePsiMinus).trace = 1 := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- Identity overlap trace `(bellStatePsiPlus * 1).trace = 1`. -/
theorem trace_bellStatePsiPlus_mul_one :
    (bellStatePsiPlus * 1).trace = 1 := by
  rw [Matrix.mul_one, trace_bellStatePsiPlus]

/-- Asymmetric two-parameter Bell-diagonal state family in the `{|Ψ⁺⟩, |Ψ⁻⟩}` sector:
`v • (((1 + w) / 2) • bellStatePsiPlus + ((1 - w) / 2) • bellStatePsiMinus) + ((1 - v) / 4) • 1`.
-/
def bellDiagonalPsiState (v w : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  v • (((1 + w) / 2) • bellStatePsiPlus + ((1 - w) / 2) • bellStatePsiMinus) +
    ((1 - v) / 4) • 1

/-- Definitional expansion of `Matrix.bellDiagonalPsiState`. -/
theorem bellDiagonalPsiState_def (v w : ℂ) :
    bellDiagonalPsiState v w =
      v • (((1 + w) / 2) • bellStatePsiPlus + ((1 - w) / 2) • bellStatePsiMinus) +
        ((1 - v) / 4) • 1 := by rfl

/-- Real-parameter Bell-diagonal state family `bellDiagonalPsiState (v : ℂ) (w : ℂ)`. -/
def bellDiagonalPsiStateReal (v w : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  bellDiagonalPsiState (v : ℂ) (w : ℂ)

/-- Definitional expansion of `Matrix.bellDiagonalPsiStateReal`. -/
theorem bellDiagonalPsiStateReal_def (v w : ℝ) :
    bellDiagonalPsiStateReal v w = bellDiagonalPsiState (v : ℂ) (w : ℂ) := by rfl

/-- `Matrix.bellDiagonalPsiState v w` has unit trace for all `v, w : ℂ`. -/
@[simp]
theorem trace_bellDiagonalPsiState (v w : ℂ) : (bellDiagonalPsiState v w).trace = 1 := by
  rw [bellDiagonalPsiState_def, trace_add, trace_smul, trace_add, trace_smul, trace_smul,
    trace_smul, trace_bellStatePsiPlus, trace_bellStatePsiMinus, trace_one]
  simp only [smul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul, Nat.cast_ofNat]
  ring

/-- `Matrix.bellDiagonalPsiStateReal v w` has unit trace for all `v, w : ℝ`. -/
@[simp]
theorem trace_bellDiagonalPsiStateReal (v w : ℝ) : (bellDiagonalPsiStateReal v w).trace = 1 :=
  trace_bellDiagonalPsiState (v : ℂ) (w : ℂ)

private lemma conj_one_kronecker_pauliZ_bellStatePsiPlus :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatZ) * bellStatePsiPlus *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatZ) = bellStatePsiMinus := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

private lemma conj_pauliZ_kronecker_one_bellStatePsiPlus :
    (pauliMatZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellStatePsiPlus *
      (pauliMatZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = bellStatePsiMinus := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

private lemma conj_pauliZ_kronecker_pauliZ_bellStatePsiPlus :
    (pauliMatZ ⊗ₖ pauliMatZ) * bellStatePsiPlus * (pauliMatZ ⊗ₖ pauliMatZ) = bellStatePsiPlus := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma conj_one_kronecker_pauliZ_bellStatePsiMinus :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatZ) * bellStatePsiMinus *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliMatZ) = bellStatePsiPlus := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

private lemma conj_pauliZ_kronecker_one_bellStatePsiMinus :
    (pauliMatZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellStatePsiMinus *
      (pauliMatZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = bellStatePsiPlus := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

private lemma conj_pauliZ_kronecker_pauliZ_bellStatePsiMinus :
    (pauliMatZ ⊗ₖ pauliMatZ) * bellStatePsiMinus * (pauliMatZ ⊗ₖ pauliMatZ) =
      bellStatePsiMinus := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Action of `Matrix.twoQubitDephasing w₁ w₂` on `Matrix.bellStatePsiPlus`:
`((1 + w₁ * w₂) / 2) • bellStatePsiPlus + ((1 - w₁ * w₂) / 2) • bellStatePsiMinus`. -/
theorem twoQubitDephasing_bellStatePsiPlus (w₁ w₂ : ℂ) :
    twoQubitDephasing w₁ w₂ bellStatePsiPlus =
      ((1 + w₁ * w₂) / 2) • bellStatePsiPlus + ((1 - w₁ * w₂) / 2) • bellStatePsiMinus := by
  rw [twoQubitDephasing_apply, one_kronecker_one, Matrix.one_mul, Matrix.mul_one,
    conj_one_kronecker_pauliZ_bellStatePsiPlus, conj_pauliZ_kronecker_one_bellStatePsiPlus,
    conj_pauliZ_kronecker_pauliZ_bellStatePsiPlus]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Action of `Matrix.twoQubitDephasing w₁ w₂` on `Matrix.bellStatePsiMinus`. -/
theorem twoQubitDephasing_bellStatePsiMinus (w₁ w₂ : ℂ) :
    twoQubitDephasing w₁ w₂ bellStatePsiMinus =
      ((1 + w₁ * w₂) / 2) • bellStatePsiMinus + ((1 - w₁ * w₂) / 2) • bellStatePsiPlus := by
  rw [twoQubitDephasing_apply, one_kronecker_one, Matrix.one_mul, Matrix.mul_one,
    conj_one_kronecker_pauliZ_bellStatePsiMinus, conj_pauliZ_kronecker_one_bellStatePsiMinus,
    conj_pauliZ_kronecker_pauliZ_bellStatePsiMinus]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Action of `Matrix.twoQubitDepolarizing v₁ v₂` on `Matrix.bellStatePsiPlus`:
`(v₁ * v₂) • bellStatePsiPlus + ((1 - v₁ * v₂) / 4) • 1`. -/
theorem twoQubitDepolarizing_bellStatePsiPlus (v₁ v₂ : ℂ) :
    twoQubitDepolarizing v₁ v₂ bellStatePsiPlus =
      (v₁ * v₂) • bellStatePsiPlus + ((1 - v₁ * v₂) / 4) • 1 := by
  rw [twoQubitDepolarizing_apply, partialTraceRight_bellStatePsiPlus,
    partialTraceLeft_bellStatePsiPlus, trace_bellStatePsiPlus, smul_kronecker, kronecker_smul,
    one_kronecker_one]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Action of `Matrix.twoQubitDepolarizing v₁ v₂` on `Matrix.bellStatePsiMinus`. -/
theorem twoQubitDepolarizing_bellStatePsiMinus (v₁ v₂ : ℂ) :
    twoQubitDepolarizing v₁ v₂ bellStatePsiMinus =
      (v₁ * v₂) • bellStatePsiMinus + ((1 - v₁ * v₂) / 4) • 1 := by
  rw [twoQubitDepolarizing_apply, partialTraceRight_bellStatePsiMinus,
    partialTraceLeft_bellStatePsiMinus, trace_bellStatePsiMinus, smul_kronecker, kronecker_smul,
    one_kronecker_one]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Equivalence between bilateral two-qubit dephasing `(w₁, w₂)` and unilateral dephasing
`(w₁ * w₂, 1)` on `Matrix.bellStatePsiPlus`. -/
theorem twoQubitDephasing_bellStatePsiPlus_eq_single (w₁ w₂ : ℂ) :
    twoQubitDephasing w₁ w₂ bellStatePsiPlus = twoQubitDephasing (w₁ * w₂) 1 bellStatePsiPlus := by
  rw [twoQubitDephasing_bellStatePsiPlus, twoQubitDephasing_bellStatePsiPlus, mul_one]

/-- Equivalence between bilateral two-qubit depolarizing `(v₁, v₂)` and unilateral depolarizing
`(v₁ * v₂, 1)` on `Matrix.bellStatePsiPlus`. -/
theorem twoQubitDepolarizing_bellStatePsiPlus_eq_single (v₁ v₂ : ℂ) :
    twoQubitDepolarizing v₁ v₂ bellStatePsiPlus =
      twoQubitDepolarizing (v₁ * v₂) 1 bellStatePsiPlus := by
  rw [twoQubitDepolarizing_bellStatePsiPlus, twoQubitDepolarizing_bellStatePsiPlus, mul_one]

private lemma twoQubitDephasing_one (w₁ w₂ : ℂ) :
    twoQubitDephasing w₁ w₂ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
  rw [twoQubitDephasing_apply]
  simp only [Matrix.mul_one, ← mul_kronecker_mul, pauliMatZ_mul_pauliZ, one_kronecker_one]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma twoQubitDepolarizing_one (v₁ v₂ : ℂ) :
    twoQubitDepolarizing v₁ v₂ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
  rw [twoQubitDepolarizing_apply, partialTraceRight_one, partialTraceLeft_one, trace_one,
    smul_kronecker, kronecker_smul, one_kronecker_one]
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_ofNat]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Bell-diagonal closure under two-qubit dephasing**:
`twoQubitDephasing w₁ w₂ (bellDiagonalPsiState v w) = bellDiagonalPsiState v (w * w₁ * w₂)`. -/
theorem twoQubitDephasing_bellDiagonalPsiState (w₁ w₂ v w : ℂ) :
    twoQubitDephasing w₁ w₂ (bellDiagonalPsiState v w) =
      bellDiagonalPsiState v (w * w₁ * w₂) := by
  rw [bellDiagonalPsiState_def, map_add, map_smul, map_add, map_smul, map_smul, map_smul,
    twoQubitDephasing_bellStatePsiPlus, twoQubitDephasing_bellStatePsiMinus,
    twoQubitDephasing_one, bellDiagonalPsiState_def]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Bell-diagonal closure under two-qubit depolarizing**:
`twoQubitDepolarizing v₁ v₂ (bellDiagonalPsiState v w) = bellDiagonalPsiState (v * v₁ * v₂) w`. -/
theorem twoQubitDepolarizing_bellDiagonalPsiState (v₁ v₂ v w : ℂ) :
    twoQubitDepolarizing v₁ v₂ (bellDiagonalPsiState v w) =
      bellDiagonalPsiState (v * v₁ * v₂) w := by
  rw [bellDiagonalPsiState_def, map_add, map_smul, map_add, map_smul, map_smul, map_smul,
    twoQubitDepolarizing_bellStatePsiPlus, twoQubitDepolarizing_bellStatePsiMinus,
    twoQubitDepolarizing_one, bellDiagonalPsiState_def]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `Matrix.bellDiagonalPsiStateReal v w` is a valid density matrix whenever `v ∈ Set.Icc 0 1` and
`w ∈ Set.Icc (-1) 1`. -/
theorem isDensityMatrix_bellDiagonalPsiStateReal {v w : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    (bellDiagonalPsiStateReal v w).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨?_, trace_bellDiagonalPsiStateReal v w⟩
  rw [bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def]
  have hp : 0 ≤ (1 + w) / 2 := by linarith [hw.1]
  have hm : 0 ≤ (1 - w) / 2 := by linarith [hw.2]
  have h1v : 0 ≤ (1 - v) / 4 := by linarith [hv.2]
  have c1 : ((1 + (w : ℂ)) / 2) = (((1 + w) / 2 : ℝ) : ℂ) := by push_cast; ring
  have c2 : ((1 - (w : ℂ)) / 2) = (((1 - w) / 2 : ℝ) : ℂ) := by push_cast; ring
  have c3 : ((1 - (v : ℂ)) / 4) = (((1 - v) / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2, c3, ofReal_smul_matrix, ofReal_smul_matrix, ofReal_smul_matrix, ofReal_smul_matrix]
  have hcomb : (((1 + w) / 2) • bellStatePsiPlus + ((1 - w) / 2) • bellStatePsiMinus).PosSemidef :=
    (posSemidef_bellStatePsiPlus.smul hp).add (posSemidef_bellStatePsiMinus.smul hm)
  exact (hcomb.smul hv.1).add (PosSemidef.one.smul h1v)

/-- **Bell-state fidelity formula** for `Matrix.bellDiagonalPsiStateReal v w`:
`RCLike.re (bellStatePsiPlus * bellDiagonalPsiStateReal v w).trace = (1 + v * (1 + 2 * w)) / 4`. -/
theorem re_trace_bellStatePsiPlus_mul_bellDiagonalPsiStateReal (v w : ℝ) :
    RCLike.re (bellStatePsiPlus * bellDiagonalPsiStateReal v w).trace =
      (1 + v * (1 + 2 * w)) / 4 := by
  rw [bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
    trace_bellStatePsiPlus_mul_self, trace_bellStatePsiPlus_mul_bellStatePsiMinus,
    trace_bellStatePsiPlus, smul_eq_mul]
  have hval : (v : ℂ) * (((1 + (w : ℂ)) / 2) * 1 + ((1 - (w : ℂ)) / 2) * 0) +
      ((1 - (v : ℂ)) / 4) * 1 = (((1 + v * (1 + 2 * w)) / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hval]
  exact Complex.ofReal_re _

/-- **Positive and negative witnesses for Bell-diagonal states and channel contraction**:
1. At `(v, w) = (3 / 4, 1)`, `ρ := bellDiagonalPsiStateReal (3 / 4) 1` is a genuine entangled
   density matrix strictly distinct from both the maximally mixed state `(4⁻¹ : ℝ) • 1` and the
   pure Bell state `bellStatePsiPlus`, achieving Bell fidelity `13 / 16 > 1 / 2`, while applying
   bilateral depolarizing `(1 / 2, 2 / 3)` and dephasing `(1 / 2, 1 / 3)` produces a density
   matrix with contracted parameters `(1 / 4, 1 / 6)` and strictly lower Bell fidelity `1 / 3`.
2. Outside the parameter box `[0, 1] × [-1, 1]`, both `bellDiagonalPsiStateReal 1 2`
   (`w = 2 ∉ [-1, 1]`) and `bellDiagonalPsiStateReal 2 1` (`v = 2 ∉ [0, 1]`) are Hermitian
   matrices of trace `1` that fail positive semidefiniteness and hence are not density matrices.
-/
theorem exists_bellDiagonalPsiStateReal_witnesses :
    (let ρ := bellDiagonalPsiStateReal (3 / 4) 1
     let σ := twoQubitDephasingReal (1 / 2) (1 / 3) (twoQubitDepolarizingReal (1 / 2) (2 / 3) ρ)
     ρ.IsDensityMatrix ∧
       ρ ≠ (4⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
       ρ ≠ bellStatePsiPlus ∧
       RCLike.re (bellStatePsiPlus * ρ).trace = 13 / 16 ∧
       1 / 2 < RCLike.re (bellStatePsiPlus * ρ).trace ∧
       σ.IsDensityMatrix ∧
       σ = bellDiagonalPsiStateReal (1 / 4) (1 / 6) ∧
       RCLike.re (bellStatePsiPlus * σ).trace = 1 / 3 ∧
       RCLike.re (bellStatePsiPlus * σ).trace < RCLike.re (bellStatePsiPlus * ρ).trace) ∧
    (let M₁ := bellDiagonalPsiStateReal 1 2
     M₁.IsHermitian ∧ M₁.trace = 1 ∧ ¬M₁.PosSemidef ∧ ¬M₁.IsDensityMatrix) ∧
    (let M₂ := bellDiagonalPsiStateReal 2 1
     M₂.IsHermitian ∧ M₂.trace = 1 ∧ ¬M₂.PosSemidef ∧ ¬M₂.IsDensityMatrix) := by
  let ρ := bellDiagonalPsiStateReal (3 / 4) 1
  let σ := twoQubitDephasingReal (1 / 2) (1 / 3) (twoQubitDepolarizingReal (1 / 2) (2 / 3) ρ)
  have hρ_dm : ρ.IsDensityMatrix :=
    isDensityMatrix_bellDiagonalPsiStateReal (by norm_num) (by norm_num)
  have hρ_ne_mix : ρ ≠ (4⁻¹ : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    intro heq
    have hent := congr_fun₂ heq (0, 1) (1, 0)
    simp [ρ, bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def] at hent
  have hρ_ne_psi : ρ ≠ bellStatePsiPlus := by
    intro heq
    have hent := congr_fun₂ heq (0, 0) (0, 0)
    simp [ρ, bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def] at hent
    norm_num at hent
  have hfid_ρ : RCLike.re (bellStatePsiPlus * ρ).trace = 13 / 16 := by
    rw [re_trace_bellStatePsiPlus_mul_bellDiagonalPsiStateReal]
    norm_num
  have hσ_eq : σ = bellDiagonalPsiStateReal (1 / 4) (1 / 6) := by
    dsimp only [σ, ρ]
    rw [twoQubitDepolarizingReal_apply, twoQubitDephasingReal_apply,
      bellDiagonalPsiStateReal_def, bellDiagonalPsiStateReal_def,
      twoQubitDepolarizing_bellDiagonalPsiState, twoQubitDephasing_bellDiagonalPsiState]
    congr 1 <;> push_cast <;> norm_num
  have hσ_dm : σ.IsDensityMatrix :=
    (hρ_dm.twoQubitDepolarizingReal (by norm_num) (by norm_num)).twoQubitDephasingReal
      (by norm_num) (by norm_num)
  have hfid_σ : RCLike.re (bellStatePsiPlus * σ).trace = 1 / 3 := by
    rw [hσ_eq, re_trace_bellStatePsiPlus_mul_bellDiagonalPsiStateReal]
    norm_num
  let x : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  let M₁ := bellDiagonalPsiStateReal 1 2
  have hM₁_not_psd : ¬M₁.PosSemidef := fun hpsd ↦ by
    have hquad := hpsd.dotProduct_mulVec_nonneg x
    have hval : star x ⬝ᵥ (M₁ *ᵥ x) = (-1 : ℂ) := by
      simp [M₁, bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def, x, dotProduct, mulVec,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    rw [hval] at hquad
    have hre := (Complex.nonneg_iff.mp hquad).1
    norm_num at hre
  have hM₁_herm : M₁.IsHermitian := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [M₁, bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def]
  let M₂ := bellDiagonalPsiStateReal 2 1
  have hM₂_not_psd : ¬M₂.PosSemidef := fun hpsd ↦ by
    have hquad := hpsd.dotProduct_mulVec_nonneg x
    have hval : star x ⬝ᵥ (M₂ *ᵥ x) = (-1 / 2 : ℂ) := by
      simp [M₂, bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def, x, dotProduct, mulVec,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    rw [hval] at hquad
    have hre := (Complex.nonneg_iff.mp hquad).1
    norm_num at hre
  have hM₂_herm : M₂.IsHermitian := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [M₂, bellDiagonalPsiStateReal_def, bellDiagonalPsiState_def]
  refine ⟨⟨hρ_dm, hρ_ne_mix, hρ_ne_psi, hfid_ρ, by linarith, hσ_dm, hσ_eq, hfid_σ, by linarith⟩,
    ⟨hM₁_herm, trace_bellDiagonalPsiStateReal 1 2, hM₁_not_psd, fun hd ↦ hM₁_not_psd hd.posSemidef⟩,
    ⟨hM₂_herm, trace_bellDiagonalPsiStateReal 2 1, hM₂_not_psd, fun hd ↦ hM₂_not_psd hd.posSemidef⟩⟩

end BellStates

end Matrix
