/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.QAOA

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Uniform Superposition State, Mixer Conjugation, and Single-Layer Ising QAOA Expectations

This module develops the uniform superposition initial state $|+\rangle^{\otimes n}$ on
`QubitSpace n`, the Heisenberg conjugation of sitewise Pauli-$Z$ observables by single-qubit
Pauli-$X$ rotations and the multi-qubit QAOA transverse-field mixer unitary, and the exact
closed-form single-site and two-site expectation formulas of Ozaeta, van Dam, and McMahon (2022)
for depth-$1$ Ising QAOA circuits on arbitrary graphs with local magnetic fields. All results live
in `PaperLib.QuantumInformation` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.QuantumInformation.plusState`: uniform superposition state $|+\rangle^{\otimes n}$ on
  `QubitSpace n`.
- `PaperLib.QuantumInformation.pairwiseIsingPotential`: classical undirected pairwise Ising
  energy potential $E_{J,h,c}^{\mathrm{pair}}(x)$.

## Main results

- `PaperLib.QuantumInformation.bornProb_plusState`,
  `PaperLib.QuantumInformation.isNormalizedState_plusState`,
  `PaperLib.QuantumInformation.norm_plusState`,
  `PaperLib.QuantumInformation.pauliXOp_plusState`,
  `PaperLib.QuantumInformation.qaoaMixerHamiltonian_plusState`,
  `PaperLib.QuantumInformation.expectationValue_pauliZOp_plusState`,
  `PaperLib.QuantumInformation.expectationValue_pauliYOp_plusState`,
  `PaperLib.QuantumInformation.expectationValue_pauliZZ_plusState`: uniform Born distribution
  $2^{-n}$, unit normalization, stabilizer and mixer-eigenstate identities, and vanishing Pauli-$Z$,
  Pauli-$Y$, and $Z_i Z_j$ expectations.
- `PaperLib.QuantumInformation.qaoaUnitary_fin_one`,
  `PaperLib.QuantumInformation.qaoaState_fin_one`,
  `PaperLib.QuantumInformation.qaoaEnergy_fin_one`: depth-$1$ reductions to `qaoaLayer`.
- `PaperLib.QuantumInformation.pauliXRotOp_conj_pauliZOp_same`,
  `PaperLib.QuantumInformation.pauliXRotOp_comm_pauliZOp_of_ne`,
  `PaperLib.QuantumInformation.pauliXRotOp_comm_pauliYOp_of_ne`,
  `PaperLib.QuantumInformation.qaoaMixerUnitary_conj_pauliZOp`,
  `PaperLib.QuantumInformation.inner_qaoaMixerUnitary_left`: Heisenberg rotation of $Z_i$ into
  $\cos(2\beta)\,Z_i + \sin(2\beta)\,Y_i$ under $R_{X,i}(\beta)$ and $U_M(\beta)$.
- `PaperLib.QuantumInformation.generalIsingHamiltonianOp_half_eq_diagBasisOp`,
  `PaperLib.QuantumInformation.expectationValue_pauliZOp_qaoaLayer_plusState`,
  `PaperLib.QuantumInformation.expectationValue_pauliZZ_qaoaLayer_plusState`,
  `PaperLib.QuantumInformation.qaoaEnergy_pairwiseIsingPotential_fin_one`: diagonal Ising
  Hamiltonian realization and exact trigonometric formulas for $\langle Z_i \rangle$,
  $\langle Z_i Z_j \rangle$, and the depth-$1$ Ising QAOA energy.

## References

- A. Ozaeta, W. van Dam, and P. L. McMahon, *Expectation values from the single-layer quantum
  approximate optimization algorithm on Ising problems*, Quantum Sci. Technol. **7** (2022),
  045036, doi:10.1088/2058-9565/ac9013.
- E. Farhi, J. Goldstone, and S. Gutmann, *A Quantum Approximate Optimization Algorithm*,
  arXiv:1411.4028 (2014), doi:10.48550/arXiv.1411.4028.
* Moises Ponce, Rebekah Herrman, Phillip C. Lotshaw, Sarah Powers, George Siopsis, et al.,
  *Graph decomposition techniques for solving combinatorial optimization problems with
  variational quantum algorithms*, arXiv:2306.00494 (2023) (source licensed under CC BY 4.0).

## Tags

quantum information, QAOA, Ising model, Pauli operators, transverse-field mixer
-/

public section

open QuantumInformation
open scoped BigOperators InnerProductSpace

namespace PaperLib.QuantumInformation

section PlusStateAndDepthOne

variable {n : ℕ}

/-- The $n$-qubit uniform superposition state $|+\rangle^{\otimes n}$ on `QubitSpace n`, defined as
the canonical square-root state of the uniform distribution $x \mapsto 2^{-n}$. -/
@[expose]
noncomputable def plusState : QubitSpace n :=
  sqrtState (fun _ : Fin n → Bool ↦ ((2 : ℝ) ^ n)⁻¹)

/-- Unfolding formula for `plusState` in terms of `sqrtState`. -/
lemma plusState_def :
    plusState (n := n) = sqrtState (fun _ : Fin n → Bool ↦ ((2 : ℝ) ^ n)⁻¹) := rfl

/-- Coordinate evaluation of `plusState` at any computational-basis bitstring $x$. -/
@[simp, grind =] lemma plusState_apply (x : Fin n → Bool) :
    (plusState (n := n)).ofLp x = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  rw [plusState_def, sqrtState_apply, Real.sqrt_inv]

/-- Every computational-basis outcome $x \in \{0,1\}^n$ has uniform Born probability $2^{-n}$ in
`plusState`. -/
@[grind =] lemma bornProb_plusState (x : Fin n → Bool) :
    bornProb (plusState (n := n)) x = ((2 : ℝ) ^ n)⁻¹ := by
  have hp : ∀ _ : Fin n → Bool, 0 ≤ ((2 : ℝ) ^ n)⁻¹ := fun _ ↦ by positivity
  rw [plusState_def, congr_fun (bornProb_sqrtState hp) x]

/-- The uniform superposition state `plusState` is a normalized quantum state. -/
theorem isNormalizedState_plusState : IsNormalizedState (plusState (n := n)) := by
  rw [plusState_def]
  refine isNormalizedState_sqrtState_of_isProbDist (ProbabilityTheory.isProbDist_iff.mpr ⟨?_, ?_⟩)
  · intro _; positivity
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)

/-- The $\ell^2$ norm of `plusState` equals $1$. -/
@[simp] lemma norm_plusState : ‖plusState (n := n)‖ = 1 := isNormalizedState_plusState.norm_eq_one

/-- Every sitewise Pauli-$X_i$ operator stabilizes `plusState`. -/
@[simp] lemma pauliXOp_plusState (i : Fin n) : pauliXOp i (plusState (n := n)) = plusState := by
  ext x; rw [pauliXOp_apply, plusState_apply, plusState_apply]

/-- `plusState` is an eigenstate of `qaoaMixerHamiltonian` with eigenvalue $n$. -/
theorem qaoaMixerHamiltonian_plusState :
    qaoaMixerHamiltonian (plusState (n := n)) = (n : ℂ) • plusState := by
  rw [qaoaMixerHamiltonian_apply]; simp [Finset.sum_const, Nat.cast_smul_eq_nsmul]

private lemma expectationValue_plusState_eq_zero_of_anticommute (i : Fin n)
    {A : QubitSpace n →ₗ[ℂ] QubitSpace n} (hanti : anticommutatorOp (pauliXOp i) A = 0) :
    expectationValue A plusState = 0 := by
  have hact : pauliXOp i (A plusState) = -A plusState := by
    have h0 : anticommutatorOp (pauliXOp i) A plusState = 0 := by rw [hanti]; rfl
    rw [anticommutatorOp_apply, pauliXOp_plusState] at h0; exact eq_neg_of_add_eq_zero_left h0
  have hinner : ⟪plusState, A plusState⟫_ℂ = -⟪plusState, A plusState⟫_ℂ := by
    calc ⟪plusState, A plusState⟫_ℂ
        = ⟪pauliXOp i plusState, A plusState⟫_ℂ := by rw [pauliXOp_plusState]
      _ = ⟪plusState, pauliXOp i (A plusState)⟫_ℂ := isSymmetric_pauliXOp i plusState (A plusState)
      _ = -⟪plusState, A plusState⟫_ℂ := by rw [hact, inner_neg_right]
  linarith [show expectationValue A plusState = -expectationValue A plusState by
    simpa [expectationValue_apply] using congr_arg Complex.re hinner]

/-- Every sitewise Pauli-$Z_i$ observable has zero expectation in `plusState`. -/
theorem expectationValue_pauliZOp_plusState (i : Fin n) :
    expectationValue (pauliZOp i) (plusState (n := n)) = 0 :=
  expectationValue_plusState_eq_zero_of_anticommute i (anticommutatorOp_pauliXOp_pauliZOp_same i)

/-- Every sitewise Pauli-$Y_i$ observable has zero expectation in `plusState`. -/
theorem expectationValue_pauliYOp_plusState (i : Fin n) :
    expectationValue (pauliYOp i) (plusState (n := n)) = 0 :=
  expectationValue_plusState_eq_zero_of_anticommute i (anticommutatorOp_pauliXOp_pauliYOp_same i)

/-- Every two-site Pauli-$Z_i Z_j$ observable on distinct sites $i \ne j$ has zero expectation in
`plusState`. -/
theorem expectationValue_pauliZZ_plusState {i j : Fin n} (hij : i ≠ j) :
    expectationValue ((pauliZOp i).comp (pauliZOp j)) (plusState (n := n)) = 0 := by
  refine expectationValue_plusState_eq_zero_of_anticommute i ?_
  have hcomm : pauliXOp i ∘ₗ pauliZOp j = pauliZOp j ∘ₗ pauliXOp i :=
    sub_eq_zero.mp (commutatorOp_pauliXOp_pauliZOp_of_ne hij)
  calc anticommutatorOp (pauliXOp i) ((pauliZOp i).comp (pauliZOp j))
      = (pauliXOp i ∘ₗ pauliZOp i) ∘ₗ pauliZOp j + pauliZOp i ∘ₗ (pauliZOp j ∘ₗ pauliXOp i) := by
          simp only [anticommutatorOp_def, LinearMap.comp_assoc]
    _ = anticommutatorOp (pauliXOp i) (pauliZOp i) ∘ₗ pauliZOp j := by
          simp only [← hcomm, anticommutatorOp_def, LinearMap.add_comp, LinearMap.comp_assoc]
    _ = 0 := by rw [anticommutatorOp_pauliXOp_pauliZOp_same, LinearMap.zero_comp]

/-- A depth-$1$ QAOA unitary reduces to a single alternating layer `qaoaLayer`. -/
@[simp] lemma qaoaUnitary_fin_one (f : (Fin n → Bool) → ℝ) (γ β : Fin 1 → ℝ) :
    qaoaUnitary f γ β = qaoaLayer f (γ 0) (β 0) := by
  rw [qaoaUnitary_succ, qaoaUnitary_zero, LinearMap.comp_id]; rfl

/-- A depth-$1$ QAOA output state reduces to applying `qaoaLayer f (γ 0) (β 0)`. -/
@[simp] lemma qaoaState_fin_one (f : (Fin n → Bool) → ℝ) (γ β : Fin 1 → ℝ) (ψ₀ : QubitSpace n) :
    qaoaState f γ β ψ₀ = qaoaLayer f (γ 0) (β 0) ψ₀ := by
  rw [qaoaState_def, qaoaUnitary_fin_one]

/-- A depth-$1$ QAOA expected cost energy reduces to the expectation in `qaoaLayer`. -/
@[simp] lemma qaoaEnergy_fin_one (f : (Fin n → Bool) → ℝ) (γ β : Fin 1 → ℝ) (ψ₀ : QubitSpace n) :
    qaoaEnergy f γ β ψ₀ = expectationValue (diagBasisOp f) (qaoaLayer f (γ 0) (β 0) ψ₀) := by
  rw [qaoaEnergy_def, qaoaState_fin_one]

end PlusStateAndDepthOne

section MixerConjugation

variable {n : ℕ}

/-- **Single-Site Heisenberg Conjugation of Pauli-$Z_i$ by $R_{X,i}(\beta)$**:
$R_{X,i}(-\beta) \circ Z_i \circ R_{X,i}(\beta) = \cos(2\beta)\,Z_i + \sin(2\beta)\,Y_i$. -/
theorem pauliXRotOp_conj_pauliZOp_same (β : ℝ) (i : Fin n) :
    (pauliXRotOp (-β) i).comp ((pauliZOp i).comp (pauliXRotOp β i)) =
      (Real.cos (2 * β) : ℂ) • pauliZOp i + (Real.sin (2 * β) : ℂ) • pauliYOp i := by
  ext ψ x
  simp only [LinearMap.comp_apply, pauliXRotOp_apply, pauliZOp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pauliYOp_apply,
    bitFlip_bitFlip, bitFlip_same, bitSpin_not, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul',
    Real.sin_two_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  linear_combination ((Real.sin β : ℂ) ^ 2 * (bitSpin (x i) : ℂ) * ψ.ofLp x) * Complex.I_sq

/-- On distinct qubit sites $i \ne j$, `pauliXRotOp β i` commutes with `pauliZOp j`. -/
lemma pauliXRotOp_comm_pauliZOp_of_ne (β : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (pauliXRotOp β i).comp (pauliZOp j) = (pauliZOp j).comp (pauliXRotOp β i) := by
  ext ψ x
  simp only [LinearMap.comp_apply, pauliXRotOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]
  ring

/-- On distinct qubit sites $i \ne j$, `pauliXRotOp β i` commutes with `pauliYOp j`. -/
lemma pauliXRotOp_comm_pauliYOp_of_ne (β : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (pauliXRotOp β i).comp (pauliYOp j) = (pauliYOp j).comp (pauliXRotOp β i) := by
  ext ψ x
  simp only [LinearMap.comp_apply, pauliXRotOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm,
    bitFlip_comm i j x]
  ring

private noncomputable def mixerFold (β : ℝ) (l : List (Fin n)) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (l.map (fun j ↦ pauliXRotOp β j)).foldr LinearMap.comp LinearMap.id

private lemma mixerFold_nil (β : ℝ) : mixerFold (n := n) β [] = LinearMap.id := rfl

private lemma mixerFold_cons (β : ℝ) (k : Fin n) (l : List (Fin n)) :
    mixerFold β (k :: l) = (pauliXRotOp β k).comp (mixerFold β l) := rfl

private lemma mixerFold_comm_pauliXRotOp (β₁ β₂ : ℝ) (l : List (Fin n)) (j : Fin n) :
    (mixerFold β₁ l).comp (pauliXRotOp β₂ j) = (pauliXRotOp β₂ j).comp (mixerFold β₁ l) := by
  induction l with
  | nil => simp [mixerFold_nil]
  | cons k l ih =>
    rw [mixerFold_cons, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, pauliXRotOp_comm,
      LinearMap.comp_assoc]

private lemma mixerFold_neg_comp_self (β : ℝ) (l : List (Fin n)) :
    (mixerFold (-β) l).comp (mixerFold β l) = LinearMap.id := by
  induction l with
  | nil => simp [mixerFold_nil]
  | cons k l ih =>
    rw [mixerFold_cons, mixerFold_cons]
    calc (pauliXRotOp (-β) k ∘ₗ mixerFold (-β) l) ∘ₗ (pauliXRotOp β k ∘ₗ mixerFold β l)
        = pauliXRotOp (-β) k ∘ₗ (mixerFold (-β) l ∘ₗ pauliXRotOp β k) ∘ₗ mixerFold β l := by
            simp only [LinearMap.comp_assoc]
      _ = (pauliXRotOp (-β) k ∘ₗ pauliXRotOp β k) ∘ₗ (mixerFold (-β) l ∘ₗ mixerFold β l) := by
            rw [mixerFold_comm_pauliXRotOp]; simp only [LinearMap.comp_assoc]
      _ = LinearMap.id := by rw [pauliXRotOp_neg_comp_self, ih, LinearMap.id_comp]

private lemma mixerFold_comm_pauliZOp_of_notMem (β : ℝ) {l : List (Fin n)} {i : Fin n}
    (hi : i ∉ l) : (mixerFold β l).comp (pauliZOp i) = (pauliZOp i).comp (mixerFold β l) := by
  induction l with
  | nil => simp [mixerFold_nil]
  | cons k l ih =>
    have hik : i ≠ k := fun h ↦ hi (List.mem_cons.mpr (Or.inl h))
    have hil : i ∉ l := fun h ↦ hi (List.mem_cons.mpr (Or.inr h))
    rw [mixerFold_cons, LinearMap.comp_assoc, ih hil, ← LinearMap.comp_assoc,
      pauliXRotOp_comm_pauliZOp_of_ne β (Ne.symm hik), LinearMap.comp_assoc]

private lemma mixerFold_conj_pauliZOp (β : ℝ) {l : List (Fin n)} (hl : l.Nodup) {i : Fin n}
    (hi : i ∈ l) :
    (mixerFold (-β) l).comp ((pauliZOp i).comp (mixerFold β l)) =
      (Real.cos (2 * β) : ℂ) • pauliZOp i + (Real.sin (2 * β) : ℂ) • pauliYOp i := by
  induction l with
  | nil => cases hi
  | cons k l ih =>
    obtain ⟨hkl, hnodup⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with rfl | hil
    · rw [mixerFold_cons, mixerFold_cons]
      calc (pauliXRotOp (-β) i ∘ₗ mixerFold (-β) l) ∘ₗ
              (pauliZOp i ∘ₗ (pauliXRotOp β i ∘ₗ mixerFold β l))
          = pauliXRotOp (-β) i ∘ₗ (mixerFold (-β) l ∘ₗ pauliZOp i) ∘ₗ
              pauliXRotOp β i ∘ₗ mixerFold β l := by simp only [LinearMap.comp_assoc]
        _ = pauliXRotOp (-β) i ∘ₗ pauliZOp i ∘ₗ (mixerFold (-β) l ∘ₗ pauliXRotOp β i) ∘ₗ
              mixerFold β l := by
              rw [mixerFold_comm_pauliZOp_of_notMem (-β) hkl]; simp only [LinearMap.comp_assoc]
        _ = pauliXRotOp (-β) i ∘ₗ pauliZOp i ∘ₗ pauliXRotOp β i ∘ₗ
              (mixerFold (-β) l ∘ₗ mixerFold β l) := by
              rw [mixerFold_comm_pauliXRotOp]; simp only [LinearMap.comp_assoc]
        _ = (Real.cos (2 * β) : ℂ) • pauliZOp i + (Real.sin (2 * β) : ℂ) • pauliYOp i := by
              rw [mixerFold_neg_comp_self, LinearMap.comp_id, pauliXRotOp_conj_pauliZOp_same]
    · have hki : k ≠ i := fun h ↦ hkl (h ▸ hil)
      rw [mixerFold_cons, mixerFold_cons]
      calc (pauliXRotOp (-β) k ∘ₗ mixerFold (-β) l) ∘ₗ
              (pauliZOp i ∘ₗ (pauliXRotOp β k ∘ₗ mixerFold β l))
          = pauliXRotOp (-β) k ∘ₗ mixerFold (-β) l ∘ₗ
              (pauliZOp i ∘ₗ pauliXRotOp β k) ∘ₗ mixerFold β l := by
              simp only [LinearMap.comp_assoc]
        _ = pauliXRotOp (-β) k ∘ₗ (mixerFold (-β) l ∘ₗ pauliXRotOp β k) ∘ₗ
              pauliZOp i ∘ₗ mixerFold β l := by
              rw [← pauliXRotOp_comm_pauliZOp_of_ne β hki]; simp only [LinearMap.comp_assoc]
        _ = (pauliXRotOp (-β) k ∘ₗ pauliXRotOp β k) ∘ₗ
              (mixerFold (-β) l ∘ₗ (pauliZOp i ∘ₗ mixerFold β l)) := by
              rw [mixerFold_comm_pauliXRotOp]; simp only [LinearMap.comp_assoc]
        _ = (Real.cos (2 * β) : ℂ) • pauliZOp i + (Real.sin (2 * β) : ℂ) • pauliYOp i := by
              rw [pauliXRotOp_neg_comp_self, LinearMap.id_comp, ih hnodup hil]

/-- **Heisenberg Conjugation of Pauli-$Z_i$ by the Multi-Qubit QAOA Mixer Unitary**:
$U_M(-\beta) \circ Z_i \circ U_M(\beta) = \cos(2\beta)\,Z_i + \sin(2\beta)\,Y_i$. -/
theorem qaoaMixerUnitary_conj_pauliZOp (β : ℝ) (i : Fin n) :
    (qaoaMixerUnitary (-β)).comp ((pauliZOp i).comp (qaoaMixerUnitary β)) =
      (Real.cos (2 * β) : ℂ) • pauliZOp i + (Real.sin (2 * β) : ℂ) • pauliYOp i := by
  rw [qaoaMixerUnitary_def, qaoaMixerUnitary_def]
  exact mixerFold_conj_pauliZOp β (List.nodup_finRange n) (List.mem_finRange i)

/-- Adjoint identity for `qaoaMixerUnitary`:
$\langle U_M(\beta)\psi, \varphi \rangle_{\mathbb{C}} =
\langle \psi, U_M(-\beta)\varphi \rangle_{\mathbb{C}}$. -/
lemma inner_qaoaMixerUnitary_left (β : ℝ) (ψ φ : QubitSpace n) :
    ⟪qaoaMixerUnitary β ψ, φ⟫_ℂ = ⟪ψ, qaoaMixerUnitary (-β) φ⟫_ℂ := by
  calc ⟪qaoaMixerUnitary β ψ, φ⟫_ℂ
      = ⟪qaoaMixerUnitary (-β) (qaoaMixerUnitary β ψ), qaoaMixerUnitary (-β) φ⟫_ℂ :=
        (inner_qaoaMixerUnitary (-β) _ _).symm
    _ = ⟪ψ, qaoaMixerUnitary (-β) φ⟫_ℂ := by
        rw [← LinearMap.comp_apply, ← qaoaMixerUnitary_add, neg_add_cancel,
          qaoaMixerUnitary_zero, LinearMap.id_apply]

end MixerConjugation

section PairwiseIsingExpectation

variable {n : ℕ}

/-- The classical undirected pairwise Ising potential
$E_{J,h,c}^{\mathrm{pair}}(x) = \frac{1}{2} \sum_{i,j} J_{ij} s(x_i) s(x_j) +
\sum_i h_i s(x_i) + c$ on $n$-bit strings. -/
@[expose]
noncomputable def pairwiseIsingPotential (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (c : ℝ)
    (x : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, J i j * (bitSpin (x i) * bitSpin (x j))) +
    (∑ i : Fin n, h i * bitSpin (x i)) + c

/-- Pointwise evaluation of `pairwiseIsingPotential J h c` at a bitstring $x$. -/
lemma pairwiseIsingPotential_apply (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (c : ℝ) (x : Fin n → Bool) :
    pairwiseIsingPotential J h c x =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, J i j * (bitSpin (x i) * bitSpin (x j))) +
        (∑ i : Fin n, h i * bitSpin (x i)) + c := rfl

/-- Operator realization of `diagBasisOp (pairwiseIsingPotential J h c)` as
`generalIsingHamiltonianOp ((1 / 2 : ℝ) • J) h c`. -/
lemma generalIsingHamiltonianOp_half_eq_diagBasisOp (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (c : ℝ) :
    generalIsingHamiltonianOp ((1 / 2 : ℝ) • J) h c =
      diagBasisOp (pairwiseIsingPotential J h c) := by
  rw [generalIsingHamiltonianOp_eq_diagBasisOp]; congr 1; ext x
  rw [pairwiseIsingPotential_apply, Finset.mul_sum]; congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply, mul_assoc]

private lemma bitSpin_mul_sin_bitSpin_mul (b : Bool) (u : ℝ) :
    bitSpin b * Real.sin (bitSpin b * u) = Real.sin u := by cases b <;> simp

private lemma cos_bitSpin_mul (b : Bool) (u : ℝ) :
    Real.cos (bitSpin b * u) = Real.cos u := by cases b <;> simp

private lemma avg_cos_linear_bitSpin (s : Finset (Fin n)) (w : Fin n → ℝ) (α : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → Bool, Real.cos (α + ∑ k ∈ s, w k * bitSpin (x k))) =
      Real.cos α * ∏ k ∈ s, Real.cos (w k) := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    simp only [Finset.sum_empty, add_zero, Finset.prod_empty, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  | @insert a s ha ih =>
    let θ : (Fin n → Bool) → ℝ := fun x ↦ α + ∑ k ∈ s, w k * bitSpin (x k)
    have hθ : ∀ x, θ (bitFlip a x) = θ x := fun x ↦ by
      simp only [θ, add_right_inj]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [bitFlip_ne x (ne_of_mem_of_not_mem hk ha)]
    have hflip : (∑ x : Fin n → Bool, Real.cos (θ x + w a * bitSpin (x a))) =
        ∑ x : Fin n → Bool, Real.cos (θ x - w a * bitSpin (x a)) := by
      refine Finset.sum_equiv (bitFlipEquiv a) (fun _ ↦ by simp) fun x _ ↦ ?_
      simp only [bitFlipEquiv_apply, hθ x, bitFlip_same, bitSpin_not, mul_neg, neg_neg,
        sub_eq_add_neg]
    have hsum : (∑ x : Fin n → Bool, Real.cos (α + ∑ k ∈ insert a s, w k * bitSpin (x k))) =
        Real.cos (w a) * ∑ x : Fin n → Bool, Real.cos (θ x) := by
      have hrew : (∑ x : Fin n → Bool, Real.cos (α + ∑ k ∈ insert a s, w k * bitSpin (x k))) =
          ∑ x : Fin n → Bool, Real.cos (θ x + w a * bitSpin (x a)) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_insert ha]; congr 1; simp only [θ]; ring
      rw [hrew]
      have hdouble : (2 : ℝ) * (∑ x : Fin n → Bool, Real.cos (θ x + w a * bitSpin (x a))) =
          (2 : ℝ) * (Real.cos (w a) * ∑ x : Fin n → Bool, Real.cos (θ x)) := by
        calc (2 : ℝ) * (∑ x : Fin n → Bool, Real.cos (θ x + w a * bitSpin (x a)))
            = (∑ x : Fin n → Bool, Real.cos (θ x + w a * bitSpin (x a))) +
                (∑ x : Fin n → Bool, Real.cos (θ x - w a * bitSpin (x a))) := by
                rw [← hflip, two_mul]
          _ = ∑ x : Fin n → Bool,
                (Real.cos (θ x + w a * bitSpin (x a)) +
                  Real.cos (θ x - w a * bitSpin (x a))) := (Finset.sum_add_distrib).symm
          _ = ∑ x : Fin n → Bool, (2 * Real.cos (w a)) * Real.cos (θ x) :=
                Finset.sum_congr rfl fun x _ ↦ by
                  have hca : Real.cos (w a * bitSpin (x a)) = Real.cos (w a) := by
                    rw [mul_comm, cos_bitSpin_mul]
                  rw [Real.cos_add, Real.cos_sub, hca]; ring
          _ = (2 : ℝ) * (Real.cos (w a) * ∑ x : Fin n → Bool, Real.cos (θ x)) := by
                rw [← Finset.mul_sum, mul_assoc]
      linarith
    rw [hsum, ← mul_assoc, mul_comm (((2 : ℝ) ^ n)⁻¹) (Real.cos (w a)), mul_assoc, ih α,
      Finset.prod_insert ha]
    ring

private lemma avg_sin_linear_bitSpin (s : Finset (Fin n)) (w : Fin n → ℝ) (α : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → Bool, Real.sin (α + ∑ k ∈ s, w k * bitSpin (x k))) =
      Real.sin α * ∏ k ∈ s, Real.cos (w k) := by
  have hsin : ∀ θ : ℝ, Real.sin θ = Real.cos (θ - Real.pi / 2) := fun θ ↦ by
    rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  have hsum : (∑ x : Fin n → Bool, Real.sin (α + ∑ k ∈ s, w k * bitSpin (x k))) =
      ∑ x : Fin n → Bool, Real.cos ((α - Real.pi / 2) + ∑ k ∈ s, w k * bitSpin (x k)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hsin]; congr 1; ring
  rw [hsum, avg_cos_linear_bitSpin, ← hsin]

private lemma sum_bitSpin_mul_eq_zero_of_bitFlip_inv (j : Fin n) {g : (Fin n → Bool) → ℝ}
    (hg : ∀ x, g (bitFlip j x) = g x) :
    (∑ x : Fin n → Bool, bitSpin (x j) * g x) = 0 := by
  have hneg : (∑ x : Fin n → Bool, bitSpin (x j) * g x) =
      -(∑ x : Fin n → Bool, bitSpin (x j) * g x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_equiv (bitFlipEquiv j) (fun _ ↦ by simp) fun x _ ↦ ?_
    simp only [bitFlipEquiv_apply, bitFlip_same, bitSpin_not, hg x, neg_mul, neg_neg]
  linarith

private lemma pairwiseIsingPotential_sub_bitFlip {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ k, J k k = 0) (h : Fin n → ℝ) (c : ℝ) (i : Fin n) (x : Fin n → Bool) :
    pairwiseIsingPotential J h c x - pairwiseIsingPotential J h c (bitFlip i x) =
      2 * bitSpin (x i) * (h i + ∑ k ∈ Finset.univ.erase i, J i k * bitSpin (x k)) := by
  rw [pairwiseIsingPotential_apply, pairwiseIsingPotential_apply]
  have hlin : (∑ k : Fin n, h k * bitSpin (x k)) - (∑ k : Fin n, h k * bitSpin (bitFlip i x k)) =
      2 * bitSpin (x i) * h i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [bitFlip_same, bitSpin_not]; ring
    · intro k _ hki; rw [bitFlip_ne x hki, sub_self]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let d : Fin n → Fin n → ℝ := fun a b ↦
    J a b * (bitSpin (x a) * bitSpin (x b) - bitSpin (bitFlip i x a) * bitSpin (bitFlip i x b))
  have hquad_sub :
      (∑ a : Fin n, ∑ b : Fin n, J a b * (bitSpin (x a) * bitSpin (x b))) -
          (∑ a : Fin n, ∑ b : Fin n, J a b * (bitSpin (bitFlip i x a) * bitSpin (bitFlip i x b))) =
        ∑ a : Fin n, ∑ b : Fin n, d a b := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ (mul_sub _ _ _).symm
  have hrow_i : (∑ b : Fin n, d i b) =
      ∑ k ∈ Finset.univ.erase i, 2 * bitSpin (x i) * (J i k * bitSpin (x k)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdii : d i i = 0 := by simp [d, hdiag i]
    rw [hdii, zero_add]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [d, bitFlip_same, bitFlip_ne x (Finset.ne_of_mem_erase hk), bitSpin_not]; ring
  have hrows_other : (∑ a ∈ Finset.univ.erase i, ∑ b : Fin n, d a b) =
      ∑ k ∈ Finset.univ.erase i, 2 * bitSpin (x i) * (J i k * bitSpin (x k)) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hai : a ≠ i := Finset.ne_of_mem_erase ha
    rw [Finset.sum_eq_single i]
    · simp only [d, bitFlip_ne x hai, bitFlip_same, bitSpin_not, hJ.apply i a]; ring
    · intro b _ hbi; simp only [d, bitFlip_ne x hai, bitFlip_ne x hbi, sub_self, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hquad : (∑ a : Fin n, ∑ b : Fin n, d a b) =
      4 * bitSpin (x i) * ∑ k ∈ Finset.univ.erase i, J i k * bitSpin (x k) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hrow_i, hrows_other,
      ← Finset.mul_sum]
    linarith
  linarith

private lemma pairwiseIsingPotential_sub_bitFlip_bitFlip {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ k, J k k = 0) (h : Fin n → ℝ) (c : ℝ) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → Bool) :
    pairwiseIsingPotential J h c x - pairwiseIsingPotential J h c (bitFlip j (bitFlip i x)) =
      2 * bitSpin (x i) * (h i + ∑ k ∈ (Finset.univ.erase i).erase j, J i k * bitSpin (x k)) +
        2 * bitSpin (x j) * (h j + ∑ k ∈ (Finset.univ.erase i).erase j, J j k * bitSpin (x k)) := by
  have h1 := pairwiseIsingPotential_sub_bitFlip hJ hdiag h c i x
  have h2 := pairwiseIsingPotential_sub_bitFlip hJ hdiag h c j (bitFlip i x)
  rw [← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at h1
  rw [← Finset.add_sum_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)] at h2
  have hsum2 : (∑ k ∈ (Finset.univ.erase j).erase i, J j k * bitSpin (bitFlip i x k)) =
      ∑ k ∈ (Finset.univ.erase i).erase j, J j k * bitSpin (x k) := by
    rw [Finset.erase_right_comm]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [bitFlip_ne x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]
  have hji : J j i = J i j := hJ.apply i j
  rw [bitFlip_ne x hij.symm, bitFlip_same, bitSpin_not, hji, hsum2] at h2
  linear_combination h1 + h2

private lemma phase_mul_conj (γ a b : ℝ) :
    Complex.exp (-Complex.I * (γ : ℂ) * (b : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ) * (a : ℂ))) =
      (Real.cos (γ * (a - b)) : ℂ) + (Real.sin (γ * (a - b)) : ℂ) * Complex.I := by
  set θ : ℝ := γ * (a - b)
  have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ) * (a : ℂ))) =
      Complex.exp (Complex.I * (γ : ℂ) * (a : ℂ)) := by rw [← Complex.exp_conj]; simp [map_mul]
  have hexp : Complex.exp (-Complex.I * (γ : ℂ) * (b : ℂ)) *
      starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ) * (a : ℂ))) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hconj, ← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma norm_mul_conj_plusState (x y : Fin n → Bool) :
    (plusState (n := n)).ofLp y * starRingEnd ℂ ((plusState (n := n)).ofLp x) =
      Complex.ofReal (((2 : ℝ) ^ n)⁻¹) := by
  have hxy : (plusState (n := n)).ofLp y = (plusState (n := n)).ofLp x := by
    rw [plusState_apply, plusState_apply]
  rw [hxy, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← bornProb_apply, bornProb_plusState]

private lemma expectationValue_diagBasisOp_diagPhaseUnitary (γ : ℝ) (f g : (Fin n → Bool) → ℝ)
    (ψ : QubitSpace n) :
    expectationValue (diagBasisOp g) (diagPhaseUnitary γ f ψ) =
      expectationValue (diagBasisOp g) ψ := by
  rw [expectationValue_diagBasisOp_eq_sum, expectationValue_diagBasisOp_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [bornProb_diagPhaseUnitary]

private lemma expectationValue_weightedShift_diagPhaseUnitary_plusState
    {T : QubitSpace n →ₗ[ℂ] QubitSpace n} (c : (Fin n → Bool) → ℂ)
    (τ : (Fin n → Bool) → (Fin n → Bool))
    (hT : ∀ ψ x, (T ψ).ofLp x = c x * ψ.ofLp (τ x)) (γ : ℝ) (f : (Fin n → Bool) → ℝ) :
    expectationValue T (diagPhaseUnitary γ f plusState) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
        (c x * ((Real.cos (γ * (f x - f (τ x))) : ℂ) +
          (Real.sin (γ * (f x - f (τ x))) : ℂ) * Complex.I)).re := by
  rw [expectationValue_apply, PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.inner_apply, hT, diagPhaseUnitary_apply, diagPhaseUnitary_apply]
  have hterm :
      c x * (Complex.exp (-Complex.I * ↑γ * ↑(f (τ x))) * plusState.ofLp (τ x)) *
          starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f x)) * plusState.ofLp x) =
        Complex.ofReal (((2 : ℝ) ^ n)⁻¹) *
          (c x * (Complex.exp (-Complex.I * ↑γ * ↑(f (τ x))) *
            starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f x))))) := by
    rw [map_mul]
    linear_combination
      (c x * Complex.exp (-Complex.I * ↑γ * ↑(f (τ x))) *
        starRingEnd ℂ (Complex.exp (-Complex.I * ↑γ * ↑(f x)))) * norm_mul_conj_plusState x (τ x)
  rw [hterm, Complex.re_ofReal_mul, phase_mul_conj]

private lemma re_neg_I_mul_ofReal_mul_cis (r θ : ℝ) :
    ((-Complex.I * (r : ℂ)) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).re =
      r * Real.sin θ := by
  have halg : (-Complex.I * (r : ℂ)) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
      ((r * Real.sin θ : ℝ) : ℂ) - ((r * Real.cos θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination -(r : ℂ) * (Real.sin θ : ℂ) * Complex.I_sq
  rw [halg, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, sub_zero]

private lemma two_mul_gamma_sum (s : Finset (Fin n)) (γ : ℝ) (c : Fin n → ℝ) (x : Fin n → Bool) :
    (2 * γ) * (∑ k ∈ s, c k * bitSpin (x k)) = ∑ k ∈ s, (2 * γ * c k) * bitSpin (x k) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Single-Site Single-Layer Ising QAOA Expectation Formula** (Ozaeta, van Dam, and McMahon,
2022): for any symmetric zero-diagonal coupling matrix $J$, local fields $h$, offset $c$, and
angles $(\gamma, \beta)$,
$\langle Z_i \rangle_{L_f(\gamma, \beta)|+\rangle^{\otimes n}} =
\sin(2\beta)\,\sin(2\gamma h_i) \prod_{k \ne i} \cos(2\gamma J_{ik})$. -/
theorem expectationValue_pauliZOp_qaoaLayer_plusState {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ k, J k k = 0) (h : Fin n → ℝ) (c γ β : ℝ) (i : Fin n) :
    expectationValue (pauliZOp i) (qaoaLayer (pairwiseIsingPotential J h c) γ β plusState) =
      Real.sin (2 * β) * Real.sin (2 * γ * h i) *
        ∏ k ∈ Finset.univ.erase i, Real.cos (2 * γ * J i k) := by
  set f := pairwiseIsingPotential J h c
  set Φ := diagPhaseUnitary γ f (plusState (n := n))
  -- Step 1: Conjugate `pauliZOp i` by `qaoaMixerUnitary β` into `Z_i` and `Y_i` terms.
  have hconj : expectationValue (pauliZOp i) (qaoaLayer f γ β plusState) =
      expectationValue
        ((qaoaMixerUnitary (-β)).comp ((pauliZOp i).comp (qaoaMixerUnitary β))) Φ := by
    rw [qaoaLayer_apply, expectationValue_apply, inner_qaoaMixerUnitary_left]; rfl
  -- Step 2: `Z_i` expectation vanishes because `diagPhaseUnitary` preserves Born probabilities.
  have hZ : expectationValue (pauliZOp i) Φ = 0 := by
    rw [pauliZOp_eq_diagBasisOp, expectationValue_diagBasisOp_diagPhaseUnitary,
      ← pauliZOp_eq_diagBasisOp, expectationValue_pauliZOp_plusState]
  -- Step 3: Evaluate `<Y_i>_Φ` via bit-flip energy differences and the uniform sine average.
  have hY : expectationValue (pauliYOp i) Φ =
      Real.sin (2 * γ * h i) * ∏ k ∈ Finset.univ.erase i, Real.cos (2 * γ * J i k) := by
    rw [expectationValue_weightedShift_diagPhaseUnitary_plusState
      (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ)) (bitFlip i) (fun ψ x ↦ pauliYOp_apply i ψ x)]
    have hsimp : (∑ x : Fin n → Bool,
          ((-Complex.I * (bitSpin (x i) : ℂ)) *
            ((Real.cos (γ * (f x - f (bitFlip i x))) : ℂ) +
              (Real.sin (γ * (f x - f (bitFlip i x))) : ℂ) * Complex.I)).re) =
        ∑ x : Fin n → Bool,
          Real.sin (2 * γ * h i + ∑ k ∈ Finset.univ.erase i, (2 * γ * J i k) * bitSpin (x k)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [re_neg_I_mul_ofReal_mul_cis, pairwiseIsingPotential_sub_bitFlip hJ hdiag h c i x]
      have harg :
          γ * (2 * bitSpin (x i) * (h i + ∑ k ∈ Finset.univ.erase i, J i k * bitSpin (x k))) =
            bitSpin (x i) *
              (2 * γ * h i + ∑ k ∈ Finset.univ.erase i, (2 * γ * J i k) * bitSpin (x k)) := by
        linear_combination bitSpin (x i) * two_mul_gamma_sum (Finset.univ.erase i) γ (J i) x
      rw [harg, bitSpin_mul_sin_bitSpin_mul]
    rw [hsimp, avg_sin_linear_bitSpin]
  rw [hconj, qaoaMixerUnitary_conj_pauliZOp, expectationValue_add, expectationValue_real_smul,
    expectationValue_real_smul, hZ, hY]
  ring

private lemma expectationValue_pauliYZ_diagPhaseUnitary_plusState {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ k, J k k = 0) (h : Fin n → ℝ) (c γ : ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    expectationValue ((pauliYOp i).comp (pauliZOp j))
        (diagPhaseUnitary γ (pairwiseIsingPotential J h c) plusState) =
      Real.sin (2 * γ * J i j) * Real.cos (2 * γ * h i) *
        ∏ k ∈ (Finset.univ.erase i).erase j, Real.cos (2 * γ * J i k) := by
  set f := pairwiseIsingPotential J h c
  set s := (Finset.univ.erase i).erase j
  rw [expectationValue_weightedShift_diagPhaseUnitary_plusState
    (fun x ↦ -Complex.I * ((bitSpin (x j) * bitSpin (x i) : ℝ) : ℂ)) (bitFlip i)
    (fun ψ x ↦ by
      rw [LinearMap.comp_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]
      push_cast; ring)]
  let A : (Fin n → Bool) → ℝ := fun x ↦ 2 * γ * h i + ∑ k ∈ s, (2 * γ * J i k) * bitSpin (x k)
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have htrig : ∀ x : Fin n → Bool,
      ((-Complex.I * ((bitSpin (x j) * bitSpin (x i) : ℝ) : ℂ)) *
          ((Real.cos (γ * (f x - f (bitFlip i x))) : ℂ) +
            (Real.sin (γ * (f x - f (bitFlip i x))) : ℂ) * Complex.I)).re =
        Real.sin (2 * γ * J i j) * Real.cos (A x) +
          bitSpin (x j) * (Real.cos (2 * γ * J i j) * Real.sin (A x)) := fun x ↦ by
    rw [re_neg_I_mul_ofReal_mul_cis, mul_assoc]
    have hdiff := pairwiseIsingPotential_sub_bitFlip hJ hdiag h c i x
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem] at hdiff
    have harg : γ * (f x - f (bitFlip i x)) =
        bitSpin (x i) * ((2 * γ * J i j) * bitSpin (x j) + A x) := by
      simp only [A]
      linear_combination γ * hdiff + bitSpin (x i) * two_mul_gamma_sum s γ (J i) x
    rw [harg, bitSpin_mul_sin_bitSpin_mul, Real.sin_add]
    have hsin_j : bitSpin (x j) * Real.sin ((2 * γ * J i j) * bitSpin (x j)) =
        Real.sin (2 * γ * J i j) := by rw [mul_comm (2 * γ * J i j), bitSpin_mul_sin_bitSpin_mul]
    have hcos_j : Real.cos ((2 * γ * J i j) * bitSpin (x j)) = Real.cos (2 * γ * J i j) := by
      rw [mul_comm, cos_bitSpin_mul]
    rw [hcos_j]; linear_combination Real.cos (A x) * hsin_j
  have hodd : (∑ x : Fin n → Bool, bitSpin (x j) * (Real.cos (2 * γ * J i j) * Real.sin (A x))) =
      0 := sum_bitSpin_mul_eq_zero_of_bitFlip_inv j fun x ↦ by
    congr 2; simp only [A, add_right_inj]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [bitFlip_ne x (Finset.ne_of_mem_erase hk)]
  simp_rw [htrig]
  rw [Finset.sum_add_distrib, hodd, add_zero, ← Finset.mul_sum, ← mul_assoc,
    mul_comm (((2 : ℝ) ^ n)⁻¹), mul_assoc]
  simp only [A]; rw [avg_cos_linear_bitSpin s (fun k ↦ 2 * γ * J i k) (2 * γ * h i)]; ring

private lemma expectationValue_pauliYY_diagPhaseUnitary_plusState {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ k, J k k = 0) (h : Fin n → ℝ) (c γ : ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    expectationValue ((pauliYOp i).comp (pauliYOp j))
        (diagPhaseUnitary γ (pairwiseIsingPotential J h c) plusState) =
      -(1 / 2 : ℝ) *
        (Real.cos (2 * γ * (h i + h j)) *
            (∏ k ∈ (Finset.univ.erase i).erase j, Real.cos (2 * γ * (J i k + J j k))) -
          Real.cos (2 * γ * (h i - h j)) *
            (∏ k ∈ (Finset.univ.erase i).erase j, Real.cos (2 * γ * (J i k - J j k)))) := by
  set f := pairwiseIsingPotential J h c
  set s := (Finset.univ.erase i).erase j
  -- Step 1: Express `<Y_i Y_j>_Φ` as a uniform average of double-flip phase cosines.
  rw [expectationValue_weightedShift_diagPhaseUnitary_plusState
    (fun x ↦ Complex.ofReal (-(bitSpin (x i) * bitSpin (x j)))) (fun x ↦ bitFlip j (bitFlip i x))
    (fun ψ x ↦ by
      rw [LinearMap.comp_apply, pauliYOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm]
      push_cast; linear_combination
        (bitSpin (x i) : ℂ) * (bitSpin (x j) : ℂ) * ψ.ofLp (bitFlip j (bitFlip i x)) *
          Complex.I_sq)]
  -- Step 2: Decompose the summand into an odd spin-flip term and `cos (U ± V)` terms.
  let U : (Fin n → Bool) → ℝ := fun x ↦ 2 * γ * h i + ∑ k ∈ s, (2 * γ * J i k) * bitSpin (x k)
  let V : (Fin n → Bool) → ℝ := fun x ↦ 2 * γ * h j + ∑ k ∈ s, (2 * γ * J j k) * bitSpin (x k)
  have htrig : ∀ x : Fin n → Bool,
      (Complex.ofReal (-(bitSpin (x i) * bitSpin (x j))) *
          ((Real.cos (γ * (f x - f (bitFlip j (bitFlip i x)))) : ℂ) +
            (Real.sin (γ * (f x - f (bitFlip j (bitFlip i x)))) : ℂ) * Complex.I)).re =
        -(bitSpin (x i) * (bitSpin (x j) * Real.cos (U x) * Real.cos (V x))) -
          (1 / 2 : ℝ) * (Real.cos (U x + V x) - Real.cos (U x - V x)) := fun x ↦ by
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hdiff := pairwiseIsingPotential_sub_bitFlip_bitFlip hJ hdiag h c hij x
    have harg : γ * (f x - f (bitFlip j (bitFlip i x))) =
        bitSpin (x i) * U x + bitSpin (x j) * V x := by
      simp only [U, V]
      linear_combination γ * hdiff + bitSpin (x i) * two_mul_gamma_sum s γ (J i) x +
        bitSpin (x j) * two_mul_gamma_sum s γ (J j) x
    rw [harg, Real.cos_add (bitSpin (x i) * U x) (bitSpin (x j) * V x),
      Real.cos_add (U x) (V x), Real.cos_sub (U x) (V x), cos_bitSpin_mul, cos_bitSpin_mul]
    have hsi := bitSpin_mul_sin_bitSpin_mul (x i) (U x)
    have hsj := bitSpin_mul_sin_bitSpin_mul (x j) (V x)
    linear_combination
      (bitSpin (x j) * Real.sin (bitSpin (x j) * V x)) * hsi + Real.sin (U x) * hsj
  -- Step 3: Annihilate the odd term under `bitFlip i` and average `cos (U ± V)`.
  have hodd :
      (∑ x : Fin n → Bool,
          bitSpin (x i) * (bitSpin (x j) * Real.cos (U x) * Real.cos (V x))) = 0 :=
    sum_bitSpin_mul_eq_zero_of_bitFlip_inv i fun x ↦ by
      have hU : U (bitFlip i x) = U x := by
        simp only [U, add_right_inj]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [bitFlip_ne x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]
      have hV : V (bitFlip i x) = V x := by
        simp only [V, add_right_inj]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [bitFlip_ne x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]
      rw [bitFlip_ne x hij.symm, hU, hV]
  have hUV_add : ∀ x : Fin n → Bool,
      U x + V x = 2 * γ * (h i + h j) + ∑ k ∈ s, (2 * γ * (J i k + J j k)) * bitSpin (x k) :=
    fun x ↦ by
      have h1 : (∑ k ∈ s, (2 * γ * J i k) * bitSpin (x k)) +
          (∑ k ∈ s, (2 * γ * J j k) * bitSpin (x k)) =
            ∑ k ∈ s, (2 * γ * (J i k + J j k)) * bitSpin (x k) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp only [U, V]; linear_combination h1
  have hUV_sub : ∀ x : Fin n → Bool,
      U x - V x = 2 * γ * (h i - h j) + ∑ k ∈ s, (2 * γ * (J i k - J j k)) * bitSpin (x k) :=
    fun x ↦ by
      have h1 : (∑ k ∈ s, (2 * γ * J i k) * bitSpin (x k)) -
          (∑ k ∈ s, (2 * γ * J j k) * bitSpin (x k)) =
            ∑ k ∈ s, (2 * γ * (J i k - J j k)) * bitSpin (x k) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp only [U, V]; linear_combination h1
  simp_rw [htrig]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hodd, neg_zero, zero_sub, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  have hplus : ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → Bool, Real.cos (U x + V x)) =
      Real.cos (2 * γ * (h i + h j)) * ∏ k ∈ s, Real.cos (2 * γ * (J i k + J j k)) := by
    simp_rw [hUV_add]
    exact avg_cos_linear_bitSpin s (fun k ↦ 2 * γ * (J i k + J j k)) (2 * γ * (h i + h j))
  have hminus : ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → Bool, Real.cos (U x - V x)) =
      Real.cos (2 * γ * (h i - h j)) * ∏ k ∈ s, Real.cos (2 * γ * (J i k - J j k)) := by
    simp_rw [hUV_sub]
    exact avg_cos_linear_bitSpin s (fun k ↦ 2 * γ * (J i k - J j k)) (2 * γ * (h i - h j))
  linarith

/-- **Two-Site Single-Layer Ising QAOA Expectation Formula** (Ozaeta, van Dam, and McMahon, 2022):
for any symmetric zero-diagonal coupling matrix $J$, local fields $h$, offset $c$, angles
$(\gamma, \beta)$, and distinct qubit sites $i \ne j$,
$\langle Z_i Z_j \rangle_{L_f(\gamma, \beta)|+\rangle^{\otimes n}}$ evaluates in closed form in
terms of products over $\{0, \dots, n-1\} \setminus \{i, j\}$. -/
theorem expectationValue_pauliZZ_qaoaLayer_plusState {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ k, J k k = 0) (h : Fin n → ℝ) (c γ β : ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    expectationValue ((pauliZOp i).comp (pauliZOp j))
        (qaoaLayer (pairwiseIsingPotential J h c) γ β plusState) =
      (Real.sin (4 * β) / 2) * Real.sin (2 * γ * J i j) *
          (Real.cos (2 * γ * h i) *
              (∏ k ∈ (Finset.univ.erase i).erase j, Real.cos (2 * γ * J i k)) +
            Real.cos (2 * γ * h j) *
              (∏ k ∈ (Finset.univ.erase j).erase i, Real.cos (2 * γ * J j k))) -
        (Real.sin (2 * β) ^ 2 / 2) *
          (Real.cos (2 * γ * (h i + h j)) *
              (∏ k ∈ (Finset.univ.erase i).erase j, Real.cos (2 * γ * (J i k + J j k))) -
            Real.cos (2 * γ * (h i - h j)) *
              (∏ k ∈ (Finset.univ.erase i).erase j, Real.cos (2 * γ * (J i k - J j k)))) := by
  set f := pairwiseIsingPotential J h c
  set Φ := diagPhaseUnitary γ f (plusState (n := n))
  -- Step 1: Conjugate `Z_i ∘ Z_j` by `qaoaMixerUnitary β` into `Z_i Z_j`, `Y_i Z_j`, `Y_j Z_i`,
  -- and `Y_i Y_j`.
  have hunitary : (qaoaMixerUnitary (n := n) β).comp (qaoaMixerUnitary (-β)) = LinearMap.id := by
    rw [← qaoaMixerUnitary_add, add_neg_cancel, qaoaMixerUnitary_zero]
  have hconjOp :
      (qaoaMixerUnitary (-β)).comp (((pauliZOp i).comp (pauliZOp j)).comp (qaoaMixerUnitary β)) =
        ((Real.cos (2 * β) ^ 2 : ℝ) : ℂ) • ((pauliZOp i).comp (pauliZOp j)) +
          ((Real.cos (2 * β) * Real.sin (2 * β) : ℝ) : ℂ) •
            (((pauliYOp j).comp (pauliZOp i)) + ((pauliYOp i).comp (pauliZOp j))) +
          ((Real.sin (2 * β) ^ 2 : ℝ) : ℂ) • ((pauliYOp i).comp (pauliYOp j)) := by
    have hsplit :
        (qaoaMixerUnitary (-β)).comp (((pauliZOp i).comp (pauliZOp j)).comp (qaoaMixerUnitary β)) =
          ((qaoaMixerUnitary (-β)).comp ((pauliZOp i).comp (qaoaMixerUnitary β))).comp
            ((qaoaMixerUnitary (-β)).comp ((pauliZOp j).comp (qaoaMixerUnitary β))) := by
      calc (qaoaMixerUnitary (-β)).comp
              (((pauliZOp i).comp (pauliZOp j)).comp (qaoaMixerUnitary β))
          = (qaoaMixerUnitary (-β)).comp
              ((pauliZOp i).comp (LinearMap.id.comp ((pauliZOp j).comp (qaoaMixerUnitary β)))) := by
              simp only [LinearMap.id_comp, LinearMap.comp_assoc]
        _ = ((qaoaMixerUnitary (-β)).comp ((pauliZOp i).comp (qaoaMixerUnitary β))).comp
              ((qaoaMixerUnitary (-β)).comp ((pauliZOp j).comp (qaoaMixerUnitary β))) := by
              rw [← hunitary]; simp only [LinearMap.comp_assoc]
    have hcommZY : ∀ ψ : QubitSpace n, pauliZOp i (pauliYOp j ψ) = pauliYOp j (pauliZOp i ψ) :=
      fun ψ ↦ DFunLike.congr_fun
        ((sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij.symm)).symm) ψ
    rw [hsplit, qaoaMixerUnitary_conj_pauliZOp, qaoaMixerUnitary_conj_pauliZOp]
    ext ψ x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      hcommZY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_pow,
      Complex.ofReal_mul]
    ring
  have hconj : expectationValue ((pauliZOp i).comp (pauliZOp j)) (qaoaLayer f γ β plusState) =
      expectationValue ((qaoaMixerUnitary (-β)).comp
        (((pauliZOp i).comp (pauliZOp j)).comp (qaoaMixerUnitary β))) Φ := by
    rw [qaoaLayer_apply, expectationValue_apply, inner_qaoaMixerUnitary_left]; rfl
  -- Step 2: Vanishing `Z_i Z_j` expectation in `Φ`, plus closed forms for `Y_i Z_j`, `Y_j Z_i`,
  -- and `Y_i Y_j`.
  have hZZ : expectationValue ((pauliZOp i).comp (pauliZOp j)) Φ = 0 := by
    have hdiagZZ : (pauliZOp i).comp (pauliZOp j) =
        diagBasisOp (fun x ↦ bitSpin (x i) * bitSpin (x j)) := by
      rw [pauliZOp_eq_diagBasisOp, pauliZOp_eq_diagBasisOp, diagBasisOp_comp]; rfl
    rw [hdiagZZ, expectationValue_diagBasisOp_diagPhaseUnitary, ← hdiagZZ,
      expectationValue_pauliZZ_plusState hij]
  have hYZ := expectationValue_pauliYZ_diagPhaseUnitary_plusState hJ hdiag h c γ hij
  have hZY := expectationValue_pauliYZ_diagPhaseUnitary_plusState hJ hdiag h c γ hij.symm
  have hji : J j i = J i j := hJ.apply i j
  rw [hji] at hZY
  have hYY := expectationValue_pauliYY_diagPhaseUnitary_plusState hJ hdiag h c γ hij
  have hsin4 : Real.cos (2 * β) * Real.sin (2 * β) = Real.sin (4 * β) / 2 := by
    rw [show (4 : ℝ) * β = 2 * (2 * β) by ring, Real.sin_two_mul (2 * β)]; ring
  rw [hconj, hconjOp, expectationValue_add, expectationValue_add, expectationValue_real_smul,
    expectationValue_real_smul, expectationValue_real_smul, expectationValue_add, hZZ, hYZ, hZY,
    hYY, hsin4]
  ring

private lemma expectationValue_sum {H ι : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (A : ι → H →ₗ[ℂ] H) (ψ : H) :
    expectationValue (∑ i ∈ s, A i) ψ = ∑ i ∈ s, expectationValue (A i) ψ :=
  map_sum (expectationValueLinearMap ψ) A s

/-- **Depth-$1$ Pairwise Ising QAOA Energy Decomposition**: for any zero-diagonal coupling matrix
$J$, local fields $h$, offset $c$, and depth-$1$ schedules $\gamma, \beta :
\mathrm{Fin}\,1 \to \mathbb{R}$, `qaoaEnergy (pairwiseIsingPotential J h c) γ β plusState`
decomposes into off-diagonal two-site expectations $\langle Z_i Z_j \rangle$ ($j \ne i$) and
single-site expectations $\langle Z_i \rangle$ in the single-layer QAOA state. -/
theorem qaoaEnergy_pairwiseIsingPotential_fin_one {J : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ k, J k k = 0) (h : Fin n → ℝ) (c : ℝ) (γ β : Fin 1 → ℝ) :
    qaoaEnergy (pairwiseIsingPotential J h c) γ β plusState =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          J i j * expectationValue ((pauliZOp i).comp (pauliZOp j))
            (qaoaLayer (pairwiseIsingPotential J h c) (γ 0) (β 0) plusState)) +
        (∑ i : Fin n, h i * expectationValue (pauliZOp i)
          (qaoaLayer (pairwiseIsingPotential J h c) (γ 0) (β 0) plusState)) + c := by
  rw [qaoaEnergy_fin_one]
  set ψ := qaoaLayer (pairwiseIsingPotential J h c) (γ 0) (β 0) plusState
  have hψ : IsNormalizedState ψ := by
    rw [isNormalizedState_iff, norm_qaoaLayer]
    exact norm_plusState
  rw [← generalIsingHamiltonianOp_half_eq_diagBasisOp, generalIsingHamiltonianOp_def,
    expectationValue_add, expectationValue_add, hψ.expectationValue_ofReal_smul_id,
    expectationValue_sum, expectationValue_sum, Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expectationValue_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Matrix.smul_apply, smul_eq_mul, hdiag i, mul_zero, Complex.ofReal_zero, zero_smul,
      expectationValue_zero, zero_add, Finset.mul_sum, expectationValue_real_smul, mul_assoc]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [expectationValue_real_smul]

end PairwiseIsingExpectation

end PaperLib.QuantumInformation
