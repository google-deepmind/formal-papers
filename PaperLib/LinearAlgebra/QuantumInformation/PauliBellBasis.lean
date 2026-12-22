module

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import PaperLib.InformationTheory.Quantum.Measurement.Basic
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Unphased Pauli Strings, SWAP Second-Moment Identity, and Bell-Basis POVMs

This module develops unphased $n$-qubit Pauli strings $\{I, X, Y, Z\}^{\otimes n}$,
Pauli-perturbed quantum states $(I + \alpha P)/2^n$, the bipartite SWAP operator and Pauli
second-moment completeness identities $\sum_P P \otimes P = 2^n \mathrm{SWAP}$, and the
single-pair and $n$-pair Bell-basis projective measurements (POVMs) over standard Lean axioms.

## Main declarations

- `QuantumInformation.pauliString`, `QuantumInformation.nonIdPauliStrings`,
  `QuantumInformation.pauliPerturbedState`,
  `QuantumInformation.isDensityMatrix_pauliPerturbedState`,
  `QuantumInformation.trace_pauliString_mul_pauliPerturbedState`: unphased $n$-qubit Pauli
  strings, trace orthogonality, and Pauli-perturbed density matrices.
- `QuantumInformation.swapMatrix`, `QuantumInformation.trace_swapMatrix_mul_kronecker`,
  `QuantumInformation.sum_pauliString_kronecker`,
  `QuantumInformation.sum_nonIdPauliStrings_kronecker`,
  `QuantumInformation.sum_nonIdPauliStrings_quadForm_sq`: SWAP operator and second-moment laws.
- `QuantumInformation.bellStateVec`, `QuantumInformation.bellProjector`,
  `QuantumInformation.bellPOVM`, `QuantumInformation.pauliBellEigenvalue`,
  `QuantumInformation.bellPOVM_expectation_pauliBellEigenvalue`,
  `QuantumInformation.pairQubitEquiv`, `QuantumInformation.nBellProjector`,
  `QuantumInformation.nBellPOVM`, `QuantumInformation.nPauliBellSign`,
  `QuantumInformation.nBellPOVM_expectation_nPauliBellSign`: two-qubit and $n$-pair Bell POVMs.
- `QuantumInformation.pauliPerturbedState_witness_pos`,
  `QuantumInformation.not_posSemidef_pauliPerturbedState_two`,
  `QuantumInformation.not_isDensityMatrix_pauliPerturbedState_two`: positive and negative
  single-qubit density-matrix witnesses.

## References

* Indrajit Ghosh, Sumit Kumar, *Kadison-Kastler Distance and Interior Angle for Masas:
  Connections with Entropy and Probabilistic Index*, arXiv:2609.38206 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace QuantumInformation

/-! ### Section 1: Unphased $n$-Qubit Pauli Strings and Pauli-Perturbed States -/

section PauliStrings

/-- Unphased $n$-qubit Pauli string $P_{x,z} = \bigotimes_{i=0}^{n-1} P_{x_i, z_i}$. -/
abbrev pauliString {n : ℕ} (x z : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliNMat 0 x z

/-- Definitional expansion of `pauliString`. -/
theorem pauliString_def {n : ℕ} (x z : Fin n → Bool) :
    pauliString x z = pauliNMat 0 x z := by rfl

/-- Entry evaluation of `pauliString`. -/
@[simp]
theorem pauliString_apply {n : ℕ} (x z a b : Fin n → Bool) :
    pauliString x z a b =
      ∏ i : Fin n,
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
  simp [pauliNMat_def]

/-- The all-false Pauli string is the identity matrix. -/
theorem pauliString_zero {n : ℕ} :
    pauliString (n := n) (fun _ ↦ false) (fun _ ↦ false) = 1 :=
  pauliNMat_zero_false_false

/-- Every unphased $n$-qubit Pauli string is Hermitian. -/
theorem pauliString_isHermitian {n : ℕ} (x z : Fin n → Bool) :
    (pauliString x z).IsHermitian := by
  rw [Matrix.IsHermitian, pauliString_def, pauliNMat_conjTranspose, neg_zero]

/-- Every unphased $n$-qubit Pauli string squares to the identity matrix. -/
theorem pauliString_mul_self {n : ℕ} (x z : Fin n → Bool) :
    pauliString x z * pauliString x z = 1 := by
  rw [pauliString_def, pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 :=
    fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_zero, Bool.xor_self, pauliNMat_zero_false_false]

/-- Every unphased $n$-qubit Pauli string belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem pauliString_mem_unitaryGroup {n : ℕ} (x z : Fin n → Bool) :
    pauliString x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNMat_mem_unitaryGroup 0 x z

/-- Trace of a single-qubit unphased Pauli matrix `pauliBitMat x z`. -/
@[simp]
theorem trace_pauliBitMat (x z : Bool) :
    (pauliBitMat x z).trace = if x = false ∧ z = false then 2 else 0 := by
  cases x <;> cases z <;> simp [Matrix.trace, Fin.sum_univ_two]

private lemma trace_pauliNMat (k : ZMod 4) {n : ℕ} (x z : Fin n → Bool) :
    (pauliNMat k x z).trace =
      if x = (fun _ ↦ false) ∧ z = (fun _ ↦ false) then pauliPhase k * (2 ^ n : ℂ) else 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, pauliNMat_def]
  rw [← Finset.mul_sum, ← Fintype.prod_sum fun i b ↦
    pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b)]
  have hsite : ∀ i : Fin n,
      (∑ b : Bool, pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b)) =
        if x i = false ∧ z i = false then (2 : ℂ) else 0 := fun i ↦ by
    rw [← trace_pauliBitMat (x i) (z i), Matrix.trace]
    exact Fintype.sum_equiv finTwoEquiv.symm _ _ (fun _ ↦ rfl)
  simp_rw [hsite]
  split_ifs with hxz
  · rcases hxz with ⟨rfl, rfl⟩; simp
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬(x i = false ∧ z i = false) := by
      by_contra hall; push Not at hall
      exact hxz ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ absurd h hi),
      mul_zero]

/-- Trace of an unphased $n$-qubit Pauli string `pauliString x z`. -/
@[simp]
theorem trace_pauliString {n : ℕ} (x z : Fin n → Bool) :
    (pauliString x z).trace =
      if x = (fun _ ↦ false) ∧ z = (fun _ ↦ false) then (2 ^ n : ℂ) else 0 := by
  rw [pauliString_def, trace_pauliNMat, pauliPhase_zero, one_mul]

/-- Trace orthogonality of unphased $n$-qubit Pauli strings. -/
theorem trace_pauliString_mul {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    (pauliString x₁ z₁ * pauliString x₂ z₂).trace =
      if x₁ = x₂ ∧ z₁ = z₂ then (2 ^ n : ℂ) else 0 := by
  rw [pauliString_def, pauliString_def, pauliNMat_mul, trace_pauliNMat]
  have hxor : ∀ a b : Bool, (xor a b = false) ↔ (a = b) := by decide
  simp only [funext_iff, hxor]
  by_cases h : (∀ x, x₁ x = x₂ x) ∧ ∀ x, z₁ x = z₂ x <;> simp [h]

/-- The finite set of non-identity $n$-qubit Pauli string indices `(x, z) ≠ (0, 0)`. -/
def nonIdPauliStrings (n : ℕ) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.erase (fun _ ↦ false, fun _ ↦ false)

theorem nonIdPauliStrings_def (n : ℕ) :
    nonIdPauliStrings n = Finset.univ.erase (fun _ ↦ false, fun _ ↦ false) := by rfl

@[simp] theorem mem_nonIdPauliStrings (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    p ∈ nonIdPauliStrings n ↔ p ≠ (fun _ ↦ false, fun _ ↦ false) := by
  rw [nonIdPauliStrings_def, Finset.mem_erase, and_iff_left (Finset.mem_univ p)]

/-- Cardinality of `nonIdPauliStrings n` equals `4 ^ n - 1`. -/
@[simp] theorem card_nonIdPauliStrings (n : ℕ) : (nonIdPauliStrings n).card = 4 ^ n - 1 := by
  rw [nonIdPauliStrings_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
  rfl

/-- Pauli-perturbed matrix $2^{-n}(I + \alpha P_{x,z})$. -/
def pauliPerturbedState {n : ℕ} (α : ℝ) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 ^ n : ℝ)⁻¹ : ℂ) • (1 + (α : ℂ) • pauliString x z)

theorem pauliPerturbedState_def {n : ℕ} (α : ℝ) (x z : Fin n → Bool) :
    pauliPerturbedState α x z = ((2 ^ n : ℝ)⁻¹ : ℂ) • (1 + (α : ℂ) • pauliString x z) := by rfl

@[simp] theorem pauliPerturbedState_apply {n : ℕ} (α : ℝ) (x z a b : Fin n → Bool) :
    pauliPerturbedState α x z a b =
      ((2 ^ n : ℝ)⁻¹ : ℂ) *
        ((if a = b then (1 : ℂ) else 0) + (α : ℂ) * pauliString x z a b) := by
  simp [pauliPerturbedState_def, Matrix.one_apply]

private lemma posSemidef_half_one_add_sign_mul {d : Type*} [Fintype d] [DecidableEq d]
    (s : ℝ) (hs : s ^ 2 = 1) {P : Matrix d d ℂ} (hPH : P.IsHermitian) (hP2 : P * P = 1) :
    (((1 / 2 : ℝ) : ℂ) • (1 + (s : ℂ) • P)).PosSemidef := by
  set Q : Matrix d d ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + (s : ℂ) • P)
  have hQ : Qᴴ * Q = Q := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hPH.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul]
    have hsC : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hs)
    have hmul : (1 + (s : ℂ) • P) * (1 + (s : ℂ) • P) = (2 : ℂ) • (1 + (s : ℂ) • P) := by
      rw [add_mul, one_mul, mul_add, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, hsC, hP2, one_smul, two_smul]; abel
    rw [hmul, smul_smul]; congr 1; norm_num
  exact hQ ▸ Matrix.posSemidef_conjTranspose_mul_self Q

/-- For every non-identity Pauli string `(x, z) ∈ nonIdPauliStrings n` and every real `α` with
`|α| ≤ 1`, `pauliPerturbedState α x z` is a density matrix. -/
theorem isDensityMatrix_pauliPerturbedState {n : ℕ} {α : ℝ} (hα : |α| ≤ 1)
    {x z : Fin n → Bool} (hxz : (x, z) ∈ nonIdPauliStrings n) :
    (pauliPerturbedState α x z).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  set P := pauliString x z
  have hQp := posSemidef_half_one_add_sign_mul 1 (by norm_num)
    (pauliString_isHermitian x z) (pauliString_mul_self x z)
  have hQm := posSemidef_half_one_add_sign_mul (-1) (by norm_num)
    (pauliString_isHermitian x z) (pauliString_mul_self x z)
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have hpos_eq : pauliPerturbedState α x z =
      ((2 ^ n : ℝ)⁻¹ : ℝ) • ((1 + α) • (((1 / 2 : ℝ) : ℂ) • (1 + (1 : ℝ) • P)) +
        (1 - α) • (((1 / 2 : ℝ) : ℂ) • (1 + (-1 : ℝ) • P))) := by
    ext a b
    simp only [pauliPerturbedState_def, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
    push_cast; ring
  refine ⟨hpos_eq ▸ ((hQp.smul (by linarith)).add (hQm.smul (by linarith))).smul (by positivity),
    ?_⟩
  have hne : ¬(x = (fun _ ↦ false) ∧ z = (fun _ ↦ false)) := fun ⟨hx, hz⟩ ↦
    (mem_nonIdPauliStrings n (x, z)).mp hxz (Prod.ext hx hz)
  rw [pauliPerturbedState_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_smul, show P.trace = 0 from by simp [P, trace_pauliString, hne], smul_zero,
    add_zero, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  push_cast; exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))

/-- Expected value of `pauliString x₁ z₁` in `pauliPerturbedState α x₂ z₂`. -/
theorem trace_pauliString_mul_pauliPerturbedState {n : ℕ} (α : ℝ)
    {x₁ z₁ x₂ z₂ : Fin n → Bool} (h1 : (x₁, z₁) ∈ nonIdPauliStrings n) :
    (pauliString x₁ z₁ * pauliPerturbedState α x₂ z₂).trace =
      if x₁ = x₂ ∧ z₁ = z₂ then (α : ℂ) else 0 := by
  have hne1 : ¬(x₁ = (fun _ ↦ false) ∧ z₁ = (fun _ ↦ false)) := fun ⟨hx, hz⟩ ↦
    (mem_nonIdPauliStrings n (x₁, z₁)).mp h1 (Prod.ext hx hz)
  rw [pauliPerturbedState_def, Algebra.mul_smul_comm, mul_add, mul_one, Algebra.mul_smul_comm,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, trace_pauliString]
  simp only [hne1, ↓reduceIte, zero_add, trace_pauliString_mul, smul_eq_mul]
  split_ifs with h
  · push_cast
    rw [mul_comm (α : ℂ), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  · simp

end PauliStrings

/-! ### Section 2: SWAP Operator and Pauli Second-Moment Identity -/

section SwapAndSecondMoment

/-- The bipartite SWAP operator on `d × d` sending `(i, j) ↦ (j, i)`. -/
def swapMatrix (d : Type*) [DecidableEq d] : Matrix (d × d) (d × d) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Definitional expansion of `swapMatrix`. -/
theorem swapMatrix_def (d : Type*) [DecidableEq d] :
    swapMatrix d = Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl

/-- Entry evaluation of `swapMatrix`. -/
@[simp]
theorem swapMatrix_apply (d : Type*) [DecidableEq d] (p q : d × d) :
    swapMatrix d p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl

/-- `swapMatrix d` is Hermitian. -/
theorem swapMatrix_isHermitian (d : Type*) [DecidableEq d] : (swapMatrix d).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, swapMatrix_apply]
  by_cases h1 : i₁ = j₂ <;> by_cases h2 : i₂ = j₁ <;> simp [h1, h2, eq_comm]

private lemma sum_prod_ite_swap {d : Type*} [Fintype d] [DecidableEq d]
    (a b : d) (f : d × d → ℂ) :
    (∑ q : d × d, (if a = q.2 ∧ b = q.1 then (1 : ℂ) else 0) * f q) = f (b, a) := by
  rw [Finset.sum_eq_single (b, a)]
  · simp
  · intro q _ hq
    simp [show ¬(a = q.2 ∧ b = q.1) from fun ⟨h1, h2⟩ ↦ hq (Prod.ext h2.symm h1.symm)]
  · exact fun h ↦ absurd (Finset.mem_univ (b, a)) h

/-- `swapMatrix d` squares to the identity matrix. -/
@[simp]
theorem swapMatrix_mul_self (d : Type*) [Fintype d] [DecidableEq d] :
    swapMatrix d * swapMatrix d = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Matrix.mul_apply]
  simp_rw [swapMatrix_apply]
  rw [sum_prod_ite_swap i₁ i₂ fun q ↦ if q.1 = j₂ ∧ q.2 = j₁ then 1 else 0]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [Matrix.one_apply, h1, h2]

/-- Swap-trick trace identity: `Tr(SWAP * (A ⊗ₖ B)) = Tr(A * B)`. -/
theorem trace_swapMatrix_mul_kronecker {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    (swapMatrix d * (A ⊗ₖ B)).trace = (A * B).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  have hinner : ∀ i₁ i₂ : d,
      (swapMatrix d * (A ⊗ₖ B)).diag (i₁, i₂) = A i₂ i₁ * B i₁ i₂ := fun i₁ i₂ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, swapMatrix_apply]
    exact sum_prod_ite_swap i₁ i₂ fun q ↦ A q.1 i₁ * B q.2 i₂
  simp_rw [hinner]; rw [Finset.sum_comm]; rfl

/-- Single-qubit Pauli completeness / second-moment identity:
`∑_{x, z} P_{x,z} ⊗ P_{x,z} = 2 • SWAP`. -/
theorem sum_pauliBitMat_kronecker :
    ∑ x : Bool, ∑ z : Bool, (pauliBitMat x z ⊗ₖ pauliBitMat x z) =
      (2 : ℂ) • swapMatrix (Fin 2) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.smul_apply, swapMatrix_apply,
    smul_eq_mul]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp <;> ring_nf

/-- Multi-qubit Pauli completeness / second-moment identity:
`∑_{x, z} P_{x,z} ⊗ P_{x,z} = 2^n • SWAP`. -/
theorem sum_pauliString_kronecker (n : ℕ) :
    ∑ p : (Fin n → Bool) × (Fin n → Bool), (pauliString p.1 p.2 ⊗ₖ pauliString p.1 p.2) =
      ((2 ^ n : ℕ) : ℂ) • swapMatrix (Fin n → Bool) := by
  classical
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, pauliString_apply, Matrix.smul_apply,
    swapMatrix_apply, smul_eq_mul]
  let e : (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2), invFun := fun p i ↦ (p.1 i, p.2 i),
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e]
  simp_rw [e, Equiv.coe_fn_mk, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i (p : Bool × Bool) ↦
    pauliBitMat p.1 p.2 (finTwoEquiv.symm (a₁ i)) (finTwoEquiv.symm (b₁ i)) *
      pauliBitMat p.1 p.2 (finTwoEquiv.symm (a₂ i)) (finTwoEquiv.symm (b₂ i))]
  have hsite : ∀ i : Fin n,
      (∑ p : Bool × Bool,
        pauliBitMat p.1 p.2 (finTwoEquiv.symm (a₁ i)) (finTwoEquiv.symm (b₁ i)) *
          pauliBitMat p.1 p.2 (finTwoEquiv.symm (a₂ i)) (finTwoEquiv.symm (b₂ i))) =
        if a₁ i = b₂ i ∧ a₂ i = b₁ i then (2 : ℂ) else 0 := fun i ↦ by
    have h0 := congrFun₂ sum_pauliBitMat_kronecker
      (finTwoEquiv.symm (a₁ i), finTwoEquiv.symm (a₂ i))
      (finTwoEquiv.symm (b₁ i), finTwoEquiv.symm (b₂ i))
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.smul_apply, swapMatrix_apply,
      smul_eq_mul] at h0
    rw [Fintype.sum_prod_type, h0]; simp only [finTwoEquiv.symm.injective.eq_iff]
    split_ifs <;> simp
  simp_rw [hsite]
  by_cases h : a₁ = b₂ ∧ a₂ = b₁
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte, mul_zero]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬(a₁ i = b₂ i ∧ a₂ i = b₁ i) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Non-identity $n$-qubit Pauli completeness / second-moment identity:
`∑_{P ≠ I} P ⊗ P = 2^n • SWAP - 1`. -/
theorem sum_nonIdPauliStrings_kronecker (n : ℕ) :
    ∑ p ∈ nonIdPauliStrings n, (pauliString p.1 p.2 ⊗ₖ pauliString p.1 p.2) =
      ((2 ^ n : ℕ) : ℂ) • swapMatrix (Fin n → Bool) - 1 := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ pauliString p.1 p.2 ⊗ₖ pauliString p.1 p.2)
    (Finset.mem_univ (fun _ : Fin n ↦ false, fun _ : Fin n ↦ false))
  rw [pauliString_zero, Matrix.one_kronecker_one] at hsplit
  change 1 + ∑ p ∈ nonIdPauliStrings n, (pauliString p.1 p.2 ⊗ₖ pauliString p.1 p.2) =
    ∑ p : (Fin n → Bool) × (Fin n → Bool), (pauliString p.1 p.2 ⊗ₖ pauliString p.1 p.2) at hsplit
  rw [sum_pauliString_kronecker] at hsplit
  exact eq_sub_of_add_eq' hsplit

private lemma quadForm_eq_ofReal_re_of_isHermitian {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (v : m → ℂ) :
    ((Complex.re (star v ⬝ᵥ A.mulVec v) : ℝ) : ℂ) = star v ⬝ᵥ A.mulVec v := by
  refine Complex.conj_eq_iff_re.mp ?_
  change star (star v ⬝ᵥ A.mulVec v) = star v ⬝ᵥ A.mulVec v
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hba : star (A a b) = A b a := by
    simpa [Matrix.conjTranspose_apply] using congrFun₂ hA.eq b a
  rw [hba, star_involutive]; ring

private lemma quadForm_kronecker_self {d : Type*} [Fintype d] (A : Matrix d d ℂ) (v : d → ℂ) :
    (star v ⬝ᵥ A.mulVec v) ^ 2 = star (fun p : d × d ↦ v p.1 * v p.2) ⬝ᵥ
      (A ⊗ₖ A).mulVec (fun p : d × d ↦ v p.1 * v p.2) := by
  rw [sq, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  simp_rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Pi.star_apply, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by ring

private lemma swapMatrix_mulVec_prod {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℂ) :
    (swapMatrix d).mulVec (fun p : d × d ↦ v p.1 * v p.2) = fun p : d × d ↦ v p.1 * v p.2 := by
  ext ⟨a₁, a₂⟩; simp only [Matrix.mulVec, dotProduct, swapMatrix_apply]
  rw [sum_prod_ite_swap a₁ a₂ fun q ↦ v q.1 * v q.2, mul_comm]

/-- Parseval / second-moment quadratic-form identity over non-identity $n$-qubit Pauli strings:
for any unit vector `v : (Fin n → Bool) → ℂ`,
`∑_{P ≠ I} (Re ⟨v | P | v⟩)^2 = 2^n - 1`. -/
theorem sum_nonIdPauliStrings_quadForm_sq (n : ℕ) (v : (Fin n → Bool) → ℂ)
    (hv : ∑ a, ‖v a‖ ^ 2 = 1) :
    ∑ p ∈ nonIdPauliStrings n,
      (Complex.re (star v ⬝ᵥ (pauliString p.1 p.2).mulVec v)) ^ 2 = (2 ^ n : ℝ) - 1 := by
  apply Complex.ofReal_injective; push_cast
  let w : (Fin n → Bool) × (Fin n → Bool) → ℂ := fun p ↦ v p.1 * v p.2
  have hterm : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      ((Complex.re (star v ⬝ᵥ (pauliString p.1 p.2).mulVec v) : ℝ) : ℂ) ^ 2 =
        star w ⬝ᵥ (pauliString p.1 p.2 ⊗ₖ pauliString p.1 p.2).mulVec w := fun p ↦ by
    rw [quadForm_eq_ofReal_re_of_isHermitian (pauliString_isHermitian p.1 p.2) v,
      quadForm_kronecker_self]
  have hsum_mat : (∑ p ∈ nonIdPauliStrings n,
      star w ⬝ᵥ (pauliString p.1 p.2 ⊗ₖ pauliString p.1 p.2).mulVec w) = star w ⬝ᵥ
      (∑ p ∈ nonIdPauliStrings n, pauliString p.1 p.2 ⊗ₖ pauliString p.1 p.2).mulVec w := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  simp_rw [hterm]
  rw [hsum_mat, sum_nonIdPauliStrings_kronecker n, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, swapMatrix_mulVec_prod v]
  have hnorm : (∑ a : Fin n → Bool, star (v a) * v a) = 1 := by
    simp_rw [show ∀ a : Fin n → Bool, star (v a) * v a = ((‖v a‖ ^ 2 : ℝ) : ℂ) from fun a ↦ by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow],
      ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have hww : star w ⬝ᵥ w = 1 := by
    simp only [w, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
    rw [show (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, star (v a * v b) * (v a * v b)) =
      (∑ a : Fin n → Bool, star (v a) * v a) * (∑ b : Fin n → Bool, star (v b) * v b) from by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [star_mul']; ring, hnorm, mul_one]
  rw [hww, smul_eq_mul, mul_one]; push_cast; rfl

end SwapAndSecondMoment

/-! ### Section 3: Bell Basis and Bell-Measurement POVMs -/

section BellBasis

/-- Orthonormal two-qubit Bell state vectors indexed by `b : Bool × Bool`. -/
def bellStateVec (b : Bool × Bool) (p : Fin 2 × Fin 2) : ℂ :=
  if xor (finTwoEquiv p.1) (finTwoEquiv p.2) = b.1 then
    (if p.1 = 1 ∧ b.2 then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  else 0

theorem bellStateVec_def (b : Bool × Bool) :
    bellStateVec b = fun p : Fin 2 × Fin 2 ↦
      if xor (finTwoEquiv p.1) (finTwoEquiv p.2) = b.1 then
        (if p.1 = 1 ∧ b.2 then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else 0 := by rfl

@[simp] theorem bellStateVec_apply (b : Bool × Bool) (p : Fin 2 × Fin 2) :
    bellStateVec b p =
      if xor (finTwoEquiv p.1) (finTwoEquiv p.2) = b.1 then
        (if p.1 = 1 ∧ b.2 then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else 0 := by rfl

private lemma sqrt_two_sq_eq_two : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Orthonormality of the four two-qubit Bell state vectors. -/
theorem bellStateVec_orthonormal (b₁ b₂ : Bool × Bool) :
    star (bellStateVec b₁) ⬝ᵥ bellStateVec b₂ = if b₁ = b₂ then 1 else 0 := by
  rcases b₁ with ⟨x₁, z₁⟩; rcases b₂ with ⟨x₂, z₂⟩
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, bellStateVec_apply,
      finTwoEquiv, Equiv.coe_fn_mk, Fin.isValue] <;>
    norm_num <;> ring_nf <;> simp [sqrt_two_sq_eq_two]

/-- Rank-one Bell-state orthogonal projector `|Φ_b⟩⟨Φ_b|`. -/
def bellProjector (b : Bool × Bool) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ bellStateVec b p * star (bellStateVec b q)

theorem bellProjector_def (b : Bool × Bool) :
    bellProjector b = Matrix.of fun p q ↦ bellStateVec b p * star (bellStateVec b q) := by rfl

@[simp] theorem bellProjector_apply (b : Bool × Bool) (p q : Fin 2 × Fin 2) :
    bellProjector b p q = bellStateVec b p * star (bellStateVec b q) := by rfl

/-- Every Bell projector `bellProjector b` is positive semidefinite. -/
theorem bellProjector_posSemidef (b : Bool × Bool) : (bellProjector b).PosSemidef := by
  let u : Matrix Unit (Fin 2 × Fin 2) ℂ := Matrix.of fun _ q ↦ star (bellStateVec b q)
  have hu : uᴴ * u = bellProjector b := by ext p q; simp [u, Matrix.mul_apply, bellProjector_apply]
  exact hu ▸ Matrix.posSemidef_conjTranspose_mul_self u

/-- Multiplication rule for Bell projectors:
`bellProjector b₁ * bellProjector b₂ = δ_{b₁,b₂} bellProjector b₁`. -/
theorem bellProjector_mul (b₁ b₂ : Bool × Bool) :
    bellProjector b₁ * bellProjector b₂ = if b₁ = b₂ then bellProjector b₁ else 0 := by
  ext p q
  have hfactor : ∀ r : Fin 2 × Fin 2, bellProjector b₁ p r * bellProjector b₂ r q =
      (bellStateVec b₁ p * star (bellStateVec b₂ q)) *
        (star (bellStateVec b₁ r) * bellStateVec b₂ r) := fun r ↦ by
    simp only [bellProjector_apply]; ring
  rw [Matrix.mul_apply]; simp_rw [hfactor, ← Finset.mul_sum]
  rw [show (∑ r : Fin 2 × Fin 2, star (bellStateVec b₁ r) * bellStateVec b₂ r) =
    if b₁ = b₂ then 1 else 0 from by simpa [dotProduct] using bellStateVec_orthonormal b₁ b₂]
  by_cases h : b₁ = b₂ <;> simp [h, bellProjector_apply]

/-- Trace of each rank-one Bell projector equals `1`. -/
@[simp] theorem trace_bellProjector (b : Bool × Bool) : (bellProjector b).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, bellProjector_apply]
  have hcomm : (∑ p : Fin 2 × Fin 2, bellStateVec b p * star (bellStateVec b p)) =
      star (bellStateVec b) ⬝ᵥ bellStateVec b := Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hcomm, bellStateVec_orthonormal]; simp

/-- Completeness of the four Bell projectors: `∑ b, bellProjector b = 1`. -/
@[simp] theorem sum_bellProjector_eq_one : ∑ b : Bool × Bool, bellProjector b = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, bellProjector_apply,
    bellStateVec_apply, Matrix.one_apply, Prod.ext_iff, finTwoEquiv, Equiv.coe_fn_mk]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    norm_num <;> ring_nf <;> simp [sqrt_two_sq_eq_two]

/-- The two-qubit Bell-basis projective measurement (POVM). -/
def bellPOVM : PaperLib.Matrix.POVM (Fin 2 × Fin 2) (Bool × Bool) ℂ :=
  ⟨bellProjector, bellProjector_posSemidef, sum_bellProjector_eq_one⟩

theorem bellPOVM_def :
    bellPOVM = ⟨bellProjector, bellProjector_posSemidef, sum_bellProjector_eq_one⟩ := by rfl

@[simp] theorem bellPOVM_apply (b : Bool × Bool) : bellPOVM b = bellProjector b := by rfl

/-- The two-qubit Bell-basis POVM is sharp (projective). -/
theorem isSharp_bellPOVM : bellPOVM.IsSharp := fun b ↦ by simp [bellProjector_mul]

/-- Eigenvalue `±1` of `pauliBitMat x z ⊗ₖ pauliBitMat x z` on the Bell state `bellStateVec b`. -/
def pauliBellEigenvalue (x z : Bool) (b : Bool × Bool) : ℝ :=
  match x, z with
  | false, false => 1
  | false, true => if b.1 = false then 1 else -1
  | true, false => if b.2 = false then 1 else -1
  | true, true => if b.1 ≠ b.2 then 1 else -1

theorem pauliBellEigenvalue_def (x z : Bool) :
    pauliBellEigenvalue x z = fun b : Bool × Bool ↦
      match x, z with
      | false, false => 1
      | false, true => if b.1 = false then 1 else -1
      | true, false => if b.2 = false then 1 else -1
      | true, true => if b.1 ≠ b.2 then 1 else -1 := by rfl

@[simp] theorem pauliBellEigenvalue_false_false (b : Bool × Bool) :
    pauliBellEigenvalue false false b = 1 := by rfl

@[simp] theorem pauliBellEigenvalue_false_true (b : Bool × Bool) :
    pauliBellEigenvalue false true b = if b.1 = false then 1 else -1 := by rfl

@[simp] theorem pauliBellEigenvalue_true_false (b : Bool × Bool) :
    pauliBellEigenvalue true false b = if b.2 = false then 1 else -1 := by rfl

@[simp] theorem pauliBellEigenvalue_true_true (b : Bool × Bool) :
    pauliBellEigenvalue true true b = if b.1 ≠ b.2 then 1 else -1 := by rfl

/-- Every Bell eigenvalue `pauliBellEigenvalue x z b` has absolute value `1`. -/
@[simp] theorem pauliBellEigenvalue_abs_eq_one (x z : Bool) (b : Bool × Bool) :
    |pauliBellEigenvalue x z b| = 1 := by
  rcases b with ⟨b₁, b₂⟩; cases x <;> cases z <;> cases b₁ <;> cases b₂ <;> simp

/-- Spectral decomposition of `pauliBitMat x z ⊗ₖ pauliBitMat x z` in the Bell basis. -/
theorem sum_pauliBellEigenvalue_smul_bellProjector (x z : Bool) :
    ∑ b : Bool × Bool, (pauliBellEigenvalue x z b : ℂ) • bellProjector b =
      pauliBitMat x z ⊗ₖ pauliBitMat x z := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, bellProjector_apply, bellStateVec_apply,
    Matrix.kronecker_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool, finTwoEquiv,
    Equiv.coe_fn_mk]
  cases x <;> cases z <;>
    (fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      norm_num <;> ring_nf <;> simp [sqrt_two_sq_eq_two])

/-- Trace of `(pauliBitMat x z ⊗ₖ pauliBitMat x z) * bellProjector b` equals
`pauliBellEigenvalue x z b`. -/
theorem trace_pauliBitMat_kronecker_bellProjector (x z : Bool) (b : Bool × Bool) :
    ((pauliBitMat x z ⊗ₖ pauliBitMat x z) * bellProjector b).trace =
      (pauliBellEigenvalue x z b : ℂ) := by
  rw [← sum_pauliBellEigenvalue_smul_bellProjector x z, Finset.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, bellProjector_mul, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb']
  · exact fun hb ↦ absurd (Finset.mem_univ b) hb

private lemma trace_mul_eq_ofReal_re_of_isHermitian {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((Complex.re (A * B).trace : ℝ) : ℂ) = (A * B).trace := by
  refine Complex.conj_eq_iff_re.mp ?_
  change star (A * B).trace = (A * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

private lemma expectation_kronecker_eq_re_trace_sq {m V : Type*} [Fintype m] [DecidableEq m]
    [Fintype V] (M : PaperLib.Matrix.POVM (m × m) V ℂ) (val : V → ℝ) (P ρ : Matrix m m ℂ)
    (hP : P.IsHermitian) (hρ : ρ.IsHermitian)
    (hspec : ∑ v : V, (val v : ℂ) • M v = P ⊗ₖ P) :
    M.expectation val (ρ ⊗ₖ ρ) = (Complex.re (P * ρ).trace) ^ 2 := by
  rw [PaperLib.Matrix.POVM.expectation_def]
  simp_rw [PaperLib.Matrix.POVM.prob_def, RCLike.re_eq_complex_re]
  have hsum : (∑ v : V, val v * Complex.re ((M v * (ρ ⊗ₖ ρ)).trace)) =
      Complex.re (((∑ v : V, (val v : ℂ) • M v) * (ρ ⊗ₖ ρ)).trace) := by
    have h1 : ∀ v : V, val v * Complex.re ((M v * (ρ ⊗ₖ ρ)).trace) =
        Complex.re (((val v : ℂ) • M v * (ρ ⊗ₖ ρ)).trace) := fun v ↦ by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp_rw [h1, ← Complex.reCLM_apply, ← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [hsum, hspec, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have htr : ((Complex.re (P * ρ).trace : ℝ) : ℂ) = (P * ρ).trace :=
    trace_mul_eq_ofReal_re_of_isHermitian hP hρ
  conv_lhs => rw [← htr, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [sq]

/-- Single-qubit Bell-measurement second-moment identity: for any Hermitian `2 × 2` matrix `ρ`,
`bellPOVM.expectation (pauliBellEigenvalue x z) (ρ ⊗ₖ ρ) = (Re Tr(P_{x,z} ρ))^2`. -/
theorem bellPOVM_expectation_pauliBellEigenvalue (x z : Bool)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    bellPOVM.expectation (pauliBellEigenvalue x z) (ρ ⊗ₖ ρ) =
      (Complex.re (pauliBitMat x z * ρ).trace) ^ 2 :=
  expectation_kronecker_eq_re_trace_sq bellPOVM (pauliBellEigenvalue x z) (pauliBitMat x z) ρ
    (pauliBitMat_isHermitian x z) hρ (sum_pauliBellEigenvalue_smul_bellProjector x z)

/-- Canonical equivalence reindexing pairs of $n$-qubit bitstrings `(Fin n → Bool) × (Fin n → Bool)`
as `n`-tuples of two-qubit indices `Fin n → Fin 2 × Fin 2`. -/
@[expose]
def pairQubitEquiv (n : ℕ) : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Fin 2 × Fin 2) where
  toFun p k := (finTwoEquiv.symm (p.1 k), finTwoEquiv.symm (p.2 k))
  invFun f := (fun k ↦ finTwoEquiv (f k).1, fun k ↦ finTwoEquiv (f k).2)
  left_inv p := by ext k <;> simp
  right_inv f := by ext k <;> simp

theorem pairQubitEquiv_def (n : ℕ) :
    pairQubitEquiv n =
      { toFun := fun p k ↦ (finTwoEquiv.symm (p.1 k), finTwoEquiv.symm (p.2 k)),
        invFun := fun f ↦ (fun k ↦ finTwoEquiv (f k).1, fun k ↦ finTwoEquiv (f k).2),
        left_inv := fun p ↦ by ext k <;> simp, right_inv := fun f ↦ by ext k <;> simp } := by
  rfl

@[simp] theorem pairQubitEquiv_apply (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) (k : Fin n) :
    pairQubitEquiv n p k = (finTwoEquiv.symm (p.1 k), finTwoEquiv.symm (p.2 k)) := by rfl

@[simp] theorem pairQubitEquiv_symm_apply (n : ℕ) (f : Fin n → Fin 2 × Fin 2) :
    (pairQubitEquiv n).symm f = (fun k ↦ finTwoEquiv (f k).1, fun k ↦ finTwoEquiv (f k).2) := by
  rfl

/-- $n$-pair Bell-basis projector indexed by `S : Fin n → Bool × Bool`. -/
def nBellProjector {n : ℕ} (S : Fin n → Bool × Bool) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  (Matrix.piKronecker (fun k ↦ bellProjector (S k))).submatrix
    (pairQubitEquiv n) (pairQubitEquiv n)

theorem nBellProjector_def {n : ℕ} (S : Fin n → Bool × Bool) :
    nBellProjector S = (Matrix.piKronecker (fun k ↦ bellProjector (S k))).submatrix
      (pairQubitEquiv n) (pairQubitEquiv n) := by rfl

@[simp] theorem nBellProjector_apply {n : ℕ} (S : Fin n → Bool × Bool)
    (p q : (Fin n → Bool) × (Fin n → Bool)) :
    nBellProjector S p q =
      ∏ k : Fin n, bellProjector (S k) (pairQubitEquiv n p k) (pairQubitEquiv n q k) := by
  simp [nBellProjector_def]

/-- Every $n$-pair Bell projector `nBellProjector S` is positive semidefinite. -/
theorem nBellProjector_posSemidef {n : ℕ} (S : Fin n → Bool × Bool) :
    (nBellProjector S).PosSemidef := by
  rw [nBellProjector_def]
  exact (Matrix.PosSemidef.piKronecker fun k ↦ bellProjector_posSemidef (S k)).submatrix
    (pairQubitEquiv n)

/-- Completeness of the $n$-pair Bell projectors: `∑ S, nBellProjector S = 1`. -/
@[simp] theorem sum_nBellProjector_eq_one {n : ℕ} :
    ∑ S : Fin n → Bool × Bool, nBellProjector S = 1 := by
  have hpi :
      (∑ S : Fin n → Bool × Bool, Matrix.piKronecker (fun k ↦ bellProjector (S k))) = 1 := by
    simpa only [PaperLib.Matrix.POVM.piKronecker_apply, bellPOVM_apply] using
      (PaperLib.Matrix.POVM.piKronecker (fun _ : Fin n ↦ bellPOVM)).sum_coe_eq_one
  ext p q
  have hpq := congrFun₂ hpi (pairQubitEquiv n p) (pairQubitEquiv n q)
  simp only [Matrix.sum_apply, nBellProjector_apply]
  simpa [Matrix.sum_apply, Matrix.one_apply, (pairQubitEquiv n).injective.eq_iff] using hpq

/-- The $n$-pair Bell-measurement POVM on `((Fin n → Bool) × (Fin n → Bool))`. -/
def nBellPOVM (n : ℕ) :
    PaperLib.Matrix.POVM ((Fin n → Bool) × (Fin n → Bool)) (Fin n → Bool × Bool) ℂ :=
  ⟨nBellProjector, nBellProjector_posSemidef, sum_nBellProjector_eq_one⟩

theorem nBellPOVM_def (n : ℕ) :
    nBellPOVM n = ⟨nBellProjector, nBellProjector_posSemidef, sum_nBellProjector_eq_one⟩ := by rfl

@[simp] theorem nBellPOVM_apply (n : ℕ) (S : Fin n → Bool × Bool) :
    nBellPOVM n S = nBellProjector S := by rfl

/-- Product of Bell eigenvalues `∏_{k=0}^{n-1} pauliBellEigenvalue (x k) (z k) (S k)`. -/
def nPauliBellSign {n : ℕ} (x z : Fin n → Bool) (S : Fin n → Bool × Bool) : ℝ :=
  ∏ k : Fin n, pauliBellEigenvalue (x k) (z k) (S k)

theorem nPauliBellSign_def {n : ℕ} (x z : Fin n → Bool) :
    nPauliBellSign x z =
      fun S : Fin n → Bool × Bool ↦ ∏ k : Fin n, pauliBellEigenvalue (x k) (z k) (S k) := by rfl

@[simp] theorem nPauliBellSign_apply {n : ℕ} (x z : Fin n → Bool) (S : Fin n → Bool × Bool) :
    nPauliBellSign x z S = ∏ k : Fin n, pauliBellEigenvalue (x k) (z k) (S k) := by rfl

/-- Every $n$-pair Bell sign `nPauliBellSign x z S` has absolute value `1`. -/
theorem abs_nPauliBellSign_eq_one {n : ℕ} (x z : Fin n → Bool) (S : Fin n → Bool × Bool) :
    |nPauliBellSign x z S| = 1 := by
  rw [nPauliBellSign_apply, Finset.abs_prod]
  exact Finset.prod_eq_one fun k _ ↦ pauliBellEigenvalue_abs_eq_one (x k) (z k) (S k)

/-- Spectral decomposition of `pauliString x z ⊗ₖ pauliString x z` in the $n$-pair Bell basis. -/
theorem sum_nPauliBellSign_smul_nBellProjector {n : ℕ} (x z : Fin n → Bool) :
    ∑ S : Fin n → Bool × Bool, (nPauliBellSign x z S : ℂ) • nBellProjector S =
      pauliString x z ⊗ₖ pauliString x z := by
  classical
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, nPauliBellSign_apply, nBellProjector_apply,
    smul_eq_mul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun k b ↦ (pauliBellEigenvalue (x k) (z k) b : ℂ) *
    bellProjector b (pairQubitEquiv n (a₁, a₂) k) (pairQubitEquiv n (b₁, b₂) k)]
  have hsite : ∀ k : Fin n,
      (∑ b : Bool × Bool, (pauliBellEigenvalue (x k) (z k) b : ℂ) *
        bellProjector b (pairQubitEquiv n (a₁, a₂) k) (pairQubitEquiv n (b₁, b₂) k)) =
      pauliBitMat (x k) (z k) (finTwoEquiv.symm (a₁ k)) (finTwoEquiv.symm (b₁ k)) *
        pauliBitMat (x k) (z k) (finTwoEquiv.symm (a₂ k)) (finTwoEquiv.symm (b₂ k)) := fun k ↦ by
    simpa [Matrix.sum_apply, Matrix.kronecker_apply, pairQubitEquiv_apply] using congrFun₂
      (sum_pauliBellEigenvalue_smul_bellProjector (x k) (z k))
      (pairQubitEquiv n (a₁, a₂) k) (pairQubitEquiv n (b₁, b₂) k)
  simp_rw [hsite, Finset.prod_mul_distrib, Matrix.kronecker_apply, pauliString_apply]

/-- $n$-pair Bell-measurement expectation identity: for any Hermitian matrix `ρ` on `Fin n → Bool`,
`(nBellPOVM n).expectation (nPauliBellSign x z) (ρ ⊗ₖ ρ) = (Re Tr(P_{x,z} ρ))^2`. -/
theorem nBellPOVM_expectation_nPauliBellSign {n : ℕ} (x z : Fin n → Bool)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : ρ.IsHermitian) :
    (nBellPOVM n).expectation (nPauliBellSign x z) (ρ ⊗ₖ ρ) =
      (Complex.re (pauliString x z * ρ).trace) ^ 2 :=
  expectation_kronecker_eq_re_trace_sq (nBellPOVM n) (nPauliBellSign x z) (pauliString x z) ρ
    (pauliString_isHermitian x z) hρ (sum_nPauliBellSign_smul_nBellProjector x z)

end BellBasis

/-! ### Section 4: Concrete Positive and Negative Density-Matrix Witnesses -/

section Witnesses

/-- Positive witness: for `n = 1`, `α = 9 / 10`, and Pauli-`X`, `pauliPerturbedState` is a
valid density matrix with Pauli-`X` expectation `9 / 10`. -/
theorem pauliPerturbedState_witness_pos :
    (pauliPerturbedState (9 / 10) (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false)).IsDensityMatrix ∧
      (pauliString (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false) *
        pauliPerturbedState (9 / 10) (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false)).trace =
        ((9 / 10 : ℝ) : ℂ) := by
  have hmem : ((fun _ : Fin 1 ↦ true), (fun _ : Fin 1 ↦ false)) ∈ nonIdPauliStrings 1 :=
    (mem_nonIdPauliStrings 1 _).mpr fun h ↦ Bool.noConfusion (congrFun (congrArg Prod.fst h) 0)
  refine ⟨isDensityMatrix_pauliPerturbedState (by norm_num) hmem, ?_⟩
  simp [trace_pauliString_mul_pauliPerturbedState (9 / 10) hmem]

/-- Negative witness: for `n = 1`, `α = 2`, and Pauli-`X`, `pauliPerturbedState` is not positive
semidefinite. -/
theorem not_posSemidef_pauliPerturbedState_two :
    ¬(pauliPerturbedState 2 (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false)).PosSemidef := by
  intro hpsd
  let v : (Fin 1 → Bool) → ℂ := fun b ↦ if b 0 then -1 else 1
  have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ x : Fin 1 → Bool, f x) = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b ↦ f (fun _ ↦ b))
      (fun x ↦ by congr 1; ext i; rw [Subsingleton.elim i 0]; rfl), add_comm]; simp
  have hval : star v ⬝ᵥ
      (pauliPerturbedState 2 (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false)).mulVec v = -1 := by
    simp only [dotProduct, Matrix.mulVec, pauliPerturbedState_apply, pauliString_apply,
      Fin.prod_univ_one]
    simp_rw [hsum1]; simp [v, finTwoEquiv, funext_iff]; norm_num
  have hre : (0 : ℝ) ≤ (-1 : ℂ).re := (RCLike.nonneg_iff.mp (hval ▸ hv)).1
  norm_num at hre

/-- Negative witness: for `n = 1`, `α = 2`, and Pauli-`X`, `pauliPerturbedState` is not a density
matrix. -/
theorem not_isDensityMatrix_pauliPerturbedState_two :
    ¬(pauliPerturbedState 2 (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false)).IsDensityMatrix :=
  fun h ↦ not_posSemidef_pauliPerturbedState_two h.posSemidef

end Witnesses

end QuantumInformation

end
