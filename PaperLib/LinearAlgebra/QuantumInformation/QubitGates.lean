module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Quantum Gate Matrices and Pauli Strings

This module develops single-qubit and multi-qubit quantum gate matrices on
`Matrix Bool Bool ℂ` and `Matrix (Fin n → Bool) (Fin n → Bool) ℂ` under standard Lean axioms:

1. Multi-qubit Hilbert space `QubitSpace`, computational basis kets `ket`, normalization predicate
   `IsNormalizedState`, single-bit flip `bitFlip`, finite Kronecker products `piKronecker`, and
   canonical equivalences `boolEquivFinTwo` and `splitBitEquiv`.
2. Single-qubit gate matrices (`pauliSingleMat`, `hadamardBoolMat`, `phaseSMat`, `tGateMat`) with
   Hermiticity, involution, and unitarity.
3. Multi-qubit site embeddings and tensor operations (`qubitEmbedMat`, `pauliStringMat`,
   `tensorMat`), two-qubit and multi-qubit controlled gates (`cnotMat`, `czMat`, `multiCtrlZMat`,
   `toffoliMat`), algebraic relations, and unitarity.

## Main definitions

- `PaperLib.QuantumInformation.QubitSpace`, `PaperLib.QuantumInformation.ket`,
  `PaperLib.QuantumInformation.IsNormalizedState`, `PaperLib.QuantumInformation.bitFlip`,
  `PaperLib.QuantumInformation.piKronecker`, `PaperLib.QuantumInformation.boolEquivFinTwo`,
  `PaperLib.QuantumInformation.splitBitEquiv`.
- `PaperLib.QuantumInformation.pauliSingleMat`, `PaperLib.QuantumInformation.hadamardBoolMat`,
  `PaperLib.QuantumInformation.phaseSMat`, `PaperLib.QuantumInformation.tGateMat`.
- `PaperLib.QuantumInformation.qubitEmbedMat`, `PaperLib.QuantumInformation.pauliStringMat`,
  `PaperLib.QuantumInformation.tensorMat`, `PaperLib.QuantumInformation.cnotMat`,
  `PaperLib.QuantumInformation.czMat`, `PaperLib.QuantumInformation.multiCtrlZMat`,
  `PaperLib.QuantumInformation.toffoliMat`.

## Main results

- `PaperLib.QuantumInformation.pauliSingleMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.hadamardBoolMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.phaseSMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.tGateMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.tGateMat_mul_self`.
- `PaperLib.QuantumInformation.qubitEmbedMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.pauliStringMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.tensorMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.cnotMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.czMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.multiCtrlZMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.toffoliMat_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.toffoliMat_eq_hadamard_mul_multiCtrlZMat`,
  `PaperLib.QuantumInformation.tGateMat_ne_phaseSMat_and_not_isHermitian`.

## References

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010, ISBN 978-1-107-00217-3, Chapters 2 and 4.
- D. Gottesman, *Stabilizer Codes and Quantum Error Correction*, Ph.D. thesis, California Institute
  of Technology, 1997 (`arXiv:quant-ph/9705052`).
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace PaperLib
namespace QuantumInformation

section BasicQubits

/-- The $n$-qubit computational-basis Hilbert space $\ell^2(\{0, 1\}^n, \mathbb{C})$. -/
abbrev QubitSpace (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

/-- Computational basis vector $|x\rangle \in \mathrm{QubitSpace}(n)$. -/
noncomputable abbrev ket {n : ℕ} (x : Fin n → Bool) : QubitSpace n := EuclideanSpace.single x 1

/-- Coordinate evaluation of a computational basis state `ket x`. -/
lemma ket_apply {n : ℕ} (x y : Fin n → Bool) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket]

/-- Predicate asserting that an $n$-qubit state vector $\psi \in \mathrm{QubitSpace}(n)$ has unit
Euclidean norm. -/
def IsNormalizedState {n : ℕ} (ψ : QubitSpace n) : Prop := ‖ψ‖ = 1

/-- Characterization of `IsNormalizedState` as unit norm `‖ψ‖ = 1`. -/
lemma isNormalizedState_iff {n : ℕ} (ψ : QubitSpace n) :
    IsNormalizedState ψ ↔ ‖ψ‖ = 1 := by rfl

/-- Flip bit `i` of an $n$-bit string `x : Fin n → Bool`. -/
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

@[grind =]
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) (j : Fin n) :
    bitFlip i x j = Function.update x i (!x i) j := by rfl

@[simp]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by simp [bitFlip]

lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by simp [bitFlip, h]

@[simp]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  ext j
  by_cases hj : j = i <;> simp [bitFlip, hj]

/-- Finite tensor (Kronecker) product of a family of matrices indexed by function types. -/
def piKronecker {ι X' X R : Type*} [Fintype ι] [CommSemiring R]
    (A : ι → Matrix X' X R) : Matrix (ι → X') (ι → X) R :=
  Matrix.of fun x' x ↦ ∏ i, A i (x' i) (x i)

@[simp, grind =]
lemma piKronecker_apply {ι X' X R : Type*} [Fintype ι] [CommSemiring R]
    (A : ι → Matrix X' X R) (x' : ι → X') (x : ι → X) :
    piKronecker A x' x = ∏ i, A i (x' i) (x i) := by rfl

/-- Finite Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem piKronecker_one {ι X R : Type*} [Fintype ι] [DecidableEq X] [CommSemiring R] :
    piKronecker (fun _ : ι ↦ (1 : Matrix X X R)) = 1 := by
  ext x y
  rw [piKronecker_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hzero : (∏ j : ι, (1 : Matrix X X R) (x j) (y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp only [hzero, h, ↓reduceIte]

/-- Multiplicativity of `piKronecker` under matrix multiplication. -/
theorem piKronecker_mul {ι X Y Z R : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    [CommSemiring R] (A : ι → Matrix X Y R) (B : ι → Matrix Y Z R) :
    piKronecker A * piKronecker B = piKronecker fun i ↦ A i * B i := by
  ext x z
  simp only [Matrix.mul_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i y ↦ A i (x i) y * B i y (z i)).symm

/-- Conjugate transpose distributes across `piKronecker`. -/
@[simp]
theorem piKronecker_conjTranspose {ι X' X R : Type*} [Fintype ι] [CommSemiring R] [StarRing R]
    (A : ι → Matrix X' X R) :
    (piKronecker A)ᴴ = piKronecker fun i ↦ (A i)ᴴ := by
  ext x x'
  simp [Matrix.conjTranspose_apply, star_prod]

/-- Matrix trace factors multiplicatively across `piKronecker`. -/
theorem trace_piKronecker {ι X R : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [CommSemiring R]
    (A : ι → Matrix X X R) :
    (piKronecker A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, piKronecker_apply]
  exact (Fintype.prod_sum fun i x ↦ A i x x).symm

end BasicQubits

section IndexEquivs

/-- Canonical bijection between `Bool` and `Fin 2` sending `false ↦ 0` and `true ↦ 1`. -/
@[expose]
def boolEquivFinTwo : Bool ≃ Fin 2 := finTwoEquiv.symm

/-- Definitional expansion of `boolEquivFinTwo`. -/
lemma boolEquivFinTwo_def : boolEquivFinTwo = finTwoEquiv.symm := by rfl

@[simp, grind =] lemma boolEquivFinTwo_false : boolEquivFinTwo false = 0 := by rfl

@[simp, grind =] lemma boolEquivFinTwo_true : boolEquivFinTwo true = 1 := by rfl

@[simp, grind =] lemma boolEquivFinTwo_symm_zero : boolEquivFinTwo.symm 0 = false := by rfl

@[simp, grind =] lemma boolEquivFinTwo_symm_one : boolEquivFinTwo.symm 1 = true := by rfl

/-- Canonical equivalence splitting an `(n + m)`-bit string into its `n`-bit prefix and `m`-bit
suffix via `Fin.castAdd m`, `Fin.natAdd n`, and `Fin.append`. -/
@[expose]
def splitBitEquiv (n m : ℕ) :
    (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun x := (fun i ↦ x (Fin.castAdd m i), fun j ↦ x (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  right_inv p := by ext i <;> simp

/-- Definitional expansion of `splitBitEquiv`. -/
lemma splitBitEquiv_def (n m : ℕ) :
    splitBitEquiv n m =
      { toFun := fun x ↦ (fun i ↦ x (Fin.castAdd m i), fun j ↦ x (Fin.natAdd n j))
        invFun := fun p ↦ Fin.append p.1 p.2
        left_inv := fun x ↦ by
          ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
        right_inv := fun p ↦ by ext i <;> simp } := by rfl

@[simp, grind =]
lemma splitBitEquiv_apply_fst (n m : ℕ) (x : Fin (n + m) → Bool) :
    (splitBitEquiv n m x).1 = fun i ↦ x (Fin.castAdd m i) := by rfl

@[simp, grind =]
lemma splitBitEquiv_apply_snd (n m : ℕ) (x : Fin (n + m) → Bool) :
    (splitBitEquiv n m x).2 = fun j ↦ x (Fin.natAdd n j) := by rfl

@[simp, grind =]
lemma splitBitEquiv_symm_apply (n m : ℕ) (p : (Fin n → Bool) × (Fin m → Bool)) :
    (splitBitEquiv n m).symm p = Fin.append p.1 p.2 := by rfl

end IndexEquivs

section SingleQubitGates

/-- Single-qubit Pauli matrices on `Bool`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`, where
`Y false true = -i` and `Y true false = i`. -/
noncomputable def pauliSingleMat (a : Fin 4) : Matrix Bool Bool ℂ :=
  match a with
  | 0 => 1
  | 1 => Matrix.of fun | false, true => 1 | true, false => 1 | _, _ => 0
  | 2 => Matrix.of fun | false, true => -Complex.I | true, false => Complex.I | _, _ => 0
  | 3 => Matrix.of fun | false, false => 1 | true, true => -1 | _, _ => 0

/-- Definitional expansion of `pauliSingleMat`. -/
lemma pauliSingleMat_def (a : Fin 4) :
    pauliSingleMat a =
      match a with
      | 0 => 1
      | 1 => Matrix.of fun | false, true => 1 | true, false => 1 | _, _ => 0
      | 2 => Matrix.of fun | false, true => -Complex.I | true, false => Complex.I | _, _ => 0
      | 3 => Matrix.of fun | false, false => 1 | true, true => -1 | _, _ => 0 := by rfl

@[simp, grind =] lemma pauliSingleMat_zero : pauliSingleMat 0 = 1 := by rfl

@[simp, grind =] lemma pauliSingleMat_one_false_false : pauliSingleMat 1 false false = 0 := by rfl

@[simp, grind =] lemma pauliSingleMat_one_false_true : pauliSingleMat 1 false true = 1 := by rfl

@[simp, grind =] lemma pauliSingleMat_one_true_false : pauliSingleMat 1 true false = 1 := by rfl

@[simp, grind =] lemma pauliSingleMat_one_true_true : pauliSingleMat 1 true true = 0 := by rfl

@[simp, grind =] lemma pauliSingleMat_two_false_false : pauliSingleMat 2 false false = 0 := by rfl

@[simp, grind =]
lemma pauliSingleMat_two_false_true : pauliSingleMat 2 false true = -Complex.I := by rfl

@[simp, grind =]
lemma pauliSingleMat_two_true_false : pauliSingleMat 2 true false = Complex.I := by rfl

@[simp, grind =] lemma pauliSingleMat_two_true_true : pauliSingleMat 2 true true = 0 := by rfl

@[simp, grind =] lemma pauliSingleMat_three_false_false : pauliSingleMat 3 false false = 1 := by rfl

@[simp, grind =] lemma pauliSingleMat_three_false_true : pauliSingleMat 3 false true = 0 := by rfl

@[simp, grind =] lemma pauliSingleMat_three_true_false : pauliSingleMat 3 true false = 0 := by rfl

@[simp, grind =] lemma pauliSingleMat_three_true_true : pauliSingleMat 3 true true = -1 := by rfl

/-- Every single-qubit Pauli matrix `pauliSingleMat a` is Hermitian. -/
theorem pauliSingleMat_isHermitian (a : Fin 4) : (pauliSingleMat a).IsHermitian := by
  fin_cases a
  · exact Matrix.isHermitian_one
  all_goals ext b c; cases b <;> cases c <;> simp

@[simp]
lemma pauliSingleMat_conjTranspose (a : Fin 4) : (pauliSingleMat a)ᴴ = pauliSingleMat a :=
  (pauliSingleMat_isHermitian a).eq

/-- Every single-qubit Pauli matrix is an involution: `pauliSingleMat a * pauliSingleMat a = 1`. -/
@[simp]
theorem pauliSingleMat_mul_self (a : Fin 4) :
    pauliSingleMat a * pauliSingleMat a = 1 := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Every single-qubit Pauli matrix belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem pauliSingleMat_mem_unitaryGroup (a : Fin 4) :
    pauliSingleMat a ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliSingleMat_conjTranspose,
    pauliSingleMat_mul_self]

/-- Single-qubit Hadamard matrix on `Bool`. -/
noncomputable def hadamardBoolMat : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = true ∧ c = true then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- Definitional expansion of `hadamardBoolMat`. -/
lemma hadamardBoolMat_def :
    hadamardBoolMat =
      Matrix.of fun b c ↦
        if b = true ∧ c = true then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rfl

@[simp, grind =]
lemma hadamardBoolMat_apply (b c : Bool) :
    hadamardBoolMat b c =
      if b = true ∧ c = true then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rfl

/-- `hadamardBoolMat` is Hermitian. -/
theorem hadamardBoolMat_isHermitian : hadamardBoolMat.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [hadamardBoolMat_apply]

@[simp]
lemma hadamardBoolMat_conjTranspose : hadamardBoolMatᴴ = hadamardBoolMat :=
  hadamardBoolMat_isHermitian.eq

/-- `hadamardBoolMat` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem hadamardBoolMat_mem_unitaryGroup : hadamardBoolMat ∈ Matrix.unitaryGroup Bool ℂ := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamardBoolMat_conjTranspose]
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, hadamardBoolMat_apply, h2]
  ring

/-- `hadamardBoolMat` is an involution: `hadamardBoolMat * hadamardBoolMat = 1`. -/
@[simp]
theorem hadamardBoolMat_mul_self : hadamardBoolMat * hadamardBoolMat = 1 := by
  have h := hadamardBoolMat_mem_unitaryGroup.2
  rwa [Matrix.star_eq_conjTranspose, hadamardBoolMat_conjTranspose] at h

/-- Single-qubit phase gate $S = \mathrm{diag}(1, i)$ on `Bool`. -/
noncomputable def phaseSMat : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.I else 1

/-- Definitional expansion of `phaseSMat`. -/
lemma phaseSMat_def : phaseSMat = Matrix.diagonal fun b ↦ if b then Complex.I else 1 := by rfl

/-- Entrywise evaluation of `phaseSMat`. -/
@[simp, grind =]
lemma phaseSMat_apply (b c : Bool) :
    phaseSMat b c = if b = c then (if b then Complex.I else 1) else 0 := by
  rw [phaseSMat_def, Matrix.diagonal_apply]

/-- `phaseSMat` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem phaseSMat_mem_unitaryGroup : phaseSMat ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [phaseSMat_def, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;> ext b <;> cases b <;> simp

/-- Squaring the phase gate yields Pauli-$Z$: `phaseSMat * phaseSMat = pauliSingleMat 3`. -/
@[simp]
theorem phaseSMat_mul_self : phaseSMat * phaseSMat = pauliSingleMat 3 := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Single-qubit $T$ ($\pi/8$) gate $T = \mathrm{diag}(1, e^{i\pi/4})$ on `Bool`. -/
noncomputable def tGateMat : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.exp (Complex.I * Real.pi / 4) else 1

/-- Definitional expansion of `tGateMat`. -/
lemma tGateMat_def :
    tGateMat = Matrix.diagonal fun b ↦ if b then Complex.exp (Complex.I * Real.pi / 4) else 1 := by
      rfl

/-- Entrywise evaluation of `tGateMat`. -/
@[simp, grind =]
lemma tGateMat_apply (b c : Bool) :
    tGateMat b c =
      if b = c then (if b then Complex.exp (Complex.I * Real.pi / 4) else 1) else 0 := by
  rw [tGateMat_def, Matrix.diagonal_apply]

private lemma star_exp_I_mul_pi_div_four :
    star (Complex.exp (Complex.I * Real.pi / 4)) = Complex.exp (-Complex.I * Real.pi / 4) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofNat]

/-- Explicit diagonal form of `tGateMatᴴ`. -/
theorem tGateAdjointMat_eq_diagonal :
    tGateMatᴴ =
      Matrix.diagonal fun b ↦ if b then Complex.exp (-Complex.I * Real.pi / 4) else 1 := by
  rw [tGateMat_def, Matrix.diagonal_conjTranspose]
  congr 1; ext b; cases b
  · simp
  · simpa using star_exp_I_mul_pi_div_four

/-- `tGateMat` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem tGateMat_mem_unitaryGroup : tGateMat ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [tGateMat_def, Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;> ext b <;> cases b <;> simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply,
    ite_true, Bool.false_eq_true, ite_false, star_one, mul_one, star_exp_I_mul_pi_div_four,
    ← Complex.exp_add]
  · rw [show (-Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 : ℂ) = 0 by ring, Complex.exp_zero]
  · rw [show (Complex.I * Real.pi / 4 + -Complex.I * Real.pi / 4 : ℂ) = 0 by ring, Complex.exp_zero]

/-- Squaring the $T$ gate yields the phase gate $S$: `tGateMat * tGateMat = phaseSMat`. -/
@[simp]
theorem tGateMat_mul_self : tGateMat * tGateMat = phaseSMat := by
  ext b c
  cases b <;> cases c
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · rw [Matrix.mul_apply, Fintype.sum_bool]
    simp only [tGateMat_apply, phaseSMat_apply, ↓reduceIte, Bool.false_eq_true, mul_zero]
    rw [← Complex.exp_add, show (Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 : ℂ) =
      (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp

end SingleQubitGates

section MultiQubitGates

/-- Embed a single-qubit matrix `A : Matrix Bool Bool ℂ` at qubit index `i : Fin n` inside the
`n`-qubit matrix algebra. -/
def qubitEmbedMat {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0

@[simp, grind =]
lemma qubitEmbedMat_apply {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    qubitEmbedMat i A x y = if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0 := by rfl

private lemma sum_qubitEmbedMat_mul {n : ℕ} (j : Fin n) (A : Matrix Bool Bool ℂ)
    (N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (qubitEmbedMat j A * N) x y = ∑ b : Bool, A (x j) b * N (Function.update x j b) y := by
  let g : Bool → Fin n → Bool := fun b ↦ Function.update x j b
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ))]
  · rw [Finset.sum_image (fun b₁ _ b₂ _ hb ↦ by simpa [g] using congrFun hb j)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hgj : ∀ k, k ≠ j → x k = g b k := fun k hk ↦ (Function.update_of_ne hk b x).symm
    simp only [qubitEmbedMat_apply, eq_true hgj, ↓reduceIte, g, Function.update_self]
  · intro z _ hz
    have hnot : ¬ ∀ k, k ≠ j → x k = z k := fun h ↦ hz (Finset.mem_image.mpr ⟨z j,
      Finset.mem_univ _, funext fun k ↦ if hk : k = j then by subst hk; simp [g]
        else by simp [g, hk, h k hk]⟩)
    simp only [qubitEmbedMat_apply, eq_false hnot, ↓reduceIte, zero_mul]

private lemma sum_mul_qubitEmbedMat {n : ℕ} (j : Fin n) (B : Matrix Bool Bool ℂ)
    (N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (N * qubitEmbedMat j B) x y = ∑ c : Bool, N x (Function.update y j c) * B c (y j) := by
  let g : Bool → Fin n → Bool := fun c ↦ Function.update y j c
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ))]
  · rw [Finset.sum_image (fun c₁ _ c₂ _ hc ↦ by simpa [g] using congrFun hc j)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hgj : ∀ k, k ≠ j → g c k = y k := fun k hk ↦ Function.update_of_ne hk c y
    simp only [qubitEmbedMat_apply, eq_true hgj, ↓reduceIte, g, Function.update_self]
  · intro w _ hw
    have hnot : ¬ ∀ k, k ≠ j → w k = y k := fun h ↦ hw (Finset.mem_image.mpr ⟨w j,
      Finset.mem_univ _, funext fun k ↦ if hk : k = j then by subst hk; simp [g]
        else by simp [g, hk, h k hk]⟩)
    simp only [qubitEmbedMat_apply, eq_false hnot, ↓reduceIte, mul_zero]

private lemma qubitEmbedMat_mul_mul_qubitEmbedMat_apply {n : ℕ} (j : Fin n)
    (A B : Matrix Bool Bool ℂ) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x y : Fin n → Bool) :
    (qubitEmbedMat j A * M * qubitEmbedMat j B) x y =
      ∑ b : Bool, ∑ c : Bool,
        A (x j) b * M (Function.update x j b) (Function.update y j c) * B c (y j) := by
  rw [sum_mul_qubitEmbedMat]
  simp_rw [sum_qubitEmbedMat_mul, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm


/-- Embedding the identity matrix on `Bool` produces the `n`-qubit identity matrix. -/
@[simp]
theorem qubitEmbedMat_one {n : ℕ} (i : Fin n) :
    qubitEmbedMat i (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  rw [qubitEmbedMat_apply, Matrix.one_apply]
  by_cases hother : ∀ j, j ≠ i → x j = y j
  · have hxy : (x = y) ↔ x i = y i :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun j ↦ if hj : j = i then hj ▸ h else hother j hj⟩
    simp [eq_true hother, Matrix.one_apply, hxy]
  · have hne : x ≠ y := fun h ↦ hother fun j _ ↦ congrFun h j
    simp [eq_false hother, hne]

/-- Single-qubit site embedding preserves matrix multiplication. -/
@[simp]
theorem qubitEmbedMat_mul {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    qubitEmbedMat i (A * B) = qubitEmbedMat i A * qubitEmbedMat i B := by
  ext x y
  rw [sum_qubitEmbedMat_mul, qubitEmbedMat_apply]
  by_cases hother : ∀ j, j ≠ i → x j = y j
  · have hupd (b : Bool) : ∀ j, j ≠ i → Function.update x i b j = y j :=
      fun j hj ↦ by rw [Function.update_of_ne hj]; exact hother j hj
    simp only [eq_true hother, ↓reduceIte, Matrix.mul_apply, qubitEmbedMat_apply,
      eq_true (hupd _), Function.update_self]
  · simp only [eq_false hother, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hnot : ¬ ∀ j, j ≠ i → Function.update x i b j = y j := fun h ↦
      hother fun j hj ↦ by simpa [Function.update_of_ne hj] using h j hj
    simp only [qubitEmbedMat_apply, eq_false hnot, ↓reduceIte, mul_zero]

/-- Single-qubit site embedding commutes with conjugate transpose. -/
@[simp]
theorem qubitEmbedMat_conjTranspose {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) :
    qubitEmbedMat i Aᴴ = (qubitEmbedMat i A)ᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, qubitEmbedMat_apply]
  have hiff : (∀ j, j ≠ i → x j = y j) ↔ (∀ j, j ≠ i → y j = x j) :=
    ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ i → x j = y j
  · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
  · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte, star_zero]

private lemma qubitEmbedMat_mul_of_ne_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    (qubitEmbedMat i A * qubitEmbedMat j B) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  rw [sum_qubitEmbedMat_mul]
  by_cases hother : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [eq_true hother, ↓reduceIte]
    rw [Finset.sum_eq_single (y i)]
    · have h1 : ∀ k, k ≠ j → Function.update x i (y i) k = y k := fun k hkj ↦ by
        by_cases hki : k = i
        · subst hki; exact Function.update_self k (y k) x
        · rw [Function.update_of_ne hki]; exact hother k hki hkj
      simp only [qubitEmbedMat_apply, eq_true h1, ↓reduceIte,
        Function.update_of_ne hij.symm]
    · intro b _ hb
      have hnot : ¬ ∀ k, k ≠ j → Function.update x i b k = y k := fun h ↦ hb <| by
        simpa [Function.update_self] using h i hij
      simp only [qubitEmbedMat_apply, eq_false hnot, ↓reduceIte, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [eq_false hother, ↓reduceIte]
    push Not at hother
    obtain ⟨k, hki, hkj, hxy⟩ := hother
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hnot : ¬ ∀ r, r ≠ j → Function.update x i b r = y r := fun h ↦ hxy <| by
      simpa [Function.update_of_ne hki] using h k hkj
    simp only [qubitEmbedMat_apply, eq_false hnot, ↓reduceIte, mul_zero]

/-- Single-qubit embeddings on distinct sites commute. -/
theorem commute_qubitEmbedMat_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    Commute (qubitEmbedMat i A) (qubitEmbedMat j B) := by
  ext x y
  change (qubitEmbedMat i A * qubitEmbedMat j B) x y =
    (qubitEmbedMat j B * qubitEmbedMat i A) x y
  rw [qubitEmbedMat_mul_of_ne_apply hij, qubitEmbedMat_mul_of_ne_apply hij.symm]
  have hiff : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ (∀ k, k ≠ j → k ≠ i → x k = y k) :=
    ⟨fun h k hkj hki ↦ h k hki hkj, fun h k hki hkj ↦ h k hkj hki⟩
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte, mul_comm]
  · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte]

/-- Single-qubit embedding of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.qubitEmbedMat {n : ℕ} (i : Fin n) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (qubitEmbedMat i A).IsHermitian := by
  rw [Matrix.IsHermitian, ← qubitEmbedMat_conjTranspose, hA.eq]

/-- Single-qubit embedding of a unitary matrix is unitary. -/
theorem qubitEmbedMat_mem_unitaryGroup {n : ℕ} (i : Fin n) {U : Matrix Bool Bool ℂ}
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    qubitEmbedMat i U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← qubitEmbedMat_conjTranspose,
    ← qubitEmbedMat_mul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [hU, qubitEmbedMat_one]

/-- Multi-qubit Pauli string matrix $\bigotimes_{i=0}^{n-1} P_{u_i}$ indexed by
`u : Fin n → Fin 4`. -/
noncomputable def pauliStringMat {n : ℕ} (u : Fin n → Fin 4) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  piKronecker fun i ↦ pauliSingleMat (u i)

/-- Definitional expansion of `pauliStringMat`. -/
lemma pauliStringMat_def {n : ℕ} (u : Fin n → Fin 4) :
    pauliStringMat u = piKronecker fun i ↦ pauliSingleMat (u i) := by rfl

/-- Entrywise evaluation of `pauliStringMat`. -/
@[simp, grind =]
lemma pauliStringMat_apply {n : ℕ} (u : Fin n → Fin 4) (x y : Fin n → Bool) :
    pauliStringMat u x y = ∏ i, pauliSingleMat (u i) (x i) (y i) := by
  rw [pauliStringMat_def, piKronecker_apply]

/-- The all-zero Pauli string yields the `n`-qubit identity matrix. -/
@[simp]
theorem pauliStringMat_zero {n : ℕ} : pauliStringMat (0 : Fin n → Fin 4) = 1 := by
  rw [pauliStringMat_def]
  simp [pauliSingleMat_zero]

/-- A single-site Pauli string `Function.update 0 i a` equals `qubitEmbedMat i (pauliSingleMat a)`.
-/
theorem pauliStringMat_single {n : ℕ} (i : Fin n) (a : Fin 4) :
    pauliStringMat (Function.update (0 : Fin n → Fin 4) i a) =
      qubitEmbedMat i (pauliSingleMat a) := by
  ext x y
  rw [pauliStringMat_apply, qubitEmbedMat_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i,
    Function.update_self]
  split_ifs with h
  · have hprod : (∏ j : {j : Fin n // j ≠ i},
        pauliSingleMat (Function.update (0 : Fin n → Fin 4) i a j.val)
          (x j.val) (y j.val)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        simp [Function.update_of_ne j.property, h j.val j.property]
    rw [hprod, mul_one]
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have hprod : (∏ k : {k : Fin n // k ≠ i},
        pauliSingleMat (Function.update (0 : Fin n → Fin 4) i a k.val)
          (x k.val) (y k.val)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : {k : Fin n // k ≠ i})) <| by
        simp [Function.update_of_ne hj, hne]
    rw [hprod, mul_zero]

/-- Conjugate transpose of any Pauli string matrix equals itself. -/
@[simp]
theorem pauliStringMat_conjTranspose {n : ℕ} (u : Fin n → Fin 4) :
    (pauliStringMat u)ᴴ = pauliStringMat u := by
  rw [pauliStringMat_def, piKronecker_conjTranspose]
  congr 1; funext i; exact pauliSingleMat_conjTranspose (u i)

/-- Every Pauli string matrix is Hermitian. -/
theorem pauliStringMat_isHermitian {n : ℕ} (u : Fin n → Fin 4) :
    (pauliStringMat u).IsHermitian :=
  pauliStringMat_conjTranspose u

/-- Every Pauli string matrix is an involution: `pauliStringMat u * pauliStringMat u = 1`. -/
@[simp]
theorem pauliStringMat_mul_self {n : ℕ} (u : Fin n → Fin 4) :
    pauliStringMat u * pauliStringMat u = 1 := by
  rw [pauliStringMat_def, piKronecker_mul]
  simp only [pauliSingleMat_mul_self]
  exact piKronecker_one

/-- Every Pauli string matrix belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem pauliStringMat_mem_unitaryGroup {n : ℕ} (u : Fin n → Fin 4) :
    pauliStringMat u ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliStringMat_conjTranspose,
    pauliStringMat_mul_self]

/-- Tensor product $A \otimes B$ of an `n`-qubit matrix `A` and an `m`-qubit matrix `B`, reindexed
to `(Fin (n + m) → Bool)` via `splitBitEquiv n m`. -/
def tensorMat {n m : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix (Fin (n + m) → Bool) (Fin (n + m) → Bool) ℂ :=
  (A ⊗ₖ B).submatrix (splitBitEquiv n m) (splitBitEquiv n m)

/-- Definitional expansion of `tensorMat`. -/
lemma tensorMat_def {n m : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    tensorMat A B = (A ⊗ₖ B).submatrix (splitBitEquiv n m) (splitBitEquiv n m) := by rfl

/-- Entrywise evaluation of `tensorMat`. -/
@[simp, grind =]
lemma tensorMat_apply {n m : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (x y : Fin (n + m) → Bool) :
    tensorMat A B x y =
      A (fun i ↦ x (Fin.castAdd m i)) (fun i ↦ y (Fin.castAdd m i)) *
        B (fun j ↦ x (Fin.natAdd n j)) (fun j ↦ y (Fin.natAdd n j)) := by rfl

/-- Tensor product of identity matrices is the identity matrix on `n + m` qubits. -/
@[simp]
theorem tensorMat_one {n m : ℕ} :
    tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) = 1 := by
  rw [tensorMat_def, Matrix.one_kronecker_one]
  ext x y; simp [Matrix.one_apply]

/-- Multiplicativity of `tensorMat`: `(A₁ ⊗ B₁) * (A₂ ⊗ B₂) = (A₁ * A₂) ⊗ (B₁ * B₂)`. -/
theorem tensorMat_mul {n m : ℕ} (A₁ A₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B₁ B₂ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    tensorMat A₁ B₁ * tensorMat A₂ B₂ = tensorMat (A₁ * A₂) (B₁ * B₂) := by
  rw [tensorMat_def, tensorMat_def, tensorMat_def, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]

/-- Conjugate transpose distributes over `tensorMat`. -/
@[simp]
theorem tensorMat_conjTranspose {n m : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (tensorMat A B)ᴴ = tensorMat Aᴴ Bᴴ := by
  rw [tensorMat_def, tensorMat_def, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

/-- Tensor product of unitary matrices is unitary. -/
theorem tensorMat_mem_unitaryGroup {n m : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ) :
    tensorMat A B ∈ Matrix.unitaryGroup (Fin (n + m) → Bool) ℂ := by
  rw [tensorMat_def, Matrix.submatrix_equiv_mem_unitary]
  exact Matrix.kronecker_mem_unitary hA hB

/-- Appending two Pauli strings corresponds to taking the tensor product of their matrices. -/
theorem pauliStringMat_append {n m : ℕ} (u : Fin n → Fin 4) (v : Fin m → Fin 4) :
    pauliStringMat (Fin.append u v) = tensorMat (pauliStringMat u) (pauliStringMat v) := by
  ext x y
  rw [pauliStringMat_apply, tensorMat_apply, pauliStringMat_apply, pauliStringMat_apply,
    Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
  · exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.append_right]

private def cnotBitMap {n : ℕ} (ctrl tgt : Fin n) (y : Fin n → Bool) : Fin n → Bool :=
  if y ctrl then bitFlip tgt y else y

private lemma cnotBitMap_involutive {n : ℕ} {ctrl tgt : Fin n} (hct : ctrl ≠ tgt) :
    Function.Involutive (cnotBitMap ctrl tgt) := by
  intro y
  by_cases hc : y ctrl
  · have hflip : bitFlip tgt y ctrl = true := by rw [bitFlip_ne y hct, hc]
    simp [cnotBitMap, hc, hflip]
  · simp [cnotBitMap, hc]

/-- Controlled-NOT gate matrix on `n` qubits with distinct control `ctrl` and target `tgt`. -/
noncomputable def cnotMat {n : ℕ} (ctrl tgt : Fin n) (_hct : ctrl ≠ tgt) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if x = (if y ctrl then bitFlip tgt y else y) then 1 else 0

/-- Definitional expansion of `cnotMat`. -/
lemma cnotMat_def {n : ℕ} (ctrl tgt : Fin n) (hct : ctrl ≠ tgt) :
    cnotMat ctrl tgt hct =
      Matrix.of fun x y ↦ if x = (if y ctrl then bitFlip tgt y else y) then 1 else 0 := by rfl

/-- Entrywise evaluation of `cnotMat`. -/
@[simp, grind =]
lemma cnotMat_apply {n : ℕ} (ctrl tgt : Fin n) (hct : ctrl ≠ tgt) (x y : Fin n → Bool) :
    cnotMat ctrl tgt hct x y = if x = (if y ctrl then bitFlip tgt y else y) then 1 else 0 := by rfl

/-- Every `cnotMat` gate is Hermitian. -/
theorem cnotMat_isHermitian {n : ℕ} (ctrl tgt : Fin n) (hct : ctrl ≠ tgt) :
    (cnotMat ctrl tgt hct).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, cnotMat_apply, cnotMat_apply]
  have hiff : y = cnotBitMap ctrl tgt x ↔ x = cnotBitMap ctrl tgt y :=
    eq_comm.trans (cnotBitMap_involutive hct).eq_iff
  change star (if y = cnotBitMap ctrl tgt x then (1 : ℂ) else 0) =
    if x = cnotBitMap ctrl tgt y then 1 else 0
  by_cases h1 : y = cnotBitMap ctrl tgt x
  · have h2 := hiff.mp h1
    simp only [eq_true h1, eq_true h2, ↓reduceIte, star_one]
  · have h2 : x ≠ cnotBitMap ctrl tgt y := mt hiff.mpr h1
    simp only [eq_false h1, eq_false h2, ↓reduceIte, star_zero]

/-- Conjugate transpose of `cnotMat` equals itself. -/
@[simp]
lemma cnotMat_conjTranspose {n : ℕ} (ctrl tgt : Fin n) (hct : ctrl ≠ tgt) :
    (cnotMat ctrl tgt hct)ᴴ = cnotMat ctrl tgt hct :=
  (cnotMat_isHermitian ctrl tgt hct).eq

/-- `cnotMat` is an involution: `cnotMat ctrl tgt hct * cnotMat ctrl tgt hct = 1`. -/
@[simp]
theorem cnotMat_mul_self {n : ℕ} (ctrl tgt : Fin n) (hct : ctrl ≠ tgt) :
    cnotMat ctrl tgt hct * cnotMat ctrl tgt hct = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (cnotBitMap ctrl tgt z)]
  · have hzz : cnotMat ctrl tgt hct (cnotBitMap ctrl tgt z) z = 1 := by
      simp [cnotMat_apply, cnotBitMap]
    rw [hzz, mul_one, cnotMat_apply]
    change (if x = cnotBitMap ctrl tgt (cnotBitMap ctrl tgt z) then (1 : ℂ) else 0) = _
    rw [cnotBitMap_involutive hct z]
  · intro y _ hy
    have hne : cnotMat ctrl tgt hct y z = 0 := by
      rw [cnotMat_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
    rw [hne, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every `cnotMat` gate belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem cnotMat_mem_unitaryGroup {n : ℕ} (ctrl tgt : Fin n) (hct : ctrl ≠ tgt) :
    cnotMat ctrl tgt hct ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cnotMat_conjTranspose,
    cnotMat_mul_self]

/-- Controlled-$Z$ gate matrix on `n` qubits for distinct sites `i` and `j`. -/
noncomputable def czMat {n : ℕ} (i j : Fin n) (_hij : i ≠ j) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x i && x j then -1 else 1

/-- Definitional expansion of `czMat`. -/
lemma czMat_def {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    czMat i j hij = Matrix.diagonal fun x ↦ if x i && x j then -1 else 1 := by rfl

/-- Entrywise evaluation of `czMat`. -/
@[simp, grind =]
lemma czMat_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x y : Fin n → Bool) :
    czMat i j hij x y = if x = y then (if x i && x j then -1 else 1) else 0 := by
  rw [czMat_def, Matrix.diagonal_apply]

/-- Every `czMat` gate is Hermitian. -/
theorem czMat_isHermitian {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (czMat i j hij).IsHermitian := by
  rw [czMat_def]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ <| funext fun x ↦ by
    cases hxi : x i <;> cases hxj : x j <;> simp [hxi, hxj]

/-- Conjugate transpose of `czMat` equals itself. -/
@[simp]
lemma czMat_conjTranspose {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (czMat i j hij)ᴴ = czMat i j hij :=
  (czMat_isHermitian i j hij).eq

/-- `czMat` is an involution: `czMat i j hij * czMat i j hij = 1`. -/
@[simp]
theorem czMat_mul_self {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    czMat i j hij * czMat i j hij = 1 := by
  rw [czMat_def, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy; cases hxi : x i <;> cases hxj : x j <;> simp [hxi, hxj]
  · simp [hxy]

/-- Every `czMat` gate belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem czMat_mem_unitaryGroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    czMat i j hij ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, czMat_conjTranspose,
    czMat_mul_self]


/-- Conjugating `cnotMat i j hij` by `hadamardBoolMat` on the target qubit `j` yields
`czMat i j hij`. -/
theorem hadamardBoolMat_mul_cnotMat_mul_hadamardBoolMat {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    qubitEmbedMat j hadamardBoolMat * cnotMat i j hij * qubitEmbedMat j hadamardBoolMat =
      czMat i j hij := by
  ext x y
  rw [qubitEmbedMat_mul_mul_qubitEmbedMat_apply]
  by_cases hother : ∀ k, k ≠ j → x k = y k
  · have hcond (b c : Bool) :
        (Function.update x j b =
            if (Function.update y j c) i then bitFlip j (Function.update y j c)
            else Function.update y j c) ↔
          b = (if x i then !c else c) := by
      have hyi : Function.update y j c i = x i := by
        rw [Function.update_of_ne hij, hother i hij]
      rw [hyi]
      constructor
      · intro h
        have hj := congrFun h j
        by_cases hxi : x i
        · simp only [eq_true hxi, ↓reduceIte, Function.update_self, bitFlip_same] at hj ⊢
          exact hj
        · simp only [eq_false hxi, ↓reduceIte, Function.update_self] at hj ⊢
          exact hj
      · intro hb
        ext k
        by_cases hk : k = j
        · subst hk; by_cases hxi : x i <;> simp [hxi, hb]
        · by_cases hxi : x i <;>
            simp [hxi, bitFlip_ne _ hk, Function.update_of_ne hk, hother k hk]
    have hterm (b c : Bool) :
        hadamardBoolMat (x j) b *
            cnotMat i j hij (Function.update x j b) (Function.update y j c) *
            hadamardBoolMat c (y j) =
          if b = (if x i then !c else c) then
            hadamardBoolMat (x j) b * hadamardBoolMat c (y j)
          else 0 := by
      rw [cnotMat_apply]
      by_cases hbc : b = (if x i then !c else c)
      · simp [eq_true ((hcond b c).mpr hbc), eq_true hbc]
      · simp [eq_false (mt (hcond b c).mp hbc), eq_false hbc]
    simp_rw [hterm]
    have hxy_iff : x = y ↔ x j = y j :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun k ↦ if hk : k = j then hk ▸ h else hother k hk⟩
    by_cases hj : x j = y j
    · simp only [czMat_apply, eq_true (hxy_iff.mpr hj), ↓reduceIte]
      rw [hj]
      cases x i <;> cases y j <;>
        norm_num [Fintype.sum_bool, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp only [czMat_apply, eq_false (mt hxy_iff.mp hj), ↓reduceIte]
      cases hxi : x i <;> cases hxj : x j <;> cases hyj : y j
      all_goals
        first
        | (rw [hxj, hyj] at hj; exact absurd rfl hj)
        | norm_num [hxi, hxj, hyj, Fintype.sum_bool, ← mul_inv, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have hne : x ≠ y := fun h ↦ hother fun k _ ↦ congrFun h k
    simp only [czMat_apply, eq_false hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have hne' : Function.update x j b ≠
        if (Function.update y j c) i then bitFlip j (Function.update y j c)
        else Function.update y j c := by
      intro heq
      refine hother fun k hk ↦ ?_
      have hk' := congrFun heq k
      by_cases hci : Function.update y j c i
      · simpa [hci, bitFlip_ne _ hk, Function.update_of_ne hk] using hk'
      · simpa [hci, Function.update_of_ne hk] using hk'
    simp [cnotMat_apply, hne']

/-- Multi-controlled-$Z$ gate on `n` qubits: applies `-1` to `|1...1⟩` when `0 < n` and `+1` to
all other computational basis states. -/
noncomputable def multiCtrlZMat (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if 0 < n ∧ ∀ i, x i = true then -1 else 1

/-- Definitional expansion of `multiCtrlZMat`. -/
lemma multiCtrlZMat_def (n : ℕ) :
    multiCtrlZMat n = Matrix.diagonal fun x ↦ if 0 < n ∧ ∀ i, x i = true then -1 else 1 := by rfl

/-- Entrywise evaluation of `multiCtrlZMat`. -/
@[simp, grind =]
lemma multiCtrlZMat_apply (n : ℕ) (x y : Fin n → Bool) :
    multiCtrlZMat n x y =
      if x = y then (if 0 < n ∧ ∀ i, x i = true then -1 else 1) else 0 := by
  rw [multiCtrlZMat_def, Matrix.diagonal_apply]

/-- `multiCtrlZMat n` is Hermitian for every `n`. -/
theorem multiCtrlZMat_isHermitian (n : ℕ) : (multiCtrlZMat n).IsHermitian := by
  rw [multiCtrlZMat_def]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ <| funext fun x ↦ by
    by_cases h : 0 < n ∧ ∀ i, x i = true <;> simp [h]

/-- Conjugate transpose of `multiCtrlZMat n` equals itself. -/
@[simp]
lemma multiCtrlZMat_conjTranspose (n : ℕ) : (multiCtrlZMat n)ᴴ = multiCtrlZMat n :=
  (multiCtrlZMat_isHermitian n).eq

/-- `multiCtrlZMat n` is an involution for every `n`. -/
@[simp]
theorem multiCtrlZMat_mul_self (n : ℕ) : multiCtrlZMat n * multiCtrlZMat n = 1 := by
  rw [multiCtrlZMat_def, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy; by_cases h : 0 < n ∧ ∀ i, x i = true <;> simp [h]
  · simp [hxy]

/-- `multiCtrlZMat n` belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem multiCtrlZMat_mem_unitaryGroup (n : ℕ) :
    multiCtrlZMat n ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, multiCtrlZMat_conjTranspose,
    multiCtrlZMat_mul_self]

/-- On $n = 0$ qubits, `multiCtrlZMat 0` is the identity matrix. -/
@[simp]
theorem multiCtrlZMat_zero : multiCtrlZMat 0 = 1 := by
  ext x y; simp [Subsingleton.elim x y, Matrix.one_apply]

/-- On $n = 1$ qubit, `multiCtrlZMat 1` equals `qubitEmbedMat 0 (pauliSingleMat 3)`. -/
theorem multiCtrlZMat_one :
    multiCtrlZMat 1 = qubitEmbedMat (0 : Fin 1) (pauliSingleMat 3) := by
  ext x y
  rw [multiCtrlZMat_apply, qubitEmbedMat_apply]
  have htrue : (∀ i : Fin 1, x i = true) ↔ x 0 = true :=
    ⟨fun h ↦ h 0, fun h i ↦ by rw [Fin.fin_one_eq_zero i, h]⟩
  by_cases hxy : x = y
  · subst hxy; cases hx : x 0 <;> simp [htrue, hx]
  · have hne : x 0 ≠ y 0 := fun h ↦ hxy (funext fun j ↦ by rw [Fin.fin_one_eq_zero j, h])
    cases hx : x 0 <;> cases hy : y 0
    · rw [hx, hy] at hne; exact absurd rfl hne
    · simp [hxy, hx, hy]
    · simp [hxy, hx, hy]
    · rw [hx, hy] at hne; exact absurd rfl hne

/-- On $n = 2$ qubits, `multiCtrlZMat 2` equals `czMat 0 1`. -/
theorem multiCtrlZMat_two : multiCtrlZMat 2 = czMat (0 : Fin 2) 1 (by decide) := by
  ext x y
  rw [multiCtrlZMat_apply, czMat_apply]
  by_cases hxy : x = y
  · subst hxy
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [Fin.forall_fin_two, hx0, hx1]
  · simp [hxy]

/-- Three-qubit Toffoli (CCNOT) gate with controls `0, 1` and target `2`. -/
noncomputable def toffoliMat : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.of fun x y ↦ if x = (if y 0 && y 1 then bitFlip 2 y else y) then 1 else 0

/-- Definitional expansion of `toffoliMat`. -/
lemma toffoliMat_def :
    toffoliMat =
      Matrix.of fun x y : Fin 3 → Bool ↦
        if x = (if y 0 && y 1 then bitFlip 2 y else y) then 1 else 0 := by rfl

/-- Entrywise evaluation of `toffoliMat`. -/
@[simp, grind =]
lemma toffoliMat_apply (x y : Fin 3 → Bool) :
    toffoliMat x y = if x = (if y 0 && y 1 then bitFlip 2 y else y) then 1 else 0 := by rfl

private def toffoliBitMap (y : Fin 3 → Bool) : Fin 3 → Bool :=
  if y 0 && y 1 then bitFlip 2 y else y

private lemma toffoliBitMap_involutive : Function.Involutive toffoliBitMap := by
  intro y
  by_cases h01 : y 0 && y 1
  · have hb : (bitFlip 2 y 0 && bitFlip 2 y 1) = true := by
      rw [bitFlip_ne y (by decide : (0 : Fin 3) ≠ 2),
        bitFlip_ne y (by decide : (1 : Fin 3) ≠ 2)]
      exact h01
    simp [toffoliBitMap, h01, hb]
  · simp [toffoliBitMap, h01]

/-- `toffoliMat` is Hermitian. -/
theorem toffoliMat_isHermitian : toffoliMat.IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, toffoliMat_apply, toffoliMat_apply]
  have hiff : y = toffoliBitMap x ↔ x = toffoliBitMap y :=
    eq_comm.trans toffoliBitMap_involutive.eq_iff
  change star (if y = toffoliBitMap x then (1 : ℂ) else 0) =
    if x = toffoliBitMap y then 1 else 0
  by_cases h1 : y = toffoliBitMap x
  · have h2 := hiff.mp h1
    simp only [eq_true h1, eq_true h2, ↓reduceIte, star_one]
  · have h2 : x ≠ toffoliBitMap y := mt hiff.mpr h1
    simp only [eq_false h1, eq_false h2, ↓reduceIte, star_zero]

/-- Conjugate transpose of `toffoliMat` equals itself. -/
@[simp]
lemma toffoliMat_conjTranspose : toffoliMatᴴ = toffoliMat := toffoliMat_isHermitian.eq

/-- `toffoliMat` is an involution: `toffoliMat * toffoliMat = 1`. -/
@[simp]
theorem toffoliMat_mul_self : toffoliMat * toffoliMat = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (toffoliBitMap z)]
  · have hzz : toffoliMat (toffoliBitMap z) z = 1 := by simp [toffoliMat_apply, toffoliBitMap]
    rw [hzz, mul_one, toffoliMat_apply]
    change (if x = toffoliBitMap (toffoliBitMap z) then (1 : ℂ) else 0) = _
    rw [toffoliBitMap_involutive z]
  · intro y _ hy
    have hne : toffoliMat y z = 0 := by
      rw [toffoliMat_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
    rw [hne, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `toffoliMat` belongs to `Matrix.unitaryGroup (Fin 3 → Bool) ℂ`. -/
theorem toffoliMat_mem_unitaryGroup : toffoliMat ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, toffoliMat_conjTranspose,
    toffoliMat_mul_self]

/-- Conjugating `multiCtrlZMat 3` by `hadamardBoolMat` on target qubit `2` yields `toffoliMat`. -/
theorem toffoliMat_eq_hadamard_mul_multiCtrlZMat :
    toffoliMat =
      qubitEmbedMat (2 : Fin 3) hadamardBoolMat * multiCtrlZMat 3 *
        qubitEmbedMat (2 : Fin 3) hadamardBoolMat := by
  ext x y
  rw [qubitEmbedMat_mul_mul_qubitEmbedMat_apply]
  by_cases hother : ∀ k, k ≠ 2 → x k = y k
  · have hy0 : y 0 = x 0 := (hother 0 (by decide)).symm
    have hy1 : y 1 = x 1 := (hother 1 (by decide)).symm
    have heq (b c : Bool) : Function.update x 2 b = Function.update y 2 c ↔ b = c := by
      constructor
      · intro h; simpa using congrFun h 2
      · intro h; subst h; ext k; by_cases hk : k = 2 <;> simp [hk, hother k]
    have hterm (b c : Bool) :
        hadamardBoolMat (x 2) b *
            multiCtrlZMat 3 (Function.update x 2 b) (Function.update y 2 c) *
            hadamardBoolMat c (y 2) =
          if b = c then
            hadamardBoolMat (x 2) b * (if x 0 && x 1 && b then -1 else 1) *
              hadamardBoolMat b (y 2)
          else 0 := by
      rw [multiCtrlZMat_apply]
      by_cases hbc : b = c
      · subst hbc
        have hall : (0 < 3 ∧ ∀ i : Fin 3, Function.update x 2 b i = true) ↔
            (x 0 && x 1 && b) = true := by
          simp only [Nat.ofNat_pos, true_and, Bool.and_eq_true]
          refine ⟨fun h ↦ ⟨⟨?_, ?_⟩, ?_⟩, fun ⟨⟨h0, h1⟩, h2⟩ i ↦ ?_⟩
          · simpa using h 0
          · simpa using h 1
          · simpa using h 2
          · fin_cases i <;> simp [h0, h1, h2]
        by_cases h1 : (x 0 && x 1 && b) = true
        · simp only [eq_true ((heq b b).mpr rfl), ↓reduceIte, hall, eq_true h1]
        · simp only [eq_true ((heq b b).mpr rfl), ↓reduceIte, hall, eq_false h1]
      · simp only [eq_false (mt (heq b c).mp hbc), eq_false hbc, ↓reduceIte, mul_zero, zero_mul]
    simp_rw [hterm]
    have hxy_iff : (x = if y 0 && y 1 then bitFlip 2 y else y) ↔
        x 2 = if x 0 && x 1 then !y 2 else y 2 := by
      rw [hy0, hy1]
      constructor
      · intro h; have h2 := congrFun h 2
        by_cases h01 : (x 0 && x 1) = true
        · simp only [eq_true h01, ↓reduceIte, bitFlip_apply] at h2 ⊢; exact h2
        · simp only [eq_false h01, ↓reduceIte] at h2 ⊢; exact h2
      · intro h; ext k; by_cases hk : k = 2
        · subst hk; by_cases h01 : x 0 && x 1 <;> simp [h01, h]
        · by_cases h01 : x 0 && x 1 <;> simp [h01, bitFlip_ne y hk, hother k hk]
    by_cases h01 : x = if y 0 && y 1 then bitFlip 2 y else y
    · have hx2 := hxy_iff.mp h01
      simp only [toffoliMat_apply, eq_true h01, ↓reduceIte]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2' : x 2 <;> cases hy2 : y 2 <;>
        simp [hx0, hx1, hx2', hy2] at hx2 ⊢ <;>
        norm_num [Fintype.sum_bool, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · have hx2 := mt hxy_iff.mpr h01
      simp only [toffoliMat_apply, eq_false h01, ↓reduceIte]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2' : x 2 <;> cases hy2 : y 2 <;>
        simp [hx0, hx1, hx2', hy2] at hx2 ⊢
  · have hne : x ≠ if y 0 && y 1 then bitFlip 2 y else y := by
      intro h; refine hother fun k hk ↦ ?_
      have hk' := congrFun h k
      by_cases h01 : (y 0 && y 1) = true
      · simp only [eq_true h01, ↓reduceIte, bitFlip_ne y hk] at hk' ⊢; exact hk'
      · simp only [eq_false h01, ↓reduceIte] at hk' ⊢; exact hk'
    simp only [toffoliMat_apply, eq_false hne, ↓reduceIte]
    symm; refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have hne' : Function.update x 2 b ≠ Function.update y 2 c := fun h ↦ hother fun k hk ↦ by
      simpa [Function.update_of_ne hk] using congrFun h k
    simp [multiCtrlZMat_apply, hne']

end MultiQubitGates

section Witnesses

/-- Concrete $T$-gate separation witness: `tGateMat ≠ phaseSMat` and `¬ tGateMat.IsHermitian`. -/
theorem tGateMat_ne_phaseSMat_and_not_isHermitian :
    tGateMat ≠ phaseSMat ∧ ¬ tGateMat.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h11 := congrFun₂ h true true
    simp only [tGateMat_apply, ↓reduceIte, phaseSMat_apply] at h11
    have hsq := congrArg (· ^ 2) h11
    have htsq : Complex.exp (Complex.I * Real.pi / 4) ^ 2 = Complex.I := by
      have h2 := congrFun₂ tGateMat_mul_self true true
      simpa [Matrix.mul_apply, sq] using h2
    rw [htsq] at hsq
    have hre := congrArg Complex.re hsq
    norm_num at hre
  · have h11 := congrFun₂ (tGateAdjointMat_eq_diagonal.symm.trans h.eq) true true
    simp only [Matrix.diagonal_apply, ↓reduceIte, tGateMat_apply] at h11
    have hmul := congrArg (· * Complex.exp (Complex.I * Real.pi / 4)) h11
    rw [← Complex.exp_add, show (-Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 : ℂ) = 0
      by ring, Complex.exp_zero] at hmul
    have htsq : Complex.exp (Complex.I * Real.pi / 4) *
        Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
      have h2 := congrFun₂ tGateMat_mul_self true true
      simpa [Matrix.mul_apply] using h2
    rw [htsq] at hmul
    have him := congrArg Complex.im hmul
    norm_num at him

end Witnesses

end QuantumInformation
end PaperLib
