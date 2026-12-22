module

public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Multi-Qubit Quantum Gates, Binary Register Encodings, and Entangling Circuits

This module provides reusable finite-dimensional multi-qubit linear algebra on computational-basis
registers `Fin n → Bool` over `ℂ`, building on `QuantumInformation` and `Matrix.kroneckerPower`:

1. **Little-endian binary register encoding**: `bitsToNat`, `natToBits`, and `bitsFinEquiv`
   identifying `Fin m → Bool` with `Fin (2 ^ m)` via $l = \sum_{i=0}^{m-1} l_i 2^i$.
2. **Single-qubit gate library on `Bool`**: `boolEquivFinTwo`, `pauliXBool`, `pauliYBool`,
   `pauliZBool`, `hadamardBool`, `rotYBool`, `phaseZBool`, and computational-basis projectors
   `proj0Bool` and `proj1Bool`, with unitarity and algebraic identities.
3. **Controlled multi-qubit gates, qubit swaps, diffusion, and transversal CNOTs**:
   `controlledGate`, `controlledNot`, `qubitSwap`, `diffusionOp`, and `cnotChain`, with general
   unitarity theorems (`controlledGate_mem_unitaryGroup`, `qubitSwap_mem_unitaryGroup`,
   `diffusionOp_mem_unitaryGroup`, `cnotChain_mem_unitaryGroup`), projector decompositions
   (`controlledGate_true_eq`, `controlledGate_false_eq`), and exact action on computational-basis
   vectors.

## Main declarations

- `QuantumInformation.bitsToNat`, `QuantumInformation.natToBits`, `QuantumInformation.bitsFinEquiv`.
- `QuantumInformation.boolEquivFinTwo`, `QuantumInformation.pauliXBool`,
  `QuantumInformation.pauliYBool`, `QuantumInformation.pauliZBool`,
  `QuantumInformation.hadamardBool`, `QuantumInformation.rotYBool`,
  `QuantumInformation.phaseZBool`, `QuantumInformation.proj0Bool`, `QuantumInformation.proj1Bool`.
- `QuantumInformation.controlledGate`, `QuantumInformation.controlledNot`,
  `QuantumInformation.qubitSwap`, `QuantumInformation.diffusionOp`,
  `QuantumInformation.cnotChain`.

## References

* Diyi Liu, Weijie Du, Lin Lin, James P. Vary, Chao Yang, *An Efficient Quantum Circuit for
  Block Encoding a Pairing Hamiltonian*, arXiv:2402.11205 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Kronecker

namespace QuantumInformation

/-! ### 1. Little-endian binary encoding of multi-qubit computational basis states -/

section BinaryEncoding

/-- Little-endian natural number value $\sum_{i=0}^{m-1} b_i 2^i$ of an $m$-bit string
`b : Fin m → Bool`. -/
def bitsToNat {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if b i then 2 ^ (i : ℕ) else 0

/-- Definitional expansion of `bitsToNat`. -/
lemma bitsToNat_def {m : ℕ} (b : Fin m → Bool) :
    bitsToNat b = ∑ i : Fin m, if b i then 2 ^ (i : ℕ) else 0 := by
  rfl

/-- Little-endian $m$-bit representation `i ↦ Nat.testBit l i` of a natural number `l`. -/
def natToBits (m l : ℕ) : Fin m → Bool :=
  fun i ↦ Nat.testBit l i

/-- Definitional expansion of `natToBits`. -/
lemma natToBits_def (m l : ℕ) : natToBits m l = fun i : Fin m ↦ Nat.testBit l i := by
  rfl

/-- Bit evaluation of `natToBits m l`. -/
@[simp, grind =]
lemma natToBits_apply (m l : ℕ) (i : Fin m) : natToBits m l i = Nat.testBit l i := by
  rfl

/-- The all-zero bitstring `fun _ : Fin m ↦ false` decodes to `0`. -/
@[simp]
lemma bitsToNat_false (m : ℕ) : bitsToNat (fun _ : Fin m ↦ false) = 0 := by
  simp [bitsToNat_def]

/-- Encoding `0` into `m` bits gives the all-zero bitstring `fun _ : Fin m ↦ false`. -/
@[simp]
lemma natToBits_zero (m : ℕ) : natToBits m 0 = fun _ : Fin m ↦ false := by
  ext i
  simp

private lemma bitsToNat_succ {m : ℕ} (b : Fin (m + 1) → Bool) :
    bitsToNat b = (if b 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin m ↦ b i.succ) := by
  rw [bitsToNat_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', bitsToNat_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Every `m`-bit string decodes to a natural number strictly less than `2 ^ m`. -/
theorem bitsToNat_lt {m : ℕ} (b : Fin m → Bool) : bitsToNat b < 2 ^ m := by
  induction m with
  | zero => simp [bitsToNat_def]
  | succ m ih =>
    rw [bitsToNat_succ, pow_succ']
    have hrest := ih (fun i : Fin m ↦ b i.succ)
    split_ifs <;> omega

/-- Re-encoding `bitsToNat b` into `m` bits recovers `b`. -/
@[simp]
theorem natToBits_bitsToNat {m : ℕ} (b : Fin m → Bool) : natToBits m (bitsToNat b) = b := by
  induction m with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    ext i
    rw [natToBits_apply, bitsToNat_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases b 0 <;> simp
    · simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv :
          ((if b 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin m ↦ b k.succ)) / 2 =
            bitsToNat (fun k : Fin m ↦ b k.succ) := by
        cases b 0 <;> simp; omega
      rw [hdiv]
      exact congrFun (ih (fun k : Fin m ↦ b k.succ)) j

/-- Decoding the `m`-bit representation of any `l < 2 ^ m` recovers `l`. -/
@[simp]
theorem bitsToNat_natToBits {m l : ℕ} (hl : l < 2 ^ m) : bitsToNat (natToBits m l) = l := by
  induction m generalizing l with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hl
    subst hl
    simp
  | succ m ih =>
    rw [bitsToNat_succ]
    have hhalf : l / 2 < 2 ^ m := by rw [pow_succ'] at hl; omega
    have hshift : (fun i : Fin m ↦ natToBits (m + 1) l i.succ) = natToBits m (l / 2) := by
      ext i
      simp [Nat.testBit_succ]
    rw [hshift, ih hhalf]
    simp only [natToBits_apply, Fin.val_zero, Nat.testBit_zero]
    cases hmod : l % 2 == 1 <;> simp_all <;> omega

/-- Canonical little-endian equivalence `(Fin m → Bool) ≃ Fin (2 ^ m)`. -/
def bitsFinEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  invFun x := natToBits m x.val
  left_inv := natToBits_bitsToNat
  right_inv x := Fin.ext (bitsToNat_natToBits x.isLt)

/-- Definitional forward map of `bitsFinEquiv`. -/
lemma bitsFinEquiv_apply (m : ℕ) (b : Fin m → Bool) :
    (bitsFinEquiv m b : ℕ) = bitsToNat b := by
  rfl

/-- Definitional inverse map of `bitsFinEquiv`. -/
lemma bitsFinEquiv_symm_apply (m : ℕ) (x : Fin (2 ^ m)) :
    (bitsFinEquiv m).symm x = natToBits m x.val := by
  rfl

end BinaryEncoding

/-! ### 2. Single-qubit gates and orthogonal projectors on `Bool` -/

section SingleQubitBool

/-- Canonical equivalence `Bool ≃ Fin 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `boolEquivFinTwo` on `false`. -/
@[simp, grind =]
lemma boolEquivFinTwo_false : boolEquivFinTwo false = 0 := by rfl

/-- Evaluation of `boolEquivFinTwo` on `true`. -/
@[simp, grind =]
lemma boolEquivFinTwo_true : boolEquivFinTwo true = 1 := by rfl

/-- Evaluation of `boolEquivFinTwo.symm` on `0`. -/
@[simp, grind =]
lemma boolEquivFinTwo_symm_zero : boolEquivFinTwo.symm 0 = false := by rfl

/-- Evaluation of `boolEquivFinTwo.symm` on `1`. -/
@[simp, grind =]
lemma boolEquivFinTwo_symm_one : boolEquivFinTwo.symm 1 = true := by rfl

/-- Single-qubit Pauli-$X$ gate on `Bool`. -/
def pauliXBool : Matrix Bool Bool ℂ :=
  (pauliXMat.map Complex.ofReal).reindex boolEquivFinTwo.symm boolEquivFinTwo.symm

/-- Single-qubit Pauli-$Y$ gate on `Bool`. -/
noncomputable def pauliYBool : Matrix Bool Bool ℂ :=
  pauliYMat.reindex boolEquivFinTwo.symm boolEquivFinTwo.symm

/-- Single-qubit Pauli-$Z$ gate on `Bool`. -/
def pauliZBool : Matrix Bool Bool ℂ :=
  (pauliZMat.map Complex.ofReal).reindex boolEquivFinTwo.symm boolEquivFinTwo.symm

/-- Single-qubit Hadamard gate $H = \frac{1}{\sqrt{2}}\begin{pmatrix}1 & 1\\ 1 & -1\end{pmatrix}$
on `Bool`. -/
noncomputable def hadamardBool : Matrix Bool Bool ℂ :=
  hadamardMat.reindex boolEquivFinTwo.symm boolEquivFinTwo.symm

/-- Single-qubit $Y$-rotation gate $R_y(\theta) = \exp(-i \frac{\theta}{2} Y)$ on `Bool`. -/
noncomputable def rotYBool (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦
    match a, b with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -(Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

/-- Single-qubit $Z$-phase rotation gate
$e^{i \phi Z} = \mathrm{diag}(e^{i\phi}, e^{-i\phi})$ on `Bool`. -/
noncomputable def phaseZBool (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b : Bool ↦
    if b then Complex.exp (-Complex.I * φ) else Complex.exp (Complex.I * φ)

/-- Rank-one orthogonal projector $E_0 = |0\rangle\langle 0|$ onto `false`. -/
def proj0Bool : Matrix Bool Bool ℂ :=
  Matrix.single false false 1

/-- Rank-one orthogonal projector $E_1 = |1\rangle\langle 1|$ onto `true`. -/
def proj1Bool : Matrix Bool Bool ℂ :=
  Matrix.single true true 1

@[simp, grind =] lemma pauliXBool_apply (a b : Bool) :
    pauliXBool a b = if a != b then 1 else 0 := by
  cases a <;> cases b <;> simp [pauliXBool]

@[simp, grind =] lemma pauliYBool_apply (a b : Bool) :
    pauliYBool a b =
      match a, b with
      | false, true => -Complex.I
      | true, false => Complex.I
      | _, _ => 0 := by
  cases a <;> cases b <;> simp [pauliYBool]

@[simp, grind =] lemma pauliZBool_apply (a b : Bool) :
    pauliZBool a b = if a == b then (if a then -1 else 1) else 0 := by
  cases a <;> cases b <;> simp [pauliZBool]

@[simp, grind =] lemma hadamardBool_apply (a b : Bool) :
    hadamardBool a b =
      if a && b then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> cases b <;> simp [hadamardBool]

@[simp, grind =] lemma rotYBool_false_false (θ : ℝ) :
    rotYBool θ false false = (Real.cos (θ / 2) : ℂ) := by rfl

@[simp, grind =] lemma rotYBool_false_true (θ : ℝ) :
    rotYBool θ false true = -(Real.sin (θ / 2) : ℂ) := by rfl

@[simp, grind =] lemma rotYBool_true_false (θ : ℝ) :
    rotYBool θ true false = (Real.sin (θ / 2) : ℂ) := by rfl

@[simp, grind =] lemma rotYBool_true_true (θ : ℝ) :
    rotYBool θ true true = (Real.cos (θ / 2) : ℂ) := by rfl

@[simp, grind =] lemma phaseZBool_apply (φ : ℝ) (a b : Bool) :
    phaseZBool φ a b =
      if a = b then
        (if a then Complex.exp (-Complex.I * φ) else Complex.exp (Complex.I * φ))
      else 0 := by
  simp [phaseZBool, Matrix.diagonal_apply]

@[simp, grind =] lemma proj0Bool_apply (a b : Bool) :
    proj0Bool a b = if a = false ∧ b = false then 1 else 0 := by
  simp [proj0Bool, Matrix.single_apply, eq_comm]

@[simp, grind =] lemma proj1Bool_apply (a b : Bool) :
    proj1Bool a b = if a = true ∧ b = true then 1 else 0 := by
  simp [proj1Bool, Matrix.single_apply, eq_comm]

/-- Completeness relation $E_0 + E_1 = I_2$ for single-qubit computational basis projectors. -/
@[simp]
theorem proj0Bool_add_proj1Bool : proj0Bool + proj1Bool = 1 := by
  ext a b
  cases a <;> cases b <;> simp

/-- Orthogonality $E_0 E_1 = 0$. -/
@[simp]
theorem proj0Bool_mul_proj1Bool : proj0Bool * proj1Bool = 0 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Orthogonality $E_1 E_0 = 0$. -/
@[simp]
theorem proj1Bool_mul_proj0Bool : proj1Bool * proj0Bool = 0 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Idempotence $E_0^2 = E_0$. -/
@[simp]
theorem proj0Bool_mul_self : proj0Bool * proj0Bool = proj0Bool := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Idempotence $E_1^2 = E_1$. -/
@[simp]
theorem proj1Bool_mul_self : proj1Bool * proj1Bool = proj1Bool := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Pauli-$X$ on `Bool` is an involution: $X^2 = I_2$. -/
@[simp]
theorem pauliXBool_mul_self : pauliXBool * pauliXBool = 1 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Pauli-$Y$ on `Bool` is an involution: $Y^2 = I_2$. -/
@[simp]
theorem pauliYBool_mul_self : pauliYBool * pauliYBool = 1 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Pauli-$Z$ on `Bool` is an involution: $Z^2 = I_2$. -/
@[simp]
theorem pauliZBool_mul_self : pauliZBool * pauliZBool = 1 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

private lemma inv_sqrt_two_mul_self_bool :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
    one_div]

/-- Hadamard on `Bool` is an involution: $H^2 = I_2$. -/
@[simp]
theorem hadamardBool_mul_self : hadamardBool * hadamardBool = 1 := by
  ext a b
  cases a <;> cases b <;> norm_num [Matrix.mul_apply, inv_sqrt_two_mul_self_bool]

/-- Hadamard on `Bool` is Hermitian: $H^\dagger = H$. -/
theorem hadamardBool_isHermitian : hadamardBool.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp

/-- Pauli-$X$ on `Bool` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem pauliXBool_mem_unitaryGroup : pauliXBool ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Pauli-$Y$ on `Bool` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem pauliYBool_mem_unitaryGroup : pauliYBool ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Pauli-$Z$ on `Bool` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem pauliZBool_mem_unitaryGroup : pauliZBool ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Hadamard on `Bool` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem hadamardBool_mem_unitaryGroup : hadamardBool ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamardBool_isHermitian.eq,
    hadamardBool_mul_self]

/-- Single-qubit rotation $R_y(\theta)$ belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem rotYBool_mem_unitaryGroup (θ : ℝ) : rotYBool θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hsc : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have htrig : Real.cos (θ / 2) * Real.cos (θ / 2) +
        Real.sin (θ / 2) * Real.sin (θ / 2) = 1 := by
      linear_combination Real.cos_sq_add_sin_sq (θ / 2)
    rw [htrig, Complex.ofReal_one]
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool,
      rotYBool_false_false, rotYBool_false_true, rotYBool_true_false, rotYBool_true_true,
      Matrix.one_apply, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, Complex.star_def,
      map_neg, Complex.conj_ofReal]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc

/-- Single-qubit phase gate $e^{i \phi Z}$ belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem phaseZBool_mem_unitaryGroup (φ : ℝ) : phaseZBool φ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, ← Complex.exp_conj, Complex.conj_ofReal, ← Complex.exp_add]

/-- Euler expansion $e^{i\phi Z} = \cos\phi \, I_2 + i \sin\phi \, Z$. -/
theorem phaseZBool_eq_cos_add_sin (φ : ℝ) :
    phaseZBool φ = (Real.cos φ : ℂ) • (1 : Matrix Bool Bool ℂ) +
      (Complex.I * (Real.sin φ : ℂ)) • pauliZBool := by
  have hexp_pos : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  have hexp_neg : Complex.exp (-(Complex.I * (φ : ℂ))) =
      (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
    have hmul : -(Complex.I * (φ : ℂ)) = Complex.I * ((-φ : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg]
      ring
    rw [hmul, mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  ext a b
  cases a <;> cases b <;>
    simp [phaseZBool_apply, hexp_pos, hexp_neg]
  ring

/-- Product law $e^{i\phi_1 Z} e^{i\phi_2 Z} = e^{i(\phi_1 + \phi_2) Z}$. -/
theorem phaseZBool_mul_phaseZBool (φ₁ φ₂ : ℝ) :
    phaseZBool φ₁ * phaseZBool φ₂ = phaseZBool (φ₁ + φ₂) := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, ← Complex.exp_add] <;> ring_nf

/-- Action of $R_y(2 \arccos v)$ on $|0\rangle$ for $v \in [-1, 1]$:
$R_y(2\arccos v) |0\rangle = v |0\rangle + \sqrt{1 - v^2} |1\rangle$. -/
theorem rotYBool_two_arccos_mulVec_zero {v : ℝ} (hv₁ : -1 ≤ v) (hv₂ : v ≤ 1) :
    rotYBool (2 * Real.arccos v) *ᵥ Pi.single false 1 =
      (v : ℂ) • Pi.single false 1 + (Real.sqrt (1 - v ^ 2) : ℂ) • Pi.single true 1 := by
  ext b
  have hhalf : 2 * Real.arccos v / 2 = Real.arccos v := by ring
  cases b <;> simp [Matrix.mulVec, dotProduct, hhalf, Real.cos_arccos hv₁ hv₂,
    Real.sin_arccos]

end SingleQubitBool

/-! ### 3. General controlled gates, swaps, diffusion, and transversal CNOTs -/

section MultiQubitGates

/-- Reindexing a square matrix by an equivalence preserves membership in `Matrix.unitaryGroup`. -/
theorem reindex_mem_unitaryGroup_iff {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] [StarRing R] (e : α ≃ β) (U : Matrix α α R) :
    U.reindex e e ∈ Matrix.unitaryGroup β R ↔ U ∈ Matrix.unitaryGroup α R := by
  simp only [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_reindex]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h (e i)) (e j)
    rw [Matrix.mul_apply, Matrix.one_apply] at hij ⊢
    have hsum : (∑ y : β, (U.reindex e e) (e i) y * (Uᴴ.reindex e e) y (e j)) =
        ∑ x : α, U i x * Uᴴ x j := by
      simpa [Matrix.reindex_apply] using
        (Equiv.sum_comp e fun y : β ↦ (U.reindex e e) (e i) y * (Uᴴ.reindex e e) y (e j)).symm
    rw [← hsum]
    simpa [e.apply_eq_iff_eq] using hij
  · intro h
    ext a b
    have hab := congrFun (congrFun h (e.symm a)) (e.symm b)
    rw [Matrix.mul_apply, Matrix.one_apply] at hab ⊢
    have hsum : (∑ x : α, U (e.symm a) x * Uᴴ x (e.symm b)) =
        ∑ y : β, (U.reindex e e) a y * (Uᴴ.reindex e e) y b := by
      simpa [Matrix.reindex_apply] using
        (Equiv.sum_comp e fun y : β ↦ (U.reindex e e) a y * (Uᴴ.reindex e e) y b)
    rw [hsum] at hab
    simpa [e.symm.apply_eq_iff_eq] using hab

/-- Controlled multi-qubit gate on `α × β`: applies `U` on register `β` when the control state
`a : α` satisfies `P a`, and acts as the identity on `β` otherwise. -/
def controlledGate {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] (U : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun (a₁, b₁) (a₂, b₂) ↦
    if a₁ = a₂ then (if P a₁ then U b₁ b₂ else (1 : Matrix β β ℂ) b₁ b₂) else 0

/-- Definitional expansion of `controlledGate`. -/
lemma controlledGate_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] (U : Matrix β β ℂ) :
    controlledGate P U =
      Matrix.of fun (a₁, b₁) (a₂, b₂) ↦
        if a₁ = a₂ then (if P a₁ then U b₁ b₂ else (1 : Matrix β β ℂ) b₁ b₂) else 0 := by
  rfl

/-- Entrywise evaluation of `controlledGate`. -/
@[simp, grind =]
lemma controlledGate_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] (U : Matrix β β ℂ) (a₁ a₂ : α) (b₁ b₂ : β) :
    controlledGate P U (a₁, b₁) (a₂, b₂) =
      if a₁ = a₂ then (if P a₁ then U b₁ b₂ else (1 : Matrix β β ℂ) b₁ b₂) else 0 := by
  rfl

/-- Composition of controlled gates with the same control predicate multiplies the target gates. -/
theorem controlledGate_mul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] (U V : Matrix β β ℂ) :
    controlledGate P U * controlledGate P V = controlledGate P (U * V) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha
    have hsum : ∀ x : α,
        (∑ y : β, controlledGate P U (a₁, b₁) (x, y) * controlledGate P V (x, y) (a₁, b₂)) =
          if x = a₁ then (if P a₁ then (U * V) b₁ b₂ else (1 : Matrix β β ℂ) b₁ b₂) else 0 := by
      intro x
      by_cases hx : x = a₁
      · subst hx
        by_cases hP : P x
        · simp [hP, Matrix.mul_apply]
        · simp [hP, Matrix.one_apply]
      · simp [hx, Ne.symm hx]
    simp_rw [hsum]
    simp
  · simp only [controlledGate_apply, ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hx : a₁ = x
    · subst hx; simp [ha]
    · simp [hx]

/-- Conjugate transpose of a controlled gate is the controlled conjugate transpose. -/
@[simp]
theorem controlledGate_conjTranspose {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] (U : Matrix β β ℂ) :
    (controlledGate P U)ᴴ = controlledGate P Uᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hP : P a₁
    · simp [hP]
    · by_cases hb : b₁ = b₂ <;> simp [hP, hb, eq_comm]
  · simp [ha, Ne.symm ha]

/-- Controlled identity gate equals the identity matrix. -/
@[simp]
theorem controlledGate_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] :
    controlledGate P (1 : Matrix β β ℂ) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂ <;> simp [ha, Matrix.one_apply]

/-- Any controlled gate whose target gate is unitary is unitary on the composite register. -/
theorem controlledGate_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (P : α → Prop) [DecidablePred P] {U : Matrix β β ℂ}
    (hU : U ∈ Matrix.unitaryGroup β ℂ) :
    controlledGate P U ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [controlledGate_conjTranspose, controlledGate_mul, hU, controlledGate_one]

/-- Action of `controlledGate P U` on a computational basis vector `Pi.single (a, b) 1`. -/
theorem controlledGate_mulVec_single {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (P : α → Prop) [DecidablePred P] (U : Matrix β β ℂ)
    (a : α) (b : β) :
    controlledGate P U *ᵥ Pi.single (a, b) 1 =
      if P a then ∑ b' : β, U b' b • Pi.single (a, b') 1 else Pi.single (a, b) 1 := by
  ext ⟨a', b'⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single b (fun y _ hy ↦ by simp [hy]) (by simp)]
  by_cases ha : a' = a
  · subst ha
    by_cases hP : P a'
    · simp only [hP, ↓reduceIte, controlledGate_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b' (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
      simp
    · simp [hP, Matrix.one_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
  · by_cases hP : P a <;> simp [ha, hP, Prod.ext_iff]

/-- Positive-control (`|1⟩`-control) decomposition $E_1 \otimes U + E_0 \otimes I$. -/
theorem controlledGate_true_eq {β : Type*} [DecidableEq β] (U : Matrix β β ℂ) :
    controlledGate (fun b : Bool ↦ b = true) U =
      proj1Bool ⊗ₖ U + proj0Bool ⊗ₖ (1 : Matrix β β ℂ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  cases a₁ <;> cases a₂ <;> simp

/-- Negative-control (`|0⟩`-control) decomposition $E_0 \otimes U + E_1 \otimes I$. -/
theorem controlledGate_false_eq {β : Type*} [DecidableEq β] (U : Matrix β β ℂ) :
    controlledGate (fun b : Bool ↦ b = false) U =
      proj0Bool ⊗ₖ U + proj1Bool ⊗ₖ (1 : Matrix β β ℂ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  cases a₁ <;> cases a₂ <;> simp

/-- Multi-controlled NOT gate on `α × Bool` flipping the target qubit when `P a` holds. -/
def controlledNot {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P] :
    Matrix (α × Bool) (α × Bool) ℂ :=
  controlledGate P pauliXBool

/-- Definitional expansion of `controlledNot`. -/
lemma controlledNot_def {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P] :
    controlledNot P = controlledGate P pauliXBool := by
  rfl

/-- Every multi-controlled NOT gate is unitary. -/
theorem controlledNot_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    controlledNot P ∈ Matrix.unitaryGroup (α × Bool) ℂ :=
  controlledGate_mem_unitaryGroup P pauliXBool_mem_unitaryGroup

/-- Action of `controlledNot P` on a basis state `(a, v)`. -/
theorem controlledNot_mulVec_single {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (a : α) (v : Bool) :
    controlledNot P *ᵥ Pi.single (a, v) 1 =
      Pi.single (a, if P a then !v else v) 1 := by
  rw [controlledNot_def, controlledGate_mulVec_single]
  ext ⟨a', v'⟩
  by_cases hP : P a
  · simp only [hP, ↓reduceIte, Fintype.univ_bool, pauliXBool_apply, bne_iff_ne, ne_eq, ite_not,
      ite_smul, zero_smul, one_smul, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    cases v <;> cases v' <;> simp [Pi.single_apply, eq_comm]
  · simp [hP]

/-- Two-qubit SWAP gate exchanging coordinates `p` and `q` in an `n`-qubit register. -/
def qubitSwap {n : ℕ} (p q : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if x = y ∘ Equiv.swap p q then 1 else 0

/-- Definitional expansion of `qubitSwap`. -/
lemma qubitSwap_def {n : ℕ} (p q : Fin n) :
    qubitSwap p q = Matrix.of fun x y ↦ if x = y ∘ Equiv.swap p q then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `qubitSwap p q`. -/
@[simp, grind =]
lemma qubitSwap_apply {n : ℕ} (p q : Fin n) (x y : Fin n → Bool) :
    qubitSwap p q x y = if x = y ∘ Equiv.swap p q then 1 else 0 := by
  rfl

/-- Swapping a qubit with itself is the identity matrix. -/
@[simp]
theorem qubitSwap_self {n : ℕ} (p : Fin n) : qubitSwap p p = 1 := by
  ext x y
  simp [Matrix.one_apply]

/-- Swapping two qubits is symmetric in `(p, q)`. -/
theorem qubitSwap_comm {n : ℕ} (p q : Fin n) : qubitSwap p q = qubitSwap q p := by
  ext x y
  simp [Equiv.swap_comm]

/-- `qubitSwap p q` belongs to `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
theorem qubitSwap_mem_unitaryGroup {n : ℕ} (p q : Fin n) :
    qubitSwap p q ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have huniq : ∀ z : Fin n → Bool,
      qubitSwap p q x z * (qubitSwap p q)ᴴ z y =
        if z = x ∘ Equiv.swap p q then (if x = y then 1 else 0) else 0 := by
    intro z
    have hxz : (x = z ∘ Equiv.swap p q) ↔ (z = x ∘ Equiv.swap p q) := by
      constructor <;> intro h <;> subst h <;> ext i <;> simp
    by_cases hz : z = x ∘ Equiv.swap p q
    · subst hz
      have hself : (x ∘ Equiv.swap p q) ∘ Equiv.swap p q = x := by ext i; simp
      rw [qubitSwap_apply, Matrix.conjTranspose_apply, qubitSwap_apply, hself]
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp [hxy, Ne.symm hxy]
    · have hne : x ≠ z ∘ Equiv.swap p q := fun h ↦ hz (hxz.mp h)
      simp [hz, hne]
  simp_rw [huniq]
  simp

/-- Action of `qubitSwap p q` on a computational basis state `Pi.single y 1`. -/
theorem qubitSwap_mulVec_single {n : ℕ} (p q : Fin n) (y : Fin n → Bool) :
    qubitSwap p q *ᵥ Pi.single y 1 = Pi.single (y ∘ Equiv.swap p q) 1 := by
  ext x
  simp [Matrix.mulVec_single, Pi.single_apply]

/-- The $m$-qubit diffusion operator $D_s = H^{\otimes m}$ on `Fin m → Bool`. -/
noncomputable def diffusionOp (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  hadamardBool.kroneckerPower (Fin m)

/-- Definitional expansion of `diffusionOp`. -/
lemma diffusionOp_def (m : ℕ) :
    diffusionOp m = hadamardBool.kroneckerPower (Fin m) := by
  rfl

/-- Entrywise formula for `diffusionOp m`. -/
@[simp, grind =]
lemma diffusionOp_apply (m : ℕ) (x y : Fin m → Bool) :
    diffusionOp m x y = ∏ i : Fin m, hadamardBool (x i) (y i) :=
  Matrix.kroneckerPower_apply (Fin m) hadamardBool x y

/-- `diffusionOp m` is an involution: $D_s^2 = I_{2^m}$. -/
@[simp]
theorem diffusionOp_mul_self (m : ℕ) : diffusionOp m * diffusionOp m = 1 := by
  rw [diffusionOp_def, ← Matrix.kroneckerPower_mul, hadamardBool_mul_self,
    Matrix.kroneckerPower_one]

/-- `diffusionOp m` is Hermitian. -/
theorem diffusionOp_isHermitian (m : ℕ) : (diffusionOp m).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, diffusionOp_apply]
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> simp

/-- `diffusionOp m` belongs to `Matrix.unitaryGroup (Fin m → Bool) ℂ`. -/
theorem diffusionOp_mem_unitaryGroup (m : ℕ) :
    diffusionOp m ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (diffusionOp_isHermitian m).eq, diffusionOp_mul_self]

/-- Action of `diffusionOp m` on $|0^m\rangle$: prepares the uniform superposition
$\frac{1}{\sqrt{2^m}} \sum_{\ell} |\ell\rangle$. -/
theorem diffusionOp_mulVec_zero (m : ℕ) :
    diffusionOp m *ᵥ Pi.single (fun _ : Fin m ↦ false) 1 =
      ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ • ∑ ℓ : Fin m → Bool, Pi.single ℓ 1 := by
  ext ℓ
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ : Fin m ↦ false)
    (fun y _ hy ↦ by simp [hy]) (by simp)]
  simp only [Pi.single_apply, ↓reduceIte, mul_one, diffusionOp_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ℓ (fun y _ hy ↦ by simp [hy.symm]) (by simp)]
  simp only [↓reduceIte, mul_one]
  have hterm : ∀ i : Fin m, hadamardBool (ℓ i) false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    intro i
    cases ℓ i <;> simp
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsqrt_real : Real.sqrt (2 ^ m : ℕ) = (Real.sqrt 2 : ℝ) ^ m := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt_complex : ((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) ^ m := by
    rw [hsqrt_real, Complex.ofReal_pow]
  rw [hsqrt_complex, inv_pow]

/-- Transversal CNOT chain on `(Fin n → Bool) × (Fin n → Bool)` mapping
$|x\rangle|y\rangle \mapsto |x\rangle|x \oplus y\rangle$. -/
def cnotChain (n : ℕ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun p q ↦ if p = (q.1, fun i ↦ xor (q.1 i) (q.2 i)) then 1 else 0

/-- Definitional expansion of `cnotChain`. -/
lemma cnotChain_def (n : ℕ) :
    cnotChain n =
      Matrix.of fun p q ↦ if p = (q.1, fun i ↦ xor (q.1 i) (q.2 i)) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `cnotChain`. -/
@[simp, grind =]
lemma cnotChain_apply (n : ℕ) (p q : (Fin n → Bool) × (Fin n → Bool)) :
    cnotChain n p q = if p = (q.1, fun i ↦ xor (q.1 i) (q.2 i)) then 1 else 0 := by
  rfl

/-- `cnotChain n` belongs to `Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ`. -/
theorem cnotChain_mem_unitaryGroup (n : ℕ) :
    cnotChain n ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  have huniq : ∀ z : (Fin n → Bool) × (Fin n → Bool),
      cnotChain n p z * (cnotChain n)ᴴ z q =
        if z = (p.1, fun i ↦ xor (p.1 i) (p.2 i)) then (if p = q then 1 else 0) else 0 := by
    intro z
    have hpz : (p = (z.1, fun i ↦ xor (z.1 i) (z.2 i))) ↔
        (z = (p.1, fun i ↦ xor (p.1 i) (p.2 i))) := by
      constructor <;> intro h
      · ext i <;> simp [h]
      · ext i <;> simp [h]
    by_cases hz : z = (p.1, fun i ↦ xor (p.1 i) (p.2 i))
    · subst hz
      have hself : (p.1, fun i ↦ xor (p.1 i) (xor (p.1 i) (p.2 i))) = p := by
        ext i <;> simp
      rw [cnotChain_apply, Matrix.conjTranspose_apply, cnotChain_apply, hself]
      by_cases hpq : p = q
      · subst hpq
        simp
      · simp [hpq, Ne.symm hpq]
    · have hne : p ≠ (z.1, fun i ↦ xor (z.1 i) (z.2 i)) := fun h ↦ hz (hpz.mp h)
      simp [hz, hne]
  simp_rw [huniq]
  simp

/-- Action of `cnotChain n` on a computational basis state $|x\rangle|y\rangle$. -/
theorem cnotChain_mulVec_single (n : ℕ) (x y : Fin n → Bool) :
    cnotChain n *ᵥ Pi.single (x, y) 1 = Pi.single (x, fun i ↦ xor (x i) (y i)) 1 := by
  ext ⟨a, b⟩
  simp [Matrix.mulVec_single, Pi.single_apply, Prod.ext_iff, eq_comm]

/-- Preparing the maximally entangled thermofield-double state
$\frac{1}{\sqrt{2^n}} \sum_x |x\rangle|x\rangle$ from $|0^n\rangle|0^n\rangle$ via
$\mathrm{CNOT}^{\otimes n} (H^{\otimes n} \otimes I_{2^n})$. -/
theorem cnotChain_diffusion_mulVec_zero (n : ℕ) :
    (cnotChain n * (diffusionOp n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) *ᵥ
        Pi.single ((fun _ : Fin n ↦ false), (fun _ : Fin n ↦ false)) 1 =
      ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ •
        ∑ x : Fin n → Bool, Pi.single (x, x) 1 := by
  rw [← Matrix.mulVec_mulVec]
  have h1 :
      (diffusionOp n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
          Pi.single ((fun _ : Fin n ↦ false), (fun _ : Fin n ↦ false)) 1 =
        ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ •
          ∑ x : Fin n → Bool, Pi.single (x, (fun _ : Fin n ↦ false)) 1 := by
    have h0 := diffusionOp_mulVec_zero n
    ext ⟨a, b⟩
    have ha := congrFun h0 a
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ : Fin n ↦ false)
      (fun y _ hy ↦ by simp [hy]) (by simp)] at ha
    simp only [Pi.single_apply, ↓reduceIte, mul_one, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul] at ha
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
    · rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
      · simp only [Matrix.kronecker_apply, Pi.single_apply, ↓reduceIte, mul_one, ha,
          Matrix.one_apply]
        by_cases hb : b = fun _ : Fin n ↦ false
        · subst hb
          simp [Pi.single_apply, Prod.ext_iff]
        · simp [hb, Prod.ext_iff]
      · intro y _ hy
        simp [hy]
      · simp
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
    · simp
  rw [h1, Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [cnotChain_mulVec_single]
  have hxor : (fun i : Fin n ↦ xor (x i) false) = x := by ext i; simp
  rw [hxor]

end MultiQubitGates

end QuantumInformation
