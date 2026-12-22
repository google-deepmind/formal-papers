module

public import PaperLib.GroupTheory.Factorization.CentralProduct
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup

/-!
# Finite Pauli Groups on One and Two Qubits

This module develops the finite group structure of the single-qubit Pauli group $P_1$ (order $16$)
and the two-qubit Pauli group $P_2 \le \mathrm{SL}_4(\mathbb{C})$ (order $64$), together with the
internal central-product decomposition $P_2 = U \circ V$ ($U \simeq V \simeq P_1$), $6$-generator
presentations, and scalar commutant characterization, reusing `PaperLib.Matrix.kroneckerReindex`
from `PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker` and `Matrix.det_kroneckerReindex` from
`PaperLib.LinearAlgebra.SemiTensorProduct.Basic`. For the general $n$-qubit Pauli group $P_n$,
see `PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli`.

## Main declarations

- `QuantumInformation.pauliPhase`, `QuantumInformation.pauliZMatC`,
  `QuantumInformation.pauliXMatC`, `QuantumInformation.pauliBitMat`,
  `QuantumInformation.pauliMulPhase`, `QuantumInformation.pauliOneMat`,
  `QuantumInformation.pauliOneUnitary`, `QuantumInformation.pauliXU`, `QuantumInformation.pauliYU`,
  `QuantumInformation.pauliZU`, `QuantumInformation.pauliIU`: phase factors $\{\pm 1, \pm i\}$,
  multiplication cocycle, and unitary single-qubit Pauli matrices in $\mathrm{U}(2)$.
- `QuantumInformation.pauliGroupOne`, `QuantumInformation.mem_pauliGroupOne_iff`,
  `QuantumInformation.mem_pauliGroupOne_iff_eq_smul`, `QuantumInformation.equivPauliGroupOne`,
  `QuantumInformation.natCard_pauliGroupOne`,
  `QuantumInformation.not_isMulCommutative_pauliGroupOne`,
  `QuantumInformation.isPGroup_pauliGroupOne`, `QuantumInformation.mem_center_pauliGroupOne_iff`,
  `QuantumInformation.natCard_center_pauliGroupOne`: the single-qubit Pauli group
  $P_1 = \langle X, Y, Z \rangle$ of order $16$, its canonical enumeration
  `ZMod 4 × Bool × Bool ≃ ↥pauliGroupOne`, its order-$4$ center, and non-commutativity.
- `Matrix.conjTranspose_kroneckerReindex`, `Matrix.isDiag_kroneckerReindex`: conjugate-transpose
  and diagonality complements for `PaperLib.Matrix.kroneckerReindex`.
- `QuantumInformation.finTwoProdEquiv`, `QuantumInformation.kroneckerReindexSL`,
  `QuantumInformation.leftPauliOneHom`, `QuantumInformation.rightPauliOneHom`,
  `QuantumInformation.pauliGroupTwoLeft`, `QuantumInformation.pauliGroupTwoRight`,
  `QuantumInformation.pauliGroupTwo`, `QuantumInformation.mem_pauliGroupTwo_iff`,
  `QuantumInformation.isInternalLocalCentralProduct_pauliGroupTwo`,
  `QuantumInformation.isInternalCentralProduct_pauliGroupTwo`,
  `QuantumInformation.mem_pauliGroupTwoLeft_inf_pauliGroupTwoRight_iff`,
  `QuantumInformation.mem_pauliGroupTwoLeft_inf_pauliGroupTwoRight_iff_coe`,
  `QuantumInformation.natCard_pauliGroupTwo_inf`, `QuantumInformation.natCard_pauliGroupTwo`,
  `QuantumInformation.pauliGroupTwo_eq_closure_six`,
  `QuantumInformation.pauliGroupTwo_eq_closure_circuit`,
  `QuantumInformation.commute_pauliTwo_generators_iff`,
  `QuantumInformation.isDiag_of_commute_pauliTwo_generators`: `finProdFinEquiv`-reindexed
  Kronecker products on `Fin 4`, embeddings $P_1 \hookrightarrow \mathrm{SL}_4(\mathbb{C})$, the
  two-qubit Pauli group $P_2 = U \circ V$ of order $64$, its intersection
  $P_2^{(L)} \cap P_2^{(R)} = \{\pm I_4, \pm i I_4\}$, its $6$-generator presentations (including
  $i(I \otimes Y)$), and the scalar/diagonal characterization of its commutant.

## References

* Fabio Bagarello, Yanga Bavuma, Francesco G. Russo, *On the Pauli group on 2-qubits in
  dynamical systems with pseudofermions*, arXiv:2308.05185 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix Pointwise Kronecker MatrixGroups

namespace QuantumInformation

section SingleQubitPauliGroup

private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- Phase factor $i^{k.\mathrm{val}} \in \{\pm 1, \pm i\}$ indexed by $k \in \mathrm{ZMod}\,4$. -/
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val

/-- Definitional equation for `pauliPhase`. -/
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl

@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]

@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]

@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]

@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]

/-- Every Pauli phase factor $i^k$ is nonzero. -/
lemma pauliPhase_ne_zero (k : ZMod 4) : pauliPhase k ≠ 0 :=
  pow_ne_zero _ Complex.I_ne_zero

private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- Additivity of `pauliPhase`: $i^{k+m} = i^k i^m$ for $k, m \in \mathrm{ZMod}\,4$. -/
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl

/-- Product of `pauliPhase` over a finite index set equals `pauliPhase` of the sum in `ZMod 4`. -/
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]

/-- Conjugating `pauliPhase k` negates the exponent in `ZMod 4`. -/
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp

/-- Every `pauliPhase k` lies in `unitary ℂ`. -/
lemma pauliPhase_mem_unitary (k : ZMod 4) : pauliPhase k ∈ unitary ℂ := by
  rw [Unitary.mem_iff, star_pauliPhase, ← pauliPhase_add, ← pauliPhase_add]
  exact ⟨by rw [neg_add_cancel, pauliPhase_zero], by rw [add_neg_cancel, pauliPhase_zero]⟩

/-- The phase map `pauliPhase : ZMod 4 → ℂ` is injective. -/
lemma pauliPhase_injective : Function.Injective pauliPhase := by
  intro a b hab
  induction a using zmod4_cases <;> induction b using zmod4_cases
  all_goals
    first
    | rfl
    | (exfalso
       have hr := congrArg Complex.re hab
       have hi := congrArg Complex.im hab
       simp only [pauliPhase_zero, pauliPhase_one, pauliPhase_two, pauliPhase_three,
         Complex.one_re, Complex.neg_re, Complex.I_re, Complex.one_im, Complex.neg_im,
         Complex.I_im, neg_zero] at hr hi
       linarith)

/-- The complexified single-qubit Pauli-$Z$ matrix `diag(1, -1)`. -/
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal

/-- Definitional representation of `pauliZMatC` as `pauliZMat.map Complex.ofReal`. -/
lemma pauliZMatC_def : pauliZMatC = pauliZMat.map Complex.ofReal :=
  rfl

/-- Entry evaluation of `pauliZMatC`. -/
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl

/-- The complexified single-qubit Pauli-$X$ matrix `[[0, 1], [1, 0]]`. -/
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal

/-- Definitional representation of `pauliXMatC` as `pauliXMat.map Complex.ofReal`. -/
lemma pauliXMatC_def : pauliXMatC = pauliXMat.map Complex.ofReal :=
  rfl

/-- Entry evaluation of `pauliXMatC`. -/
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl

private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
lemma pauliZMatC_mul_self : pauliZMatC * pauliZMatC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma pauliXMatC_mul_self : pauliXMatC * pauliXMatC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma pauliZMatC_det : pauliZMatC.det = -1 := by
  simp [Matrix.det_fin_two]

@[simp]
lemma pauliXMatC_det : pauliXMatC.det = -1 := by
  simp [Matrix.det_fin_two]

/-- The four unphased Pauli matrices indexed by $(x, z) \in \mathrm{Bool} \times \mathrm{Bool}$:
$(0,0) \mapsto I$, $(1,0) \mapsto X$, $(0,1) \mapsto Z$, $(1,1) \mapsto Y$. -/
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat

@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl

@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl

@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl

@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl

/-- Every unphased Pauli matrix `pauliBitMat x z` is Hermitian. -/
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian

/-- Every unphased Pauli matrix squares to the identity: `pauliBitMat x z * pauliBitMat x z = 1`. -/
@[simp]
lemma pauliBitMat_mul_self (x z : Bool) : pauliBitMat x z * pauliBitMat x z = 1 := by
  cases x <;> cases z <;> simp

/-- Every unphased Pauli matrix lies in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
lemma pauliBitMat_mem_unitaryGroup (x z : Bool) :
    pauliBitMat x z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (pauliBitMat_isHermitian x z).eq,
    pauliBitMat_mul_self]

/-- The determinant of `pauliBitMat x z` is `1` when `(x, z) = (false, false)` and `-1` otherwise.
-/
lemma pauliBitMat_det (x z : Bool) :
    (pauliBitMat x z).det = if x = false ∧ z = false then 1 else -1 := by
  cases x <;> cases z <;> simp

/-- Phase cocycle `pauliMulPhase x₁ z₁ x₂ z₂ : ZMod 4` governing multiplication of two unphased
single-qubit Pauli matrices: $P_{x_1, z_1} P_{x_2, z_2} = i^{\mathrm{pauliMulPhase}}
P_{x_1 \oplus x_2, z_1 \oplus z_2}$. -/
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0

@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl

@[simp]
lemma pauliMulPhase_false_false_left (x z : Bool) : pauliMulPhase false false x z = 0 := by
  cases x <;> cases z <;> rfl

@[simp]
lemma pauliMulPhase_false_false_right (x z : Bool) : pauliMulPhase x z false false = 0 := by
  cases x <;> cases z <;> rfl

@[simp]
lemma pauliMulPhase_true_false_false_true : pauliMulPhase true false false true = 3 := rfl

@[simp]
lemma pauliMulPhase_true_false_true_true : pauliMulPhase true false true true = 1 := rfl

@[simp]
lemma pauliMulPhase_false_true_true_false : pauliMulPhase false true true false = 1 := rfl

@[simp]
lemma pauliMulPhase_false_true_true_true : pauliMulPhase false true true true = 3 := rfl

@[simp]
lemma pauliMulPhase_true_true_true_false : pauliMulPhase true true true false = 3 := rfl

@[simp]
lemma pauliMulPhase_true_true_false_true : pauliMulPhase true true false true = 1 := rfl

/-- Product formula for unphased single-qubit Pauli matrices. -/
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Single-qubit Pauli group matrix $i^k P_{x,z} \in \mathrm{Mat}_{2 \times 2}(\mathbb{C})$ for
$(k, x, z) \in \mathrm{ZMod}\,4 \times \mathrm{Bool} \times \mathrm{Bool}$. -/
noncomputable def pauliOneMat (k : ZMod 4) (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliPhase k • pauliBitMat x z

/-- Definitional equation for `pauliOneMat`. -/
lemma pauliOneMat_def (k : ZMod 4) (x z : Bool) :
    pauliOneMat k x z = pauliPhase k • pauliBitMat x z :=
  rfl

@[simp]
lemma pauliOneMat_zero_false_false : pauliOneMat 0 false false = 1 := by
  simp [pauliOneMat_def]

/-- Product of two `pauliOneMat` elements. -/
lemma pauliOneMat_mul (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Bool) :
    pauliOneMat k₁ x₁ z₁ * pauliOneMat k₂ x₂ z₂ =
      pauliOneMat (k₁ + k₂ + pauliMulPhase x₁ z₁ x₂ z₂) (xor x₁ x₂) (xor z₁ z₂) := by
  rw [pauliOneMat_def, pauliOneMat_def, pauliOneMat_def, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, smul_smul, pauliBitMat_mul, smul_smul, ← pauliPhase_add,
    ← pauliPhase_add]
  congr 2
  abel

/-- Every `pauliOneMat k x z` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
lemma pauliOneMat_mem_unitaryGroup (k : ZMod 4) (x z : Bool) :
    pauliOneMat k x z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliOneMat_def,
    Matrix.conjTranspose_smul, (pauliBitMat_isHermitian x z).eq, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, pauliBitMat_mul_self, smul_smul, star_pauliPhase, ← pauliPhase_add,
    neg_add_cancel, pauliPhase_zero, one_smul]

/-- Single-qubit Pauli element packaged inside `Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def pauliOneUnitary (k : ZMod 4) (x z : Bool) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨pauliOneMat k x z, pauliOneMat_mem_unitaryGroup k x z⟩

@[simp, grind =]
lemma coe_pauliOneUnitary (k : ZMod 4) (x z : Bool) :
    (pauliOneUnitary k x z : Matrix (Fin 2) (Fin 2) ℂ) = pauliOneMat k x z :=
  rfl

@[simp]
lemma pauliOneUnitary_zero_false_false : pauliOneUnitary 0 false false = 1 := by
  ext i j; simp

/-- Multiplication law in `Matrix.unitaryGroup (Fin 2) ℂ` for `pauliOneUnitary`. -/
lemma pauliOneUnitary_mul (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Bool) :
    pauliOneUnitary k₁ x₁ z₁ * pauliOneUnitary k₂ x₂ z₂ =
      pauliOneUnitary (k₁ + k₂ + pauliMulPhase x₁ z₁ x₂ z₂) (xor x₁ x₂) (xor z₁ z₂) := by
  apply Subtype.ext
  exact pauliOneMat_mul k₁ k₂ x₁ z₁ x₂ z₂

/-- Inverse of `pauliOneUnitary k x z` is `pauliOneUnitary (-k) x z`. -/
lemma pauliOneUnitary_inv (k : ZMod 4) (x z : Bool) :
    (pauliOneUnitary k x z)⁻¹ = pauliOneUnitary (-k) x z := by
  apply inv_eq_of_mul_eq_one_left
  rw [pauliOneUnitary_mul, pauliMulPhase_self, add_zero, neg_add_cancel, Bool.xor_self,
    Bool.xor_self, pauliOneUnitary_zero_false_false]

/-- Squared determinant of any `pauliOneMat k x z` equals $1$. -/
lemma pauliOneMat_det_sq (k : ZMod 4) (x z : Bool) :
    (pauliOneMat k x z).det ^ 2 = 1 := by
  rw [pauliOneMat_def, Matrix.det_smul, Fintype.card_fin, pauliBitMat_det]
  have hp4 : pauliPhase k ^ 4 = 1 := by
    rw [pauliPhase_def, ← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
  split_ifs
  · simpa [mul_pow, ← pow_mul] using hp4
  · rw [mul_neg_one, neg_sq, ← pow_mul]
    exact hp4

private lemma pauliOneMat_zero_one_eq_zero_iff (k : ZMod 4) (x z : Bool) :
    pauliOneMat k x z 0 1 = 0 ↔ x = false := by
  cases x <;> cases z
  · simp [pauliOneMat_def]
  · simp [pauliOneMat_def]
  · simp [pauliOneMat_def, pauliPhase_ne_zero k]
  · simp [pauliOneMat_def, pauliPhase_ne_zero k, Complex.I_ne_zero]

private lemma eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma pauliOneMat_injective_aux (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Bool)
    (h : pauliOneMat k₁ x₁ z₁ = pauliOneMat k₂ x₂ z₂) :
    k₁ = k₂ ∧ x₁ = x₂ ∧ z₁ = z₂ := by
  have h01 := congrFun (congrFun h 0) 1
  have hx : x₁ = x₂ := by
    cases hx1 : x₁ <;> cases hx2 : x₂
    · rfl
    · exfalso
      have h01' := congrFun (congrFun h 0) 1
      rw [hx1, hx2] at h01'
      have hc := (pauliOneMat_zero_one_eq_zero_iff k₁ false z₁).mpr rfl
      rw [h01', pauliOneMat_zero_one_eq_zero_iff] at hc
      cases hc
    · exfalso
      have h01' := congrFun (congrFun h 0) 1
      rw [hx1, hx2] at h01'
      have hc := (pauliOneMat_zero_one_eq_zero_iff k₂ false z₂).mpr rfl
      rw [← h01', pauliOneMat_zero_one_eq_zero_iff] at hc
      cases hc
    · rfl
  subst hx
  have hz : z₁ = z₂ := by
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    have h10 := congrFun (congrFun h 1) 0
    cases x₁ <;> cases z₁ <;> cases z₂
    · rfl
    · exfalso
      have h00' : pauliPhase k₁ = pauliPhase k₂ := by simpa [pauliOneMat_def] using h00
      have h11' : pauliPhase k₁ = -pauliPhase k₂ := by simpa [pauliOneMat_def] using h11
      exact pauliPhase_ne_zero k₁ (eq_zero_of_eq_neg (by linear_combination h00' + h11'))
    · exfalso
      have h00' : pauliPhase k₁ = pauliPhase k₂ := by simpa [pauliOneMat_def] using h00
      have h11' : -pauliPhase k₁ = pauliPhase k₂ := by simpa [pauliOneMat_def] using h11
      exact pauliPhase_ne_zero k₂ (eq_zero_of_eq_neg (by linear_combination -h00' - h11'))
    · rfl
    · rfl
    · exfalso
      have h01' : pauliPhase k₁ = pauliPhase k₂ * (-Complex.I) := by
        simpa [pauliOneMat_def] using h01
      have h10' : pauliPhase k₁ = pauliPhase k₂ * Complex.I := by
        simpa [pauliOneMat_def] using h10
      exact pauliPhase_ne_zero k₁ (eq_zero_of_eq_neg (by linear_combination h01' + h10'))
    · exfalso
      have h01' : pauliPhase k₁ * (-Complex.I) = pauliPhase k₂ := by
        simpa [pauliOneMat_def] using h01
      have h10' : pauliPhase k₁ * Complex.I = pauliPhase k₂ := by
        simpa [pauliOneMat_def] using h10
      exact pauliPhase_ne_zero k₂ (eq_zero_of_eq_neg (by linear_combination -h01' - h10'))
    · rfl
  subst hz
  have hk : k₁ = k₂ := by
    cases x₁ <;> cases z₁
    · exact pauliPhase_injective <| by simpa [pauliOneMat_def] using congrFun (congrFun h 0) 0
    · exact pauliPhase_injective <| by simpa [pauliOneMat_def] using congrFun (congrFun h 0) 0
    · exact pauliPhase_injective <| by simpa [pauliOneMat_def] using h01
    · exact pauliPhase_injective <| by simpa [pauliOneMat_def] using congrFun (congrFun h 1) 0
  exact ⟨hk, rfl, rfl⟩

/-- The parameterization `(k, x, z) ↦ pauliOneUnitary k x z` is injective. -/
lemma pauliOneUnitary_injective :
    Function.Injective (fun p : ZMod 4 × Bool × Bool ↦ pauliOneUnitary p.1 p.2.1 p.2.2) := by
  intro ⟨k₁, x₁, z₁⟩ ⟨k₂, x₂, z₂⟩ h
  obtain ⟨hk, hx, hz⟩ := pauliOneMat_injective_aux k₁ k₂ x₁ z₁ x₂ z₂ (congrArg Subtype.val h)
  simp [hk, hx, hz]

/-- Pauli-$X$ inside `Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def pauliXU : Matrix.unitaryGroup (Fin 2) ℂ := pauliOneUnitary 0 true false

/-- Pauli-$Y$ inside `Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def pauliYU : Matrix.unitaryGroup (Fin 2) ℂ := pauliOneUnitary 0 true true

/-- Pauli-$Z$ inside `Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def pauliZU : Matrix.unitaryGroup (Fin 2) ℂ := pauliOneUnitary 0 false true

/-- Scalar phase matrix $i I_2$ inside `Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def pauliIU : Matrix.unitaryGroup (Fin 2) ℂ := pauliOneUnitary 1 false false

@[simp] lemma coe_pauliXU : (pauliXU : Matrix (Fin 2) (Fin 2) ℂ) = pauliXMatC := by
  simp [pauliXU, pauliOneMat_def]

@[simp] lemma coe_pauliYU : (pauliYU : Matrix (Fin 2) (Fin 2) ℂ) = pauliYMat := by
  simp [pauliYU, pauliOneMat_def]

@[simp] lemma coe_pauliZU : (pauliZU : Matrix (Fin 2) (Fin 2) ℂ) = pauliZMatC := by
  simp [pauliZU, pauliOneMat_def]

@[simp] lemma coe_pauliIU : (pauliIU : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • 1 := by
  simp [pauliIU, pauliOneMat_def]

/-- Cyclic Pauli identity $Z X = i Y$ in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
lemma pauliZU_mul_pauliXU : pauliZU * pauliXU = pauliIU * pauliYU := by
  ext i j; simp [pauliZU, pauliXU, pauliIU, pauliYU, pauliOneUnitary_mul]

/-- Cyclic Pauli identity $X Y = i Z$ in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
lemma pauliXU_mul_pauliYU : pauliXU * pauliYU = pauliIU * pauliZU := by
  ext i j; simp [pauliXU, pauliYU, pauliIU, pauliZU, pauliOneUnitary_mul]

/-- Cyclic Pauli identity $Y Z = i X$ in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
lemma pauliYU_mul_pauliZU : pauliYU * pauliZU = pauliIU * pauliXU := by
  ext i j; simp [pauliYU, pauliZU, pauliIU, pauliXU, pauliOneUnitary_mul]

/-- The single-qubit Pauli group $P_1 = \langle X, Y, Z \rangle \le \mathrm{U}(2)$ of order $16$. -/
noncomputable def pauliGroupOne : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  Subgroup.closure {pauliXU, pauliYU, pauliZU}

/-- Definitional characterization of `pauliGroupOne`. -/
lemma pauliGroupOne_def :
    pauliGroupOne = Subgroup.closure {pauliXU, pauliYU, pauliZU} :=
  rfl

lemma pauliXU_mem_pauliGroupOne : pauliXU ∈ pauliGroupOne :=
  Subgroup.subset_closure (by simp)

lemma pauliYU_mem_pauliGroupOne : pauliYU ∈ pauliGroupOne :=
  Subgroup.subset_closure (by simp)

lemma pauliZU_mem_pauliGroupOne : pauliZU ∈ pauliGroupOne :=
  Subgroup.subset_closure (by simp)

lemma pauliIU_mem_pauliGroupOne : pauliIU ∈ pauliGroupOne := by
  have hYU : pauliYU * pauliYU = 1 := Subtype.ext (by simp)
  have h : pauliIU = pauliZU * pauliXU * pauliYU := by
    rw [pauliZU_mul_pauliXU, mul_assoc, hYU, mul_one]
  rw [h]
  exact pauliGroupOne.mul_mem (pauliGroupOne.mul_mem pauliZU_mem_pauliGroupOne
    pauliXU_mem_pauliGroupOne) pauliYU_mem_pauliGroupOne

lemma pauliOneUnitary_mem_pauliGroupOne (k : ZMod 4) (x z : Bool) :
    pauliOneUnitary k x z ∈ pauliGroupOne := by
  have hbit : pauliOneUnitary 0 x z ∈ pauliGroupOne := by
    cases x <;> cases z
    · simpa only [pauliOneUnitary_zero_false_false] using pauliGroupOne.one_mem
    · exact pauliZU_mem_pauliGroupOne
    · exact pauliXU_mem_pauliGroupOne
    · exact pauliYU_mem_pauliGroupOne
  have hphase : ∀ m : ZMod 4, pauliOneUnitary m false false ∈ pauliGroupOne := by
    intro m
    induction m using zmod4_cases
    · simpa only [pauliOneUnitary_zero_false_false] using pauliGroupOne.one_mem
    · exact pauliIU_mem_pauliGroupOne
    · have h2 : pauliIU * pauliIU = pauliOneUnitary 2 false false := by
        rw [pauliIU, pauliOneUnitary_mul]; rfl
      rw [← h2]
      exact pauliGroupOne.mul_mem pauliIU_mem_pauliGroupOne pauliIU_mem_pauliGroupOne
    · have h3 : (pauliIU)⁻¹ = pauliOneUnitary 3 false false := by
        rw [pauliIU, pauliOneUnitary_inv]; rfl
      rw [← h3]
      exact pauliGroupOne.inv_mem pauliIU_mem_pauliGroupOne
  have hmul : pauliOneUnitary k x z = pauliOneUnitary k false false * pauliOneUnitary 0 x z := by
    rw [pauliOneUnitary_mul, pauliMulPhase_false_false_left, add_zero, add_zero, Bool.false_xor,
      Bool.false_xor]
  rw [hmul]
  exact pauliGroupOne.mul_mem (hphase k) hbit

/-- Exact membership characterization of `pauliGroupOne`: $U \in P_1$ iff $U = i^k P_{x,z}$. -/
@[simp, grind =]
theorem mem_pauliGroupOne_iff {U : Matrix.unitaryGroup (Fin 2) ℂ} :
    U ∈ pauliGroupOne ↔ ∃ (k : ZMod 4) (x z : Bool), U = pauliOneUnitary k x z := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · refine Subgroup.closure_induction (p := fun V _ ↦ ∃ k x z, V = pauliOneUnitary k x z)
      (fun V hV ↦ ?_) ⟨0, false, false, pauliOneUnitary_zero_false_false.symm⟩
      (fun _ _ _ _ ⟨k₁, x₁, z₁, h₁⟩ ⟨k₂, x₂, z₂, h₂⟩ ↦ ?_)
      (fun _ _ ⟨k, x, z, h⟩ ↦ ?_) hU
    · rcases hV with rfl | rfl | rfl
      · exact ⟨0, true, false, rfl⟩
      · exact ⟨0, true, true, rfl⟩
      · exact ⟨0, false, true, rfl⟩
    · subst h₁ h₂
      exact ⟨_, _, _, pauliOneUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂⟩
    · subst h
      exact ⟨-k, x, z, pauliOneUnitary_inv k x z⟩
  · rintro ⟨k, x, z, rfl⟩
    exact pauliOneUnitary_mem_pauliGroupOne k x z

/-- Explicit enumeration equivalence $P_1 = \{\pm I, \pm iI, \pm X, \pm iX, \pm Y, \pm iY, \pm Z,
\pm iZ\}$ matching `16` elements. -/
theorem mem_pauliGroupOne_iff_eq_smul {U : Matrix.unitaryGroup (Fin 2) ℂ} :
    U ∈ pauliGroupOne ↔
      (∃ c ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ),
        ∃ P ∈ ({(1 : Matrix (Fin 2) (Fin 2) ℂ), pauliXMatC, pauliYMat, pauliZMatC} :
          Set (Matrix (Fin 2) (Fin 2) ℂ)),
          (U : Matrix (Fin 2) (Fin 2) ℂ) = c • P) := by
  rw [mem_pauliGroupOne_iff]
  constructor
  · rintro ⟨k, x, z, rfl⟩
    refine ⟨pauliPhase k, ?_, pauliBitMat x z, ?_, rfl⟩
    · induction k using zmod4_cases <;> simp
    · cases x <;> cases z <;> simp
  · rintro ⟨c, hc, P, hP, hU⟩
    have hk : ∃ k : ZMod 4, pauliPhase k = c := by
      rcases hc with rfl | rfl | rfl | rfl
      exacts [⟨0, pauliPhase_zero⟩, ⟨2, pauliPhase_two⟩, ⟨1, pauliPhase_one⟩,
        ⟨3, pauliPhase_three⟩]
    have hbit : ∃ x z : Bool, pauliBitMat x z = P := by
      rcases hP with rfl | rfl | rfl | rfl
      exacts [⟨false, false, rfl⟩, ⟨true, false, rfl⟩, ⟨true, true, rfl⟩, ⟨false, true, rfl⟩]
    obtain ⟨k, rfl⟩ := hk
    obtain ⟨x, z, rfl⟩ := hbit
    exact ⟨k, x, z, Subtype.ext hU⟩

/-- Every element of `pauliGroupOne` has squared determinant equal to $1$. -/
lemma det_sq_eq_one_of_mem_pauliGroupOne {U : Matrix.unitaryGroup (Fin 2) ℂ}
    (hU : U ∈ pauliGroupOne) : (U : Matrix (Fin 2) (Fin 2) ℂ).det ^ 2 = 1 := by
  obtain ⟨k, x, z, rfl⟩ := mem_pauliGroupOne_iff.mp hU
  exact pauliOneMat_det_sq k x z

/-- Canonical bijection `ZMod 4 × Bool × Bool ≃ ↥pauliGroupOne`. -/
noncomputable def equivPauliGroupOne : ZMod 4 × Bool × Bool ≃ ↥pauliGroupOne :=
  Equiv.ofBijective
    (fun p ↦ ⟨pauliOneUnitary p.1 p.2.1 p.2.2, pauliOneUnitary_mem_pauliGroupOne p.1 p.2.1 p.2.2⟩)
    ⟨fun _ _ h ↦ pauliOneUnitary_injective (congrArg Subtype.val h),
     fun ⟨_, h⟩ ↦ let ⟨k, x, z, hk⟩ := mem_pauliGroupOne_iff.mp h; ⟨(k, x, z), Subtype.ext hk.symm⟩⟩

@[simp, grind =]
lemma equivPauliGroupOne_apply (p : ZMod 4 × Bool × Bool) :
    (equivPauliGroupOne p : Matrix.unitaryGroup (Fin 2) ℂ) = pauliOneUnitary p.1 p.2.1 p.2.2 :=
  rfl

/-- Inverse evaluation of `equivPauliGroupOne` on `pauliOneUnitary k x z`. -/
@[simp, grind =]
lemma equivPauliGroupOne_symm_apply (k : ZMod 4) (x z : Bool) :
    equivPauliGroupOne.symm ⟨pauliOneUnitary k x z, pauliOneUnitary_mem_pauliGroupOne k x z⟩ =
      (k, x, z) :=
  equivPauliGroupOne.symm_apply_eq.mpr rfl

/-- The single-qubit Pauli group $P_1$ has finite order $16$. -/
theorem natCard_pauliGroupOne : Nat.card ↥pauliGroupOne = 16 := by
  rw [← Nat.card_congr equivPauliGroupOne, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The single-qubit Pauli group $P_1$ is a $2$-group. -/
theorem isPGroup_pauliGroupOne : IsPGroup 2 ↥pauliGroupOne := by
  have : Finite ↥pauliGroupOne := Nat.finite_of_card_ne_zero (by rw [natCard_pauliGroupOne]; decide)
  exact IsPGroup.of_card (n := 4) (by rw [natCard_pauliGroupOne]; norm_num)

/-- The single-qubit Pauli group $P_1$ is non-abelian ($XZ = -ZX$). -/
theorem not_isMulCommutative_pauliGroupOne : ¬ IsMulCommutative ↥pauliGroupOne := by
  intro ⟨⟨hcomm⟩⟩
  have h := hcomm ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩ ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩
  have hmat := congrArg (fun u : ↥pauliGroupOne ↦ ((u : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmat
  norm_num at hmat

/-- The center of `pauliGroupOne` consists precisely of the scalar phase elements `pauliOneUnitary
k false false` ($k \in \mathrm{ZMod}\,4$). -/
theorem mem_center_pauliGroupOne_iff (U : ↥pauliGroupOne) :
    U ∈ Subgroup.center ↥pauliGroupOne ↔ ∃ k : ZMod 4, (U : Matrix.unitaryGroup (Fin 2) ℂ) =
      pauliOneUnitary k false false := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hU
    obtain ⟨k, x, z, hk⟩ := mem_pauliGroupOne_iff.mp U.property
    have hX := congrArg (fun g : ↥pauliGroupOne ↦ ((g : Matrix.unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) (hU ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩)
    have hZ := congrArg (fun g : ↥pauliGroupOne ↦ ((g : Matrix.unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) (hU ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hk] at hX hZ
    cases x <;> cases z
    · exact ⟨k, hk⟩
    · have h01' : pauliPhase k = -pauliPhase k := by
        simpa [pauliOneMat_def, Matrix.mul_apply, Fin.sum_univ_two] using
          (congrFun (congrFun hX 0) 1).symm
      exact absurd (eq_zero_of_eq_neg h01') (pauliPhase_ne_zero k)
    · have h01' : pauliPhase k = -pauliPhase k := by
        simpa [pauliOneMat_def, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hZ 0) 1
      exact absurd (eq_zero_of_eq_neg h01') (pauliPhase_ne_zero k)
    · have h01' : pauliPhase k * Complex.I = -(pauliPhase k * Complex.I) := by
        simpa [pauliOneMat_def, Matrix.mul_apply, Fin.sum_univ_two] using
          (congrFun (congrFun hZ 0) 1).symm
      exact absurd (eq_zero_of_eq_neg h01')
        (mul_ne_zero (pauliPhase_ne_zero k) Complex.I_ne_zero)
  · rintro ⟨k, hk⟩ g
    obtain ⟨m, x, z, hm⟩ := mem_pauliGroupOne_iff.mp g.property
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hk, hm]
    apply Subtype.ext
    rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, coe_pauliOneUnitary,
      coe_pauliOneUnitary, pauliOneMat_mul, pauliOneMat_mul, pauliMulPhase_false_false_left,
      pauliMulPhase_false_false_right, Bool.xor_false, Bool.false_xor, Bool.xor_false,
      Bool.false_xor, add_comm m k]

/-- Order of the center of `pauliGroupOne` is $4$. -/
theorem natCard_center_pauliGroupOne : Nat.card ↥(Subgroup.center ↥pauliGroupOne) = 4 := by
  let e : ZMod 4 ≃ ↥(Subgroup.center ↥pauliGroupOne) :=
    Equiv.ofBijective
      (fun k ↦ ⟨⟨pauliOneUnitary k false false, pauliOneUnitary_mem_pauliGroupOne k false false⟩,
        (mem_center_pauliGroupOne_iff _).mpr ⟨k, rfl⟩⟩)
      ⟨fun a b hab ↦ pauliPhase_injective <| by
          simpa [pauliOneMat_def] using congrFun (congrFun
            (congrArg (fun x : ↥(Subgroup.center ↥pauliGroupOne) ↦
              ((x.val.val : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) hab) 0) 0,
       fun ⟨U, hU⟩ ↦ let ⟨k, hk⟩ := (mem_center_pauliGroupOne_iff U).mp hU
          ⟨k, Subtype.ext (Subtype.ext hk.symm)⟩⟩
  rw [← Nat.card_congr e, Nat.card_zmod]

end SingleQubitPauliGroup

end QuantumInformation

namespace Matrix

open PaperLib.Matrix (kroneckerReindex kroneckerReindex_apply)

open scoped Kronecker

/-- Conjugate-transpose distributes over `PaperLib.Matrix.kroneckerReindex` over any commutative
magma with `StarMul`. -/
@[simp, grind =]
lemma conjTranspose_kroneckerReindex {m₁ n₁ m₂ n₂ : ℕ} {R : Type*} [CommMagma R] [StarMul R]
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (kroneckerReindex A B)ᴴ = kroneckerReindex Aᴴ Bᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, star_mul, mul_comm]

/-- The reindexed Kronecker product `PaperLib.Matrix.kroneckerReindex A B` of two diagonal square
matrices is diagonal. -/
lemma isDiag_kroneckerReindex {m n : ℕ} {R : Type*} [MulZeroClass R]
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsDiag) (hB : B.IsDiag) : (kroneckerReindex A B).IsDiag := by
  intro i j hij
  have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
    finProdFinEquiv.symm.injective.ne hij
  simp only [finProdFinEquiv_symm_apply, ne_eq, Prod.mk.injEq, not_and_or] at hne
  rw [kroneckerReindex_apply]
  rcases hne with h1 | h2
  · rw [hA h1, zero_mul]
  · rw [hB h2, mul_zero]

end Matrix

namespace QuantumInformation

section TwoQubitPauliGroup

/-- Canonical bijection between pairs of qubit indices `Fin 2 × Fin 2` and `Fin 4`. -/
def finTwoProdEquiv : Fin 2 × Fin 2 ≃ Fin 4 :=
  finProdFinEquiv (m := 2) (n := 2)

/-- Definitional identification of `finTwoProdEquiv` with `finProdFinEquiv`. -/
lemma finTwoProdEquiv_def : finTwoProdEquiv = finProdFinEquiv (m := 2) (n := 2) :=
  rfl

@[simp] lemma finTwoProdEquiv_symm_zero : finTwoProdEquiv.symm 0 = (0, 0) := rfl

@[simp] lemma finTwoProdEquiv_symm_one : finTwoProdEquiv.symm 1 = (0, 1) := rfl

@[simp] lemma finTwoProdEquiv_symm_two : finTwoProdEquiv.symm 2 = (1, 0) := rfl

@[simp] lemma finTwoProdEquiv_symm_three : finTwoProdEquiv.symm 3 = (1, 1) := rfl

@[simp] lemma finTwoProdEquiv_apply_zero_zero : finTwoProdEquiv (0, 0) = 0 := rfl

@[simp] lemma finTwoProdEquiv_apply_zero_one : finTwoProdEquiv (0, 1) = 1 := rfl

@[simp] lemma finTwoProdEquiv_apply_one_zero : finTwoProdEquiv (1, 0) = 2 := rfl

@[simp] lemma finTwoProdEquiv_apply_one_one : finTwoProdEquiv (1, 1) = 3 := rfl

/-- A `PaperLib.Matrix.kroneckerReindex` product of matrices with squared determinant $1$ lies in
`SL(4, ℂ)`. -/
def kroneckerReindexSL (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ^ 2 = 1)
    (hB : B.det ^ 2 = 1) : SL(4, ℂ) :=
  ⟨PaperLib.Matrix.kroneckerReindex A B, by rw [Matrix.det_kroneckerReindex, hA, hB, one_mul]⟩

@[simp, grind =]
lemma coe_kroneckerReindexSL (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ^ 2 = 1)
    (hB : B.det ^ 2 = 1) :
    (kroneckerReindexSL A B hA hB : Matrix (Fin 4) (Fin 4) ℂ) =
      PaperLib.Matrix.kroneckerReindex A B :=
  rfl

/-- Canonical embedding $P_1 \hookrightarrow \mathrm{SL}_4(\mathbb{C})$ sending
$U \mapsto U \otimes I_2$. -/
noncomputable def leftPauliOneHom : ↥pauliGroupOne →* SL(4, ℂ) where
  toFun U := kroneckerReindexSL (U.val : Matrix (Fin 2) (Fin 2) ℂ) 1
    (det_sq_eq_one_of_mem_pauliGroupOne U.property) (by rw [Matrix.det_one, one_pow])
  map_one' := Subtype.ext <| by
    change PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1
    exact PaperLib.Matrix.kroneckerReindex_one_one
  map_mul' U V := Subtype.ext <| by
    change PaperLib.Matrix.kroneckerReindex ((U.val : Matrix (Fin 2) (Fin 2) ℂ) *
        (V.val : Matrix (Fin 2) (Fin 2) ℂ)) 1 =
      PaperLib.Matrix.kroneckerReindex (U.val : Matrix (Fin 2) (Fin 2) ℂ) 1 *
        PaperLib.Matrix.kroneckerReindex (V.val : Matrix (Fin 2) (Fin 2) ℂ) 1
    rw [← PaperLib.Matrix.kroneckerReindex_mul, mul_one]

/-- Canonical embedding $P_1 \hookrightarrow \mathrm{SL}_4(\mathbb{C})$ sending
$V \mapsto I_2 \otimes V$. -/
noncomputable def rightPauliOneHom : ↥pauliGroupOne →* SL(4, ℂ) where
  toFun V := kroneckerReindexSL 1 (V.val : Matrix (Fin 2) (Fin 2) ℂ)
    (by rw [Matrix.det_one, one_pow]) (det_sq_eq_one_of_mem_pauliGroupOne V.property)
  map_one' := Subtype.ext <| by
    change PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1
    exact PaperLib.Matrix.kroneckerReindex_one_one
  map_mul' U V := Subtype.ext <| by
    change PaperLib.Matrix.kroneckerReindex 1
      ((U.val : Matrix (Fin 2) (Fin 2) ℂ) * (V.val : Matrix (Fin 2) (Fin 2) ℂ)) =
      PaperLib.Matrix.kroneckerReindex 1 (U.val : Matrix (Fin 2) (Fin 2) ℂ) *
        PaperLib.Matrix.kroneckerReindex 1 (V.val : Matrix (Fin 2) (Fin 2) ℂ)
    rw [← PaperLib.Matrix.kroneckerReindex_mul, one_mul]

@[simp]
lemma coe_leftPauliOneHom (U : ↥pauliGroupOne) :
    (leftPauliOneHom U : Matrix (Fin 4) (Fin 4) ℂ) =
      PaperLib.Matrix.kroneckerReindex (U.val : Matrix (Fin 2) (Fin 2) ℂ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

@[simp]
lemma coe_rightPauliOneHom (V : ↥pauliGroupOne) :
    (rightPauliOneHom V : Matrix (Fin 4) (Fin 4) ℂ) =
      PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (V.val : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

/-- `leftPauliOneHom` is injective. -/
lemma leftPauliOneHom_injective : Function.Injective leftPauliOneHom := by
  intro U V hUV
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  have h := congrFun (congrFun (congrArg (fun g : SL(4, ℂ) ↦ (g : Matrix (Fin 4) (Fin 4) ℂ)) hUV)
    (finProdFinEquiv (i, (0 : Fin 2)))) (finProdFinEquiv (j, (0 : Fin 2)))
  rw [coe_leftPauliOneHom, coe_leftPauliOneHom,
    PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv,
    PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv] at h
  simpa only [Matrix.one_apply_eq, mul_one] using h

/-- `rightPauliOneHom` is injective. -/
lemma rightPauliOneHom_injective : Function.Injective rightPauliOneHom := by
  intro U V hUV
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  have h := congrFun (congrFun (congrArg (fun g : SL(4, ℂ) ↦ (g : Matrix (Fin 4) (Fin 4) ℂ)) hUV)
    (finProdFinEquiv ((0 : Fin 2), i))) (finProdFinEquiv ((0 : Fin 2), j))
  rw [coe_rightPauliOneHom, coe_rightPauliOneHom,
    PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv,
    PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv] at h
  simpa only [Matrix.one_apply_eq, one_mul] using h

/-- Elements in the image of `leftPauliOneHom` and `rightPauliOneHom` commute pairwise. -/
lemma commute_leftPauliOneHom_rightPauliOneHom (U V : ↥pauliGroupOne) :
    Commute (leftPauliOneHom U) (rightPauliOneHom V) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_leftPauliOneHom,
    coe_rightPauliOneHom, ← PaperLib.Matrix.kroneckerReindex_mul,
    ← PaperLib.Matrix.kroneckerReindex_mul, mul_one, one_mul, mul_one, one_mul]

/-- The left factor subgroup $P_1 \otimes I_2 \le \mathrm{SL}_4(\mathbb{C})$. -/
noncomputable def pauliGroupTwoLeft : Subgroup SL(4, ℂ) :=
  leftPauliOneHom.range

/-- The right factor subgroup $I_2 \otimes P_1 \le \mathrm{SL}_4(\mathbb{C})$. -/
noncomputable def pauliGroupTwoRight : Subgroup SL(4, ℂ) :=
  rightPauliOneHom.range

/-- The two-qubit Pauli group $P_2 = \{M \otimes N \mid M, N \in P_1\} \le
\mathrm{SL}_4(\mathbb{C})$. -/
noncomputable def pauliGroupTwo : Subgroup SL(4, ℂ) :=
  pauliGroupTwoLeft ⊔ pauliGroupTwoRight

/-- Definitional representation of `pauliGroupTwo`. -/
lemma pauliGroupTwo_def : pauliGroupTwo = pauliGroupTwoLeft ⊔ pauliGroupTwoRight :=
  rfl

lemma le_pauliGroupTwo_left : pauliGroupTwoLeft ≤ pauliGroupTwo :=
  le_sup_left

lemma le_pauliGroupTwo_right : pauliGroupTwoRight ≤ pauliGroupTwo :=
  le_sup_right

/-- Internal local central-product decomposition of $P_2$ inside $\mathrm{SL}_4(\mathbb{C})$:
$P_2 = (P_1 \otimes I_2) \circ (I_2 \otimes P_1)$. -/
theorem isInternalLocalCentralProduct_pauliGroupTwo :
    pauliGroupTwoLeft.IsInternalLocalCentralProduct pauliGroupTwoRight pauliGroupTwo := by
  rw [Subgroup.isInternalLocalCentralProduct_iff_sup_eq_and_commute]
  refine ⟨rfl, ?_⟩
  rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩
  exact commute_leftPauliOneHom_rightPauliOneHom U V

/-- Inside the group $P_2$, `pauliGroupTwoLeft` and `pauliGroupTwoRight` form an internal central
product. -/
theorem isInternalCentralProduct_pauliGroupTwo :
    (pauliGroupTwoLeft.subgroupOf pauliGroupTwo).IsInternalCentralProduct
      (pauliGroupTwoRight.subgroupOf pauliGroupTwo) :=
  isInternalLocalCentralProduct_pauliGroupTwo.isInternalCentralProduct_subgroupOf

/-- Exact membership characterization of $P_2$: $g \in P_2$ iff $g = M \otimes N$ for some
$M, N \in P_1$. -/
@[simp, grind =]
theorem mem_pauliGroupTwo_iff {g : SL(4, ℂ)} :
    g ∈ pauliGroupTwo ↔ ∃ U V : ↥pauliGroupOne,
      (g : Matrix (Fin 4) (Fin 4) ℂ) =
        PaperLib.Matrix.kroneckerReindex (U.val : Matrix (Fin 2) (Fin 2) ℂ)
          (V.val : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · intro hg
    have hgmul : (g : SL(4, ℂ)) ∈
        (pauliGroupTwoLeft : Set SL(4, ℂ)) * (pauliGroupTwoRight : Set SL(4, ℂ)) := by
      rw [isInternalLocalCentralProduct_pauliGroupTwo.mul_eq_coe]
      exact hg
    rcases hgmul with ⟨_, ⟨U, rfl⟩, _, ⟨V, rfl⟩, rfl⟩
    refine ⟨U, V, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_leftPauliOneHom, coe_rightPauliOneHom,
      ← PaperLib.Matrix.kroneckerReindex_mul, mul_one, one_mul]
  · rintro ⟨U, V, hUV⟩
    have hg : g = leftPauliOneHom U * rightPauliOneHom V := by
      apply Subtype.ext
      rw [hUV, Matrix.SpecialLinearGroup.coe_mul, coe_leftPauliOneHom, coe_rightPauliOneHom,
        ← PaperLib.Matrix.kroneckerReindex_mul, mul_one, one_mul]
    rw [hg]
    exact pauliGroupTwo.mul_mem (le_pauliGroupTwo_left ⟨U, rfl⟩) (le_pauliGroupTwo_right ⟨V, rfl⟩)

/-- Every matrix in `pauliGroupTwo` is unitary. -/
lemma mem_unitaryGroup_of_mem_pauliGroupTwo {g : SL(4, ℂ)} (hg : g ∈ pauliGroupTwo) :
    (g : Matrix (Fin 4) (Fin 4) ℂ) ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  obtain ⟨U, V, hUV⟩ := mem_pauliGroupTwo_iff.mp hg
  rw [Matrix.mem_unitaryGroup_iff, hUV, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kroneckerReindex, ← PaperLib.Matrix.kroneckerReindex_mul]
  have h1 := U.val.property
  have h2 := V.val.property
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h1 h2
  rw [h1, h2, PaperLib.Matrix.kroneckerReindex_one_one]

private lemma inf_pauliGroupTwo_eq_scalar {g : SL(4, ℂ)}
    (hg : g ∈ pauliGroupTwoLeft ⊓ pauliGroupTwoRight) :
    ∃ k : ZMod 4, g = leftPauliOneHom ⟨pauliOneUnitary k false false,
      pauliOneUnitary_mem_pauliGroupOne k false false⟩ := by
  rcases hg with ⟨⟨U, hU⟩, ⟨V, hV⟩⟩
  have heq : PaperLib.Matrix.kroneckerReindex (U.val : Matrix (Fin 2) (Fin 2) ℂ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (V.val : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := congrArg (fun x : SL(4, ℂ) ↦ (x : Matrix (Fin 4) (Fin 4) ℂ)) (hU.trans hV.symm)
    simpa only [coe_leftPauliOneHom, coe_rightPauliOneHom] using h
  have h02 : (U.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have h := congrFun (congrFun heq (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))))
      (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))
    rw [PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv,
      PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv] at h
    simpa [Matrix.one_apply] using h
  have h00 : (U.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (V.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    have h := congrFun (congrFun heq (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))))
      (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
    rw [PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv,
      PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv] at h
    simpa [Matrix.one_apply] using h
  have h22 : (U.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (V.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    have h := congrFun (congrFun heq (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))))
      (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))
    rw [PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv,
      PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv] at h
    simpa [Matrix.one_apply] using h
  obtain ⟨k, x, z, hUx⟩ := mem_pauliGroupOne_iff.mp U.property
  have hU_entry : ∀ i j : Fin 2, (U.val : Matrix (Fin 2) (Fin 2) ℂ) i j =
      pauliOneMat k x z i j := by
    intro i j; rw [hUx, coe_pauliOneUnitary]
  have hxz : x = false ∧ z = false := by
    cases x <;> cases z
    · exact ⟨rfl, rfl⟩
    · exfalso
      have ha : pauliPhase k = -pauliPhase k := by
        simpa [pauliOneMat_def] using
          (hU_entry 0 0).symm.trans ((h00.trans h22.symm).trans (hU_entry 1 1))
      exact pauliPhase_ne_zero k (eq_zero_of_eq_neg ha)
    · exfalso
      have h02' : pauliPhase k = 0 := by simpa [pauliOneMat_def] using (hU_entry 0 1).symm.trans h02
      exact pauliPhase_ne_zero k h02'
    · exfalso
      have h02' : -(pauliPhase k * Complex.I) = 0 := by
        simpa [pauliOneMat_def] using (hU_entry 0 1).symm.trans h02
      exact (mul_ne_zero (pauliPhase_ne_zero k) Complex.I_ne_zero) (neg_eq_zero.mp h02')
  refine ⟨k, ?_⟩
  rw [← hU]
  congr 1
  ext i j
  rw [hU_entry i j, hxz.1, hxz.2]
  rfl

/-- Exact characterization of the intersection `pauliGroupTwoLeft ⊓ pauliGroupTwoRight`: its
elements are precisely the four scalar phases `leftPauliOneHom ⟨pauliOneUnitary k false false, _⟩`
($k \in \mathrm{ZMod}\,4$). -/
theorem mem_pauliGroupTwoLeft_inf_pauliGroupTwoRight_iff (g : SL(4, ℂ)) :
    g ∈ pauliGroupTwoLeft ⊓ pauliGroupTwoRight ↔
      ∃ k : ZMod 4, g = leftPauliOneHom ⟨pauliOneUnitary k false false,
        pauliOneUnitary_mem_pauliGroupOne k false false⟩ := by
  refine ⟨inf_pauliGroupTwo_eq_scalar, ?_⟩
  rintro ⟨k, rfl⟩
  refine ⟨⟨⟨pauliOneUnitary k false false, pauliOneUnitary_mem_pauliGroupOne k false false⟩, rfl⟩,
    ⟨⟨pauliOneUnitary k false false, pauliOneUnitary_mem_pauliGroupOne k false false⟩,
      Subtype.ext <| by
        rw [coe_rightPauliOneHom, coe_leftPauliOneHom, coe_pauliOneUnitary, pauliOneMat_def,
          pauliBitMat_false_false, PaperLib.Matrix.kroneckerReindex_smul,
          PaperLib.Matrix.smul_kroneckerReindex]⟩⟩

/-- Matrix-level characterization of the intersection
$P_2^{(L)} \cap P_2^{(R)} = \{\pm I_4, \pm i I_4\}$. -/
theorem mem_pauliGroupTwoLeft_inf_pauliGroupTwoRight_iff_coe (g : SL(4, ℂ)) :
    g ∈ pauliGroupTwoLeft ⊓ pauliGroupTwoRight ↔
      (g : Matrix (Fin 4) (Fin 4) ℂ) ∈
        ({(1 : Matrix (Fin 4) (Fin 4) ℂ), -1, Complex.I • 1, (-Complex.I) • 1} :
          Set (Matrix (Fin 4) (Fin 4) ℂ)) := by
  rw [mem_pauliGroupTwoLeft_inf_pauliGroupTwoRight_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [coe_leftPauliOneHom, coe_pauliOneUnitary, pauliOneMat_def, pauliBitMat_false_false,
      PaperLib.Matrix.smul_kroneckerReindex, PaperLib.Matrix.kroneckerReindex_one_one]
    induction k using zmod4_cases <;> simp
  · intro hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    have hk : ∃ k : ZMod 4, pauliPhase k • (1 : Matrix (Fin 4) (Fin 4) ℂ) = g := by
      rcases hg with h | h | h | h
      · exact ⟨0, by rw [h, pauliPhase_zero, one_smul]⟩
      · exact ⟨2, by rw [h, pauliPhase_two, neg_one_smul]⟩
      · exact ⟨1, by rw [h, pauliPhase_one]⟩
      · exact ⟨3, by rw [h, pauliPhase_three]⟩
    obtain ⟨k, hk⟩ := hk
    refine ⟨k, Subtype.ext ?_⟩
    rw [coe_leftPauliOneHom, coe_pauliOneUnitary, pauliOneMat_def, pauliBitMat_false_false,
      PaperLib.Matrix.smul_kroneckerReindex, PaperLib.Matrix.kroneckerReindex_one_one, hk]

/-- Order of the overlap `(P_1 ⊗ I_2) ⊓ (I_2 ⊗ P_1)` equals $4$. -/
theorem natCard_pauliGroupTwo_inf :
    Nat.card ↥(pauliGroupTwoLeft ⊓ pauliGroupTwoRight) = 4 := by
  let e : ZMod 4 ≃ ↥(pauliGroupTwoLeft ⊓ pauliGroupTwoRight) :=
    Equiv.ofBijective
      (fun k ↦ ⟨leftPauliOneHom ⟨pauliOneUnitary k false false,
          pauliOneUnitary_mem_pauliGroupOne k false false⟩,
        (mem_pauliGroupTwoLeft_inf_pauliGroupTwoRight_iff _).mpr ⟨k, rfl⟩⟩)
      ⟨fun a b hab ↦ pauliPhase_injective <| by
          have h := congrFun (congrFun (congrArg
            (fun x : ↥(pauliGroupTwoLeft ⊓ pauliGroupTwoRight) ↦ (x.val : Matrix (Fin 4) (Fin 4) ℂ))
            hab) (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))))
            (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
          simpa [coe_leftPauliOneHom, pauliOneMat_def,
            PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv] using h,
       fun ⟨_, hg⟩ ↦ let ⟨k, hk⟩ := (mem_pauliGroupTwoLeft_inf_pauliGroupTwoRight_iff _).mp hg
          ⟨k, Subtype.ext hk.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_zmod]

/-- The two-qubit Pauli group $P_2$ has finite order $64$. -/
theorem natCard_pauliGroupTwo : Nat.card ↥pauliGroupTwo = 64 := by
  have hcard := isInternalCentralProduct_pauliGroupTwo.natCard_mul_inf
  have hL : Nat.card ↥(pauliGroupTwoLeft.subgroupOf pauliGroupTwo) = 16 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_pauliGroupTwo_left).toEquiv]
    change Nat.card ↥leftPauliOneHom.range = 16
    rw [← Nat.card_congr (Equiv.ofBijective leftPauliOneHom.rangeRestrict
        ⟨fun _ _ h ↦ leftPauliOneHom_injective (congrArg Subtype.val h),
         leftPauliOneHom.rangeRestrict_surjective⟩), natCard_pauliGroupOne]
  have hR : Nat.card ↥(pauliGroupTwoRight.subgroupOf pauliGroupTwo) = 16 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_pauliGroupTwo_right).toEquiv]
    change Nat.card ↥rightPauliOneHom.range = 16
    rw [← Nat.card_congr (Equiv.ofBijective rightPauliOneHom.rangeRestrict
        ⟨fun _ _ h ↦ rightPauliOneHom_injective (congrArg Subtype.val h),
         rightPauliOneHom.rangeRestrict_surjective⟩), natCard_pauliGroupOne]
  have hinfEquiv :
      ↥(pauliGroupTwoLeft.subgroupOf pauliGroupTwo ⊓
          pauliGroupTwoRight.subgroupOf pauliGroupTwo) ≃
        ↥(pauliGroupTwoLeft ⊓ pauliGroupTwoRight) :=
    { toFun := fun ⟨x, hxL, hxR⟩ ↦ ⟨x.val, hxL, hxR⟩
      invFun := fun ⟨x, hxL, hxR⟩ ↦ ⟨⟨x, le_pauliGroupTwo_left hxL⟩, hxL, hxR⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hinf : Nat.card ↥(pauliGroupTwoLeft.subgroupOf pauliGroupTwo ⊓
      pauliGroupTwoRight.subgroupOf pauliGroupTwo) = 4 := by
    rw [Nat.card_congr hinfEquiv, natCard_pauliGroupTwo_inf]
  rw [hL, hR, hinf] at hcard
  omega

private lemma map_pauliGroupOne_le_closure (f : ↥pauliGroupOne →* SL(4, ℂ))
    (K : Subgroup SL(4, ℂ))
    (hX : f ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩ ∈ K)
    (hY : f ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩ ∈ K)
    (hZ : f ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩ ∈ K) :
    f.range ≤ K := by
  rintro _ ⟨⟨U, hU⟩, rfl⟩
  refine Subgroup.closure_induction (p := fun u hu ↦ f ⟨u, hu⟩ ∈ K)
    (fun x hx ↦ ?_) (by change f 1 ∈ K; rw [map_one]; exact K.one_mem)
    (fun x y hx hy ihx ihy ↦ by
      have hmul : (⟨x * y, pauliGroupOne.mul_mem hx hy⟩ : ↥pauliGroupOne) =
          ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [hmul, map_mul]
      exact K.mul_mem ihx ihy)
    (fun x hx ihx ↦ by
      have hinv : (⟨x⁻¹, pauliGroupOne.inv_mem hx⟩ : ↥pauliGroupOne) = (⟨x, hx⟩)⁻¹ := rfl
      rw [hinv, map_inv]
      exact K.inv_mem ihx) hU
  rcases hx with rfl | rfl | rfl
  exacts [hX, hY, hZ]

/-- $P_2$ is generated by $\{X \otimes I, Y \otimes I, Z \otimes I, I \otimes Z, I \otimes X,
I \otimes Y\} \subseteq \mathrm{SL}_4(\mathbb{C})$. -/
theorem pauliGroupTwo_eq_closure_six :
    pauliGroupTwo = Subgroup.closure
      { leftPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
        leftPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩,
        leftPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
        rightPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
        rightPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
        rightPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩ } := by
  let S : Set SL(4, ℂ) :=
    { leftPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
      leftPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩,
      leftPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
      rightPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
      rightPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
      rightPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩ }
  change pauliGroupTwo = Subgroup.closure S
  refine le_antisymm ?_ (Subgroup.closure_le _ |>.mpr ?_)
  · rw [pauliGroupTwo_def, sup_le_iff]
    refine ⟨map_pauliGroupOne_le_closure leftPauliOneHom (Subgroup.closure S)
        (Subgroup.subset_closure (by simp [S]))
        (Subgroup.subset_closure (by simp [S]))
        (Subgroup.subset_closure (by simp [S])),
      map_pauliGroupOne_le_closure rightPauliOneHom (Subgroup.closure S)
        (Subgroup.subset_closure (by simp [S]))
        (Subgroup.subset_closure (by simp [S]))
        (Subgroup.subset_closure (by simp [S]))⟩
  · rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact le_pauliGroupTwo_left ⟨⟨pauliXU, pauliXU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_left ⟨⟨pauliYU, pauliYU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_left ⟨⟨pauliZU, pauliZU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_right ⟨⟨pauliZU, pauliZU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_right ⟨⟨pauliXU, pauliXU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_right ⟨⟨pauliYU, pauliYU_mem_pauliGroupOne⟩, rfl⟩

/-- $P_2$ is equally generated by $\{X \otimes I, Y \otimes I, Z \otimes I, I \otimes Z,
I \otimes X, i(I \otimes Y)\} \subseteq \mathrm{SL}_4(\mathbb{C})$. -/
theorem pauliGroupTwo_eq_closure_circuit :
    pauliGroupTwo = Subgroup.closure
      { leftPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
        leftPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩,
        leftPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
        rightPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
        rightPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
        rightPauliOneHom ⟨pauliIU * pauliYU,
          pauliGroupOne.mul_mem pauliIU_mem_pauliGroupOne pauliYU_mem_pauliGroupOne⟩ } := by
  let S' : Set SL(4, ℂ) :=
    { leftPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
      leftPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩,
      leftPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
      rightPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩,
      rightPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩,
      rightPauliOneHom ⟨pauliIU * pauliYU,
        pauliGroupOne.mul_mem pauliIU_mem_pauliGroupOne pauliYU_mem_pauliGroupOne⟩ }
  change pauliGroupTwo = Subgroup.closure S'
  refine le_antisymm ?_ (Subgroup.closure_le _ |>.mpr ?_)
  · rw [pauliGroupTwo_eq_closure_six, Subgroup.closure_le]
    have hX : leftPauliOneHom ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩ ∈ Subgroup.closure S' :=
      Subgroup.subset_closure (by simp [S'])
    have hY : leftPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩ ∈ Subgroup.closure S' :=
      Subgroup.subset_closure (by simp [S'])
    have hZ : leftPauliOneHom ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩ ∈ Subgroup.closure S' :=
      Subgroup.subset_closure (by simp [S'])
    have hI_eq : (⟨pauliIU, pauliIU_mem_pauliGroupOne⟩ : ↥pauliGroupOne) =
        ⟨pauliZU, pauliZU_mem_pauliGroupOne⟩ * ⟨pauliXU, pauliXU_mem_pauliGroupOne⟩ *
          ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩ := by
      apply Subtype.ext
      have hYU : pauliYU * pauliYU = 1 := Subtype.ext (by simp)
      rw [Subgroup.coe_mul, Subgroup.coe_mul, pauliZU_mul_pauliXU, mul_assoc, hYU, mul_one]
    have hI_lr : leftPauliOneHom ⟨pauliIU, pauliIU_mem_pauliGroupOne⟩ =
        rightPauliOneHom ⟨pauliIU, pauliIU_mem_pauliGroupOne⟩ := by
      apply Subtype.ext
      rw [coe_leftPauliOneHom, coe_rightPauliOneHom, coe_pauliIU,
        PaperLib.Matrix.smul_kroneckerReindex, PaperLib.Matrix.kroneckerReindex_smul]
    have hI_mem : rightPauliOneHom ⟨pauliIU, pauliIU_mem_pauliGroupOne⟩ ∈ Subgroup.closure S' := by
      rw [← hI_lr, hI_eq, map_mul, map_mul]
      exact (Subgroup.closure S').mul_mem ((Subgroup.closure S').mul_mem hZ hX) hY
    have hIY : rightPauliOneHom ⟨pauliIU * pauliYU,
        pauliGroupOne.mul_mem pauliIU_mem_pauliGroupOne pauliYU_mem_pauliGroupOne⟩ ∈
        Subgroup.closure S' := Subgroup.subset_closure (by simp [S'])
    have hRY_eq : rightPauliOneHom ⟨pauliYU, pauliYU_mem_pauliGroupOne⟩ =
        (rightPauliOneHom ⟨pauliIU, pauliIU_mem_pauliGroupOne⟩)⁻¹ *
          rightPauliOneHom ⟨pauliIU * pauliYU,
            pauliGroupOne.mul_mem pauliIU_mem_pauliGroupOne pauliYU_mem_pauliGroupOne⟩ := by
      rw [← map_inv, ← map_mul]
      congr 1
      apply Subtype.ext
      change pauliYU = pauliIU⁻¹ * (pauliIU * pauliYU)
      rw [inv_mul_cancel_left]
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hX
    · exact hY
    · exact hZ
    · exact Subgroup.subset_closure (by simp [S'])
    · exact Subgroup.subset_closure (by simp [S'])
    · rw [hRY_eq]; exact (Subgroup.closure S').mul_mem ((Subgroup.closure S').inv_mem hI_mem) hIY
  · rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact le_pauliGroupTwo_left ⟨⟨pauliXU, pauliXU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_left ⟨⟨pauliYU, pauliYU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_left ⟨⟨pauliZU, pauliZU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_right ⟨⟨pauliZU, pauliZU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_right ⟨⟨pauliXU, pauliXU_mem_pauliGroupOne⟩, rfl⟩
    · exact le_pauliGroupTwo_right ⟨⟨pauliIU * pauliYU,
        pauliGroupOne.mul_mem pauliIU_mem_pauliGroupOne pauliYU_mem_pauliGroupOne⟩, rfl⟩

private lemma isDiag_pauliZMatC : pauliZMatC.IsDiag := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp
  · simp
  · exact absurd rfl hij

private lemma offDiag_zero_of_commute_diag {M D : Matrix (Fin 4) (Fin 4) ℂ}
    (hcomm : Commute M D) (hD : Matrix.IsDiag D) {i j : Fin 4}
    (hne : D j j - D i i ≠ 0) : M i j = 0 := by
  have hij := congrFun (congrFun hcomm.eq i) j
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hD hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    Finset.sum_eq_single i (fun k _ hki ↦ by simp [hD hki.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hij
  have hzero : (D j j - D i i) * M i j = 0 := by linear_combination hij
  exact (mul_eq_zero.mp hzero).resolve_left hne

private lemma fin4_div_mod :
    Fin.divNat (0 : Fin (2 * 2)) = (0 : Fin 2) ∧ Fin.divNat (1 : Fin (2 * 2)) = (0 : Fin 2) ∧
    Fin.divNat (2 : Fin (2 * 2)) = (1 : Fin 2) ∧ Fin.divNat (3 : Fin (2 * 2)) = (1 : Fin 2) ∧
    Fin.modNat (0 : Fin (2 * 2)) = (0 : Fin 2) ∧ Fin.modNat (1 : Fin (2 * 2)) = (1 : Fin 2) ∧
    Fin.modNat (2 : Fin (2 * 2)) = (0 : Fin 2) ∧ Fin.modNat (3 : Fin (2 * 2)) = (1 : Fin 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma commute_four_pauliTwo_implies_scalar (M : Matrix (Fin 4) (Fin 4) ℂ)
    (h1 : Commute M (PaperLib.Matrix.kroneckerReindex pauliXMatC (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    (h3 : Commute M (PaperLib.Matrix.kroneckerReindex pauliZMatC (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    (h4 : Commute M (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliZMatC))
    (h5 : Commute M (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliXMatC)) :
    ∃ c : ℂ, M = c • 1 := by
  have he : ∀ (A : Matrix (Fin 4) (Fin 4) ℂ) (_ : Commute M A) (i j : Fin 4),
      (M * A) i j = (A * M) i j := fun A hA i j ↦ congrFun (congrFun hA.eq i) j
  have hZL :
      Matrix.IsDiag (PaperLib.Matrix.kroneckerReindex pauliZMatC (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Matrix.isDiag_kroneckerReindex isDiag_pauliZMatC Matrix.isDiag_one
  have hZR :
      Matrix.IsDiag (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliZMatC) :=
    Matrix.isDiag_kroneckerReindex Matrix.isDiag_one isDiag_pauliZMatC
  have h01 : M 0 1 = 0 := offDiag_zero_of_commute_diag h4 hZR (by simp [fin4_div_mod]; norm_num)
  have h10 : M 1 0 = 0 := offDiag_zero_of_commute_diag h4 hZR (by simp [fin4_div_mod])
  have h02 : M 0 2 = 0 := offDiag_zero_of_commute_diag h3 hZL (by simp [fin4_div_mod]; norm_num)
  have h20 : M 2 0 = 0 := offDiag_zero_of_commute_diag h3 hZL (by simp [fin4_div_mod])
  have h03 : M 0 3 = 0 := offDiag_zero_of_commute_diag h3 hZL (by simp [fin4_div_mod]; norm_num)
  have h30 : M 3 0 = 0 := offDiag_zero_of_commute_diag h3 hZL (by simp [fin4_div_mod])
  have h12 : M 1 2 = 0 := offDiag_zero_of_commute_diag h3 hZL (by simp [fin4_div_mod]; norm_num)
  have h21 : M 2 1 = 0 := offDiag_zero_of_commute_diag h3 hZL (by simp [fin4_div_mod])
  have h13 : M 1 3 = 0 := offDiag_zero_of_commute_diag h3 hZL (by simp [fin4_div_mod]; norm_num)
  have h31 : M 3 1 = 0 := offDiag_zero_of_commute_diag h3 hZL (by simp [fin4_div_mod])
  have h23 : M 2 3 = 0 := offDiag_zero_of_commute_diag h4 hZR (by simp [fin4_div_mod]; norm_num)
  have h32 : M 3 2 = 0 := offDiag_zero_of_commute_diag h4 hZR (by simp [fin4_div_mod])
  have hd10 : M 1 1 = M 0 0 := by
    have h := (he _ h5 0 1).symm
    simpa [Matrix.mul_apply, Fin.sum_univ_four, fin4_div_mod, Matrix.one_apply] using h
  have hd23 : M 2 2 = M 3 3 := by
    have h := he _ h5 2 3
    simpa [Matrix.mul_apply, Fin.sum_univ_four, fin4_div_mod, Matrix.one_apply] using h
  have hd20 : M 2 2 = M 0 0 := by
    have h := (he _ h1 0 2).symm
    simpa [Matrix.mul_apply, Fin.sum_univ_four, fin4_div_mod, Matrix.one_apply] using h
  have hd30 : M 3 3 = M 0 0 := hd23.symm.trans hd20
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32, hd10, hd20, hd30]

/-- A matrix `M : Matrix (Fin 4) (Fin 4) ℂ` commutes with the circuit Pauli generators
$\{X \otimes I, Y \otimes I, Z \otimes I, I \otimes Z, I \otimes X, i(I \otimes Y)\}$ if and
only if it is a scalar multiple of the identity (`∃ c : ℂ, M = c • 1`). -/
theorem commute_pauliTwo_generators_iff (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (∀ g ∈ ({ PaperLib.Matrix.kroneckerReindex pauliXMatC (1 : Matrix (Fin 2) (Fin 2) ℂ),
              PaperLib.Matrix.kroneckerReindex pauliYMat (1 : Matrix (Fin 2) (Fin 2) ℂ),
              PaperLib.Matrix.kroneckerReindex pauliZMatC (1 : Matrix (Fin 2) (Fin 2) ℂ),
              PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliZMatC,
              PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliXMatC,
              Complex.I •
                PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliYMat } :
              Set (Matrix (Fin 4) (Fin 4) ℂ)),
      Commute M g) ↔ ∃ c : ℂ, M = c • 1 := by
  refine ⟨fun h ↦ commute_four_pauliTwo_implies_scalar M
      (h _ (by simp)) (h _ (by simp)) (h _ (by simp)) (h _ (by simp)), ?_⟩
  rintro ⟨c, rfl⟩ g _
  simp [Commute, SemiconjBy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- Any matrix commuting with all six circuit Pauli generators is diagonal (`Matrix.IsDiag M`). -/
theorem isDiag_of_commute_pauliTwo_generators {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ g ∈ ({ PaperLib.Matrix.kroneckerReindex pauliXMatC (1 : Matrix (Fin 2) (Fin 2) ℂ),
                  PaperLib.Matrix.kroneckerReindex pauliYMat (1 : Matrix (Fin 2) (Fin 2) ℂ),
                  PaperLib.Matrix.kroneckerReindex pauliZMatC (1 : Matrix (Fin 2) (Fin 2) ℂ),
                  PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliZMatC,
                  PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliXMatC,
                  Complex.I •
                    PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℂ) pauliYMat } :
                  Set (Matrix (Fin 4) (Fin 4) ℂ)),
      Commute M g) :
    Matrix.IsDiag M := by
  obtain ⟨c, rfl⟩ := (commute_pauliTwo_generators_iff M).mp h
  intro i j hij
  simp [Matrix.one_apply_ne hij]

end TwoQubitPauliGroup

end QuantumInformation
