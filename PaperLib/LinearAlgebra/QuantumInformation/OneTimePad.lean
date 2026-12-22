module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Multi-Qubit Kronecker Operators and the Quantum One-Time Pad

This module develops multi-qubit tensor-product (Kronecker) operators, product states, and the
Boykin–Roychowdhury Quantum One-Time Pad (QOTP) on the canonical $n$-qubit Hilbert space
`QuantumInformation.QubitSpace n` (`EuclideanSpace ℂ (Fin n → Bool)`).

1. **Multi-Qubit Kronecker Operators and Product States**:
   - `qubitKronOp`: the $\mathbb{C}$-linear operator $\bigotimes_{i=0}^{n-1} A_i$ on
     `QubitSpace n` associated with $A : \mathrm{Fin}\,n \to \mathrm{Mat}_{2\times 2}(\mathbb{C})$,
     with functoriality (`qubitKronOp_one`, `qubitKronOp_comp`), Hilbert-space adjoint
     (`adjoint_qubitKronOp`), and norm preservation for families of unitary matrices
     (`norm_qubitKronOp_of_mem_unitaryGroup`).
   - `productState`: the separable $n$-qubit state $\bigotimes_{i=0}^{n-1} |p_i\rangle$ for
     single-qubit vectors $p_i \in \mathbb{C}^2$, its action under `qubitKronOp`
     (`qubitKronOp_productState`), and its normalization (`isNormalizedState_productState`).
2. **Quantum One-Time Pad (Boykin–Roychowdhury)**:
   - `QOTPKey`: an $n$-qubit QOTP secret key assigning a $(Z\text{-bit}, X\text{-bit})$ pair
     $(a_i, b_i) \in \mathrm{Bool} \times \mathrm{Bool}$ to each qubit $i \in \mathrm{Fin}\,n$.
   - `qotpSingleMat` and `qotpSingleDecMat`: single-qubit unitary matrices $X^b Z^a$ and $Z^a X^b$.
   - `qotpZStage`, `qotpXStage`, `qotpEnc`, `qotpDec`, and `qotpLinearIsometryEquiv`: multi-qubit
     QOTP encryption $E_K = \bigotimes_i X^{b_i} Z^{a_i}$ and decryption
     $D_K = \bigotimes_i Z^{a_i} X^{b_i}$, exact inversion identities, and equivalence with
     `qubitKronOp`.
   - **Boykin–Roychowdhury Information-Theoretic Security Theorem**:
     `sum_qotpEnc_comp_qotpDec_eq_smul_id`, `qotp_information_theoretic_security`, and
     `qotp_indistinguishable_of_isDensityOperator` show that averaging $E_K \circ \rho \circ D_K$
     uniformly over all $4^n$ keys $K \in \mathrm{QOTPKey}(n)$ maps every linear operator $\rho$ to
     $\frac{\mathrm{Tr}(\rho)}{2^n}\,\mathrm{id}_{\mathrm{QubitSpace}(n)}$ and every density
     operator to the maximally mixed state.

## Main declarations

- `QuantumInformation.qubitKronOp`, `QuantumInformation.qubitKronOp_one`,
  `QuantumInformation.qubitKronOp_comp`, `QuantumInformation.adjoint_qubitKronOp`,
  `QuantumInformation.norm_qubitKronOp_of_mem_unitaryGroup`:
  multi-qubit Kronecker tensor-product linear operators on `QubitSpace n`.
- `QuantumInformation.productState`, `QuantumInformation.qubitKronOp_productState`,
  `QuantumInformation.isNormalizedState_productState`:
  separable $n$-qubit product states and their action under Kronecker operators.
- `QuantumInformation.QOTPKey`, `QuantumInformation.qotpSingleMat`,
  `QuantumInformation.qotpSingleDecMat`, `QuantumInformation.qotpSingleMat_mem_unitaryGroup`,
  `QuantumInformation.qotpSingleDecMat_mem_unitaryGroup`:
  single-qubit QOTP encryption and decryption matrices.
- `QuantumInformation.qotpZStage`, `QuantumInformation.qotpXStage`,
  `QuantumInformation.qotpEnc`, `QuantumInformation.qotpDec`,
  `QuantumInformation.qotpEnc_eq_qubitKronOp`, `QuantumInformation.qotpDec_eq_qubitKronOp`,
  `QuantumInformation.qotpDec_qotpEnc`, `QuantumInformation.qotpEnc_qotpDec`,
  `QuantumInformation.qotpLinearIsometryEquiv`:
  multi-qubit QOTP encryption/decryption operators and isometry equivalence.
- `QuantumInformation.sum_qotpEnc_comp_qotpDec_eq_smul_id`,
  `QuantumInformation.qotp_information_theoretic_security`,
  `QuantumInformation.qotp_indistinguishable_of_isDensityOperator`:
  Boykin–Roychowdhury twirling and information-theoretic security of the Quantum One-Time Pad.

## References

* Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar Debnath, Debasish Roy, Kouichi Sakurai, et
  al., *An Experimentally Validated Feasible Quantum Protocol for Identity-Based Signature with
  Application to Secure Email Communication*, arXiv:2403.18247 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section QubitKronOp

variable {n : ℕ}

/-- The $n$-qubit tensor product (Kronecker product) linear operator
$\bigotimes_{i=0}^{n-1} A_i : \mathrm{QubitSpace}(n) \to_{\mathbb{C}} \mathrm{QubitSpace}(n)$
of a family of $2 \times 2$ complex matrices
$A : \mathrm{Fin}\,n \to \mathrm{Mat}_{2\times 2}(\mathbb{C})$, acting in the computational basis by
$\langle x \mid (\bigotimes_i A_i) \mid y \rangle = \prod_{i=0}^{n-1} (A_i)_{x_i, y_i}$. -/
noncomputable def qubitKronOp (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ :=
    WithLp.toLp 2 fun x ↦
      ∑ y : Fin n → Bool,
        (∏ i : Fin n, A i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) * ψ.ofLp y
  map_add' ψ φ := by
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x
    simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate evaluation of `qubitKronOp A`. -/
@[simp, grind =]
lemma qubitKronOp_apply (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (qubitKronOp A ψ).ofLp x =
      ∑ y : Fin n → Bool,
        (∏ i : Fin n, A i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) * ψ.ofLp y := by
  rfl

/-- Evaluating `qubitKronOp A` on a computational basis ket $|y\rangle$ at coordinate $x$ extracts
the product of matrix entries $\prod_i (A_i)_{x_i, y_i}$. -/
lemma qubitKronOp_ket_apply (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (y x : Fin n → Bool) :
    (qubitKronOp A (ket y)).ofLp x =
      ∏ i : Fin n, A i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i)) := by
  simp [ket_apply]

/-- Computational-basis matrix element
$\langle |x\rangle, (\bigotimes_i A_i)|y\rangle \rangle_{\mathbb{C}}$. -/
lemma inner_ket_qubitKronOp_ket (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin n → Bool) :
    ⟪ket x, qubitKronOp A (ket y)⟫_ℂ =
      ∏ i : Fin n, A i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i)) := by
  rw [inner_ket_left, qubitKronOp_ket_apply]

/-- The tensor product of identity matrices $\bigotimes_{i=0}^{n-1} I_2$ is the identity operator on
`QubitSpace n`. -/
@[simp]
theorem qubitKronOp_one :
    qubitKronOp (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = LinearMap.id := by
  ext ψ x
  rw [qubitKronOp_apply, LinearMap.id_apply]
  have hprod : ∀ y : Fin n → Bool,
      (∏ i : Fin n, (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) =
      if x = y then 1 else 0 := by
    intro y
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [hxy, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := Function.ne_iff.mp hxy
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Matrix.one_apply_ne]
      exact fun h ↦ hi (finTwoEquiv.symm.injective h)
  simp [hprod]

/-- Functoriality of `qubitKronOp`:
$(\bigotimes_i A_i) \circ (\bigotimes_i B_i) = \bigotimes_i (A_i B_i)$. -/
theorem qubitKronOp_comp (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitKronOp A).comp (qubitKronOp B) = qubitKronOp (fun i ↦ A i * B i) := by
  ext ψ x
  rw [LinearMap.comp_apply, qubitKronOp_apply, qubitKronOp_apply]
  simp_rw [qubitKronOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hbij : ∀ i : Fin n,
      (A i * B i) (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i)) =
      ∑ b : Bool,
        A i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm b) *
          B i (finTwoEquiv.symm b) (finTwoEquiv.symm (y i)) := by
    intro i
    rw [Matrix.mul_apply]
    exact (Equiv.sum_comp finTwoEquiv.symm _).symm
  simp_rw [hbij, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- Applying `qubitKronOp A` to `qubitKronOp B ψ` equals `qubitKronOp (fun i ↦ A i * B i) ψ`. -/
lemma qubitKronOp_qubitKronOp (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitSpace n) :
    qubitKronOp A (qubitKronOp B ψ) = qubitKronOp (fun i ↦ A i * B i) ψ :=
  DFunLike.congr_fun (qubitKronOp_comp A B) ψ

/-- The Hilbert-space adjoint of `qubitKronOp A` is the tensor product of conjugate transposes
`qubitKronOp (fun i ↦ (A i).conjTranspose)`. -/
theorem adjoint_qubitKronOp (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.adjoint (qubitKronOp A) = qubitKronOp (fun i ↦ (A i).conjTranspose) := by
  ext ψ x
  rw [← inner_ket_left, LinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, qubitKronOp_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Pi.star_apply, qubitKronOp_ket_apply, mul_comm, RCLike.star_def, map_prod]
  rfl

/-- If every matrix $A_i$ is unitary, then `qubitKronOp A` preserves the $\ell^2$ norm on
`QubitSpace n`. -/
theorem norm_qubitKronOp_of_mem_unitaryGroup {A : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i, A i ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ψ : QubitSpace n) :
    ‖qubitKronOp A ψ‖ = ‖ψ‖ := by
  have hcomp : qubitKronOp (fun i ↦ (A i).conjTranspose) (qubitKronOp A ψ) = ψ := by
    rw [qubitKronOp_qubitKronOp]
    have h1 : (fun i ↦ (A i).conjTranspose * A i) = fun _ ↦ 1 := by
      funext i
      exact Matrix.mem_unitaryGroup_iff'.mp (hA i)
    rw [h1, qubitKronOp_one, LinearMap.id_apply]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_left, adjoint_qubitKronOp, hcomp,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Separable $n$-qubit product state $\bigotimes_{i=0}^{n-1} (p_{i,0}|0\rangle + p_{i,1}|1\rangle)$
in `QubitSpace n`. -/
noncomputable def productState (p : Fin n → Fin 2 → ℂ) : QubitSpace n :=
  WithLp.toLp 2 fun x ↦ ∏ i : Fin n, p i (finTwoEquiv.symm (x i))

/-- Coordinate evaluation of `productState p` at bitstring $x$. -/
@[simp, grind =]
lemma productState_apply (p : Fin n → Fin 2 → ℂ) (x : Fin n → Bool) :
    (productState p).ofLp x = ∏ i : Fin n, p i (finTwoEquiv.symm (x i)) := by
  rfl

/-- Action of a multi-qubit Kronecker operator on a separable product state:
$(\bigotimes_i A_i)(\bigotimes_i |p_i\rangle) = \bigotimes_i (A_i |p_i\rangle)$. -/
theorem qubitKronOp_productState (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (p : Fin n → Fin 2 → ℂ) :
    qubitKronOp A (productState p) = productState (fun i ↦ (A i).mulVec (p i)) := by
  ext x
  rw [qubitKronOp_apply, productState_apply]
  have hmv : ∀ i : Fin n,
      (A i).mulVec (p i) (finTwoEquiv.symm (x i)) =
      ∑ b : Bool, A i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm b) *
        p i (finTwoEquiv.symm b) := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    exact (Equiv.sum_comp finTwoEquiv.symm _).symm
  simp_rw [hmv, Fintype.prod_sum, Finset.prod_mul_distrib, productState_apply]

/-- Squared $\ell^2$ norm of a product state equals the product of squared norms of its single-qubit
factors. -/
theorem norm_sq_productState (p : Fin n → Fin 2 → ℂ) :
    ‖productState p‖ ^ 2 = ∏ i : Fin n, (‖p i 0‖ ^ 2 + ‖p i 1‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : Fin n → Bool,
      ‖(productState p).ofLp x‖ ^ 2 = ∏ i : Fin n, ‖p i (finTwoEquiv.symm (x i))‖ ^ 2 := by
    intro x
    rw [productState_apply, norm_prod, Finset.prod_pow]
  simp_rw [hterm]
  have hsum : ∀ i : Fin n,
      (∑ b : Bool, ‖p i (finTwoEquiv.symm b)‖ ^ 2) = ‖p i 0‖ ^ 2 + ‖p i 1‖ ^ 2 := by
    intro i
    rw [Fintype.sum_bool]
    change ‖p i 1‖ ^ 2 + ‖p i 0‖ ^ 2 = ‖p i 0‖ ^ 2 + ‖p i 1‖ ^ 2
    ring
  have hps := (Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
    ‖p i (finTwoEquiv.symm b)‖ ^ 2).symm
  rw [hps]
  exact Finset.prod_congr rfl fun i _ ↦ hsum i

/-- A product state $\bigotimes_i (a_i|0\rangle + b_i|1\rangle)$ is normalized whenever every
single-qubit factor satisfies $|a_i|^2 + |b_i|^2 = 1$. -/
theorem isNormalizedState_productState {p : Fin n → Fin 2 → ℂ}
    (hp : ∀ i, ‖p i 0‖ ^ 2 + ‖p i 1‖ ^ 2 = 1) :
    IsNormalizedState (productState p) := by
  rw [isNormalizedState_iff]
  have hsq : ‖productState p‖ ^ 2 = 1 := by
    rw [norm_sq_productState]
    exact Finset.prod_eq_one fun i _ ↦ hp i
  nlinarith [norm_nonneg (productState p)]

end QubitKronOp

section QuantumOneTimePad

variable {n : ℕ}

/-- An $n$-qubit Quantum One-Time Pad key assigning a pair $(a_i, b_i) \in \mathrm{Bool} \times
\mathrm{Bool}$ of $(Z\text{-bit}, X\text{-bit})$ to each qubit $i \in \mathrm{Fin}\,n$. -/
abbrev QOTPKey (n : ℕ) : Type :=
  Fin n → Bool × Bool

private lemma pauliZMatC_conjTranspose_aux : pauliZMatC.conjTranspose = pauliZMatC := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMatC_def]

private lemma pauliXMatC_conjTranspose_aux : pauliXMatC.conjTranspose = pauliXMatC := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMatC_def]

/-- Single-qubit Quantum One-Time Pad encryption matrix
$X^b Z^a \in \mathrm{Mat}_{2\times 2}(\mathbb{C})$ for $Z$-bit $a$ and $X$-bit $b$. -/
noncomputable def qotpSingleMat (zBit xBit : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if xBit then pauliXMatC else 1) * (if zBit then pauliZMatC else 1)

/-- Definitional expansion of `qotpSingleMat`. -/
lemma qotpSingleMat_def (zBit xBit : Bool) :
    qotpSingleMat zBit xBit =
      (if xBit then pauliXMatC else 1) * (if zBit then pauliZMatC else 1) := by
  rfl

/-- Single-qubit Quantum One-Time Pad decryption matrix
$Z^a X^b \in \mathrm{Mat}_{2\times 2}(\mathbb{C})$ for $Z$-bit $a$ and $X$-bit $b$. -/
noncomputable def qotpSingleDecMat (zBit xBit : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if zBit then pauliZMatC else 1) * (if xBit then pauliXMatC else 1)

/-- Definitional expansion of `qotpSingleDecMat`. -/
lemma qotpSingleDecMat_def (zBit xBit : Bool) :
    qotpSingleDecMat zBit xBit =
      (if zBit then pauliZMatC else 1) * (if xBit then pauliXMatC else 1) := by
  rfl

/-- The conjugate transpose of the single-qubit QOTP encryption matrix $X^b Z^a$ is $Z^a X^b$. -/
@[simp]
lemma qotpSingleMat_conjTranspose (zBit xBit : Bool) :
    (qotpSingleMat zBit xBit).conjTranspose = qotpSingleDecMat zBit xBit := by
  cases zBit <;> cases xBit <;>
    simp [qotpSingleMat_def, qotpSingleDecMat_def, Matrix.conjTranspose_mul,
      pauliZMatC_conjTranspose_aux, pauliXMatC_conjTranspose_aux]

/-- The conjugate transpose of `qotpSingleDecMat` is `qotpSingleMat`. -/
@[simp]
lemma qotpSingleDecMat_conjTranspose (zBit xBit : Bool) :
    (qotpSingleDecMat zBit xBit).conjTranspose = qotpSingleMat zBit xBit := by
  rw [← qotpSingleMat_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Multiplying the single-qubit QOTP decryption matrix $Z^a X^b$ by $X^b Z^a$ yields $I_2$. -/
@[simp]
lemma qotpSingleDecMat_mul_qotpSingleMat (zBit xBit : Bool) :
    qotpSingleDecMat zBit xBit * qotpSingleMat zBit xBit = 1 := by
  cases zBit <;> cases xBit <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [qotpSingleMat_def, qotpSingleDecMat_def, pauliZMatC_def, pauliXMatC_def,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Multiplying the single-qubit QOTP encryption matrix $X^b Z^a$ by $Z^a X^b$ yields $I_2$. -/
@[simp]
lemma qotpSingleMat_mul_qotpSingleDecMat (zBit xBit : Bool) :
    qotpSingleMat zBit xBit * qotpSingleDecMat zBit xBit = 1 := by
  cases zBit <;> cases xBit <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [qotpSingleMat_def, qotpSingleDecMat_def, pauliZMatC_def, pauliXMatC_def,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Every single-qubit QOTP encryption matrix $X^b Z^a$ belongs to $\mathrm{U}(2)$. -/
theorem qotpSingleMat_mem_unitaryGroup (zBit xBit : Bool) :
    qotpSingleMat zBit xBit ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qotpSingleMat_conjTranspose,
    qotpSingleMat_mul_qotpSingleDecMat]

/-- Every single-qubit QOTP decryption matrix $Z^a X^b$ belongs to $\mathrm{U}(2)$. -/
theorem qotpSingleDecMat_mem_unitaryGroup (zBit xBit : Bool) :
    qotpSingleDecMat zBit xBit ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qotpSingleDecMat_conjTranspose,
    qotpSingleDecMat_mul_qotpSingleMat]

/-- Entrywise evaluation of `qotpSingleMat zBit xBit` on Boolean indices
$r, c \in \mathrm{Bool}$. -/
lemma qotpSingleMat_apply_finTwoEquiv_symm (zBit xBit r c : Bool) :
    qotpSingleMat zBit xBit (finTwoEquiv.symm r) (finTwoEquiv.symm c) =
      if c = xor r xBit then (bitSpin (zBit && c) : ℂ) else 0 := by
  cases zBit <;> cases xBit <;> cases r <;> cases c <;>
    simp [qotpSingleMat_def, pauliZMatC_def, pauliXMatC_def, finTwoEquiv,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise evaluation of `qotpSingleDecMat zBit xBit` on Boolean indices
$r, c \in \mathrm{Bool}$. -/
lemma qotpSingleDecMat_apply_finTwoEquiv_symm (zBit xBit r c : Bool) :
    qotpSingleDecMat zBit xBit (finTwoEquiv.symm r) (finTwoEquiv.symm c) =
      if c = xor r xBit then (bitSpin (zBit && r) : ℂ) else 0 := by
  cases zBit <;> cases xBit <;> cases r <;> cases c <;>
    simp [qotpSingleDecMat_def, pauliZMatC_def, pauliXMatC_def, finTwoEquiv,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Phase-flip ($Z$) stage of the Quantum One-Time Pad: applies $Z^{z_i}$ to each qubit $i$. -/
def qotpZStage (zKey : Fin n → Bool) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp fun x ↦ ∏ i : Fin n, bitSpin (zKey i && x i)

/-- Definitional expansion of `qotpZStage`. -/
lemma qotpZStage_def (zKey : Fin n → Bool) :
    qotpZStage zKey = diagBasisOp fun x ↦ ∏ i : Fin n, bitSpin (zKey i && x i) := by
  rfl

/-- Coordinate evaluation of `qotpZStage`. -/
@[simp, grind =]
lemma qotpZStage_apply (zKey : Fin n → Bool) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (qotpZStage zKey ψ).ofLp x =
      ((∏ i : Fin n, bitSpin (zKey i && x i) : ℝ) : ℂ) * ψ.ofLp x := by
  rfl

/-- Action of `qotpZStage` on a computational basis ket $|x\rangle$. -/
@[simp]
lemma qotpZStage_ket (zKey x : Fin n → Bool) :
    qotpZStage zKey (ket x) = ((∏ i : Fin n, bitSpin (zKey i && x i) : ℝ) : ℂ) • ket x :=
  diagBasisOp_ket _ x

/-- `qotpZStage zKey` is an involution on `QubitSpace n`. -/
@[simp]
lemma qotpZStage_comp_self (zKey : Fin n → Bool) :
    (qotpZStage zKey).comp (qotpZStage zKey) = LinearMap.id := by
  rw [qotpZStage_def, diagBasisOp_comp]
  have h1 : ((fun x : Fin n → Bool ↦ ∏ i : Fin n, bitSpin (zKey i && x i)) *
      (fun x : Fin n → Bool ↦ ∏ i : Fin n, bitSpin (zKey i && x i))) = 1 := by
    funext x
    simp [← Finset.prod_mul_distrib]
  rw [h1, diagBasisOp_one]

/-- Applying `qotpZStage zKey` twice to $\psi$ returns $\psi$. -/
@[simp]
lemma qotpZStage_qotpZStage (zKey : Fin n → Bool) (ψ : QubitSpace n) :
    qotpZStage zKey (qotpZStage zKey ψ) = ψ :=
  DFunLike.congr_fun (qotpZStage_comp_self zKey) ψ

/-- Bit-flip ($X$) stage of the Quantum One-Time Pad: applies $X^{b_i}$ to each qubit $i$. -/
def qotpXStage (xKey : Fin n → Bool) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp (fun i ↦ xor (x i) (xKey i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate evaluation of `qotpXStage`. -/
@[simp, grind =]
lemma qotpXStage_apply (xKey : Fin n → Bool) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (qotpXStage xKey ψ).ofLp x = ψ.ofLp (fun i ↦ xor (x i) (xKey i)) := by
  rfl

private lemma xor_involutive_right (b c : Bool) : xor (xor b c) c = b := by
  cases b <;> cases c <;> rfl

private lemma fun_xor_eq_iff (xKey x y : Fin n → Bool) :
    (fun i ↦ xor (x i) (xKey i)) = y ↔ x = fun i ↦ xor (y i) (xKey i) := by
  constructor <;> intro h <;> funext i
  · rw [← congrFun h i, xor_involutive_right]
  · rw [congrFun h i, xor_involutive_right]

/-- Action of `qotpXStage` on a computational basis ket $|y\rangle$. -/
@[simp]
lemma qotpXStage_ket (xKey y : Fin n → Bool) :
    qotpXStage xKey (ket y) = ket (fun i ↦ xor (y i) (xKey i)) := by
  ext x
  simp [ket_apply, fun_xor_eq_iff]

/-- `qotpXStage xKey` is an involution on `QubitSpace n`. -/
@[simp]
lemma qotpXStage_comp_self (xKey : Fin n → Bool) :
    (qotpXStage xKey).comp (qotpXStage xKey) = LinearMap.id := by
  ext ψ x
  simp

/-- Applying `qotpXStage xKey` twice to $\psi$ returns $\psi$. -/
@[simp]
lemma qotpXStage_qotpXStage (xKey : Fin n → Bool) (ψ : QubitSpace n) :
    qotpXStage xKey (qotpXStage xKey ψ) = ψ :=
  DFunLike.congr_fun (qotpXStage_comp_self xKey) ψ

/-- Multi-qubit Quantum One-Time Pad encryption operator
$E_K = \bigotimes_{i=0}^{n-1} X^{(K_i)_2} Z^{(K_i)_1}$ on `QubitSpace n`. -/
def qotpEnc (K : QOTPKey n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (qotpXStage (fun i ↦ (K i).2)).comp (qotpZStage (fun i ↦ (K i).1))

/-- Definitional expansion of `qotpEnc`. -/
lemma qotpEnc_def (K : QOTPKey n) :
    qotpEnc K = (qotpXStage (fun i ↦ (K i).2)).comp (qotpZStage (fun i ↦ (K i).1)) := by
  rfl

/-- Coordinate evaluation of `qotpEnc K ψ` at $x$. -/
@[simp, grind =]
lemma qotpEnc_apply (K : QOTPKey n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (qotpEnc K ψ).ofLp x =
      ((∏ i : Fin n, bitSpin ((K i).1 && xor (x i) (K i).2) : ℝ) : ℂ) *
        ψ.ofLp (fun i ↦ xor (x i) (K i).2) := by
  rfl

/-- Action of `qotpEnc K` on a computational basis ket $|y\rangle$. -/
@[simp]
lemma qotpEnc_ket (K : QOTPKey n) (y : Fin n → Bool) :
    qotpEnc K (ket y) =
      ((∏ i : Fin n, bitSpin ((K i).1 && y i) : ℝ) : ℂ) •
        ket (fun i ↦ xor (y i) (K i).2) := by
  rw [qotpEnc_def, LinearMap.comp_apply, qotpZStage_ket, map_smul, qotpXStage_ket]

/-- Multi-qubit Quantum One-Time Pad decryption operator
$D_K = \bigotimes_{i=0}^{n-1} Z^{(K_i)_1} X^{(K_i)_2}$ on `QubitSpace n`. -/
def qotpDec (K : QOTPKey n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (qotpZStage (fun i ↦ (K i).1)).comp (qotpXStage (fun i ↦ (K i).2))

/-- Definitional expansion of `qotpDec`. -/
lemma qotpDec_def (K : QOTPKey n) :
    qotpDec K = (qotpZStage (fun i ↦ (K i).1)).comp (qotpXStage (fun i ↦ (K i).2)) := by
  rfl

/-- Coordinate evaluation of `qotpDec K ψ` at $x$. -/
@[simp, grind =]
lemma qotpDec_apply (K : QOTPKey n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (qotpDec K ψ).ofLp x =
      ((∏ i : Fin n, bitSpin ((K i).1 && x i) : ℝ) : ℂ) *
        ψ.ofLp (fun i ↦ xor (x i) (K i).2) := by
  rfl

/-- Action of `qotpDec K` on a computational basis ket $|y\rangle$. -/
@[simp]
lemma qotpDec_ket (K : QOTPKey n) (y : Fin n → Bool) :
    qotpDec K (ket y) =
      ((∏ i : Fin n, bitSpin ((K i).1 && xor (y i) (K i).2) : ℝ) : ℂ) •
        ket (fun i ↦ xor (y i) (K i).2) := by
  rw [qotpDec_def, LinearMap.comp_apply, qotpXStage_ket, qotpZStage_ket]

/-- `qotpEnc K` agrees with `qubitKronOp (fun i ↦ qotpSingleMat (K i).1 (K i).2)`. -/
theorem qotpEnc_eq_qubitKronOp (K : QOTPKey n) :
    qotpEnc K = qubitKronOp (fun i ↦ qotpSingleMat (K i).1 (K i).2) := by
  ext ψ x
  rw [qotpEnc_apply, qubitKronOp_apply]
  have hprod : ∀ y : Fin n → Bool,
      (∏ i : Fin n, qotpSingleMat (K i).1 (K i).2
        (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) =
      if y = (fun i ↦ xor (x i) (K i).2) then
        ((∏ i : Fin n, bitSpin ((K i).1 && y i) : ℝ) : ℂ)
      else 0 := by
    intro y
    simp_rw [qotpSingleMat_apply_finTwoEquiv_symm]
    by_cases hy : y = fun i ↦ xor (x i) (K i).2
    · subst hy
      simp
    · simp only [hy, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i : Fin n, y i ≠ xor (x i) (K i).2 := Function.ne_iff.mp hy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp [hprod]

/-- `qotpDec K` agrees with `qubitKronOp (fun i ↦ qotpSingleDecMat (K i).1 (K i).2)`. -/
theorem qotpDec_eq_qubitKronOp (K : QOTPKey n) :
    qotpDec K = qubitKronOp (fun i ↦ qotpSingleDecMat (K i).1 (K i).2) := by
  ext ψ x
  rw [qotpDec_apply, qubitKronOp_apply]
  have hprod : ∀ y : Fin n → Bool,
      (∏ i : Fin n, qotpSingleDecMat (K i).1 (K i).2
        (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))) =
      if y = (fun i ↦ xor (x i) (K i).2) then
        ((∏ i : Fin n, bitSpin ((K i).1 && x i) : ℝ) : ℂ)
      else 0 := by
    intro y
    simp_rw [qotpSingleDecMat_apply_finTwoEquiv_symm]
    by_cases hy : y = fun i ↦ xor (x i) (K i).2
    · subst hy
      simp
    · simp only [hy, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i : Fin n, y i ≠ xor (x i) (K i).2 := Function.ne_iff.mp hy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp [hprod]

/-- Decrypting $E_K(\psi)$ with key $K$ recovers $\psi$. -/
@[simp]
theorem qotpDec_qotpEnc (K : QOTPKey n) (ψ : QubitSpace n) :
    qotpDec K (qotpEnc K ψ) = ψ := by
  rw [qotpDec_def, qotpEnc_def, LinearMap.comp_apply, LinearMap.comp_apply,
    qotpXStage_qotpXStage, qotpZStage_qotpZStage]

/-- Encrypting $D_K(\psi)$ with key $K$ recovers $\psi$. -/
@[simp]
theorem qotpEnc_qotpDec (K : QOTPKey n) (ψ : QubitSpace n) :
    qotpEnc K (qotpDec K ψ) = ψ := by
  rw [qotpEnc_def, qotpDec_def, LinearMap.comp_apply, LinearMap.comp_apply,
    qotpZStage_qotpZStage, qotpXStage_qotpXStage]

/-- Operator-level left inversion: $D_K \circ E_K = \mathrm{id}$. -/
@[simp]
theorem qotpDec_comp_qotpEnc (K : QOTPKey n) :
    (qotpDec K).comp (qotpEnc K) = LinearMap.id :=
  LinearMap.ext (qotpDec_qotpEnc K)

/-- Operator-level right inversion: $E_K \circ D_K = \mathrm{id}$. -/
@[simp]
theorem qotpEnc_comp_qotpDec (K : QOTPKey n) :
    (qotpEnc K).comp (qotpDec K) = LinearMap.id :=
  LinearMap.ext (qotpEnc_qotpDec K)

/-- The Hilbert-space adjoint of `qotpEnc K` is `qotpDec K`. -/
@[simp]
theorem adjoint_qotpEnc (K : QOTPKey n) :
    LinearMap.adjoint (qotpEnc K) = qotpDec K := by
  rw [qotpEnc_eq_qubitKronOp, qotpDec_eq_qubitKronOp, adjoint_qubitKronOp]
  simp

/-- The Hilbert-space adjoint of `qotpDec K` is `qotpEnc K`. -/
@[simp]
theorem adjoint_qotpDec (K : QOTPKey n) :
    LinearMap.adjoint (qotpDec K) = qotpEnc K := by
  rw [← adjoint_qotpEnc, LinearMap.adjoint_adjoint]

/-- QOTP encryption preserves the $\ell^2$ norm. -/
@[simp]
theorem norm_qotpEnc (K : QOTPKey n) (ψ : QubitSpace n) :
    ‖qotpEnc K ψ‖ = ‖ψ‖ := by
  rw [qotpEnc_eq_qubitKronOp]
  exact norm_qubitKronOp_of_mem_unitaryGroup (fun i ↦ qotpSingleMat_mem_unitaryGroup _ _) ψ

/-- QOTP decryption preserves the $\ell^2$ norm. -/
@[simp]
theorem norm_qotpDec (K : QOTPKey n) (ψ : QubitSpace n) :
    ‖qotpDec K ψ‖ = ‖ψ‖ := by
  rw [qotpDec_eq_qubitKronOp]
  exact norm_qubitKronOp_of_mem_unitaryGroup (fun i ↦ qotpSingleDecMat_mem_unitaryGroup _ _) ψ

/-- `qotpEnc K ψ` is normalized if and only if $\psi$ is normalized. -/
lemma isNormalizedState_qotpEnc_iff (K : QOTPKey n) (ψ : QubitSpace n) :
    IsNormalizedState (qotpEnc K ψ) ↔ IsNormalizedState ψ := by
  simp [isNormalizedState_iff]

/-- `qotpDec K ψ` is normalized if and only if $\psi$ is normalized. -/
lemma isNormalizedState_qotpDec_iff (K : QOTPKey n) (ψ : QubitSpace n) :
    IsNormalizedState (qotpDec K ψ) ↔ IsNormalizedState ψ := by
  simp [isNormalizedState_iff]

/-- QOTP encryption and decryption bundled as a $\mathbb{C}$-linear isometric equivalence on
`QubitSpace n`. -/
noncomputable def qotpLinearIsometryEquiv (K : QOTPKey n) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (qotpEnc K) (qotpDec K) (qotpEnc_comp_qotpDec K)
      (qotpDec_comp_qotpEnc K)
  norm_map' := norm_qotpEnc K

/-- Applying `qotpLinearIsometryEquiv K` evaluates `qotpEnc K`. -/
@[simp, grind =]
lemma qotpLinearIsometryEquiv_apply (K : QOTPKey n) (ψ : QubitSpace n) :
    qotpLinearIsometryEquiv K ψ = qotpEnc K ψ := by
  rfl

/-- Applying `(qotpLinearIsometryEquiv K).symm` evaluates `qotpDec K`. -/
@[simp, grind =]
lemma qotpLinearIsometryEquiv_symm_apply (K : QOTPKey n) (ψ : QubitSpace n) :
    (qotpLinearIsometryEquiv K).symm ψ = qotpDec K ψ := by
  rfl

private lemma sum_bool_bitSpin_mul (a b : Bool) :
    (∑ c : Bool, (bitSpin (c && a) : ℂ) * (bitSpin (c && b) : ℂ)) =
      if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num

private lemma sum_zKey_prod_bitSpin (y w : Fin n → Bool) :
    (∑ z : Fin n → Bool,
      ∏ i : Fin n, ((bitSpin (z i && y i) : ℂ) * (bitSpin (z i && w i) : ℂ))) =
      if y = w then (2 : ℂ) ^ n else 0 := by
  have hprod := (Fintype.prod_sum (fun (i : Fin n) (c : Bool) ↦
    ((bitSpin (c && y i) : ℂ) * (bitSpin (c && w i) : ℂ)))).symm
  rw [hprod]
  simp_rw [sum_bool_bitSpin_mul]
  by_cases hyw : y = w
  · subst hyw
    simp
  · simp only [hyw, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i : Fin n, y i ≠ w i := Function.ne_iff.mp hyw
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma ofLp_finset_sum {α : Type*} (s : Finset α) (f : α → QubitSpace n)
    (x : Fin n → Bool) :
    (∑ a ∈ s, f a).ofLp x = ∑ a ∈ s, (f a).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma basis_expansion_qubitSpace (φ : QubitSpace n) :
    φ = ∑ w : Fin n → Bool, φ.ofLp w • ket w := by
  ext x
  rw [ofLp_finset_sum]
  simp [ket_apply]

private lemma trace_eq_sum_diag_ket (ρ : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    LinearMap.trace ℂ (QubitSpace n) ρ =
      ∑ y : Fin n → Bool, (ρ (ket y)).ofLp y := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis ρ,
    Matrix.trace]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, ← ket_eq_basisFun]

/-- **Boykin–Roychowdhury Quantum One-Time Pad Twirling Identity**:
summing $E_K \circ \rho \circ D_K$ over all $4^n$ keys $K \in \mathrm{QOTPKey}(n)$ yields
$2^n\,\mathrm{Tr}(\rho)\,\mathrm{id}_{\mathrm{QubitSpace}(n)}$. -/
theorem sum_qotpEnc_comp_qotpDec_eq_smul_id (ρ : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    (∑ K : QOTPKey n, (qotpEnc K).comp (ρ.comp (qotpDec K))) =
      ((2 : ℂ) ^ n * LinearMap.trace ℂ (QubitSpace n) ρ) • LinearMap.id := by
  ext ψ x
  rw [LinearMap.sum_apply, ofLp_finset_sum]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.smul_apply, smul_eq_mul]
  let e : QOTPKey n ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun K ↦ (fun i ↦ (K i).1, fun i ↦ (K i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ z b : Fin n → Bool,
      (qotpEnc (e.symm (z, b)) (ρ (qotpDec (e.symm (z, b)) ψ))).ofLp x =
        ∑ w : Fin n → Bool,
          (∏ i : Fin n, ((bitSpin (z i && xor (x i) (b i)) : ℂ) *
            (bitSpin (z i && w i) : ℂ))) *
            (ρ (ket w)).ofLp (fun i ↦ xor (x i) (b i)) *
            ψ.ofLp (fun i ↦ xor (w i) (b i)) := by
    intro z b
    have hz : (fun i ↦ (e.symm (z, b) i).1) = z := rfl
    have hb : (fun i ↦ (e.symm (z, b) i).2) = b := rfl
    rw [qotpEnc_def, qotpDec_def, LinearMap.comp_apply, LinearMap.comp_apply, hz, hb]
    have hexp : qotpZStage z (qotpXStage b ψ) =
        ∑ w : Fin n → Bool,
          (((∏ i : Fin n, bitSpin (z i && w i) : ℝ) : ℂ) *
            ψ.ofLp (fun i ↦ xor (w i) (b i))) • ket w := by
      conv_lhs => rw [basis_expansion_qubitSpace (qotpZStage z (qotpXStage b ψ))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [qotpZStage_apply, qotpXStage_apply]
    rw [hexp, map_sum, map_sum, qotpXStage_apply, ofLp_finset_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_smul, qotpZStage_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_prod, Finset.prod_mul_distrib]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hsum_z : ∀ b : Fin n → Bool,
      (∑ z : Fin n → Bool, ∑ w : Fin n → Bool,
        (∏ i : Fin n, ((bitSpin (z i && xor (x i) (b i)) : ℂ) *
          (bitSpin (z i && w i) : ℂ))) *
          (ρ (ket w)).ofLp (fun i ↦ xor (x i) (b i)) *
          ψ.ofLp (fun i ↦ xor (w i) (b i))) =
      (2 : ℂ) ^ n * (ρ (ket (fun i ↦ xor (x i) (b i)))).ofLp (fun i ↦ xor (x i) (b i)) *
        ψ.ofLp x := by
    intro b
    rw [Finset.sum_comm]
    have hterm : ∀ w : Fin n → Bool,
        (∑ z : Fin n → Bool,
          (∏ i : Fin n, ((bitSpin (z i && xor (x i) (b i)) : ℂ) *
            (bitSpin (z i && w i) : ℂ))) *
            (ρ (ket w)).ofLp (fun i ↦ xor (x i) (b i)) *
            ψ.ofLp (fun i ↦ xor (w i) (b i))) =
        if (fun i ↦ xor (x i) (b i)) = w then
          (2 : ℂ) ^ n * (ρ (ket w)).ofLp (fun i ↦ xor (x i) (b i)) *
            ψ.ofLp (fun i ↦ xor (w i) (b i))
        else 0 := by
      intro w
      simp_rw [← Finset.sum_mul, sum_zKey_prod_bitSpin]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  simp_rw [hsum_z, ← Finset.sum_mul, ← Finset.mul_sum, trace_eq_sum_diag_ket]
  congr 2
  let xorEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun b i ↦ xor (x i) (b i)
      invFun := fun y i ↦ xor (x i) (y i)
      left_inv := fun b ↦ by funext i; dsimp; cases x i <;> cases b i <;> rfl
      right_inv := fun y ↦ by funext i; dsimp; cases x i <;> cases y i <;> rfl }
  exact Equiv.sum_comp xorEquiv fun y ↦ (ρ (ket y)).ofLp y

/-- **Boykin–Roychowdhury Information-Theoretic Security of the Quantum One-Time Pad**:
averaging $E_K \circ \rho \circ D_K$ uniformly over all $4^n$ keys $K \in \mathrm{QOTPKey}(n)$
maps $\rho$ to $\frac{\mathrm{Tr}(\rho)}{2^n}\,\mathrm{id}_{\mathrm{QubitSpace}(n)}$. -/
theorem qotp_information_theoretic_security (ρ : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    ((4 : ℂ) ^ n)⁻¹ • (∑ K : QOTPKey n, (qotpEnc K).comp (ρ.comp (qotpDec K))) =
      (((2 : ℂ) ^ n)⁻¹ * LinearMap.trace ℂ (QubitSpace n) ρ) • LinearMap.id := by
  rw [sum_qotpEnc_comp_qotpDec_eq_smul_id, smul_smul]
  congr 1
  have h4 : (4 : ℂ) ^ n = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by
    rw [← mul_pow]
    norm_num
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [h4, mul_inv, mul_assoc, inv_mul_cancel_left₀ h2ne]

/-- **Perfect Ciphertext Indistinguishability**: for any two density operators $\rho_1, \rho_2$ on
`QubitSpace n`, their uniform QOTP-encrypted states are identically equal to the maximally mixed
state $\frac{1}{2^n}\,\mathrm{id}_{\mathrm{QubitSpace}(n)}$. -/
theorem qotp_indistinguishable_of_isDensityOperator
    {ρ₁ ρ₂ : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hρ₁ : IsDensityOperator ρ₁) (hρ₂ : IsDensityOperator ρ₂) :
    ((4 : ℂ) ^ n)⁻¹ • (∑ K : QOTPKey n, (qotpEnc K).comp (ρ₁.comp (qotpDec K))) =
      ((4 : ℂ) ^ n)⁻¹ • (∑ K : QOTPKey n, (qotpEnc K).comp (ρ₂.comp (qotpDec K))) := by
  rw [qotp_information_theoretic_security, qotp_information_theoretic_security,
    hρ₁.trace_eq_one, hρ₂.trace_eq_one]

end QuantumOneTimePad

end QuantumInformation

end
