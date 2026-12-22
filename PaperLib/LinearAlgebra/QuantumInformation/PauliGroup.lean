module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger

/-!
# Single-Qubit Pauli Algebra, Diagonal Ising Hamiltonians, and Multi-Qubit QAOA Operators

This module develops the algebraic, spectral, isometric, commutation, and uncertainty theory of
single-qubit Pauli matrices and the Ising projector, computational basis kets and Boolean spins,
the canonical single-qubit operator–matrix isometric bridge, diagonal Ising Hamiltonians, and
multi-qubit Pauli-$Z_i$, Pauli-$X_i$, and Pauli-$Y_i$ operators with sitewise Lie commutation and
Robertson–Schrödinger and Heisenberg uncertainty relations on `QubitSpace n`.

## Main declarations

- `QuantumInformation.pauliZMat_isHermitian`, `QuantumInformation.pauliXMat_isHermitian`,
  `QuantumInformation.pauliYMat_isHermitian`, `QuantumInformation.pauliZProjector_isHermitian`,
  `QuantumInformation.pauliZMat_mem_orthogonalGroup`,
  `QuantumInformation.pauliXMat_mem_orthogonalGroup`, `QuantumInformation.two_smul_pauliZProjector`:
  single-qubit Pauli and projector algebra.
- `QuantumInformation.ket_eq_basisFun`, `QuantumInformation.orthonormal_ket`,
  `QuantumInformation.singleQubitIndexEquiv`, `QuantumInformation.singleQubitSpaceEquiv`,
  `QuantumInformation.singleQubitSpaceEquiv_pauliZOp`,
  `QuantumInformation.singleQubitSpaceEquiv_pauliXOp`,
  `QuantumInformation.singleQubitSpaceEquiv_pauliYOp`,
  `QuantumInformation.singleQubitSpaceEquiv_pauliZProjector`: computational basis, spins, and
  single-qubit matrix-to-operator bridge.
- `QuantumInformation.isSymmetric_diagBasisOp`, `QuantumInformation.diagBasisAlgHom`,
  `QuantumInformation.diagBasisAlgHom_injective`,
  `QuantumInformation.abs_covariance_diagBasisOp_le_stdDev_mul_stdDev`,
  `QuantumInformation.covariance_sq_diagBasisOp_le_variance_mul_variance`: diagonal Ising operators.
- `QuantumInformation.pauliZLinearIsometryEquiv`, `QuantumInformation.pauliXLinearIsometryEquiv`,
  `QuantumInformation.pauliYLinearIsometryEquiv`,
  `QuantumInformation.commutatorOp_pauliZOp_pauliXOp_same`,
  `QuantumInformation.robertson_schrodinger_uncertainty_pauliZOp_pauliXOp`,
  `QuantumInformation.heisenberg_stdDev_uncertainty_pauliZOp_pauliXOp`,
  `QuantumInformation.abs_expectationValue_pauliZOp_ket_zero_eq_one`,
  `QuantumInformation.stdDev_pauliXOp_mul_stdDev_pauliYOp_ket_zero_eq_one`: multi-qubit Pauli
  algebra, uncertainty relations, and sharp saturation witnesses on `QubitSpace 2`.

## References

* Salvatore Tirone, Maddalena Ghio, Giulia Livieri, Vittorio Giovannetti, Stefano Marmi, *Kelly
  Betting with Quantum Payoff: a continuous variable approach*, arXiv:2001.11395 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace QuantumInformation

variable {n : ℕ}

/-- The single-qubit Pauli-$Z$ matrix is symmetric ($Z^{\mathsf{T}} = Z$). -/
lemma pauliZMat_isSymm : pauliZMat.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The single-qubit Pauli-$X$ matrix is symmetric ($X^{\mathsf{T}} = X$). -/
lemma pauliXMat_isSymm : pauliXMat.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The binary Ising projector $\Pi_1 = \frac{1}{2}(I_2 - Z)$ is symmetric. -/
lemma pauliZProjector_isSymm : pauliZProjector.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The single-qubit Pauli-$Z$ matrix is Hermitian ($Z^{\dagger} = Z$). -/
lemma pauliZMat_isHermitian : pauliZMat.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr pauliZMat_isSymm

/-- The single-qubit Pauli-$X$ matrix is Hermitian ($X^{\dagger} = X$). -/
lemma pauliXMat_isHermitian : pauliXMat.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr pauliXMat_isSymm

/-- The single-qubit Pauli-$Y$ matrix is Hermitian ($Y^{\dagger} = Y$). -/
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The binary Ising projector $\Pi_1 = \frac{1}{2}(I_2 - Z)$ is Hermitian. -/
lemma pauliZProjector_isHermitian : pauliZProjector.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr pauliZProjector_isSymm

/-- Transpose invariance of the single-qubit Pauli-$Z$ matrix: $Z^{\mathsf{T}} = Z$. -/
@[simp] lemma pauliZMat_transpose : pauliZMat.transpose = pauliZMat := pauliZMat_isSymm

/-- Transpose invariance of the single-qubit Pauli-$X$ matrix: $X^{\mathsf{T}} = X$. -/
@[simp] lemma pauliXMat_transpose : pauliXMat.transpose = pauliXMat := pauliXMat_isSymm

/-- Transpose invariance of the binary Ising projector: $\Pi_1^{\mathsf{T}} = \Pi_1$. -/
@[simp] lemma pauliZProjector_transpose : pauliZProjector.transpose = pauliZProjector :=
  pauliZProjector_isSymm

/-- Skew-symmetry of the single-qubit Pauli-$Y$ matrix: $Y^{\mathsf{T}} = -Y$. -/
@[simp] lemma pauliYMat_transpose : pauliYMat.transpose = -pauliYMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Conjugate-transpose invariance of the single-qubit Pauli-$Y$ matrix: $Y^{\dagger} = Y$. -/
@[simp] lemma pauliYMat_conjTranspose : pauliYMat.conjTranspose = pauliYMat := pauliYMat_isHermitian

/-- The single-qubit Pauli-$Z$ matrix is an involution: $Z \cdot Z = I_2$. -/
@[simp] lemma pauliZMat_mul_self : pauliZMat * pauliZMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The single-qubit Pauli-$X$ matrix is an involution: $X \cdot X = I_2$. -/
@[simp] lemma pauliXMat_mul_self : pauliXMat * pauliXMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The single-qubit Pauli-$Y$ matrix is an involution: $Y \cdot Y = I_2$. -/
@[simp] lemma pauliYMat_mul_self : pauliYMat * pauliYMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The square of the single-qubit Pauli-$Z$ matrix is the identity matrix: $Z^2 = I_2$. -/
lemma pauliZMat_sq : pauliZMat ^ 2 = 1 := by rw [sq, pauliZMat_mul_self]

/-- The square of the single-qubit Pauli-$X$ matrix is the identity matrix: $X^2 = I_2$. -/
lemma pauliXMat_sq : pauliXMat ^ 2 = 1 := by rw [sq, pauliXMat_mul_self]

/-- The square of the single-qubit Pauli-$Y$ matrix is the identity matrix: $Y^2 = I_2$. -/
lemma pauliYMat_sq : pauliYMat ^ 2 = 1 := by rw [sq, pauliYMat_mul_self]

/-- The single-qubit Pauli-$Z$ matrix belongs to the real orthogonal group $\mathrm{O}(2)$. -/
lemma pauliZMat_mem_orthogonalGroup : pauliZMat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, pauliZMat_transpose, pauliZMat_mul_self]

/-- The single-qubit Pauli-$X$ matrix belongs to the real orthogonal group $\mathrm{O}(2)$. -/
lemma pauliXMat_mem_orthogonalGroup : pauliXMat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, pauliXMat_transpose, pauliXMat_mul_self]

/-- The single-qubit Pauli-$Z$ and Pauli-$X$ matrices anticommute: $ZX + XZ = 0$. -/
@[simp] lemma pauliZMat_mul_pauliXMat_add_pauliXMat_mul_pauliZMat :
    pauliZMat * pauliXMat + pauliXMat * pauliZMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Symmetric form of single-qubit Pauli anticommutation: $XZ + ZX = 0$. -/
lemma pauliXMat_mul_pauliZMat_add_pauliZMat_mul_pauliXMat :
    pauliXMat * pauliZMat + pauliZMat * pauliXMat = 0 := by
  rw [add_comm, pauliZMat_mul_pauliXMat_add_pauliXMat_mul_pauliZMat]

/-- Reversing the product of the Pauli-$X$ and Pauli-$Z$ matrices negates it: $XZ = -ZX$. -/
lemma pauliXMat_mul_pauliZMat : pauliXMat * pauliZMat = -(pauliZMat * pauliXMat) :=
  eq_neg_of_add_eq_zero_left pauliXMat_mul_pauliZMat_add_pauliZMat_mul_pauliXMat

/-- Conjugating the Pauli-$Z$ matrix by the Pauli-$X$ matrix negates $Z$: $XZX = -Z$. -/
@[simp] lemma pauliXMat_mul_pauliZMat_mul_pauliXMat :
    pauliXMat * pauliZMat * pauliXMat = -pauliZMat := by
  rw [pauliXMat_mul_pauliZMat, neg_mul, mul_assoc, pauliXMat_mul_self, mul_one]

/-- Conjugating the Pauli-$X$ matrix by the Pauli-$Z$ matrix negates $X$: $ZXZ = -X$. -/
@[simp] lemma pauliZMat_mul_pauliXMat_mul_pauliZMat :
    pauliZMat * pauliXMat * pauliZMat = -pauliXMat := by
  rw [mul_assoc, pauliXMat_mul_pauliZMat, mul_neg, ← mul_assoc, pauliZMat_mul_self, one_mul]

/-- Over $\mathbb{C}$, the product of $Z_{\mathbb{C}}$ and $X_{\mathbb{C}}$ equals $iY$. -/
lemma pauliZMat_map_mul_pauliXMat_map :
    pauliZMat.map Complex.ofReal * pauliXMat.map Complex.ofReal = Complex.I • pauliYMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Over $\mathbb{C}$, the product of $X_{\mathbb{C}}$ and $Y$ equals $iZ_{\mathbb{C}}$. -/
lemma pauliXMat_map_mul_pauliYMat :
    pauliXMat.map Complex.ofReal * pauliYMat = Complex.I • pauliZMat.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Over $\mathbb{C}$, the product of $Y$ and $Z_{\mathbb{C}}$ equals $iX_{\mathbb{C}}$. -/
lemma pauliYMat_mul_pauliZMat_map :
    pauliYMat * pauliZMat.map Complex.ofReal = Complex.I • pauliXMat.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Over $\mathbb{C}$, the complexified Pauli-$X$ matrix and $Y$ anticommute. -/
@[simp] lemma pauliXMat_map_mul_pauliYMat_add_pauliYMat_mul_pauliXMat_map :
    pauliXMat.map Complex.ofReal * pauliYMat + pauliYMat * pauliXMat.map Complex.ofReal = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Over $\mathbb{C}$, $Y$ and the complexified Pauli-$Z$ matrix anticommute. -/
@[simp] lemma pauliYMat_mul_pauliZMat_map_add_pauliZMat_map_mul_pauliYMat :
    pauliYMat * pauliZMat.map Complex.ofReal + pauliZMat.map Complex.ofReal * pauliYMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The trace of the single-qubit Pauli-$Z$ matrix vanishes: $\mathrm{tr}(Z) = 0$. -/
@[simp] lemma pauliZMat_trace : pauliZMat.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]

/-- The trace of the single-qubit Pauli-$X$ matrix vanishes: $\mathrm{tr}(X) = 0$. -/
@[simp] lemma pauliXMat_trace : pauliXMat.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]

/-- The trace of the single-qubit Pauli-$Y$ matrix vanishes: $\mathrm{tr}(Y) = 0$. -/
@[simp] lemma pauliYMat_trace : pauliYMat.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two]

/-- The trace of the binary Ising projector equals $1$: $\mathrm{tr}(\Pi_1) = 1$. -/
@[simp] lemma pauliZProjector_trace : pauliZProjector.trace = 1 := by
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- The determinant of the single-qubit Pauli-$Z$ matrix equals $-1$. -/
@[simp] lemma pauliZMat_det : pauliZMat.det = -1 := by simp [Matrix.det_fin_two]

/-- The determinant of the single-qubit Pauli-$X$ matrix equals $-1$. -/
@[simp] lemma pauliXMat_det : pauliXMat.det = -1 := by simp [Matrix.det_fin_two]

/-- The determinant of the single-qubit Pauli-$Y$ matrix equals $-1$. -/
@[simp] lemma pauliYMat_det : pauliYMat.det = -1 := by simp [Matrix.det_fin_two]

/-- The determinant of the rank-one binary Ising projector vanishes: $\det(\Pi_1) = 0$. -/
@[simp] lemma pauliZProjector_det : pauliZProjector.det = 0 := by norm_num [Matrix.det_fin_two]

/-- The binary Ising projector $\Pi_1$ is idempotent: $\Pi_1 \cdot \Pi_1 = \Pi_1$. -/
@[simp] lemma pauliZProjector_mul_self : pauliZProjector * pauliZProjector = pauliZProjector := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The square of the binary Ising projector equals itself: $\Pi_1^2 = \Pi_1$. -/
lemma pauliZProjector_sq : pauliZProjector ^ 2 = pauliZProjector := by
  rw [sq, pauliZProjector_mul_self]

/-- Spectral relation between the Ising projector and the Pauli-$Z$ matrix: $2\Pi_1 = I_2 - Z$. -/
lemma two_smul_pauliZProjector : (2 : ℝ) • pauliZProjector = 1 - pauliZMat := by
  rw [pauliZProjector_def, smul_smul]; norm_num

/-- Spectral decomposition of the Pauli-$Z$ matrix via the Ising projector: $I_2 - 2\Pi_1 = Z$. -/
lemma one_sub_two_smul_pauliZProjector : 1 - (2 : ℝ) • pauliZProjector = pauliZMat := by
  rw [two_smul_pauliZProjector, sub_sub_cancel]

/-- Left multiplication of the Ising projector $\Pi_1$ by $Z$ acts by $-1$: $Z\Pi_1 = -\Pi_1$. -/
@[simp] lemma pauliZMat_mul_pauliZProjector : pauliZMat * pauliZProjector = -pauliZProjector := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Right multiplication of the Ising projector $\Pi_1$ by $Z$ acts by $-1$: $\Pi_1 Z = -\Pi_1$. -/
@[simp] lemma pauliZProjector_mul_pauliZMat : pauliZProjector * pauliZMat = -pauliZProjector := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Identification of `ket x` with the canonical basis vector `EuclideanSpace.basisFun`. -/
lemma ket_eq_basisFun (x : Fin n → Bool) : ket x = EuclideanSpace.basisFun (Fin n → Bool) ℂ x := by
  rw [EuclideanSpace.basisFun_apply, ket_def]

/-- The computational basis kets $\{|x\rangle\}_x$ form an orthonormal family in `QubitSpace n`. -/
lemma orthonormal_ket (n : ℕ) : Orthonormal ℂ (ket (n := n)) :=
  funext ket_eq_basisFun ▸ (EuclideanSpace.basisFun (Fin n → Bool) ℂ).orthonormal

/-- Orthonormality of kets: $\langle |x\rangle, |y\rangle \rangle_{\mathbb{C}} = \delta_{x,y}$. -/
lemma inner_ket_ket (x y : Fin n → Bool) : ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_ket_left, ket_apply, eq_comm]

/-- Self-inner product of any basis ket: $\langle |x\rangle, |x\rangle \rangle_{\mathbb{C}} = 1$. -/
lemma inner_ket_self (x : Fin n → Bool) : ⟪ket x, ket x⟫_ℂ = 1 := by rw [inner_ket_ket]; simp

/-- Distinct basis kets are orthogonal when $x \ne y$. -/
lemma inner_ket_of_ne {x y : Fin n → Bool} (hxy : x ≠ y) : ⟪ket x, ket y⟫_ℂ = 0 := by
  rw [inner_ket_ket]; simp [hxy]

/-- Every computational basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ has unit norm. -/
@[simp] lemma norm_ket (x : Fin n → Bool) : ‖ket x‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_ket_self]; simp

/-- Every computational basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ is a normalized state. -/
lemma isNormalizedState_ket (x : Fin n → Bool) : IsNormalizedState (ket x) := norm_ket x

/-- Every computational basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ is nonzero. -/
lemma ket_ne_zero (x : Fin n → Bool) : ket x ≠ 0 := (isNormalizedState_ket x).ne_zero

/-- The computational basis ket map $x \mapsto |x\rangle$ is injective. -/
lemma ket_injective : Function.Injective (ket (n := n)) :=
  funext ket_eq_basisFun ▸ (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis.injective

/-- Two computational basis kets are equal if and only if their bitstrings are equal. -/
@[simp] lemma ket_inj {x y : Fin n → Bool} : ket x = ket y ↔ x = y := ket_injective.eq_iff

/-- Every spin eigenvalue is an involution: $\mathrm{bitSpin}(b) \cdot \mathrm{bitSpin}(b) = 1$. -/
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp

/-- Every Boolean spin eigenvalue squares to $1$: $\mathrm{bitSpin}(b)^2 = 1$. -/
@[simp] lemma bitSpin_sq (b : Bool) : bitSpin b ^ 2 = 1 := by rw [sq, bitSpin_mul_self]

/-- Every Boolean spin eigenvalue is nonzero: $\mathrm{bitSpin}(b) \ne 0$. -/
lemma bitSpin_ne_zero (b : Bool) : bitSpin b ≠ 0 := by cases b <;> simp

/-- Every Boolean spin eigenvalue has unit absolute value: $|\mathrm{bitSpin}(b)| = 1$. -/
@[simp] lemma abs_bitSpin (b : Bool) : |bitSpin b| = 1 := by cases b <;> simp

/-- Logical negation of a Boolean bit negates its spin eigenvalue. -/
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp

/-- The sum of the spin eigenvalues of a bit and its negation vanishes. -/
lemma bitSpin_add_bitSpin_not (b : Bool) : bitSpin b + bitSpin (!b) = 0 := by
  rw [bitSpin_not, add_neg_cancel]

/-- Half of $1 - \mathrm{bitSpin}(b)$ recovers the $\{0, 1\}$-indicator of $b = \mathrm{true}$. -/
lemma half_one_sub_bitSpin (b : Bool) : (1 - bitSpin b) / 2 = if b then 1 else 0 := by
  cases b <;> simp

/-- Half of $1 + \mathrm{bitSpin}(b)$ recovers the $\{0, 1\}$-indicator of $b = \mathrm{false}$. -/
lemma half_one_add_bitSpin (b : Bool) : (1 + bitSpin b) / 2 = if b then 0 else 1 := by
  cases b <;> simp

/-- Decomposition of `bitSpin b` in terms of the binary indicator of $b = \mathrm{true}$. -/
lemma bitSpin_eq_one_sub_two_ite (b : Bool) : bitSpin b = 1 - 2 * (if b then 1 else 0) := by
  linarith [half_one_sub_bitSpin b]

/-- Canonical bijection between single-qubit bitstrings `Fin 1 → Bool` and `Fin 2`. -/
def singleQubitIndexEquiv : (Fin 1 → Bool) ≃ Fin 2 :=
  (Equiv.funUnique (Fin 1) Bool).trans finTwoEquiv.symm

/-- Definitional expansion of `singleQubitIndexEquiv`. -/
lemma singleQubitIndexEquiv_def :
    singleQubitIndexEquiv = (Equiv.funUnique (Fin 1) Bool).trans finTwoEquiv.symm := rfl

/-- Evaluating `singleQubitIndexEquiv` on $x$ applies `finTwoEquiv.symm` to $x(0)$. -/
@[simp, grind =] lemma singleQubitIndexEquiv_apply (x : Fin 1 → Bool) :
    singleQubitIndexEquiv x = finTwoEquiv.symm (x 0) := rfl

/-- Evaluating `singleQubitIndexEquiv.symm` at $a \in \{0, 1\}$ yields `finTwoEquiv a`. -/
@[simp, grind =] lemma singleQubitIndexEquiv_symm_apply (a : Fin 2) (i : Fin 1) :
    singleQubitIndexEquiv.symm a i = finTwoEquiv a := rfl

/-- Canonical $\mathbb{C}$-linear isometric equivalence from `QubitSpace 1` to $\mathbb{C}^2$. -/
noncomputable def singleQubitSpaceEquiv : QubitSpace 1 ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ singleQubitIndexEquiv

/-- Definitional expansion of `singleQubitSpaceEquiv`. -/
lemma singleQubitSpaceEquiv_def :
    singleQubitSpaceEquiv = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ singleQubitIndexEquiv := rfl

/-- Coordinate evaluation of `singleQubitSpaceEquiv` on $\psi$ at $a \in \{0, 1\}$. -/
@[simp, grind =] lemma singleQubitSpaceEquiv_apply (ψ : QubitSpace 1) (a : Fin 2) :
    (singleQubitSpaceEquiv ψ).ofLp a = ψ.ofLp (singleQubitIndexEquiv.symm a) := rfl

/-- Coordinate evaluation of `singleQubitSpaceEquiv.symm` on $\psi \in \mathbb{C}^2$ at $x$. -/
@[simp, grind =] lemma singleQubitSpaceEquiv_symm_apply (ψ : EuclideanSpace ℂ (Fin 2))
    (x : Fin 1 → Bool) :
    (singleQubitSpaceEquiv.symm ψ).ofLp x = ψ.ofLp (singleQubitIndexEquiv x) := by
  rw [singleQubitSpaceEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-- Evaluating `singleQubitSpaceEquiv ψ` at `singleQubitIndexEquiv x` recovers $\psi(x)$. -/
lemma singleQubitSpaceEquiv_apply_singleQubitIndexEquiv (ψ : QubitSpace 1) (x : Fin 1 → Bool) :
    (singleQubitSpaceEquiv ψ).ofLp (singleQubitIndexEquiv x) = ψ.ofLp x := by
  simp only [singleQubitSpaceEquiv_apply, Equiv.symm_apply_apply]

/-- Conjugating `pauliZOp 0` by `singleQubitSpaceEquiv` gives `toEuclideanLin` of `pauliZMat`. -/
lemma singleQubitSpaceEquiv_pauliZOp :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliZOp 0 ∘ₗ singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin (pauliZMat.map Complex.ofReal) := by
  ext ψ a; fin_cases a <;>
    simp [finTwoEquiv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Conjugating `pauliXOp 0` by `singleQubitSpaceEquiv` gives `toEuclideanLin` of `pauliXMat`. -/
lemma singleQubitSpaceEquiv_pauliXOp :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliXOp 0 ∘ₗ singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin (pauliXMat.map Complex.ofReal) := by
  ext ψ a; fin_cases a <;>
    simp [finTwoEquiv, bitFlip_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- Conjugating `pauliYOp 0` by `singleQubitSpaceEquiv` gives `toEuclideanLin` of `pauliYMat`. -/
lemma singleQubitSpaceEquiv_pauliYOp :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliYOp 0 ∘ₗ singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin pauliYMat := by
  ext ψ a; fin_cases a <;>
    simp [finTwoEquiv, bitFlip_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- Conjugating the indicator Hamiltonian by `singleQubitSpaceEquiv` gives `pauliZProjector`. -/
lemma singleQubitSpaceEquiv_pauliZProjector :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ
      diagBasisOp (fun x : Fin 1 → Bool ↦ if x 0 then (1 : ℝ) else 0) ∘ₗ
        singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin (pauliZProjector.map Complex.ofReal) := by
  ext ψ a; fin_cases a <;>
    simp [finTwoEquiv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma fin_one_fun_eq_iff (x y : Fin 1 → Bool) : x = y ↔ x 0 = y 0 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, h]⟩

private lemma bitFlip_zero_eq_iff (x y : Fin 1 → Bool) : bitFlip 0 x = y ↔ (!x 0) = y 0 := by
  rw [fin_one_fun_eq_iff, bitFlip_same]

/-- Computational-basis matrix elements of `pauliZOp 0` on `QubitSpace 1` match `pauliZMat`. -/
lemma inner_ket_pauliZOp_single (x y : Fin 1 → Bool) :
    ⟪ket x, pauliZOp 0 (ket y)⟫_ℂ =
      pauliZMat (singleQubitIndexEquiv x) (singleQubitIndexEquiv y) := by
  rw [inner_ket_left]
  cases h1 : x 0 <;> cases h2 : y 0 <;> simp [finTwoEquiv, fin_one_fun_eq_iff, h1, h2]

/-- Computational-basis matrix elements of `pauliXOp 0` on `QubitSpace 1` match `pauliXMat`. -/
lemma inner_ket_pauliXOp_single (x y : Fin 1 → Bool) :
    ⟪ket x, pauliXOp 0 (ket y)⟫_ℂ =
      pauliXMat (singleQubitIndexEquiv x) (singleQubitIndexEquiv y) := by
  rw [inner_ket_left]
  cases h1 : x 0 <;> cases h2 : y 0 <;> simp [finTwoEquiv, bitFlip_zero_eq_iff, h1, h2]

/-- Computational-basis matrix elements of `pauliYOp 0` on `QubitSpace 1` match `pauliYMat`. -/
lemma inner_ket_pauliYOp_single (x y : Fin 1 → Bool) :
    ⟪ket x, pauliYOp 0 (ket y)⟫_ℂ =
      pauliYMat (singleQubitIndexEquiv x) (singleQubitIndexEquiv y) := by
  rw [inner_ket_left]
  cases h1 : x 0 <;> cases h2 : y 0 <;> simp [finTwoEquiv, bitFlip_zero_eq_iff, h1, h2]

/-- Computational-basis matrix elements of the indicator Hamiltonian match `pauliZProjector`. -/
lemma inner_ket_pauliZProjector_single (x y : Fin 1 → Bool) :
    ⟪ket x, diagBasisOp (fun z : Fin 1 → Bool ↦ if z 0 then (1 : ℝ) else 0) (ket y)⟫_ℂ =
      pauliZProjector (singleQubitIndexEquiv x) (singleQubitIndexEquiv y) := by
  rw [inner_ket_left]
  cases h1 : x 0 <;> cases h2 : y 0 <;> simp [finTwoEquiv, fin_one_fun_eq_iff, h1, h2]

/-- Every diagonal Ising operator `diagBasisOp f` with real potential $f$ is symmetric. -/
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Each basis ket $|x\rangle$ is an eigenvector of `diagBasisOp f` with eigenvalue $f(x)$. -/
lemma diagBasisOp_ket (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    diagBasisOp f (ket x) = (f x : ℂ) • ket x := by ext y; by_cases h : y = x <;> simp [h]

/-- The complex expectation value of `diagBasisOp f` in $|x\rangle$ equals $(f(x) : \mathbb{C})$. -/
lemma complexExpectation_diagBasisOp_ket (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    complexExpectation (diagBasisOp f) (ket x) = f x := by
  rw [complexExpectation_apply, diagBasisOp_ket, inner_smul_right, inner_ket_self, mul_one]

/-- The real expectation value of `diagBasisOp f` in the basis state $|x\rangle$ equals $f(x)$. -/
lemma expectationValue_diagBasisOp_ket (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    expectationValue (diagBasisOp f) (ket x) = f x := by
  rw [expectationValue_eq_re_complexExpectation, complexExpectation_diagBasisOp_ket]; simp

/-- The shifted deviation vector of `diagBasisOp f` in any basis state $|x\rangle$ vanishes. -/
lemma deviationOp_diagBasisOp_ket (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    deviationOp (diagBasisOp f) (ket x) (ket x) = 0 := by
  rw [deviationOp_apply, diagBasisOp_ket, expectationValue_diagBasisOp_ket, sub_self]

/-- The variance of a diagonal Ising Hamiltonian `diagBasisOp f` in $|x\rangle$ vanishes. -/
lemma variance_diagBasisOp_ket (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    variance (diagBasisOp f) (ket x) = 0 := by
  rw [variance_apply, deviationOp_diagBasisOp_ket, norm_zero, sq, mul_zero]

/-- The standard deviation of `diagBasisOp f` in any basis state $|x\rangle$ vanishes. -/
lemma stdDev_diagBasisOp_ket (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    stdDev (diagBasisOp f) (ket x) = 0 := by
  rw [stdDev_apply, deviationOp_diagBasisOp_ket, norm_zero]

/-- The diagonal operator assignment $f \mapsto \mathrm{diagBasisOp}(f)$ is injective. -/
lemma diagBasisOp_injective : Function.Injective (diagBasisOp (n := n)) := by
  intro f g hfg; funext x; have hx := congrArg (expectationValue · (ket x)) hfg
  rwa [expectationValue_diagBasisOp_ket, expectationValue_diagBasisOp_ket] at hx

/-- The diagonal computational-basis operator of $1$ is the identity on `QubitSpace n`. -/
@[simp] lemma diagBasisOp_one : diagBasisOp (1 : (Fin n → Bool) → ℝ) = LinearMap.id := by
  ext ψ x; simp

/-- Addition of diagonal computational-basis operators corresponds to pointwise addition. -/
lemma diagBasisOp_add (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp (f + g) = diagBasisOp f + diagBasisOp g := by ext ψ x; simp [add_mul]

/-- Subtraction of diagonal computational-basis operators corresponds to pointwise subtraction. -/
lemma diagBasisOp_sub (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp (f - g) = diagBasisOp f - diagBasisOp g := by ext ψ x; simp [sub_mul]

/-- Negation of a diagonal computational-basis operator corresponds to pointwise negation. -/
lemma diagBasisOp_neg (f : (Fin n → Bool) → ℝ) : diagBasisOp (-f) = -diagBasisOp f := by
  ext ψ x; simp

/-- Real scalar multiplication of `diagBasisOp` corresponds to pointwise scalar multiplication. -/
lemma diagBasisOp_smul (r : ℝ) (f : (Fin n → Bool) → ℝ) :
    diagBasisOp (r • f) = (r : ℂ) • diagBasisOp f := by ext ψ x; simp [mul_assoc]

/-- Composition of diagonal operators corresponds to pointwise multiplication of potentials. -/
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]

/-- `diagBasisOp` bundled as a unital $\mathbb{R}$-algebra homomorphism on `QubitSpace n`. -/
noncomputable def diagBasisAlgHom (n : ℕ) :
    ((Fin n → Bool) → ℝ) →ₐ[ℝ] (QubitSpace n →ₗ[ℂ] QubitSpace n) where
  toFun := diagBasisOp
  map_one' := diagBasisOp_one
  map_mul' f g := (diagBasisOp_comp f g).symm
  map_zero' := diagBasisOp_zero
  map_add' := diagBasisOp_add
  commutes' r := by ext ψ x; simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `diagBasisAlgHom n` at a pseudo-Boolean function $f$ equals `diagBasisOp f`. -/
@[simp, grind =] lemma diagBasisAlgHom_apply (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    diagBasisAlgHom n f = diagBasisOp f := rfl

/-- The bundled unital $\mathbb{R}$-algebra homomorphism `diagBasisAlgHom n` is injective. -/
lemma diagBasisAlgHom_injective (n : ℕ) : Function.Injective (diagBasisAlgHom n) :=
  diagBasisOp_injective

/-- Any two diagonal computational-basis operators commute: $[H_f, H_g] = 0$. -/
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]

/-- The anticommutator of two diagonal Ising operators equals $2\,\mathrm{diagBasisOp}(fg)$. -/
lemma anticommutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    anticommutatorOp (diagBasisOp f) (diagBasisOp g) = (2 : ℂ) • diagBasisOp (f * g) := by
  rw [anticommutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm g f, two_smul]

/-- Product-expectation formula for the covariance of two diagonal Ising Hamiltonians. -/
lemma covariance_diagBasisOp_eq (f g : (Fin n → Bool) → ℝ) (ψ : QubitSpace n) :
    covariance (diagBasisOp f) (diagBasisOp g) ψ = expectationValue (diagBasisOp (f * g)) ψ -
      expectationValue (diagBasisOp f) ψ * expectationValue (diagBasisOp g) ψ := by
  rw [covariance_eq_expectationValue_comp_sub_mul_of_commutatorOp_eq_zero
    (commutatorOp_diagBasisOp f g), diagBasisOp_comp]

/-- The covariance of any two diagonal Ising operators vanishes in every basis state $|x\rangle$. -/
lemma covariance_diagBasisOp_ket (f g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    covariance (diagBasisOp f) (diagBasisOp g) (ket x) = 0 := by
  rw [covariance_diagBasisOp_eq, expectationValue_diagBasisOp_ket,
    expectationValue_diagBasisOp_ket, expectationValue_diagBasisOp_ket, Pi.mul_apply, sub_self]

/-- Real part of the deviation inner product of two diagonal observables in a normalized state. -/
lemma re_inner_deviationOp_diagBasisOp_eq_covariance (f g : (Fin n → Bool) → ℝ)
    {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    (⟪deviationOp (diagBasisOp f) ψ ψ, deviationOp (diagBasisOp g) ψ ψ⟫_ℂ).re =
      covariance (diagBasisOp f) (diagBasisOp g) ψ :=
  re_inner_deviationOp_eq_covariance hψ (isSymmetric_diagBasisOp f) (isSymmetric_diagBasisOp g)

/-- **Cauchy–Schwarz Standard-Deviation Bound for Diagonal Ising Observables**: for real functions
$f, g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ and a normalized state
$\psi \in \mathrm{QubitSpace}(n)$,
$|\mathrm{Cov}_\psi(H_f, H_g)| \le \sigma_\psi(H_f)\,\sigma_\psi(H_g)$. -/
theorem abs_covariance_diagBasisOp_le_stdDev_mul_stdDev (f g : (Fin n → Bool) → ℝ)
    {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    |covariance (diagBasisOp f) (diagBasisOp g) ψ| ≤
      stdDev (diagBasisOp f) ψ * stdDev (diagBasisOp g) ψ :=
  abs_covariance_le_stdDev_mul_stdDev hψ (isSymmetric_diagBasisOp f) (isSymmetric_diagBasisOp g)

/-- **Cauchy–Schwarz Variance Bound for Diagonal Ising Observables**: for real functions
$f, g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ and a normalized state
$\psi \in \mathrm{QubitSpace}(n)$,
$\mathrm{Cov}_\psi(H_f, H_g)^2 \le \mathrm{Var}_\psi(H_f)\,\mathrm{Var}_\psi(H_g)$. -/
theorem covariance_sq_diagBasisOp_le_variance_mul_variance (f g : (Fin n → Bool) → ℝ)
    {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    covariance (diagBasisOp f) (diagBasisOp g) ψ ^ 2 ≤
      variance (diagBasisOp f) ψ * variance (diagBasisOp g) ψ :=
  covariance_sq_le_variance_mul_variance hψ (isSymmetric_diagBasisOp f) (isSymmetric_diagBasisOp g)

private lemma norm_of_isSymmetric_of_involutive {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric)
    (hinv : Function.Involutive T) (ψ : H) : ‖T ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← hT (T ψ) ψ, hinv ψ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

private lemma bitFlip_eq_iff (i : Fin n) (y x : Fin n → Bool) :
    bitFlip i y = x ↔ y = bitFlip i x := by
  rw [← bitFlipEquiv_apply, ← Equiv.eq_symm_apply, bitFlipEquiv_symm, bitFlipEquiv_apply]

/-- Every multi-qubit Pauli-$Z_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))

/-- Every multi-qubit Pauli-$Z_i$ operator is an involution: $Z_i \circ Z_i = \mathrm{id}$. -/
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]

/-- Applying `pauliZOp i` twice to any state $\psi \in \mathrm{QubitSpace}(n)$ returns $\psi$. -/
@[simp] lemma pauliZOp_apply_pauliZOp (i : Fin n) (ψ : QubitSpace n) :
    pauliZOp i (pauliZOp i ψ) = ψ := DFunLike.congr_fun (pauliZOp_comp_self i) ψ

/-- Every multi-qubit Pauli-$Z_i$ operator preserves the $\ell^2$ norm: $\|Z_i\psi\| = \|\psi\|$. -/
@[simp] lemma norm_pauliZOp (i : Fin n) (ψ : QubitSpace n) : ‖pauliZOp i ψ‖ = ‖ψ‖ :=
  norm_of_isSymmetric_of_involutive (isSymmetric_pauliZOp i) (pauliZOp_apply_pauliZOp i) ψ

/-- Every multi-qubit Pauli-$Z_i$ operator preserves normalized quantum states. -/
lemma IsNormalizedState.pauliZOp (i : Fin n) {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    IsNormalizedState (pauliZOp i ψ) := by rw [isNormalizedState_iff, norm_pauliZOp, hψ.norm_eq_one]

/-- `pauliZOp i` bundled as a $\mathbb{C}$-linear isometric equivalence on `QubitSpace n`. -/
noncomputable def pauliZLinearIsometryEquiv (i : Fin n) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv := LinearEquiv.ofInvolutive (pauliZOp i) (pauliZOp_apply_pauliZOp i)
  norm_map' := norm_pauliZOp i

/-- Evaluation of `pauliZLinearIsometryEquiv i` agrees with `pauliZOp i`. -/
@[simp, grind =] lemma pauliZLinearIsometryEquiv_apply (i : Fin n) (ψ : QubitSpace n) :
    pauliZLinearIsometryEquiv i ψ = pauliZOp i ψ := rfl

/-- The inverse of `pauliZLinearIsometryEquiv i` is `pauliZLinearIsometryEquiv i` itself. -/
@[simp] lemma pauliZLinearIsometryEquiv_symm (i : Fin n) :
    (pauliZLinearIsometryEquiv i).symm = pauliZLinearIsometryEquiv i := rfl

/-- All multi-qubit Pauli-$Z$ operators pairwise commute: $[Z_i, Z_j] = 0$. -/
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _

/-- Action of `pauliZOp i` on a basis ket: $Z_i|x\rangle = \mathrm{bitSpin}(x_i)|x\rangle$. -/
lemma pauliZOp_ket (i : Fin n) (x : Fin n → Bool) :
    pauliZOp i (ket x) = (bitSpin (x i) : ℂ) • ket x := diagBasisOp_ket (fun y ↦ bitSpin (y i)) x

/-- The expectation value of `pauliZOp i` in $|x\rangle$ equals $\mathrm{bitSpin}(x_i)$. -/
lemma expectationValue_pauliZOp_ket (i : Fin n) (x : Fin n → Bool) :
    expectationValue (pauliZOp i) (ket x) = bitSpin (x i) :=
  expectationValue_diagBasisOp_ket (fun y ↦ bitSpin (y i)) x

/-- The variance of `pauliZOp i` in any computational basis state $|x\rangle$ vanishes. -/
lemma variance_pauliZOp_ket (i : Fin n) (x : Fin n → Bool) : variance (pauliZOp i) (ket x) = 0 :=
  variance_diagBasisOp_ket (fun y ↦ bitSpin (y i)) x

/-- Coordinate bit-flips commute across all sites: $\tau_j(\tau_i(x)) = \tau_i(\tau_j(x))$. -/
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]

/-- Flipping the $i$-th bit of $x$ produces a bitstring distinct from $x$: $\tau_i(x) \ne x$. -/
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi

/-- Every multi-qubit Pauli-$X_i$ operator is an involution: $X_i \circ X_i = \mathrm{id}$. -/
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]

/-- Applying `pauliXOp i` twice to any state $\psi \in \mathrm{QubitSpace}(n)$ returns $\psi$. -/
@[simp] lemma pauliXOp_apply_pauliXOp (i : Fin n) (ψ : QubitSpace n) :
    pauliXOp i (pauliXOp i ψ) = ψ := DFunLike.congr_fun (pauliXOp_comp_self i) ψ

/-- Every multi-qubit Pauli-$X_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp

/-- Every multi-qubit Pauli-$X_i$ operator preserves the $\ell^2$ norm: $\|X_i\psi\| = \|\psi\|$. -/
@[simp] lemma norm_pauliXOp (i : Fin n) (ψ : QubitSpace n) : ‖pauliXOp i ψ‖ = ‖ψ‖ :=
  norm_of_isSymmetric_of_involutive (isSymmetric_pauliXOp i) (pauliXOp_apply_pauliXOp i) ψ

/-- Every multi-qubit Pauli-$X_i$ operator preserves normalized quantum states. -/
lemma IsNormalizedState.pauliXOp (i : Fin n) {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    IsNormalizedState (pauliXOp i ψ) := by rw [isNormalizedState_iff, norm_pauliXOp, hψ.norm_eq_one]

/-- `pauliXOp i` bundled as a $\mathbb{C}$-linear isometric equivalence on `QubitSpace n`. -/
noncomputable def pauliXLinearIsometryEquiv (i : Fin n) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv := LinearEquiv.ofInvolutive (pauliXOp i) (pauliXOp_apply_pauliXOp i)
  norm_map' := norm_pauliXOp i

/-- Evaluation of `pauliXLinearIsometryEquiv i` agrees with `pauliXOp i`. -/
@[simp, grind =] lemma pauliXLinearIsometryEquiv_apply (i : Fin n) (ψ : QubitSpace n) :
    pauliXLinearIsometryEquiv i ψ = pauliXOp i ψ := rfl

/-- The inverse of `pauliXLinearIsometryEquiv i` is `pauliXLinearIsometryEquiv i` itself. -/
@[simp] lemma pauliXLinearIsometryEquiv_symm (i : Fin n) :
    (pauliXLinearIsometryEquiv i).symm = pauliXLinearIsometryEquiv i := rfl

/-- Action of `pauliXOp i` on a computational basis state: $X_i|x\rangle = |\tau_i(x)\rangle$. -/
lemma pauliXOp_ket (i : Fin n) (x : Fin n → Bool) : pauliXOp i (ket x) = ket (bitFlip i x) := by
  ext y; simp [pauliXOp_apply, ket_apply, bitFlip_eq_iff]

/-- All multi-qubit Pauli-$X$ operators pairwise commute: $[X_i, X_j] = 0$. -/
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]

/-- Every multi-qubit Pauli-$Y_i$ operator is an involution: $Y_i \circ Y_i = \mathrm{id}$. -/
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]

/-- Applying `pauliYOp i` twice to any state $\psi \in \mathrm{QubitSpace}(n)$ returns $\psi$. -/
@[simp] lemma pauliYOp_apply_pauliYOp (i : Fin n) (ψ : QubitSpace n) :
    pauliYOp i (pauliYOp i ψ) = ψ := DFunLike.congr_fun (pauliYOp_comp_self i) ψ

/-- Every multi-qubit Pauli-$Y_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring

/-- Every multi-qubit Pauli-$Y_i$ operator preserves the $\ell^2$ norm: $\|Y_i\psi\| = \|\psi\|$. -/
@[simp] lemma norm_pauliYOp (i : Fin n) (ψ : QubitSpace n) : ‖pauliYOp i ψ‖ = ‖ψ‖ :=
  norm_of_isSymmetric_of_involutive (isSymmetric_pauliYOp i) (pauliYOp_apply_pauliYOp i) ψ

/-- Every multi-qubit Pauli-$Y_i$ operator preserves normalized quantum states. -/
lemma IsNormalizedState.pauliYOp (i : Fin n) {ψ : QubitSpace n} (hψ : IsNormalizedState ψ) :
    IsNormalizedState (pauliYOp i ψ) := by rw [isNormalizedState_iff, norm_pauliYOp, hψ.norm_eq_one]

/-- `pauliYOp i` bundled as a $\mathbb{C}$-linear isometric equivalence on `QubitSpace n`. -/
noncomputable def pauliYLinearIsometryEquiv (i : Fin n) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv := LinearEquiv.ofInvolutive (pauliYOp i) (pauliYOp_apply_pauliYOp i)
  norm_map' := norm_pauliYOp i

/-- Evaluation of `pauliYLinearIsometryEquiv i` agrees with `pauliYOp i`. -/
@[simp, grind =] lemma pauliYLinearIsometryEquiv_apply (i : Fin n) (ψ : QubitSpace n) :
    pauliYLinearIsometryEquiv i ψ = pauliYOp i ψ := rfl

/-- The inverse of `pauliYLinearIsometryEquiv i` is `pauliYLinearIsometryEquiv i` itself. -/
@[simp] lemma pauliYLinearIsometryEquiv_symm (i : Fin n) :
    (pauliYLinearIsometryEquiv i).symm = pauliYLinearIsometryEquiv i := rfl

/-- Action of `pauliYOp i` on a computational basis ket $|x\rangle$. -/
lemma pauliYOp_ket (i : Fin n) (x : Fin n → Bool) :
    pauliYOp i (ket x) = (Complex.I * (bitSpin (x i) : ℂ)) • ket (bitFlip i x) := by
  ext y; by_cases hy : y = bitFlip i x <;> simp [pauliYOp_apply, ket_apply, bitFlip_eq_iff, hy]

/-- All multi-qubit Pauli-$Y$ operators pairwise commute: $[Y_i, Y_j] = 0$. -/
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring

/-- Same-site Pauli composition law: $Z_i \circ X_i = i Y_i$. -/
lemma pauliZOp_comp_pauliXOp_same (i : Fin n) :
    pauliZOp i ∘ₗ pauliXOp i = Complex.I • pauliYOp i := by
  ext ψ x; cases h : x i <;> simp [h, ← mul_assoc]

/-- Same-site Pauli composition law: $X_i \circ Y_i = i Z_i$. -/
lemma pauliXOp_comp_pauliYOp_same (i : Fin n) :
    pauliXOp i ∘ₗ pauliYOp i = Complex.I • pauliZOp i := by ext ψ x; cases h : x i <;> simp [h]

/-- Same-site Pauli composition law: $Y_i \circ Z_i = i X_i$. -/
lemma pauliYOp_comp_pauliZOp_same (i : Fin n) :
    pauliYOp i ∘ₗ pauliZOp i = Complex.I • pauliXOp i := by ext ψ x; cases h : x i <;> simp [h]

/-- On the same qubit site $i$, $X_i$ and $Z_i$ anticommute: $\{X_i, Z_i\} = 0$. -/
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]

/-- Symmetric form of same-site Pauli anticommutation: $\{Z_i, X_i\} = 0$. -/
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]

/-- On the same qubit site $i$, $X_i$ and $Y_i$ anticommute: $\{X_i, Y_i\} = 0$. -/
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]

/-- On the same qubit site $i$, $Y_i$ and $Z_i$ anticommute: $\{Y_i, Z_i\} = 0$. -/
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]

private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]

/-- On the same qubit site $i$, the commutator of $X_i$ and $Z_i$ equals $2(X_i \circ Z_i)$. -/
lemma commutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    commutatorOp (pauliXOp i) (pauliZOp i) = (2 : ℂ) • (pauliXOp i ∘ₗ pauliZOp i) := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliXOp_pauliZOp_same i),
    sub_neg_eq_add, two_smul]

/-- Same-site Pauli Lie commutation relation $[Z_i, X_i] = 2i Y_i$. -/
lemma commutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    commutatorOp (pauliZOp i) (pauliXOp i) = ((2 : ℂ) * Complex.I) • pauliYOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliZOp_pauliXOp_same i)
    (pauliZOp_comp_pauliXOp_same i)

/-- Same-site Pauli Lie commutation relation $[X_i, Y_i] = 2i Z_i$. -/
lemma commutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    commutatorOp (pauliXOp i) (pauliYOp i) = ((2 : ℂ) * Complex.I) • pauliZOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliXOp_pauliYOp_same i)
    (pauliXOp_comp_pauliYOp_same i)

/-- Same-site Pauli Lie commutation relation $[Y_i, Z_i] = 2i X_i$. -/
lemma commutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    commutatorOp (pauliYOp i) (pauliZOp i) = ((2 : ℂ) * Complex.I) • pauliXOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliYOp_pauliZOp_same i)
    (pauliYOp_comp_pauliZOp_same i)

/-- On distinct qubit sites $i \ne j$, $X_i$ and $Z_j$ commute: $[X_i, Z_j] = 0$. -/
lemma commutatorOp_pauliXOp_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliXOp i) (pauliZOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]

/-- On distinct qubit sites $i \ne j$, $Z_i$ and $X_j$ commute: $[Z_i, X_j] = 0$. -/
lemma commutatorOp_pauliZOp_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliZOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_ne x hij]

/-- On distinct qubit sites $i \ne j$, $X_i$ and $Y_j$ commute: $[X_i, Y_j] = 0$. -/
lemma commutatorOp_pauliXOp_pauliYOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliXOp i) (pauliYOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm,
    bitFlip_comm j i x]

/-- On distinct qubit sites $i \ne j$, $Y_i$ and $Z_j$ commute: $[Y_i, Z_j] = 0$. -/
lemma commutatorOp_pauliYOp_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliYOp i) (pauliZOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]; ring

/-- Every basis ket $|x\rangle$ is orthogonal to its bit-flipped image $X_i|x\rangle$. -/
@[simp] lemma inner_ket_pauliXOp_ket (i : Fin n) (x : Fin n → Bool) :
    ⟪ket x, pauliXOp i (ket x)⟫_ℂ = 0 := by
  rw [pauliXOp_ket, inner_ket_of_ne (bitFlip_ne_self i x).symm]

/-- The complex expectation value of `pauliXOp i` in any basis state $|x\rangle$ vanishes. -/
lemma complexExpectation_pauliXOp_ket (i : Fin n) (x : Fin n → Bool) :
    complexExpectation (pauliXOp i) (ket x) = 0 := by
  rw [complexExpectation_apply, inner_ket_pauliXOp_ket]

/-- The real expectation value of `pauliXOp i` in any basis state $|x\rangle$ vanishes. -/
lemma expectationValue_pauliXOp_ket (i : Fin n) (x : Fin n → Bool) :
    expectationValue (pauliXOp i) (ket x) = 0 := by
  rw [expectationValue_eq_re_complexExpectation, complexExpectation_pauliXOp_ket, Complex.zero_re]

/-- The deviation vector of `pauliXOp i` in $|x\rangle$ is $|\tau_i(x)\rangle$. -/
lemma deviationOp_pauliXOp_ket (i : Fin n) (x : Fin n → Bool) :
    deviationOp (pauliXOp i) (ket x) (ket x) = ket (bitFlip i x) := by
  rw [deviationOp_apply, pauliXOp_ket, expectationValue_pauliXOp_ket]; simp

/-- The variance of `pauliXOp i` in any basis state $|x\rangle$ equals $1$. -/
lemma variance_pauliXOp_ket (i : Fin n) (x : Fin n → Bool) : variance (pauliXOp i) (ket x) = 1 := by
  rw [variance_apply, deviationOp_pauliXOp_ket, norm_ket, one_pow]

/-- The standard deviation of `pauliXOp i` in any basis state $|x\rangle$ equals $1$. -/
lemma stdDev_pauliXOp_ket (i : Fin n) (x : Fin n → Bool) : stdDev (pauliXOp i) (ket x) = 1 := by
  rw [stdDev_apply, deviationOp_pauliXOp_ket, norm_ket]

/-- Every basis ket $|x\rangle$ is orthogonal to $Y_i|x\rangle$. -/
@[simp] lemma inner_ket_pauliYOp_ket (i : Fin n) (x : Fin n → Bool) :
    ⟪ket x, pauliYOp i (ket x)⟫_ℂ = 0 := by
  rw [pauliYOp_ket, inner_smul_right, inner_ket_of_ne (bitFlip_ne_self i x).symm, mul_zero]

/-- The complex expectation value of `pauliYOp i` in any basis state $|x\rangle$ vanishes. -/
lemma complexExpectation_pauliYOp_ket (i : Fin n) (x : Fin n → Bool) :
    complexExpectation (pauliYOp i) (ket x) = 0 := by
  rw [complexExpectation_apply, inner_ket_pauliYOp_ket]

/-- The real expectation value of `pauliYOp i` in any basis state $|x\rangle$ vanishes. -/
lemma expectationValue_pauliYOp_ket (i : Fin n) (x : Fin n → Bool) :
    expectationValue (pauliYOp i) (ket x) = 0 := by
  rw [expectationValue_eq_re_complexExpectation, complexExpectation_pauliYOp_ket, Complex.zero_re]

/-- The variance of `pauliYOp i` in any basis state $|x\rangle$ equals $1$. -/
lemma variance_pauliYOp_ket (i : Fin n) (x : Fin n → Bool) : variance (pauliYOp i) (ket x) = 1 := by
  rw [(isNormalizedState_ket x).variance_eq_expectationValue_comp_self_sub_sq
    (isSymmetric_pauliYOp i), pauliYOp_comp_self, (isNormalizedState_ket x).expectationValue_id,
    expectationValue_pauliYOp_ket]; norm_num

/-- The standard deviation of `pauliYOp i` in any basis state $|x\rangle$ equals $1$. -/
lemma stdDev_pauliYOp_ket (i : Fin n) (x : Fin n → Bool) : stdDev (pauliYOp i) (ket x) = 1 := by
  rw [← sqrt_variance, variance_pauliYOp_ket, Real.sqrt_one]

private lemma norm_inner_eq_two_mul_abs_expectationValue {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B C : H →ₗ[ℂ] H}
    (hcomm : commutatorOp A B = ((2 : ℂ) * Complex.I) • C) (hC : C.IsSymmetric) (ψ : H) :
    ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ = 2 * |expectationValue C ψ| := by
  rw [hcomm, LinearMap.smul_apply, inner_smul_right, ← coe_expectationValue_of_isSymmetric hC ψ]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma commutatorOp_pauliZOp_pauliXOp_norm_sq_eq (i : Fin n) (ψ : QubitSpace n) :
    ‖⟪ψ, commutatorOp (pauliZOp i) (pauliXOp i) ψ⟫_ℂ‖ ^ 2 =
      4 * expectationValue (pauliYOp i) ψ ^ 2 := by
  rw [norm_inner_eq_two_mul_abs_expectationValue (commutatorOp_pauliZOp_pauliXOp_same i)
    (isSymmetric_pauliYOp i) ψ, mul_pow, sq_abs]; ring

private lemma heisenberg_stdDev_of_two_mul_I_smul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B C : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hC : C.IsSymmetric) (hcomm : commutatorOp A B = ((2 : ℂ) * Complex.I) • C) (ψ : H) :
    |expectationValue C ψ| ≤ stdDev A ψ * stdDev B ψ := by
  linarith [heisenberg_stdDev_uncertainty (ψ := ψ) hA hB,
    norm_inner_eq_two_mul_abs_expectationValue hcomm hC ψ]

/-- **Multi-Qubit Robertson–Schrödinger Uncertainty Relation for Pauli-$Z_i$ and Pauli-$X_i$**:
for any site $i \in \mathrm{Fin}\,n$ and normalized state $\psi \in \mathrm{QubitSpace}(n)$,
$\mathrm{Cov}_\psi(Z_i, X_i)^2 + \langle Y_i \rangle_\psi^2 \le
\mathrm{Var}_\psi(Z_i)\,\mathrm{Var}_\psi(X_i)$. -/
theorem robertson_schrodinger_uncertainty_pauliZOp_pauliXOp (i : Fin n) {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    covariance (pauliZOp i) (pauliXOp i) ψ ^ 2 + expectationValue (pauliYOp i) ψ ^ 2 ≤
      variance (pauliZOp i) ψ * variance (pauliXOp i) ψ := by
  linarith [robertson_schrodinger_uncertainty hψ (isSymmetric_pauliZOp i) (isSymmetric_pauliXOp i),
    commutatorOp_pauliZOp_pauliXOp_norm_sq_eq i ψ]

/-- **Multi-Qubit Heisenberg Variance Uncertainty Relation for Pauli-$Z_i$ and Pauli-$X_i$**:
for any site $i \in \mathrm{Fin}\,n$ and vector $\psi \in \mathrm{QubitSpace}(n)$,
$\langle Y_i \rangle_\psi^2 \le \mathrm{Var}_\psi(Z_i)\,\mathrm{Var}_\psi(X_i)$. -/
theorem heisenberg_variance_uncertainty_pauliZOp_pauliXOp (i : Fin n) (ψ : QubitSpace n) :
    expectationValue (pauliYOp i) ψ ^ 2 ≤ variance (pauliZOp i) ψ * variance (pauliXOp i) ψ := by
  linarith [heisenberg_variance_uncertainty (ψ := ψ) (isSymmetric_pauliZOp i)
    (isSymmetric_pauliXOp i), commutatorOp_pauliZOp_pauliXOp_norm_sq_eq i ψ]

/-- **Multi-Qubit Heisenberg Standard-Deviation Uncertainty Relation for $Z_i$ and $X_i$**:
for any site $i \in \mathrm{Fin}\,n$ and vector $\psi \in \mathrm{QubitSpace}(n)$,
$|\langle Y_i \rangle_\psi| \le \sigma_\psi(Z_i)\,\sigma_\psi(X_i)$. -/
theorem heisenberg_stdDev_uncertainty_pauliZOp_pauliXOp (i : Fin n) (ψ : QubitSpace n) :
    |expectationValue (pauliYOp i) ψ| ≤ stdDev (pauliZOp i) ψ * stdDev (pauliXOp i) ψ :=
  heisenberg_stdDev_of_two_mul_I_smul (isSymmetric_pauliZOp i) (isSymmetric_pauliXOp i)
    (isSymmetric_pauliYOp i) (commutatorOp_pauliZOp_pauliXOp_same i) ψ

/-- **Multi-Qubit Heisenberg Standard-Deviation Uncertainty Relation for $X_i$ and $Y_i$**:
for any site $i \in \mathrm{Fin}\,n$ and vector $\psi \in \mathrm{QubitSpace}(n)$,
$|\langle Z_i \rangle_\psi| \le \sigma_\psi(X_i)\,\sigma_\psi(Y_i)$. -/
theorem heisenberg_stdDev_uncertainty_pauliXOp_pauliYOp (i : Fin n) (ψ : QubitSpace n) :
    |expectationValue (pauliZOp i) ψ| ≤ stdDev (pauliXOp i) ψ * stdDev (pauliYOp i) ψ :=
  heisenberg_stdDev_of_two_mul_I_smul (isSymmetric_pauliXOp i) (isSymmetric_pauliYOp i)
    (isSymmetric_pauliZOp i) (commutatorOp_pauliXOp_pauliYOp_same i) ψ

/-- **Multi-Qubit Heisenberg Standard-Deviation Uncertainty Relation for $Y_i$ and $Z_i$**:
for any site $i \in \mathrm{Fin}\,n$ and vector $\psi \in \mathrm{QubitSpace}(n)$,
$|\langle X_i \rangle_\psi| \le \sigma_\psi(Y_i)\,\sigma_\psi(Z_i)$. -/
theorem heisenberg_stdDev_uncertainty_pauliYOp_pauliZOp (i : Fin n) (ψ : QubitSpace n) :
    |expectationValue (pauliXOp i) ψ| ≤ stdDev (pauliYOp i) ψ * stdDev (pauliZOp i) ψ :=
  heisenberg_stdDev_of_two_mul_I_smul (isSymmetric_pauliYOp i) (isSymmetric_pauliZOp i)
    (isSymmetric_pauliXOp i) (commutatorOp_pauliYOp_pauliZOp_same i) ψ

/-- Sharp saturation witness on `QubitSpace 2`: in $|00\rangle$, $|\langle Z_0 \rangle| = 1$. -/
theorem abs_expectationValue_pauliZOp_ket_zero_eq_one :
    |expectationValue (pauliZOp (0 : Fin 2)) (ket (fun _ : Fin 2 ↦ false))| = 1 := by
  rw [expectationValue_pauliZOp_ket]; simp

/-- Sharp saturation witness on `QubitSpace 2`: in $|00\rangle$, $\sigma(X_0)\sigma(Y_0) = 1$. -/
theorem stdDev_pauliXOp_mul_stdDev_pauliYOp_ket_zero_eq_one :
    stdDev (pauliXOp (0 : Fin 2)) (ket (fun _ : Fin 2 ↦ false)) *
      stdDev (pauliYOp (0 : Fin 2)) (ket (fun _ : Fin 2 ↦ false)) = 1 := by
  rw [stdDev_pauliXOp_ket, stdDev_pauliYOp_ket, mul_one]

end QuantumInformation
