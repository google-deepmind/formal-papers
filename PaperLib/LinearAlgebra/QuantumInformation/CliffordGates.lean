module

public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Multi-Qubit Clifford Gates, Unitary Conjugation Calculus, and Projector Algebra

This module extends the multi-qubit Pauli operator framework on `QubitSpace n` with the standard
Clifford generating gates — single-qubit Hadamard (`hadamardOp'`), two-qubit controlled-$Z$
(`czOp'`), and two-qubit controlled-$X$ / CNOT (`cxOp`) — together with the
computational-$|0\rangle$ projection $\frac{1}{2}(I + Z_i)$ (`pauliZPlusProjector`), unitary
operator embeddings via `LinearMap.adjoint`, and exact Clifford conjugation identities under
`Unitary.conjStarAlgAut`.

## Main declarations

- `QuantumInformation.linearIsometryEquivToUnitary`: canonical embedding of any linear isometric
  equivalence on a finite-dimensional complex Hilbert space into `unitary (H →ₗ[ℂ] H)`.
- `QuantumInformation.pauliXUnitary`, `QuantumInformation.pauliZUnitary`,
  `QuantumInformation.pauliYUnitary`: sitewise Pauli unitaries on `QubitSpace n`.
- `QuantumInformation.pauliZPlusProjector`: binary $|0\rangle$-projection
  $\frac{1}{2}(1 + Z_i)$ and its `*`-projection and eigenvalue-absorption calculus.
- `QuantumInformation.hadamardOp'`, `QuantumInformation.hadamardLinearIsometryEquiv`,
  `QuantumInformation.hadamardUnitary`, `QuantumInformation.singleQubitSpaceEquiv_hadamardOp`:
  sitewise Hadamard gate on `QubitSpace n`, matrix bridge to `hadamardMat`, and $H_i$ conjugation
  sending $X_i \leftrightarrow Z_i$ and $Y_i \mapsto -Y_i$.
- `QuantumInformation.czOp'`, `QuantumInformation.czLinearIsometryEquiv'`,
  `QuantumInformation.czUnitary`: symmetric controlled-$Z$ gate on `QubitSpace n` and its Clifford
  conjugation action sending $X_i \mapsto X_i Z_j$ ($i \ne j$).
- `QuantumInformation.cxOp`, `QuantumInformation.cxLinearIsometryEquiv`,
  `QuantumInformation.cxUnitary`, `QuantumInformation.cxOp_eq_hadamardOp_comp_czOp`:
  controlled-$X$ (CNOT) gate on `QubitSpace n`, Hadamard–$CZ$ decomposition
  $\mathrm{CX}_{c,t} = H_t\,\mathrm{CZ}_{c,t}\,H_t$ ($c \ne t$), and its Clifford action sending
  $Z_t \mapsto Z_c Z_t$ and $X_c \mapsto X_c X_t$.
-/

public section

open scoped InnerProductSpace

namespace QuantumInformation

section UnitaryEmbeddings

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Canonical embedding of a linear isometric equivalence `e : H ≃ₗᵢ[ℂ] H` on a
finite-dimensional complex inner product space into `unitary (H →ₗ[ℂ] H)`. -/
noncomputable def linearIsometryEquivToUnitary (e : H ≃ₗᵢ[ℂ] H) : unitary (H →ₗ[ℂ] H) where
  val := e.toLinearEquiv.toLinearMap
  property := by
    rw [Unitary.mem_iff]
    change e.toLinearEquiv.toLinearMap.adjoint ∘ₗ e.toLinearEquiv.toLinearMap = LinearMap.id ∧
      e.toLinearEquiv.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap.adjoint = LinearMap.id
    rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm e]
    refine ⟨?_, ?_⟩ <;> ext x <;> simp

/-- Underlying linear operator of `linearIsometryEquivToUnitary e`. -/
@[simp, grind =]
lemma coe_linearIsometryEquivToUnitary (e : H ≃ₗᵢ[ℂ] H) :
    ((linearIsometryEquivToUnitary e : unitary (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H) =
      e.toLinearEquiv.toLinearMap := by
  rfl

/-- Adjoint (star) of `linearIsometryEquivToUnitary e` is `linearIsometryEquivToUnitary e.symm`. -/
@[simp]
lemma star_linearIsometryEquivToUnitary (e : H ≃ₗᵢ[ℂ] H) :
    star (linearIsometryEquivToUnitary e) = linearIsometryEquivToUnitary e.symm := by
  ext1
  change (linearIsometryEquivToUnitary e).val.adjoint = (linearIsometryEquivToUnitary e.symm).val
  rw [coe_linearIsometryEquivToUnitary, coe_linearIsometryEquivToUnitary]
  exact LinearIsometryEquiv.adjoint_toLinearMap_eq_symm e

private lemma conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp
    (e : H ≃ₗᵢ[ℂ] H) (hsymm : e.symm = e) (A : H →ₗ[ℂ] H) :
    Unitary.conjStarAlgAut ℂ (H →ₗ[ℂ] H) (linearIsometryEquivToUnitary e) A =
      e.toLinearEquiv.toLinearMap ∘ₗ A ∘ₗ e.toLinearEquiv.toLinearMap := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_linearIsometryEquivToUnitary,
    hsymm, coe_linearIsometryEquivToUnitary]
  rfl

end UnitaryEmbeddings

section PauliUnitariesAndProjector

variable {n : ℕ}

/-- Multi-qubit Pauli-$X_i$ operator packaged in `unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)`. -/
noncomputable def pauliXUnitary (i : Fin n) : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  linearIsometryEquivToUnitary (pauliXLinearIsometryEquiv i)

/-- Multi-qubit Pauli-$Z_i$ operator packaged in `unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)`. -/
noncomputable def pauliZUnitary (i : Fin n) : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  linearIsometryEquivToUnitary (pauliZLinearIsometryEquiv i)

/-- Multi-qubit Pauli-$Y_i$ operator packaged in `unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)`. -/
noncomputable def pauliYUnitary (i : Fin n) : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  linearIsometryEquivToUnitary (pauliYLinearIsometryEquiv i)

@[simp, grind =]
lemma coe_pauliXUnitary (i : Fin n) :
    ((pauliXUnitary i : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
      QubitSpace n →ₗ[ℂ] QubitSpace n) = pauliXOp i := by
  rfl

@[simp, grind =]
lemma coe_pauliZUnitary (i : Fin n) :
    ((pauliZUnitary i : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
      QubitSpace n →ₗ[ℂ] QubitSpace n) = pauliZOp i := by
  rfl

@[simp, grind =]
lemma coe_pauliYUnitary (i : Fin n) :
    ((pauliYUnitary i : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
      QubitSpace n →ₗ[ℂ] QubitSpace n) = pauliYOp i := by
  rfl

@[simp]
lemma star_pauliXUnitary (i : Fin n) : star (pauliXUnitary i) = pauliXUnitary i := by
  rw [pauliXUnitary, star_linearIsometryEquivToUnitary, pauliXLinearIsometryEquiv_symm]

@[simp]
lemma star_pauliZUnitary (i : Fin n) : star (pauliZUnitary i) = pauliZUnitary i := by
  rw [pauliZUnitary, star_linearIsometryEquivToUnitary, pauliZLinearIsometryEquiv_symm]

@[simp]
lemma star_pauliYUnitary (i : Fin n) : star (pauliYUnitary i) = pauliYUnitary i := by
  rw [pauliYUnitary, star_linearIsometryEquivToUnitary, pauliYLinearIsometryEquiv_symm]

/-- Orthogonal projector $\frac{1}{2}(1 + Z_i)$ onto the computational $|0\rangle$-subspace at
qubit site $i \in \mathrm{Fin}\,n$ on `QubitSpace n`. -/
def pauliZPlusProjector (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ if x i then (0 : ℝ) else 1)

/-- Definitional expansion of `pauliZPlusProjector`. -/
lemma pauliZPlusProjector_def (i : Fin n) :
    pauliZPlusProjector i = diagBasisOp (fun x ↦ if x i then (0 : ℝ) else 1) := by
  rfl

/-- Coordinate evaluation of `pauliZPlusProjector i`. -/
@[simp, grind =]
lemma pauliZPlusProjector_apply (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZPlusProjector i ψ).ofLp x = if x i then 0 else ψ.ofLp x := by
  rw [pauliZPlusProjector_def, diagBasisOp_apply]
  cases h : x i <;> simp

/-- Spectral expression $\frac{1}{2}(1 + Z_i) = \mathrm{pauliZPlusProjector}(i)$. -/
theorem pauliZPlusProjector_eq_half_one_add (i : Fin n) :
    pauliZPlusProjector i = (1 / 2 : ℂ) • (1 + pauliZOp i) := by
  ext ψ x
  simp only [pauliZPlusProjector_apply, LinearMap.smul_apply, LinearMap.add_apply,
    PiLp.smul_apply, PiLp.add_apply, pauliZOp_apply, smul_eq_mul]
  change (if x i then 0 else ψ.ofLp x) = (1 / 2 : ℂ) * (ψ.ofLp x + bitSpin (x i) * ψ.ofLp x)
  cases h : x i <;> simp; ring

/-- Every `pauliZPlusProjector i` is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliZPlusProjector (i : Fin n) : (pauliZPlusProjector i).IsSymmetric :=
  isSymmetric_diagBasisOp _

/-- Every `pauliZPlusProjector i` is idempotent. -/
@[simp]
lemma pauliZPlusProjector_comp_self (i : Fin n) :
    pauliZPlusProjector i ∘ₗ pauliZPlusProjector i = pauliZPlusProjector i := by
  ext ψ x
  cases h : x i <;> simp [h]

/-- Every `pauliZPlusProjector i` is a self-adjoint `*`-projection on `QubitSpace n`. -/
theorem isStarProjection_pauliZPlusProjector (i : Fin n) :
    IsStarProjection (pauliZPlusProjector i) := by
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection, LinearMap.isSymmetricProjection_iff]
  exact ⟨pauliZPlusProjector_comp_self i, isSymmetric_pauliZPlusProjector i⟩

/-- Eigenvalue absorption: $Z_i \circ P_{+,i} = P_{+,i}$. -/
@[simp]
lemma pauliZOp_comp_pauliZPlusProjector (i : Fin n) :
    pauliZOp i ∘ₗ pauliZPlusProjector i = pauliZPlusProjector i := by
  ext ψ x
  cases h : x i <;> simp [h]

/-- Eigenvalue absorption: $P_{+,i} \circ Z_i = P_{+,i}$. -/
@[simp]
lemma pauliZPlusProjector_comp_pauliZOp (i : Fin n) :
    pauliZPlusProjector i ∘ₗ pauliZOp i = pauliZPlusProjector i := by
  ext ψ x
  cases h : x i <;> simp [h]

/-- Action of `pauliZPlusProjector i` on a computational basis ket $|x\rangle$. -/
lemma pauliZPlusProjector_ket (i : Fin n) (x : Fin n → Bool) :
    pauliZPlusProjector i (ket x) = if x i then 0 else ket x := by
  cases h : x i <;> ext y <;> simp <;> by_cases hy : y = x <;> simp [hy, h]

/-- Orthogonal projectors $P_{+,i}$ and $P_{+,j}$ commute for all $i, j \in \mathrm{Fin}\,n$. -/
lemma pauliZPlusProjector_comm (i j : Fin n) :
    pauliZPlusProjector i ∘ₗ pauliZPlusProjector j =
      pauliZPlusProjector j ∘ₗ pauliZPlusProjector i := by
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, pauliZPlusProjector_apply]
  cases hi : x i <;> cases hj : x j <;> simp

end PauliUnitariesAndProjector

section HadamardGate

variable {n : ℕ}

private lemma inv_sqrt_two_sq_complex :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
    one_div]

/-- Single-qubit Hadamard linear operator $H_i$ acting on site $i \in \mathrm{Fin}\,n$ of
`QubitSpace n`. -/
noncomputable def hadamardOp' (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (ψ.ofLp (Function.update x i false) +
        (bitSpin (x i) : ℂ) * ψ.ofLp (Function.update x i true)))
  map_add' ψ φ := by
    ext x
    simp only [PiLp.add_apply, mul_add]
    ring
  map_smul' c ψ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional expansion of `hadamardOp' i`. -/
private lemma hadamardOp_def (i : Fin n) (ψ : QubitSpace n) :
    hadamardOp' i ψ = WithLp.toLp 2 (fun x ↦
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (ψ.ofLp (Function.update x i false) +
          (bitSpin (x i) : ℂ) * ψ.ofLp (Function.update x i true))) := by
  rfl

/-- Coordinate evaluation of `hadamardOp' i`. -/
@[simp, grind =]
lemma hadamardOp_apply' (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (hadamardOp' i ψ).ofLp x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (ψ.ofLp (Function.update x i false) +
          (bitSpin (x i) : ℂ) * ψ.ofLp (Function.update x i true)) := by
  rfl

private lemma update_bitFlip_false (i : Fin n) (x : Fin n → Bool) :
    Function.update (bitFlip i x) i false = Function.update x i false := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, bitFlip_ne x hj]

private lemma update_bitFlip_true (i : Fin n) (x : Fin n → Bool) :
    Function.update (bitFlip i x) i true = Function.update x i true := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, bitFlip_ne x hj]

private lemma update_false_of_false {i : Fin n} {x : Fin n → Bool} (hx : x i = false) :
    Function.update x i false = x := by
  rw [← hx, Function.update_eq_self]

private lemma update_true_of_true {i : Fin n} {x : Fin n → Bool} (hx : x i = true) :
    Function.update x i true = x := by
  rw [← hx, Function.update_eq_self]

private lemma update_true_of_false {i : Fin n} {x : Fin n → Bool} (hx : x i = false) :
    Function.update x i true = bitFlip i x := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hx]
  · simp [Function.update_of_ne hj, bitFlip_ne x hj]

private lemma update_false_of_true {i : Fin n} {x : Fin n → Bool} (hx : x i = true) :
    Function.update x i false = bitFlip i x := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hx]
  · simp [Function.update_of_ne hj, bitFlip_ne x hj]

/-- Every sitewise Hadamard operator `hadamardOp' i` is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_hadamardOp (i : Fin n) : (hadamardOp' i).IsSymmetric := by
  classical
  intro ψ φ
  simp only [PiLp.inner_apply, RCLike.inner_apply, hadamardOp_apply', map_mul, map_add,
    map_inv₀, Complex.conj_ofReal]
  simp_rw [mul_comm (φ.ofLp _)]
  have hterm (x : Fin n → Bool) :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (starRingEnd ℂ (ψ.ofLp (Function.update x i false)) +
            (bitSpin (x i) : ℂ) * starRingEnd ℂ (ψ.ofLp (Function.update x i true))) *
          φ.ofLp x +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (starRingEnd ℂ (ψ.ofLp (Function.update (bitFlip i x) i false)) +
            (bitSpin (bitFlip i x i) : ℂ) *
              starRingEnd ℂ (ψ.ofLp (Function.update (bitFlip i x) i true))) *
          φ.ofLp (bitFlip i x) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (φ.ofLp (Function.update x i false) +
            (bitSpin (x i) : ℂ) * φ.ofLp (Function.update x i true)) *
          starRingEnd ℂ (ψ.ofLp x) +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (φ.ofLp (Function.update (bitFlip i x) i false) +
            (bitSpin (bitFlip i x i) : ℂ) *
              φ.ofLp (Function.update (bitFlip i x) i true)) *
          starRingEnd ℂ (ψ.ofLp (bitFlip i x)) := by
    rw [update_bitFlip_false, update_bitFlip_true]
    cases hx : x i
    · rw [update_false_of_false hx, update_true_of_false hx]
      simp [hx]
      ring
    · rw [update_true_of_true hx, update_false_of_true hx]
      simp [hx]
      ring
  have h1 := Fintype.sum_equiv (bitFlipEquiv i)
    (fun x ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (starRingEnd ℂ (ψ.ofLp (Function.update x i false)) +
        (bitSpin (x i) : ℂ) * starRingEnd ℂ (ψ.ofLp (Function.update x i true))) *
      φ.ofLp x)
    (fun x ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (starRingEnd ℂ (ψ.ofLp (Function.update (bitFlip i x) i false)) +
        (bitSpin (bitFlip i x i) : ℂ) *
          starRingEnd ℂ (ψ.ofLp (Function.update (bitFlip i x) i true))) *
      φ.ofLp (bitFlip i x))
    (fun x ↦ by simp [bitFlipEquiv_apply])
  have h2 := Fintype.sum_equiv (bitFlipEquiv i)
    (fun x ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (φ.ofLp (Function.update x i false) +
        (bitSpin (x i) : ℂ) * φ.ofLp (Function.update x i true)) *
      starRingEnd ℂ (ψ.ofLp x))
    (fun x ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (φ.ofLp (Function.update (bitFlip i x) i false) +
        (bitSpin (bitFlip i x i) : ℂ) *
          φ.ofLp (Function.update (bitFlip i x) i true)) *
      starRingEnd ℂ (ψ.ofLp (bitFlip i x)))
    (fun x ↦ by simp [bitFlipEquiv_apply])
  have hsum :
      2 * ∑ x : Fin n → Bool,
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (starRingEnd ℂ (ψ.ofLp (Function.update x i false)) +
              (bitSpin (x i) : ℂ) * starRingEnd ℂ (ψ.ofLp (Function.update x i true))) *
            φ.ofLp x =
        2 * ∑ x : Fin n → Bool,
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (φ.ofLp (Function.update x i false) +
              (bitSpin (x i) : ℂ) * φ.ofLp (Function.update x i true)) *
            starRingEnd ℂ (ψ.ofLp x) := by
    rw [two_mul, two_mul]
    conv_lhs => rhs; rw [h1]
    conv_rhs => rhs; rw [h2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ hterm x
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hsum

/-- Every `hadamardOp' i` is an involution: $H_i \circ H_i = \mathrm{id}$. -/
@[simp]
lemma hadamardOp_comp_self' (i : Fin n) : hadamardOp' i ∘ₗ hadamardOp' i = LinearMap.id := by
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, hadamardOp_apply',
    Function.update_self, Function.update_idem, bitSpin_false, Complex.ofReal_one, one_mul,
    bitSpin_true, Complex.ofReal_neg, neg_mul]
  cases h : x i
  · rw [update_false_of_false h]
    simp only [bitSpin_false, Complex.ofReal_one, one_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp x + ψ.ofLp (Function.update x i true)) +
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp x + -ψ.ofLp (Function.update x i true)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (2 * ψ.ofLp x) := by ring
      _ = ψ.ofLp x := by rw [inv_sqrt_two_sq_complex]; ring
  · rw [update_true_of_true h]
    simp only [bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one, one_mul, neg_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (Function.update x i false) + ψ.ofLp x) +
            -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (Function.update x i false) + -ψ.ofLp x)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (2 * ψ.ofLp x) := by ring
      _ = ψ.ofLp x := by rw [inv_sqrt_two_sq_complex]; ring

/-- Applying `hadamardOp i` twice returns the original state. -/
@[simp]
lemma hadamardOp_apply_hadamardOp (i : Fin n) (ψ : QubitSpace n) :
    hadamardOp' i (hadamardOp' i ψ) = ψ :=
  DFunLike.congr_fun (hadamardOp_comp_self' i) ψ

/-- Every sitewise Hadamard operator `hadamardOp i` preserves the $\ell^2$ norm. -/
@[simp]
lemma norm_hadamardOp (i : Fin n) (ψ : QubitSpace n) : ‖hadamardOp' i ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← (isSymmetric_hadamardOp i) (hadamardOp' i ψ) ψ,
    hadamardOp_apply_hadamardOp, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- `hadamardOp i` bundled as a $\mathbb{C}$-linear isometric equivalence on `QubitSpace n`. -/
noncomputable def hadamardLinearIsometryEquiv (i : Fin n) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv := LinearEquiv.ofInvolutive (hadamardOp' i) (hadamardOp_apply_hadamardOp i)
  norm_map' := norm_hadamardOp i

@[simp, grind =]
lemma hadamardLinearIsometryEquiv_apply (i : Fin n) (ψ : QubitSpace n) :
    hadamardLinearIsometryEquiv i ψ = hadamardOp' i ψ := by
  rfl

@[simp]
lemma hadamardLinearIsometryEquiv_symm (i : Fin n) :
    (hadamardLinearIsometryEquiv i).symm = hadamardLinearIsometryEquiv i := by
  rfl

/-- Sitewise Hadamard gate packaged in `unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)`. -/
noncomputable def hadamardUnitary (i : Fin n) : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  linearIsometryEquivToUnitary (hadamardLinearIsometryEquiv i)

@[simp, grind =]
lemma coe_hadamardUnitary (i : Fin n) :
    ((hadamardUnitary i : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
      QubitSpace n →ₗ[ℂ] QubitSpace n) = hadamardOp' i := by
  rfl

@[simp]
lemma star_hadamardUnitary (i : Fin n) : star (hadamardUnitary i) = hadamardUnitary i := by
  rw [hadamardUnitary, star_linearIsometryEquivToUnitary, hadamardLinearIsometryEquiv_symm]

/-- Conjugating `hadamardOp 0` on `QubitSpace 1` by `singleQubitSpaceEquiv` yields
`Matrix.toEuclideanLin hadamardMat`. -/
theorem singleQubitSpaceEquiv_hadamardOp :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ hadamardOp' (0 : Fin 1) ∘ₗ
      singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin hadamardMat := by
  ext ψ a
  fin_cases a <;>
    simp [finTwoEquiv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hadamardMat_apply] <;>
    ring

private lemma fin_one_fun_eq_iff (x y : Fin 1 → Bool) : x = y ↔ x 0 = y 0 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, h]⟩

/-- Computational-basis matrix elements of `hadamardOp 0` on `QubitSpace 1` agree with
`hadamardMat`. -/
lemma inner_ket_hadamardOp_single (x y : Fin 1 → Bool) :
    ⟪ket x, hadamardOp' 0 (ket y)⟫_ℂ =
      hadamardMat (singleQubitIndexEquiv x) (singleQubitIndexEquiv y) := by
  rw [inner_ket_left, hadamardOp_apply']
  cases h1 : x 0 <;> cases h2 : y 0 <;>
    simp [finTwoEquiv, fin_one_fun_eq_iff, h1, h2, hadamardMat_apply]

/-- Action of `hadamardOp i` on a computational basis ket $|x\rangle$. -/
private lemma hadamardOp_ket (i : Fin n) (x : Fin n → Bool) :
    hadamardOp' i (ket x) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (ket (Function.update x i false) +
          (bitSpin (x i) : ℂ) • ket (Function.update x i true)) := by
  ext y
  simp only [hadamardOp_apply', PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  by_cases hxi : x i
  · have hxt : Function.update x i true = x := update_true_of_true hxi
    have hxf : Function.update x i false = bitFlip i x := update_false_of_true hxi
    rw [hxt, hxf, hxi, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one]
    by_cases hyi : y i
    · have hyf : Function.update y i false ≠ x := fun h ↦ by
        have := congrFun h i
        simp [hxi] at this
      have hyt : Function.update y i true = x ↔ y = x := by
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hxt⟩
        ext j
        by_cases hj : j = i
        · subst hj; rw [hyi, hxi]
        · exact (Function.update_of_ne hj true y) ▸ congrFun h j
      have hybf : y = bitFlip i x ↔ False := iff_false_intro fun h ↦ by
        have := congrFun h i
        simp [hyi, hxi] at this
      rw [hyi, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one]
      simp [hyf, hyt, hybf]
    · have hyi' : y i = false := Bool.eq_false_iff.mpr hyi
      have hyf : Function.update y i false ≠ x := fun h ↦ by
        have := congrFun h i
        simp [hxi] at this
      have hyt : Function.update y i true = x ↔ y = bitFlip i x := by
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ update_bitFlip_true i x |>.trans hxt⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp [hyi', hxi]
        · rw [bitFlip_ne x hj, ← Function.update_of_ne hj true y, h]
      have hyx : y = x ↔ False := iff_false_intro fun h ↦ by
        have := congrFun h i
        simp [hyi', hxi] at this
      rw [hyi', bitSpin_false, Complex.ofReal_one]
      simp [hyf, hyt, hyx]
  · have hxi' : x i = false := Bool.eq_false_iff.mpr hxi
    have hxf : Function.update x i false = x := update_false_of_false hxi'
    have hxt : Function.update x i true = bitFlip i x := update_true_of_false hxi'
    rw [hxf, hxt, hxi', bitSpin_false, Complex.ofReal_one]
    by_cases hyi : y i
    · have hyf : Function.update y i false = x ↔ y = bitFlip i x := by
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ update_bitFlip_false i x |>.trans hxf⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp [hyi, hxi']
        · rw [bitFlip_ne x hj, ← Function.update_of_ne hj false y, h]
      have hyt : Function.update y i true ≠ x := fun h ↦ by
        have := congrFun h i
        simp [hxi'] at this
      have hyx : y = x ↔ False := iff_false_intro fun h ↦ by
        have := congrFun h i
        simp [hyi, hxi'] at this
      rw [hyi, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one]
      simp [hyf, hyt, hyx]
    · have hyi' : y i = false := Bool.eq_false_iff.mpr hyi
      have hyt : Function.update y i true ≠ x := fun h ↦ by
        have := congrFun h i
        simp [hxi'] at this
      have hyf : Function.update y i false = x ↔ y = x := by
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hxf⟩
        ext j
        by_cases hj : j = i
        · subst hj; rw [hyi', hxi']
        · exact (Function.update_of_ne hj false y) ▸ congrFun h j
      have hybf : y = bitFlip i x ↔ False := iff_false_intro fun h ↦ by
        have := congrFun h i
        simp [hyi', hxi'] at this
      rw [hyi', bitSpin_false, Complex.ofReal_one]
      simp [hyt, hyf, hybf]

end HadamardGate

section ControlledZGate

variable {n : ℕ}

/-- Two-qubit controlled-$Z$ linear operator $\mathrm{CZ}_{i,j}$ on `QubitSpace n`, acting
diagonally in the computational basis by $(x \mapsto (-1)^{x_i \wedge x_j})$. -/
def czOp' (i j : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ if x i && x j then -1 else 1)

/-- Definitional expansion of `czOp i j`. -/
lemma czOp_def' (i j : Fin n) :
    czOp' i j = diagBasisOp (fun x ↦ if x i && x j then -1 else 1) := by
  rfl

/-- Coordinate evaluation of `czOp i j`. -/
@[simp, grind =]
lemma czOp_apply' (i j : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (czOp' i j ψ).ofLp x = (if x i && x j then (-1 : ℂ) else 1) * ψ.ofLp x := by
  rw [czOp_def', diagBasisOp_apply]
  cases x i <;> cases x j <;> simp

/-- Symmetry of controlled-$Z$: $\mathrm{CZ}_{i,j} = \mathrm{CZ}_{j,i}$. -/
private lemma czOp_comm (i j : Fin n) : czOp' i j = czOp' j i := by
  ext ψ x
  simp only [czOp_apply', Bool.and_comm]

/-- Diagonal degeneracy of controlled-$Z$: $\mathrm{CZ}_{i,i} = Z_i$. -/
@[simp]
lemma czOp_same (i : Fin n) : czOp' i i = pauliZOp i := by
  ext ψ x
  cases h : x i <;> simp [h]

/-- Every controlled-$Z$ operator `czOp i j` is symmetric (Hermitian) on `QubitSpace n`. -/
private lemma isSymmetric_czOp (i j : Fin n) : (czOp' i j).IsSymmetric :=
  isSymmetric_diagBasisOp _

/-- Every controlled-$Z$ operator `czOp i j` is an involution. -/
@[simp]
lemma czOp_comp_self' (i j : Fin n) : czOp' i j ∘ₗ czOp' i j = LinearMap.id := by
  ext ψ x
  cases h1 : x i <;> cases h2 : x j <;> simp [h1, h2]

/-- Applying `czOp i j` twice returns the original state. -/
@[simp]
lemma czOp_apply_czOp' (i j : Fin n) (ψ : QubitSpace n) :
    czOp' i j (czOp' i j ψ) = ψ :=
  DFunLike.congr_fun (czOp_comp_self' i j) ψ

/-- Every controlled-$Z$ operator `czOp i j` preserves the $\ell^2$ norm. -/
@[simp]
lemma norm_czOp' (i j : Fin n) (ψ : QubitSpace n) : ‖czOp' i j ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← (isSymmetric_czOp i j) (czOp' i j ψ) ψ,
    czOp_apply_czOp', ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Action of `czOp i j` on a computational basis ket $|x\rangle$. -/
private lemma czOp_ket (i j : Fin n) (x : Fin n → Bool) :
    czOp' i j (ket x) = (if x i && x j then (-1 : ℂ) else 1) • ket x := by
  ext y
  by_cases hy : y = x
  · subst hy
    cases h1 : y i <;> cases h2 : y j <;> simp [h1, h2]
  · simp only [czOp_apply', ket_apply, hy, ↓reduceIte, mul_zero, PiLp.smul_apply, smul_eq_mul]

/-- `czOp i j` bundled as a $\mathbb{C}$-linear isometric equivalence on `QubitSpace n`. -/
noncomputable def czLinearIsometryEquiv' (i j : Fin n) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv := LinearEquiv.ofInvolutive (czOp' i j) (czOp_apply_czOp' i j)
  norm_map' := norm_czOp' i j

@[simp, grind =]
lemma czLinearIsometryEquiv_apply' (i j : Fin n) (ψ : QubitSpace n) :
    czLinearIsometryEquiv' i j ψ = czOp' i j ψ := by
  rfl

@[local simp]
private lemma czLinearIsometryEquiv_symm (i j : Fin n) :
    (czLinearIsometryEquiv' i j).symm = czLinearIsometryEquiv' i j := by
  rfl

/-- Controlled-$Z$ gate packaged in `unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)`. -/
noncomputable def czUnitary (i j : Fin n) : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  linearIsometryEquivToUnitary (czLinearIsometryEquiv' i j)

@[simp, grind =]
lemma coe_czUnitary (i j : Fin n) :
    ((czUnitary i j : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
      QubitSpace n →ₗ[ℂ] QubitSpace n) = czOp' i j := by
  rfl

@[simp]
lemma star_czUnitary (i j : Fin n) : star (czUnitary i j) = czUnitary i j := by
  rw [czUnitary, star_linearIsometryEquivToUnitary, czLinearIsometryEquiv_symm]

/-- Symmetry of controlled-$Z$ unitaries: `czUnitary i j = czUnitary j i`. -/
lemma czUnitary_comm (i j : Fin n) : czUnitary i j = czUnitary j i :=
  Subtype.ext (czOp_comm i j)

end ControlledZGate

section ControlledXGate

variable {n : ℕ}

/-- Bitstring involution underlying controlled-$X$ (`CNOT`): when `c ≠ t`, flips target bit `t`
whenever control bit `c` is `true`; reduces to the identity when `c = t`. -/
def cnotBit (c t : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  if c = t then x else if x c then bitFlip t x else x

/-- Definitional expansion of `cnotBit`. -/
lemma cnotBit_def (c t : Fin n) (x : Fin n → Bool) :
    cnotBit c t x = if c = t then x else if x c then bitFlip t x else x := by
  rfl

/-- Coordinatewise evaluation of `cnotBit c t x` when `c ≠ t`. -/
lemma cnotBit_eval {c t : Fin n} (hct : c ≠ t) (x : Fin n → Bool) (j : Fin n) :
    cnotBit c t x j = if j = t then xor (x t) (x c) else x j := by
  simp only [cnotBit_def, hct, ↓reduceIte]
  by_cases hxc : x c <;> by_cases hjt : j = t <;> simp [hxc, hjt, bitFlip_eval]

/-- When control and target coincide, `cnotBit i i x = x`. -/
@[simp]
lemma cnotBit_same (i : Fin n) (x : Fin n → Bool) : cnotBit i i x = x := by
  simp [cnotBit_def]

/-- Applying `cnotBit c t` twice returns the original bitstring. -/
@[simp, grind =]
lemma cnotBit_cnotBit (c t : Fin n) (x : Fin n → Bool) :
    cnotBit c t (cnotBit c t x) = x := by
  by_cases hct : c = t
  · subst hct; simp
  · simp only [cnotBit_def, hct, ↓reduceIte]
    by_cases hxc : x c
    · simp [hxc, bitFlip_ne x hct]
    · simp [hxc]

/-- The bitstring map `cnotBit c t` is an involution on `Fin n → Bool`. -/
lemma cnotBit_involutive (c t : Fin n) : Function.Involutive (cnotBit c t) :=
  cnotBit_cnotBit c t

private def cnotBitEquiv (c t : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (cnotBit_involutive c t).toPerm

private lemma cnotBit_eq_iff (c t : Fin n) (y x : Fin n → Bool) :
    cnotBit c t y = x ↔ y = cnotBit c t x := by
  have h : (cnotBitEquiv c t) y = x ↔ y = (cnotBitEquiv c t).symm x :=
    (Equiv.eq_symm_apply (cnotBitEquiv c t)).symm
  simpa [cnotBitEquiv, Function.Involutive.toPerm_symm] using h

/-- Two-qubit controlled-$X$ (`CNOT`) linear operator $\mathrm{CX}_{c,t}$ on `QubitSpace n`
with control `c` and target `t` (defined as the identity when `c = t`). -/
def cxOp (c t : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (cnotBit c t x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `cxOp c t`. -/
lemma cxOp_def (c t : Fin n) (ψ : QubitSpace n) :
    cxOp c t ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (cnotBit c t x)) := by
  rfl

/-- Coordinate evaluation of `cxOp c t`. -/
@[simp, grind =]
lemma cxOp_apply (c t : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (cxOp c t ψ).ofLp x = ψ.ofLp (cnotBit c t x) := by
  rfl

/-- Diagonal guard: `cxOp i i = LinearMap.id`. -/
@[simp]
lemma cxOp_same (i : Fin n) : cxOp i i = LinearMap.id := by
  ext ψ x
  simp

/-- Every controlled-$X$ operator `cxOp c t` is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_cxOp (c t : Fin n) : (cxOp c t).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, cxOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (cnotBitEquiv c t) (fun _ ↦ by simp) fun x _ ↦ by
    simp [cnotBitEquiv]

/-- Every controlled-$X$ operator `cxOp c t` is an involution. -/
@[simp]
lemma cxOp_comp_self (c t : Fin n) : cxOp c t ∘ₗ cxOp c t = LinearMap.id := by
  ext ψ x
  simp

/-- Applying `cxOp c t` twice returns the original state. -/
@[simp]
lemma cxOp_apply_cxOp (c t : Fin n) (ψ : QubitSpace n) : cxOp c t (cxOp c t ψ) = ψ :=
  DFunLike.congr_fun (cxOp_comp_self c t) ψ

/-- Every controlled-$X$ operator `cxOp c t` preserves the $\ell^2$ norm. -/
@[simp]
lemma norm_cxOp (c t : Fin n) (ψ : QubitSpace n) : ‖cxOp c t ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← (isSymmetric_cxOp c t) (cxOp c t ψ) ψ, cxOp_apply_cxOp,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Action of `cxOp c t` on a computational basis ket $|x\rangle$. -/
lemma cxOp_ket (c t : Fin n) (x : Fin n → Bool) :
    cxOp c t (ket x) = ket (cnotBit c t x) := by
  ext y
  simp [ket_apply, cnotBit_eq_iff]

/-- `cxOp c t` bundled as a $\mathbb{C}$-linear isometric equivalence on `QubitSpace n`. -/
noncomputable def cxLinearIsometryEquiv (c t : Fin n) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv := LinearEquiv.ofInvolutive (cxOp c t) (cxOp_apply_cxOp c t)
  norm_map' := norm_cxOp c t

@[simp, grind =]
lemma cxLinearIsometryEquiv_apply (c t : Fin n) (ψ : QubitSpace n) :
    cxLinearIsometryEquiv c t ψ = cxOp c t ψ := by
  rfl

@[simp]
lemma cxLinearIsometryEquiv_symm (c t : Fin n) :
    (cxLinearIsometryEquiv c t).symm = cxLinearIsometryEquiv c t := by
  rfl

/-- Controlled-$X$ gate packaged in `unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)`. -/
noncomputable def cxUnitary (c t : Fin n) : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  linearIsometryEquivToUnitary (cxLinearIsometryEquiv c t)

@[simp, grind =]
lemma coe_cxUnitary (c t : Fin n) :
    ((cxUnitary c t : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
      QubitSpace n →ₗ[ℂ] QubitSpace n) = cxOp c t := by
  rfl

@[simp]
lemma star_cxUnitary (c t : Fin n) : star (cxUnitary c t) = cxUnitary c t := by
  rw [cxUnitary, star_linearIsometryEquivToUnitary, cxLinearIsometryEquiv_symm]

/-- Hadamard–controlled-$Z$ circuit identity for $c \ne t$:
$\mathrm{CX}_{c,t} = H_t \circ \mathrm{CZ}_{c,t} \circ H_t$. -/
theorem cxOp_eq_hadamardOp_comp_czOp {c t : Fin n} (hct : c ≠ t) :
    cxOp c t = hadamardOp' t ∘ₗ czOp' c t ∘ₗ hadamardOp' t := by
  ext ψ x
  simp only [cxOp_apply, LinearMap.coe_comp, Function.comp_apply, hadamardOp_apply', czOp_apply',
    Function.update_self, Function.update_idem]
  have huf : Function.update x t false c = x c := Function.update_of_ne hct false x
  have hut : Function.update x t true c = x c := Function.update_of_ne hct true x
  rw [huf, hut]
  cases hxc : x c <;> cases hxt : x t
  · have hcnot : cnotBit c t x = Function.update x t false := by
      ext j; by_cases hj : j = t <;> simp [cnotBit_eval hct, hj, hxc, hxt]
    rw [hcnot]
    symm
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul,
      bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg, neg_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (Function.update x t false) + ψ.ofLp (Function.update x t true)) +
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (Function.update x t false) + -ψ.ofLp (Function.update x t true)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (2 * ψ.ofLp (Function.update x t false)) := by ring
      _ = ψ.ofLp (Function.update x t false) := by rw [inv_sqrt_two_sq_complex]; ring
  · have hcnot : cnotBit c t x = Function.update x t true := by
      ext j; by_cases hj : j = t <;> simp [cnotBit_eval hct, hj, hxc, hxt]
    rw [hcnot]
    symm
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul,
      bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg, neg_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (Function.update x t false) + ψ.ofLp (Function.update x t true)) +
            -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (Function.update x t false) + -ψ.ofLp (Function.update x t true))))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (2 * ψ.ofLp (Function.update x t true)) := by ring
      _ = ψ.ofLp (Function.update x t true) := by rw [inv_sqrt_two_sq_complex]; ring
  · have hcnot : cnotBit c t x = Function.update x t true := by
      ext j; by_cases hj : j = t <;> simp [cnotBit_eval hct, hj, hxc, hxt]
    rw [hcnot]
    symm
    simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul,
      bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg, neg_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (Function.update x t false) + ψ.ofLp (Function.update x t true)) +
            -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (Function.update x t false) + -ψ.ofLp (Function.update x t true))))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (2 * ψ.ofLp (Function.update x t true)) := by ring
      _ = ψ.ofLp (Function.update x t true) := by rw [inv_sqrt_two_sq_complex]; ring
  · have hcnot : cnotBit c t x = Function.update x t false := by
      ext j; by_cases hj : j = t <;> simp [cnotBit_eval hct, hj, hxc, hxt]
    rw [hcnot]
    symm
    simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul,
      bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg, neg_mul, neg_neg]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (Function.update x t false) + ψ.ofLp (Function.update x t true)) +
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (ψ.ofLp (Function.update x t false) + -ψ.ofLp (Function.update x t true)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (2 * ψ.ofLp (Function.update x t false)) := by ring
      _ = ψ.ofLp (Function.update x t false) := by rw [inv_sqrt_two_sq_complex]; ring

end ControlledXGate

section CommutationAndCliffordConjugation

variable {n : ℕ}

/-- All multi-qubit Pauli-$X$ operators pairwise commute under composition. -/
lemma pauliXOp_comp_pauliXOp_comm (i j : Fin n) :
    pauliXOp i ∘ₗ pauliXOp j = pauliXOp j ∘ₗ pauliXOp i := by
  ext ψ x
  simp [bitFlip_comm i j x]

/-- All multi-qubit Pauli-$Z$ operators pairwise commute under composition. -/
lemma pauliZOp_comp_pauliZOp_comm (i j : Fin n) :
    pauliZOp i ∘ₗ pauliZOp j = pauliZOp j ∘ₗ pauliZOp i := by
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, pauliZOp_apply]
  ring

/-- Distinct-site Pauli-$X$ and Pauli-$Z$ operators commute under composition. -/
lemma pauliXOp_comp_pauliZOp_comm {i j : Fin n} (hij : i ≠ j) :
    pauliXOp i ∘ₗ pauliZOp j = pauliZOp j ∘ₗ pauliXOp i := by
  ext ψ x
  simp [bitFlip_ne x hij.symm]

private lemma update_comm_ne {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) (a b : Bool) :
    Function.update (Function.update x i a) j b =
      Function.update (Function.update x j b) i a := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [hki, hkj, hij, hij.symm]

private lemma update_bitFlip_ne {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) (b : Bool) :
    Function.update (bitFlip j x) i b = bitFlip j (Function.update x i b) := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [bitFlip_apply, Function.update_apply, hki, hkj, hij, hij.symm]

/-- All sitewise Hadamard operators pairwise commute under composition. -/
lemma hadamardOp_comp_hadamardOp_comm (i j : Fin n) :
    hadamardOp' i ∘ₗ hadamardOp' j = hadamardOp' j ∘ₗ hadamardOp' i := by
  by_cases hij : i = j
  · subst hij; rfl
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, hadamardOp_apply']
  have huf : Function.update x i false j = x j := Function.update_of_ne (Ne.symm hij) false x
  have hut : Function.update x i true j = x j := Function.update_of_ne (Ne.symm hij) true x
  have hvf : Function.update x j false i = x i := Function.update_of_ne hij false x
  have hvt : Function.update x j true i = x i := Function.update_of_ne hij true x
  rw [huf, hut, hvf, hvt]
  rw [update_comm_ne hij x false false, update_comm_ne hij x false true,
    update_comm_ne hij x true false, update_comm_ne hij x true true]
  ring

/-- On distinct sites $i \ne j$, $H_i$ commutes with $X_j$. -/
lemma hadamardOp_comp_pauliXOp_comm {i j : Fin n} (hij : i ≠ j) :
    hadamardOp' i ∘ₗ pauliXOp j = pauliXOp j ∘ₗ hadamardOp' i := by
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, hadamardOp_apply', pauliXOp_apply,
    bitFlip_ne x hij]
  rw [update_bitFlip_ne hij x false, update_bitFlip_ne hij x true]

/-- On distinct sites $i \ne j$, $H_i$ commutes with $Z_j$. -/
lemma hadamardOp_comp_pauliZOp_comm {i j : Fin n} (hij : i ≠ j) :
    hadamardOp' i ∘ₗ pauliZOp j = pauliZOp j ∘ₗ hadamardOp' i := by
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, hadamardOp_apply', pauliZOp_apply,
    Function.update_of_ne hij.symm]
  ring

/-- On distinct sites $i \ne j$, $H_i$ commutes with $Y_j$. -/
lemma hadamardOp_comp_pauliYOp_comm {i j : Fin n} (hij : i ≠ j) :
    hadamardOp' i ∘ₗ pauliYOp j = pauliYOp j ∘ₗ hadamardOp' i := by
  have h1 : Complex.I • (hadamardOp' i ∘ₗ pauliYOp j) =
      hadamardOp' i ∘ₗ (pauliZOp j ∘ₗ pauliXOp j) := by
    rw [pauliZOp_comp_pauliXOp_same, LinearMap.comp_smul]
  have h2 : Complex.I • (pauliYOp j ∘ₗ hadamardOp' i) =
      (pauliZOp j ∘ₗ pauliXOp j) ∘ₗ hadamardOp' i := by
    rw [pauliZOp_comp_pauliXOp_same, LinearMap.smul_comp]
  apply smul_right_injective (QubitSpace n →ₗ[ℂ] QubitSpace n) Complex.I_ne_zero
  dsimp only
  rw [h1, h2, ← LinearMap.comp_assoc, hadamardOp_comp_pauliZOp_comm hij, LinearMap.comp_assoc,
    hadamardOp_comp_pauliXOp_comm hij, ← LinearMap.comp_assoc]

/-- Every controlled-$Z$ gate `czOp i j` commutes with every Pauli-$Z_k$ operator. -/
lemma czOp_comp_pauliZOp_comm (i j k : Fin n) :
    czOp' i j ∘ₗ pauliZOp k = pauliZOp k ∘ₗ czOp' i j :=
  sub_eq_zero.mp (commutatorOp_diagBasisOp _ _)

/-- All controlled-$Z$ gates pairwise commute under composition. -/
lemma czOp_comp_czOp_comm (i j a b : Fin n) :
    czOp' i j ∘ₗ czOp' a b = czOp' a b ∘ₗ czOp' i j :=
  sub_eq_zero.mp (commutatorOp_diagBasisOp _ _)

/-- A controlled-$Z$ gate `czOp i j` commutes with $X_k$ whenever $k \ne i$ and $k \ne j$. -/
lemma czOp_comp_pauliXOp_comm {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    czOp' i j ∘ₗ pauliXOp k = pauliXOp k ∘ₗ czOp' i j := by
  ext ψ x
  simp [bitFlip_ne x hki.symm, bitFlip_ne x hkj.symm]

/-- A controlled-$X$ gate `cxOp c t` commutes with $Z_k$ whenever $k \ne t$. -/
lemma cxOp_comp_pauliZOp_comm {c t k : Fin n} (hkt : k ≠ t) :
    cxOp c t ∘ₗ pauliZOp k = pauliZOp k ∘ₗ cxOp c t := by
  by_cases hct : c = t
  · subst hct; simp
  ext ψ x
  simp [cnotBit_eval hct x k, hkt]

/-- A controlled-$X$ gate `cxOp c t` commutes with $X_k$ whenever $k \ne c$. -/
lemma cxOp_comp_pauliXOp_comm {c t k : Fin n} (hkc : k ≠ c) :
    cxOp c t ∘ₗ pauliXOp k = pauliXOp k ∘ₗ cxOp c t := by
  by_cases hct : c = t
  · subst hct; simp
  ext ψ x
  have h1 : bitFlip k (cnotBit c t x) = cnotBit c t (bitFlip k x) := by
    ext j
    simp only [bitFlip_eval, cnotBit_eval hct]
    by_cases hkt : k = t
    · subst hkt
      by_cases hjk : j = k <;> simp [hjk, hkc.symm]
    · by_cases hjk : j = k <;> by_cases hjt : j = t <;>
        simp [hjk, hjt, hkt, Ne.symm hkt, hkc.symm]
  simp [h1]

/-- Controlled-$X$ gates $\mathrm{CX}_{c,t}$ and $\mathrm{CX}_{c',t'}$ commute whenever the
first target differs from the second control ($t \ne c'$) and the first control differs from the
second target ($c \ne t'$). -/
lemma cxOp_comp_cxOp_comm {c t c' t' : Fin n} (htc : t ≠ c') (hct' : c ≠ t') :
    cxOp c t ∘ₗ cxOp c' t' = cxOp c' t' ∘ₗ cxOp c t := by
  by_cases h1 : c = t
  · subst h1; simp
  by_cases h2 : c' = t'
  · subst h2; simp
  ext ψ x
  have hbit : cnotBit c' t' (cnotBit c t x) = cnotBit c t (cnotBit c' t' x) := by
    ext j
    simp only [cnotBit_eval h1, cnotBit_eval h2, htc.symm, ↓reduceIte, hct']
    by_cases htt : t = t'
    · subst htt
      by_cases hjt : j = t <;> simp [hjt]
      cases x t <;> cases x c <;> cases x c' <;> rfl
    · by_cases hjt : j = t <;> by_cases hjt' : j = t' <;> simp [hjt, hjt', htt, Ne.symm htt]
  simp [hbit]

/-- Hadamard conjugation of Pauli-$X$: $H_i X_i H_i = Z_i$. -/
@[simp]
theorem hadamardOp_conj_pauliXOp (i : Fin n) :
    hadamardOp' i ∘ₗ pauliXOp i ∘ₗ hadamardOp' i = pauliZOp i := by
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, hadamardOp_apply', pauliXOp_apply,
    pauliZOp_apply, update_bitFlip_false, update_bitFlip_true, Function.update_idem]
  cases h : x i
  · rw [update_false_of_false h, update_true_of_false h]
    simp only [h, bitFlip_same, Bool.not_false, Bool.not_true]
    simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg,
      one_mul, neg_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp x + -ψ.ofLp (bitFlip i x)) +
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp x + ψ.ofLp (bitFlip i x)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (2 * ψ.ofLp x) := by ring
      _ = ψ.ofLp x := by rw [inv_sqrt_two_sq_complex]; ring
  · rw [update_true_of_true h, update_false_of_true h]
    simp only [h, bitFlip_same, Bool.not_true, Bool.not_false]
    simp only [bitSpin_true, bitSpin_false, Complex.ofReal_neg, Complex.ofReal_one,
      one_mul, neg_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (bitFlip i x) + -ψ.ofLp x) +
            -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ.ofLp (bitFlip i x) + ψ.ofLp x)))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (-(2 * ψ.ofLp x)) := by ring
      _ = -ψ.ofLp x := by rw [inv_sqrt_two_sq_complex]; ring

/-- Hadamard conjugation of Pauli-$Z$: $H_i Z_i H_i = X_i$. -/
@[simp]
theorem hadamardOp_conj_pauliZOp (i : Fin n) :
    hadamardOp' i ∘ₗ pauliZOp i ∘ₗ hadamardOp' i = pauliXOp i := by
  calc
    hadamardOp' i ∘ₗ pauliZOp i ∘ₗ hadamardOp' i
        = hadamardOp' i ∘ₗ (hadamardOp' i ∘ₗ pauliXOp i ∘ₗ hadamardOp' i) ∘ₗ hadamardOp' i := by
          rw [hadamardOp_conj_pauliXOp]
    _ = (hadamardOp' i ∘ₗ hadamardOp' i) ∘ₗ pauliXOp i ∘ₗ (hadamardOp' i ∘ₗ hadamardOp' i) := by
          simp only [LinearMap.comp_assoc]
    _ = pauliXOp i := by rw [hadamardOp_comp_self', LinearMap.id_comp, LinearMap.comp_id]

/-- Hadamard conjugation of Pauli-$Y$: $H_i Y_i H_i = -Y_i$. -/
@[simp]
theorem hadamardOp_conj_pauliYOp (i : Fin n) :
    hadamardOp' i ∘ₗ pauliYOp i ∘ₗ hadamardOp' i = -pauliYOp i := by
  apply smul_right_injective (QubitSpace n →ₗ[ℂ] QubitSpace n) Complex.I_ne_zero
  dsimp only
  calc
    Complex.I • (hadamardOp' i ∘ₗ pauliYOp i ∘ₗ hadamardOp' i)
        = hadamardOp' i ∘ₗ (Complex.I • pauliYOp i) ∘ₗ hadamardOp' i := by
          symm; rw [LinearMap.smul_comp, LinearMap.comp_smul]
    _ = hadamardOp' i ∘ₗ (pauliZOp i ∘ₗ pauliXOp i) ∘ₗ hadamardOp' i := by
          rw [pauliZOp_comp_pauliXOp_same]
    _ = (hadamardOp' i ∘ₗ pauliZOp i ∘ₗ hadamardOp' i) ∘ₗ
          (hadamardOp' i ∘ₗ pauliXOp i ∘ₗ hadamardOp' i) := by
          symm
          calc (hadamardOp' i ∘ₗ pauliZOp i ∘ₗ hadamardOp' i) ∘ₗ
                (hadamardOp' i ∘ₗ pauliXOp i ∘ₗ hadamardOp' i)
              = hadamardOp' i ∘ₗ pauliZOp i ∘ₗ
                  ((hadamardOp' i ∘ₗ hadamardOp' i) ∘ₗ pauliXOp i) ∘ₗ hadamardOp' i := by
                simp only [LinearMap.comp_assoc]
            _ = hadamardOp' i ∘ₗ (pauliZOp i ∘ₗ pauliXOp i) ∘ₗ hadamardOp' i := by
                rw [hadamardOp_comp_self', LinearMap.id_comp]
                simp only [LinearMap.comp_assoc]
    _ = pauliXOp i ∘ₗ pauliZOp i := by
          rw [hadamardOp_conj_pauliZOp, hadamardOp_conj_pauliXOp]
    _ = -(pauliZOp i ∘ₗ pauliXOp i) := by
          have h := anticommutatorOp_pauliXOp_pauliZOp_same i
          rw [anticommutatorOp_def] at h
          exact eq_neg_of_add_eq_zero_left h
    _ = Complex.I • (-pauliYOp i) := by
          rw [pauliZOp_comp_pauliXOp_same, smul_neg]

/-- Hadamard conjugation leaves Pauli-$X_j$ invariant on distinct sites $i \ne j$. -/
lemma hadamardOp_conj_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    hadamardOp' i ∘ₗ pauliXOp j ∘ₗ hadamardOp' i = pauliXOp j := by
  rw [← LinearMap.comp_assoc, hadamardOp_comp_pauliXOp_comm hij, LinearMap.comp_assoc,
    hadamardOp_comp_self', LinearMap.comp_id]

/-- Hadamard conjugation leaves Pauli-$Z_j$ invariant on distinct sites $i \ne j$. -/
lemma hadamardOp_conj_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    hadamardOp' i ∘ₗ pauliZOp j ∘ₗ hadamardOp' i = pauliZOp j := by
  rw [← LinearMap.comp_assoc, hadamardOp_comp_pauliZOp_comm hij, LinearMap.comp_assoc,
    hadamardOp_comp_self', LinearMap.comp_id]

/-- Conjugating any Pauli-$Z_k$ by $\mathrm{CZ}_{i,j}$ leaves it invariant. -/
@[simp]
lemma czOp_conj_pauliZOp (i j k : Fin n) :
    czOp' i j ∘ₗ pauliZOp k ∘ₗ czOp' i j = pauliZOp k := by
  rw [← LinearMap.comp_assoc, czOp_comp_pauliZOp_comm, LinearMap.comp_assoc,
    czOp_comp_self', LinearMap.comp_id]

/-- Conjugating $X_i$ by $\mathrm{CZ}_{i,j}$ ($i \ne j$) yields $X_i \circ Z_j$. -/
theorem czOp_conj_pauliXOp_left {i j : Fin n} (hij : i ≠ j) :
    czOp' i j ∘ₗ pauliXOp i ∘ₗ czOp' i j = pauliXOp i ∘ₗ pauliZOp j := by
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, czOp_apply', pauliXOp_apply, pauliZOp_apply,
    bitFlip_same, bitFlip_ne x hij.symm]
  cases hi : x i <;> cases hj : x j <;> simp

/-- Conjugating $X_j$ by $\mathrm{CZ}_{i,j}$ ($i \ne j$) yields $Z_i \circ X_j$. -/
theorem czOp_conj_pauliXOp_right {i j : Fin n} (hij : i ≠ j) :
    czOp' i j ∘ₗ pauliXOp j ∘ₗ czOp' i j = pauliZOp i ∘ₗ pauliXOp j := by
  rw [czOp_comm i j, czOp_conj_pauliXOp_left hij.symm, pauliXOp_comp_pauliZOp_comm hij.symm]

/-- Conjugating $X_k$ by $\mathrm{CZ}_{i,j}$ leaves $X_k$ invariant when $k \ne i$ and $k \ne j$. -/
lemma czOp_conj_pauliXOp_of_ne {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    czOp' i j ∘ₗ pauliXOp k ∘ₗ czOp' i j = pauliXOp k := by
  rw [← LinearMap.comp_assoc, czOp_comp_pauliXOp_comm hki hkj, LinearMap.comp_assoc,
    czOp_comp_self', LinearMap.comp_id]

/-- Conjugating control-$Z_c$ by $\mathrm{CX}_{c,t}$ leaves $Z_c$ invariant. -/
lemma cxOp_conj_pauliZOp_left {c t : Fin n} (hct : c ≠ t) :
    cxOp c t ∘ₗ pauliZOp c ∘ₗ cxOp c t = pauliZOp c := by
  rw [← LinearMap.comp_assoc, cxOp_comp_pauliZOp_comm hct, LinearMap.comp_assoc,
    cxOp_comp_self, LinearMap.comp_id]

/-- Conjugating target-$Z_t$ by $\mathrm{CX}_{c,t}$ ($c \ne t$) yields $Z_c \circ Z_t$. -/
theorem cxOp_conj_pauliZOp_right {c t : Fin n} (hct : c ≠ t) :
    cxOp c t ∘ₗ pauliZOp t ∘ₗ cxOp c t = pauliZOp c ∘ₗ pauliZOp t := by
  rw [cxOp_eq_hadamardOp_comp_czOp hct]
  calc
    (hadamardOp' t ∘ₗ czOp' c t ∘ₗ hadamardOp' t) ∘ₗ pauliZOp t ∘ₗ
        (hadamardOp' t ∘ₗ czOp' c t ∘ₗ hadamardOp' t)
        = hadamardOp' t ∘ₗ (czOp' c t ∘ₗ (hadamardOp' t ∘ₗ pauliZOp t ∘ₗ hadamardOp' t) ∘ₗ
            czOp' c t) ∘ₗ hadamardOp' t := by
          simp only [LinearMap.comp_assoc]
    _ = hadamardOp' t ∘ₗ (czOp' c t ∘ₗ pauliXOp t ∘ₗ czOp' c t) ∘ₗ hadamardOp' t := by
          rw [hadamardOp_conj_pauliZOp]
    _ = hadamardOp' t ∘ₗ (pauliZOp c ∘ₗ pauliXOp t) ∘ₗ hadamardOp' t := by
          rw [czOp_conj_pauliXOp_right hct]
    _ = (hadamardOp' t ∘ₗ pauliZOp c) ∘ₗ (pauliXOp t ∘ₗ hadamardOp' t) := by
          simp only [LinearMap.comp_assoc]
    _ = pauliZOp c ∘ₗ (hadamardOp' t ∘ₗ pauliXOp t ∘ₗ hadamardOp' t) := by
          rw [hadamardOp_comp_pauliZOp_comm hct.symm]
          simp only [LinearMap.comp_assoc]
    _ = pauliZOp c ∘ₗ pauliZOp t := by
          rw [hadamardOp_conj_pauliXOp]

/-- Conjugating $Z_k$ by $\mathrm{CX}_{c,t}$ leaves $Z_k$ invariant when $k \ne t$. -/
lemma cxOp_conj_pauliZOp_of_ne {c t k : Fin n} (hkt : k ≠ t) :
    cxOp c t ∘ₗ pauliZOp k ∘ₗ cxOp c t = pauliZOp k := by
  rw [← LinearMap.comp_assoc, cxOp_comp_pauliZOp_comm hkt, LinearMap.comp_assoc,
    cxOp_comp_self, LinearMap.comp_id]

/-- Conjugating control-$X_c$ by $\mathrm{CX}_{c,t}$ ($c \ne t$) yields $X_c \circ X_t$. -/
theorem cxOp_conj_pauliXOp_left {c t : Fin n} (hct : c ≠ t) :
    cxOp c t ∘ₗ pauliXOp c ∘ₗ cxOp c t = pauliXOp c ∘ₗ pauliXOp t := by
  rw [cxOp_eq_hadamardOp_comp_czOp hct]
  calc
    (hadamardOp' t ∘ₗ czOp' c t ∘ₗ hadamardOp' t) ∘ₗ pauliXOp c ∘ₗ
        (hadamardOp' t ∘ₗ czOp' c t ∘ₗ hadamardOp' t)
        = hadamardOp' t ∘ₗ (czOp' c t ∘ₗ (hadamardOp' t ∘ₗ pauliXOp c ∘ₗ hadamardOp' t) ∘ₗ
            czOp' c t) ∘ₗ hadamardOp' t := by
          simp only [LinearMap.comp_assoc]
    _ = hadamardOp' t ∘ₗ (czOp' c t ∘ₗ pauliXOp c ∘ₗ czOp' c t) ∘ₗ hadamardOp' t := by
          rw [hadamardOp_conj_pauliXOp_of_ne hct.symm]
    _ = hadamardOp' t ∘ₗ (pauliXOp c ∘ₗ pauliZOp t) ∘ₗ hadamardOp' t := by
          rw [czOp_conj_pauliXOp_left hct]
    _ = (hadamardOp' t ∘ₗ pauliXOp c) ∘ₗ (pauliZOp t ∘ₗ hadamardOp' t) := by
          simp only [LinearMap.comp_assoc]
    _ = pauliXOp c ∘ₗ (hadamardOp' t ∘ₗ pauliZOp t ∘ₗ hadamardOp' t) := by
          rw [hadamardOp_comp_pauliXOp_comm hct.symm]
          simp only [LinearMap.comp_assoc]
    _ = pauliXOp c ∘ₗ pauliXOp t := by
          rw [hadamardOp_conj_pauliZOp]

/-- Conjugating target-$X_t$ by $\mathrm{CX}_{c,t}$ ($c \ne t$) leaves $X_t$ invariant. -/
lemma cxOp_conj_pauliXOp_right {c t : Fin n} (hct : c ≠ t) :
    cxOp c t ∘ₗ pauliXOp t ∘ₗ cxOp c t = pauliXOp t := by
  rw [← LinearMap.comp_assoc, cxOp_comp_pauliXOp_comm hct.symm, LinearMap.comp_assoc,
    cxOp_comp_self, LinearMap.comp_id]

/-- Conjugating $X_k$ by $\mathrm{CX}_{c,t}$ leaves $X_k$ invariant when $k \ne c$. -/
lemma cxOp_conj_pauliXOp_of_ne {c t k : Fin n} (hkc : k ≠ c) :
    cxOp c t ∘ₗ pauliXOp k ∘ₗ cxOp c t = pauliXOp k := by
  rw [← LinearMap.comp_assoc, cxOp_comp_pauliXOp_comm hkc, LinearMap.comp_assoc,
    cxOp_comp_self, LinearMap.comp_id]

/-- Unitary conjugation identity for Hadamard on Pauli-$X$:
$\mathrm{Ad}_{H_i}(X_i) = Z_i$. -/
theorem conjStarAlgAut_hadamardUnitary_pauliXOp (i : Fin n) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (hadamardUnitary i) (pauliXOp i) = pauliZOp i := by
  rw [hadamardUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact hadamardOp_conj_pauliXOp i

/-- Unitary conjugation identity for Hadamard on Pauli-$Z$:
$\mathrm{Ad}_{H_i}(Z_i) = X_i$. -/
theorem conjStarAlgAut_hadamardUnitary_pauliZOp (i : Fin n) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (hadamardUnitary i) (pauliZOp i) = pauliXOp i := by
  rw [hadamardUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact hadamardOp_conj_pauliZOp i

/-- Unitary conjugation identity for Hadamard on Pauli-$Y$:
$\mathrm{Ad}_{H_i}(Y_i) = -Y_i$. -/
theorem conjStarAlgAut_hadamardUnitary_pauliYOp (i : Fin n) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (hadamardUnitary i) (pauliYOp i) = -pauliYOp i := by
  rw [hadamardUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact hadamardOp_conj_pauliYOp i

/-- Unitary conjugation by $H_i$ fixes $X_j$ for $i \ne j$. -/
lemma conjStarAlgAut_hadamardUnitary_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (hadamardUnitary i) (pauliXOp j) = pauliXOp j := by
  rw [hadamardUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact hadamardOp_conj_pauliXOp_of_ne hij

/-- Unitary conjugation by $H_i$ fixes $Z_j$ for $i \ne j$. -/
lemma conjStarAlgAut_hadamardUnitary_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (hadamardUnitary i) (pauliZOp j) = pauliZOp j := by
  rw [hadamardUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact hadamardOp_conj_pauliZOp_of_ne hij

/-- Unitary conjugation by $\mathrm{CZ}_{i,j}$ fixes every $Z_k$. -/
lemma conjStarAlgAut_czUnitary_pauliZOp (i j k : Fin n) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (czUnitary i j) (pauliZOp k) = pauliZOp k := by
  rw [czUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact czOp_conj_pauliZOp i j k

/-- Unitary conjugation by $\mathrm{CZ}_{i,j}$ ($i \ne j$) maps $X_i \mapsto X_i Z_j$. -/
theorem conjStarAlgAut_czUnitary_pauliXOp_left {i j : Fin n} (hij : i ≠ j) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (czUnitary i j) (pauliXOp i) = pauliXOp i * pauliZOp j := by
  rw [czUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact czOp_conj_pauliXOp_left hij

/-- Unitary conjugation by $\mathrm{CZ}_{i,j}$ ($i \ne j$) maps $X_j \mapsto Z_i X_j$. -/
theorem conjStarAlgAut_czUnitary_pauliXOp_right {i j : Fin n} (hij : i ≠ j) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (czUnitary i j) (pauliXOp j) = pauliZOp i * pauliXOp j := by
  rw [czUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact czOp_conj_pauliXOp_right hij

/-- Unitary conjugation by $\mathrm{CZ}_{i,j}$ fixes $X_k$ when $k \ne i$ and $k \ne j$. -/
lemma conjStarAlgAut_czUnitary_pauliXOp_of_ne {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (czUnitary i j) (pauliXOp k) = pauliXOp k := by
  rw [czUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact czOp_conj_pauliXOp_of_ne hki hkj

/-- Unitary conjugation by $\mathrm{CX}_{c,t}$ ($c \ne t$) fixes $Z_c$. -/
lemma conjStarAlgAut_cxUnitary_pauliZOp_left {c t : Fin n} (hct : c ≠ t) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliZOp c) = pauliZOp c := by
  rw [cxUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact cxOp_conj_pauliZOp_left hct

/-- Unitary conjugation by $\mathrm{CX}_{c,t}$ ($c \ne t$) maps $Z_t \mapsto Z_c Z_t$. -/
theorem conjStarAlgAut_cxUnitary_pauliZOp_right {c t : Fin n} (hct : c ≠ t) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliZOp t) = pauliZOp c * pauliZOp t := by
  rw [cxUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact cxOp_conj_pauliZOp_right hct

/-- Unitary conjugation by $\mathrm{CX}_{c,t}$ fixes $Z_k$ when $k \ne t$. -/
lemma conjStarAlgAut_cxUnitary_pauliZOp_of_ne {c t k : Fin n} (hkt : k ≠ t) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliZOp k) = pauliZOp k := by
  rw [cxUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact cxOp_conj_pauliZOp_of_ne hkt

/-- Unitary conjugation by $\mathrm{CX}_{c,t}$ ($c \ne t$) maps $X_c \mapsto X_c X_t$. -/
theorem conjStarAlgAut_cxUnitary_pauliXOp_left {c t : Fin n} (hct : c ≠ t) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliXOp c) = pauliXOp c * pauliXOp t := by
  rw [cxUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact cxOp_conj_pauliXOp_left hct

/-- Unitary conjugation by $\mathrm{CX}_{c,t}$ ($c \ne t$) fixes $X_t$. -/
lemma conjStarAlgAut_cxUnitary_pauliXOp_right {c t : Fin n} (hct : c ≠ t) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliXOp t) = pauliXOp t := by
  rw [cxUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact cxOp_conj_pauliXOp_right hct

/-- Unitary conjugation by $\mathrm{CX}_{c,t}$ fixes $X_k$ when $k \ne c$. -/
lemma conjStarAlgAut_cxUnitary_pauliXOp_of_ne {c t k : Fin n} (hkc : k ≠ c) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliXOp k) = pauliXOp k := by
  rw [cxUnitary, conjStarAlgAut_linearIsometryEquivToUnitary_eq_comp _ rfl]
  exact cxOp_conj_pauliXOp_of_ne hkc

end CommutationAndCliffordConjugation

section SeparationWitnesses

/-- Positive projection witness on the two-qubit space `QubitSpace 2`:
`pauliZPlusProjector 0` is a self-adjoint projection. -/
theorem isStarProjection_pauliZPlusProjector_zero :
    IsStarProjection (pauliZPlusProjector (0 : Fin 2)) :=
  isStarProjection_pauliZPlusProjector 0

/-- Non-triviality witness: `pauliZPlusProjector (0 : Fin 2) ≠ 0`. -/
theorem pauliZPlusProjector_zero_ne_zero :
    pauliZPlusProjector (0 : Fin 2) ≠ 0 := by
  intro h
  have hv := congr_arg (fun T : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 ↦
    (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) h
  simp at hv

/-- Non-identity witness: `pauliZPlusProjector (0 : Fin 2) ≠ 1`. -/
theorem pauliZPlusProjector_zero_ne_one :
    pauliZPlusProjector (0 : Fin 2) ≠ 1 := by
  intro h
  have hv := congr_arg (fun T : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 ↦
    (T (ket (fun _ ↦ true))).ofLp (fun _ ↦ true)) h
  simp at hv

/-- Negative commutation witness on `QubitSpace 2`:
`czOp 0 1` does not commute with `pauliXOp 0`. -/
theorem czOp_pauliXOp_not_commute :
    czOp' (0 : Fin 2) 1 ∘ₗ pauliXOp (0 : Fin 2) ≠
      pauliXOp (0 : Fin 2) ∘ₗ czOp' (0 : Fin 2) 1 := by
  intro h
  have hv := congr_arg (fun T : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 ↦
    (T (ket ![true, true])).ofLp ![false, true]) h
  simp only [LinearMap.coe_comp, Function.comp_apply, czOp_apply', pauliXOp_apply, ket_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
  have hflip : bitFlip (0 : Fin 2) ![false, true] = ![true, true] := by
    ext i; fin_cases i <;> simp [bitFlip_apply]
  simp only [hflip, ↓reduceIte, mul_one, Bool.false_and, Bool.false_eq_true] at hv
  norm_num at hv

/-- Negative commutation witness on `QubitSpace 2`:
`cxOp 0 1` does not commute with `pauliZOp 1`. -/
theorem cxOp_pauliZOp_not_commute :
    cxOp (0 : Fin 2) 1 ∘ₗ pauliZOp (1 : Fin 2) ≠
      pauliZOp (1 : Fin 2) ∘ₗ cxOp (0 : Fin 2) 1 := by
  intro h
  have hv := congr_arg (fun T : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 ↦
    (T (ket ![true, false])).ofLp ![true, true]) h
  simp only [LinearMap.coe_comp, Function.comp_apply, cxOp_apply, pauliZOp_apply, ket_apply] at hv
  have h1 : cnotBit (0 : Fin 2) 1 ![true, true] = ![true, false] := by
    ext i; fin_cases i <;> simp [cnotBit_def, bitFlip_apply]
  have ht0 : (![true, true] : Fin 2 → Bool) 1 = true := rfl
  have hf0 : (![true, false] : Fin 2 → Bool) 1 = false := rfl
  rw [h1, hf0, ht0] at hv
  simp at hv
  norm_num at hv

end SeparationWitnesses

end QuantumInformation
