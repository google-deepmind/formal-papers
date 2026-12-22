module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.SiteSwap
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Qubit Pure-State Concurrence, Spin-Flip Conjugation, and Linear Entropy

This module formalizes Wootters' (1998) pure-state concurrence for two-qubit quantum states,
connecting the anti-unitary spin-flip expectation amplitude with the determinant, purity, and
linear entropy of the single-qubit reduced density matrices, as well as product-state and maximally
entangled characterizations and local unitary invariance.

## Main declarations

- `QuantumInformation.twoQubitConj`, `QuantumInformation.twoQubitConj_def`,
  `QuantumInformation.twoQubitConj_apply`, `QuantumInformation.twoQubitConj_symm`,
  `QuantumInformation.twoQubitConj_twoQubitConj`, `QuantumInformation.inner_twoQubitConj`.
- `QuantumInformation.twoQubitSpinFlip`, `QuantumInformation.twoQubitSpinFlip_def`,
  `QuantumInformation.twoQubitSpinFlip_apply`, `QuantumInformation.twoQubitSpinFlip_symm`,
  `QuantumInformation.twoQubitSpinFlip_twoQubitSpinFlip`.
- `QuantumInformation.twoQubitSpinFlipAmplitude`,
  `QuantumInformation.twoQubitSpinFlipAmplitude_def`,
  `QuantumInformation.twoQubitSpinFlipAmplitude_apply`,
  `QuantumInformation.twoQubitSpinFlipAmplitude_eq`,
  `QuantumInformation.inner_twoQubitSpinFlip_left`.
- `QuantumInformation.twoQubitConcurrence`, `QuantumInformation.twoQubitConcurrence_def`,
  `QuantumInformation.twoQubitConcurrence_apply`, `QuantumInformation.twoQubitConcurrence_nonneg`,
  `QuantumInformation.twoQubitConcurrence_eq`.
- `QuantumInformation.twoQubitProdEquiv`, `QuantumInformation.twoQubitProdEquiv_def`,
  `QuantumInformation.twoQubitProdEquiv_apply`, `QuantumInformation.twoQubitProdEquiv_symm_apply`,
  `QuantumInformation.twoQubitSpaceEquiv`, `QuantumInformation.twoQubitSpaceEquiv_def`,
  `QuantumInformation.twoQubitSpaceEquiv_apply`, `QuantumInformation.twoQubitSpaceEquiv_symm_apply`,
  `QuantumInformation.qubitSpaceConcurrence`, `QuantumInformation.qubitSpaceConcurrence_def`,
  `QuantumInformation.qubitSpaceConcurrence_apply`,
  `QuantumInformation.qubitSpaceConcurrence_twoQubitSpaceEquiv`,
  `QuantumInformation.qubitSpaceConcurrence_nonneg`,
  `QuantumInformation.qubitSpaceConcurrence_le_one`.
- `QuantumInformation.twoQubitConcurrence_sq_eq_four_mul_det_partialTraceRight`,
  `QuantumInformation.twoQubitConcurrence_sq_add_two_mul_purity`,
  `QuantumInformation.twoQubitConcurrence_sq_eq_two_mul_linearEntropy`,
  `QuantumInformation.twoQubitConcurrence_sq_eq_two_mul_linearEntropy_left`,
  `QuantumInformation.twoQubitConcurrence_le_one`.
- `QuantumInformation.twoQubitConcurrence_tensor_eq_zero`,
  `QuantumInformation.twoQubitConcurrence_eq_zero_iff_exists_tensor`,
  `QuantumInformation.twoQubitConcurrence_eq_one_iff_partialTraceRight`,
  `QuantumInformation.twoQubitConcurrence_bellState`,
  `QuantumInformation.qubitSpaceConcurrence_twoQubitSingletState`,
  `QuantumInformation.qubitSpaceConcurrence_twoQubitTripletState`,
  `QuantumInformation.twoQubitConcurrence_kronecker_unitary`.

## References

* Yusef Maleki, *Stereographic Geometry of Coherence and Which-path Information*,
  arXiv:2106.06884 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace QuantumInformation

/-! ### Section 1: Computational-Basis Conjugation and Spin-Flip Operator -/

section SpinFlip

/-- Componentwise complex conjugation on the computational basis of
`EuclideanSpace ℂ (Fin 2 × Fin 2)`, packaged as an anti-unitary isometric involution. -/
@[expose] noncomputable def twoQubitConj :
    EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) where
  toFun ψ := WithLp.toLp 2 (fun p ↦ starRingEnd ℂ (ψ.ofLp p))
  invFun ψ := WithLp.toLp 2 (fun p ↦ starRingEnd ℂ (ψ.ofLp p))
  left_inv ψ := by ext p; simp
  right_inv ψ := by ext p; simp
  map_add' ψ φ := by ext p; simp
  map_smul' c ψ := by ext p; simp
  norm_map' ψ := by simp [EuclideanSpace.norm_eq]

/-- Definitional expansion of `twoQubitConj`. -/
theorem twoQubitConj_def (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConj ψ = WithLp.toLp 2 (fun p ↦ starRingEnd ℂ (ψ.ofLp p)) :=
  rfl

/-- Coordinatewise evaluation of `twoQubitConj`. -/
@[simp, grind =]
theorem twoQubitConj_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) (p : Fin 2 × Fin 2) :
    (twoQubitConj ψ).ofLp p = starRingEnd ℂ (ψ.ofLp p) :=
  rfl

/-- Componentwise complex conjugation is its own inverse. -/
@[simp]
theorem twoQubitConj_symm : twoQubitConj.symm = twoQubitConj :=
  rfl

/-- Componentwise complex conjugation is an involution. -/
@[simp]
theorem twoQubitConj_twoQubitConj (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConj (twoQubitConj ψ) = ψ := by
  ext p
  simp

/-- Componentwise complex conjugation reverses the complex inner product. -/
theorem inner_twoQubitConj (ψ φ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ⟪twoQubitConj ψ, twoQubitConj φ⟫_ℂ = starRingEnd ℂ ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, twoQubitConj_apply, RCLike.inner_apply, starRingEnd_apply,
    star_star, map_sum, map_mul]

private lemma pauliY_kronecker_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ).ofLp (0, 0) = -ψ.ofLp (1, 1) ∧
    ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ).ofLp (0, 1) = ψ.ofLp (1, 0) ∧
    ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ).ofLp (1, 0) = ψ.ofLp (0, 1) ∧
    ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ).ofLp (1, 1) = -ψ.ofLp (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kronecker_apply, pauliYMat_apply_zero_zero,
      pauliYMat_apply_zero_one, pauliYMat_apply_one_zero, pauliYMat_apply_one_one,
      neg_mul, mul_neg, Complex.I_mul_I]
    ring

private lemma pauliY_kronecker_involutive (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConj ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin
      (twoQubitConj ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ))) = ψ := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [pauliY_kronecker_apply]

/-- Wootters' time-reversal spin-flip operator `ψ ↦ (σ_y ⊗ σ_y) ψ^*` on two-qubit states,
packaged as an anti-unitary isometric involution on `EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
@[expose] noncomputable def twoQubitSpinFlip :
    EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) where
  toFun ψ := twoQubitConj ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ)
  invFun ψ := twoQubitConj ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ)
  left_inv ψ := by exact pauliY_kronecker_involutive ψ
  right_inv ψ := by exact pauliY_kronecker_involutive ψ
  map_add' ψ φ := by simp
  map_smul' c ψ := by simp [map_smulₛₗ]
  norm_map' ψ := by
    change ‖twoQubitConj ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ)‖ = ‖ψ‖
    rw [twoQubitConj.norm_map]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
      pauliY_kronecker_apply, norm_neg]
    ring

/-- Definitional expansion of `twoQubitSpinFlip`. -/
theorem twoQubitSpinFlip_def (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitSpinFlip ψ = twoQubitConj ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ) :=
  rfl

/-- Evaluation of `twoQubitSpinFlip` on a two-qubit state vector. -/
@[grind =]
theorem twoQubitSpinFlip_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitSpinFlip ψ = twoQubitConj ((pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ) :=
  rfl

/-- The spin-flip operator is its own inverse. -/
@[simp]
theorem twoQubitSpinFlip_symm : twoQubitSpinFlip.symm = twoQubitSpinFlip :=
  rfl

/-- Applying the spin-flip operator twice recovers the original state. -/
@[simp]
theorem twoQubitSpinFlip_twoQubitSpinFlip (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitSpinFlip (twoQubitSpinFlip ψ) = ψ :=
  pauliY_kronecker_involutive ψ

/-- The complex spin-flip overlap amplitude
`⟪ψ^*, (σ_y ⊗ σ_y) ψ⟫_ℂ = 2 (ψ_{01} ψ_{10} - ψ_{00} ψ_{11})`. -/
@[expose] noncomputable def twoQubitSpinFlipAmplitude (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) : ℂ :=
  ⟪twoQubitConj ψ, (pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ⟫_ℂ

/-- Definitional expansion of `twoQubitSpinFlipAmplitude`. -/
theorem twoQubitSpinFlipAmplitude_def (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitSpinFlipAmplitude ψ =
      ⟪twoQubitConj ψ, (pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ⟫_ℂ :=
  rfl

/-- Simp-normal expansion of `twoQubitSpinFlipAmplitude`. -/
@[simp, grind =]
theorem twoQubitSpinFlipAmplitude_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitSpinFlipAmplitude ψ =
      ⟪twoQubitConj ψ, (pauliYMat ⊗ₖ pauliYMat).toEuclideanLin ψ⟫_ℂ :=
  rfl

/-- Explicit determinant formula for `twoQubitSpinFlipAmplitude` in computational-basis
coordinates: `twoQubitSpinFlipAmplitude ψ = 2 * (ψ (0, 1) * ψ (1, 0) - ψ (0, 0) * ψ (1, 1))`. -/
theorem twoQubitSpinFlipAmplitude_eq (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitSpinFlipAmplitude ψ = 2 * (ψ (0, 1) * ψ (1, 0) - ψ (0, 0) * ψ (1, 1)) := by
  simp only [twoQubitSpinFlipAmplitude_apply, PiLp.inner_apply, twoQubitConj_apply,
    RCLike.inner_apply, starRingEnd_apply, star_star, Fintype.sum_prod_type, Fin.sum_univ_two,
    pauliY_kronecker_apply]
  ring

/-- Identification of `twoQubitSpinFlipAmplitude ψ` with
the inner product `⟪twoQubitSpinFlip ψ, ψ⟫_ℂ`. -/
theorem inner_twoQubitSpinFlip_left (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ⟪twoQubitSpinFlip ψ, ψ⟫_ℂ = twoQubitSpinFlipAmplitude ψ := by
  simp only [twoQubitSpinFlip_apply, twoQubitSpinFlipAmplitude_eq, PiLp.inner_apply,
    twoQubitConj_apply, RCLike.inner_apply, starRingEnd_apply, star_star, Fintype.sum_prod_type,
    Fin.sum_univ_two, pauliY_kronecker_apply]
  ring

end SpinFlip

/-! ### Section 2: Two-Qubit Concurrence and `QubitSpace 2` Bridge -/

section ConcurrenceDefs

/-- Wootters' two-qubit pure-state concurrence `C(ψ) = ‖⟪ψ^*, (σ_y ⊗ σ_y) ψ⟫_ℂ‖`. -/
@[expose] noncomputable def twoQubitConcurrence (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) : ℝ :=
  ‖twoQubitSpinFlipAmplitude ψ‖

/-- Definitional expansion of `twoQubitConcurrence`. -/
theorem twoQubitConcurrence_def (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConcurrence ψ = ‖twoQubitSpinFlipAmplitude ψ‖ :=
  rfl

/-- Simp-normal expansion of `twoQubitConcurrence`. -/
@[simp, grind =]
theorem twoQubitConcurrence_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConcurrence ψ = ‖twoQubitSpinFlipAmplitude ψ‖ :=
  rfl

/-- Two-qubit concurrence is always nonnegative. -/
theorem twoQubitConcurrence_nonneg (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    0 ≤ twoQubitConcurrence ψ :=
  norm_nonneg _

/-- Explicit coordinate formula for two-qubit concurrence:
`C(ψ) = 2 ‖ψ (0, 1) * ψ (1, 0) - ψ (0, 0) * ψ (1, 1)‖`. -/
theorem twoQubitConcurrence_eq (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConcurrence ψ = 2 * ‖ψ (0, 1) * ψ (1, 0) - ψ (0, 0) * ψ (1, 1)‖ := by
  rw [twoQubitConcurrence_apply, twoQubitSpinFlipAmplitude_eq, norm_mul]
  norm_num

/-- Canonical index equivalence between `Fin 2 × Fin 2` and two-qubit bitstrings `Fin 2 → Bool`. -/
@[expose] def twoQubitProdEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Bool) where
  toFun p := ![finTwoEquiv p.1, finTwoEquiv p.2]
  invFun x := (finTwoEquiv.symm (x 0), finTwoEquiv.symm (x 1))
  left_inv p := by ext <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp

/-- Definitional expansion of `twoQubitProdEquiv`. -/
theorem twoQubitProdEquiv_def :
    twoQubitProdEquiv =
      { toFun := fun p ↦ ![finTwoEquiv p.1, finTwoEquiv p.2]
        invFun := fun x ↦ (finTwoEquiv.symm (x 0), finTwoEquiv.symm (x 1))
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun x ↦ by
          ext i
          fin_cases i <;> simp } :=
  rfl

/-- Evaluation of `twoQubitProdEquiv` on `(a, b) : Fin 2 × Fin 2`. -/
@[simp, grind =]
theorem twoQubitProdEquiv_apply (p : Fin 2 × Fin 2) :
    twoQubitProdEquiv p = ![finTwoEquiv p.1, finTwoEquiv p.2] :=
  rfl

/-- Evaluation of `twoQubitProdEquiv.symm` on a two-qubit bitstring `x : Fin 2 → Bool`. -/
@[simp, grind =]
theorem twoQubitProdEquiv_symm_apply (x : Fin 2 → Bool) :
    twoQubitProdEquiv.symm x = (finTwoEquiv.symm (x 0), finTwoEquiv.symm (x 1)) :=
  rfl

/-- Canonical `ℂ`-linear isometric equivalence between `EuclideanSpace ℂ (Fin 2 × Fin 2)` and
`QubitSpace 2`. -/
@[expose] noncomputable def twoQubitSpaceEquiv :
    EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ[ℂ] QubitSpace 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ twoQubitProdEquiv

/-- Definitional expansion of `twoQubitSpaceEquiv`. -/
theorem twoQubitSpaceEquiv_def :
    twoQubitSpaceEquiv = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ twoQubitProdEquiv :=
  rfl

/-- Coordinatewise evaluation of `twoQubitSpaceEquiv`. -/
@[simp, grind =]
theorem twoQubitSpaceEquiv_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) (x : Fin 2 → Bool) :
    (twoQubitSpaceEquiv ψ).ofLp x = ψ.ofLp (twoQubitProdEquiv.symm x) :=
  rfl

/-- Coordinatewise evaluation of `twoQubitSpaceEquiv.symm`. -/
@[simp, grind =]
theorem twoQubitSpaceEquiv_symm_apply (ψ : QubitSpace 2) (p : Fin 2 × Fin 2) :
    (twoQubitSpaceEquiv.symm ψ).ofLp p = ψ.ofLp (twoQubitProdEquiv p) := by
  rw [twoQubitSpaceEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- Concurrence of a two-qubit state vector `ψ : QubitSpace 2`. -/
@[expose] noncomputable def qubitSpaceConcurrence (ψ : QubitSpace 2) : ℝ :=
  twoQubitConcurrence (twoQubitSpaceEquiv.symm ψ)

/-- Definitional expansion of `qubitSpaceConcurrence`. -/
theorem qubitSpaceConcurrence_def (ψ : QubitSpace 2) :
    qubitSpaceConcurrence ψ = twoQubitConcurrence (twoQubitSpaceEquiv.symm ψ) :=
  rfl

/-- Unfolding expansion of `qubitSpaceConcurrence`. -/
@[grind =]
theorem qubitSpaceConcurrence_apply (ψ : QubitSpace 2) :
    qubitSpaceConcurrence ψ = twoQubitConcurrence (twoQubitSpaceEquiv.symm ψ) :=
  rfl

/-- Compatibility of `qubitSpaceConcurrence` with the isometric equivalence `twoQubitSpaceEquiv`. -/
@[simp, grind =]
theorem qubitSpaceConcurrence_twoQubitSpaceEquiv (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    qubitSpaceConcurrence (twoQubitSpaceEquiv ψ) = twoQubitConcurrence ψ := by
  simp [qubitSpaceConcurrence_apply]

/-- Concurrence on `QubitSpace 2` is always nonnegative. -/
theorem qubitSpaceConcurrence_nonneg (ψ : QubitSpace 2) :
    0 ≤ qubitSpaceConcurrence ψ :=
  twoQubitConcurrence_nonneg _

end ConcurrenceDefs

/-! ### Section 3: Reduced Density Matrix Determinant, Purity, and Linear Entropy -/

section ReducedStateLaws

private lemma twoQubitConcurrence_eq_two_mul_norm_det (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConcurrence ψ = 2 * ‖(Matrix.unflattenBipartite ψ.ofLp).det‖ := by
  rw [twoQubitConcurrence_eq, Matrix.det_fin_two]
  simp only [Matrix.unflattenBipartite_apply]
  have hneg : ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0) =
      -(ψ (0, 1) * ψ (1, 0) - ψ (0, 0) * ψ (1, 1)) := by ring
  rw [hneg, norm_neg]

/-- For any two-qubit state vector `ψ`, the square of its concurrence equals four times the
determinant of its single-qubit reduced density matrix:
`C(ψ)^2 = 4 Re(det(Tr₂ |ψ⟩⟨ψ|))`. -/
theorem twoQubitConcurrence_sq_eq_four_mul_det_partialTraceRight
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConcurrence ψ ^ 2 = 4 * ((Matrix.pureStateDensity ψ).partialTraceRight.det).re := by
  rw [twoQubitConcurrence_eq_two_mul_norm_det, mul_pow, Matrix.pureStateDensity_def,
    Matrix.partialTraceRight_pureVecDensity, Matrix.det_mul, Matrix.det_conjTranspose,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring

private lemma two_mul_det_add_trace_mul_self (M : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * M.det + (M * M).trace = M.trace ^ 2 := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Conservation law relating two-qubit concurrence and single-qubit reduced purity:
`C(ψ)^2 + 2 purity(Tr₂ |ψ⟩⟨ψ|) = 2 ‖ψ‖^4`. -/
theorem twoQubitConcurrence_sq_add_two_mul_purity (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConcurrence ψ ^ 2 + 2 * (Matrix.pureStateDensity ψ).partialTraceRight.purity =
      2 * ‖ψ‖ ^ 4 := by
  set M := (Matrix.pureStateDensity ψ).partialTraceRight
  have htr : M.trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_partialTraceRight, Matrix.trace_pureStateDensity]
    rfl
  have hid := congrArg Complex.re (congrArg (2 * ·) (two_mul_det_add_trace_mul_self M))
  rw [mul_add, ← mul_assoc, htr, ← Complex.ofReal_pow] at hid
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero] at hid
  rw [twoQubitConcurrence_sq_eq_four_mul_det_partialTraceRight, Matrix.purity_apply,
    RCLike.re_to_complex]
  dsimp only [M] at hid ⊢
  nlinarith

/-- For any normalized two-qubit pure state (`‖ψ‖ = 1`), the squared concurrence equals twice the
linear entropy of the right-reduced single-qubit state:
`C(ψ)^2 = 2 linearEntropy(Tr₂ |ψ⟩⟨ψ|)`. -/
theorem twoQubitConcurrence_sq_eq_two_mul_linearEntropy
    {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hψ : ‖ψ‖ = 1) :
    twoQubitConcurrence ψ ^ 2 =
      2 * (Matrix.pureStateDensity ψ).partialTraceRight.linearEntropy := by
  have hpur := twoQubitConcurrence_sq_add_two_mul_purity ψ
  rw [hψ, one_pow, mul_one] at hpur
  rw [Matrix.linearEntropy_def]
  linarith

/-- For any normalized two-qubit pure state (`‖ψ‖ = 1`), the squared concurrence equals twice the
linear entropy of the left-reduced single-qubit state:
`C(ψ)^2 = 2 linearEntropy(Tr₁ |ψ⟩⟨ψ|)`. -/
theorem twoQubitConcurrence_sq_eq_two_mul_linearEntropy_left
    {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hψ : ‖ψ‖ = 1) :
    twoQubitConcurrence ψ ^ 2 =
      2 * (Matrix.pureStateDensity ψ).partialTraceLeft.linearEntropy := by
  rw [twoQubitConcurrence_sq_eq_two_mul_linearEntropy hψ, Matrix.pureStateDensity_def,
    Matrix.linearEntropy_partialTraceRight_pureVecDensity]

/-- Every normalized two-qubit pure state (`‖ψ‖ = 1`) has concurrence at most `1`. -/
theorem twoQubitConcurrence_le_one {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hψ : ‖ψ‖ = 1) :
    twoQubitConcurrence ψ ≤ 1 := by
  have hdm : (Matrix.pureStateDensity ψ).partialTraceRight.IsDensityMatrix :=
    (Matrix.isDensityMatrix_pureStateDensity hψ).partialTraceRight
  have hle : (Matrix.pureStateDensity ψ).partialTraceRight.linearEntropy ≤ 1 - (2 : ℝ)⁻¹ := by
    simpa using hdm.linearEntropy_le
  have hsq : twoQubitConcurrence ψ ^ 2 ≤ 1 := by
    rw [twoQubitConcurrence_sq_eq_two_mul_linearEntropy hψ]
    linarith
  nlinarith [twoQubitConcurrence_nonneg ψ]

/-- Every normalized two-qubit state in `QubitSpace 2` (`‖ψ‖ = 1`) has concurrence at most `1`. -/
theorem qubitSpaceConcurrence_le_one {ψ : QubitSpace 2} (hψ : ‖ψ‖ = 1) :
    qubitSpaceConcurrence ψ ≤ 1 := by
  rw [qubitSpaceConcurrence_apply]
  exact twoQubitConcurrence_le_one (by simpa [LinearIsometryEquiv.norm_map] using hψ)

end ReducedStateLaws

/-! ### Section 4: Product-State Vanishing, Maximal Entanglement, and Local Unitary Invariance -/

section ExtremalAndInvariance

/-- Every tensor-product two-qubit state `u ⊗ v` has concurrence `0`. -/
theorem twoQubitConcurrence_tensor_eq_zero (u v : EuclideanSpace ℂ (Fin 2)) :
    twoQubitConcurrence (WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ u p.1 * v p.2) = 0 := by
  rw [twoQubitConcurrence_eq]
  have hzero : u 0 * v 1 * (u 1 * v 0) - u 0 * v 0 * (u 1 * v 1) = 0 := by ring
  simp [hzero]

/-- **Product-state characterization of vanishing concurrence**: a two-qubit vector `ψ` has
concurrence `0` if and only if it factors as a tensor product `u ⊗ v` of single-qubit vectors. -/
theorem twoQubitConcurrence_eq_zero_iff_exists_tensor (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConcurrence ψ = 0 ↔
      ∃ u v : EuclideanSpace ℂ (Fin 2), ψ = WithLp.toLp 2 fun p ↦ u p.1 * v p.2 := by
  refine ⟨fun hconc ↦ ?_, ?_⟩
  · rw [twoQubitConcurrence_eq, mul_eq_zero, norm_eq_zero, sub_eq_zero] at hconc
    have hdet : ψ (0, 1) * ψ (1, 0) = ψ (0, 0) * ψ (1, 1) := by
      rcases hconc with h2 | hsub
      · norm_num at h2
      · exact hsub
    by_cases h00 : ψ (0, 0) ≠ 0
    · refine ⟨WithLp.toLp 2 ![1, ψ (1, 0) / ψ (0, 0)], WithLp.toLp 2 ![ψ (0, 0), ψ (0, 1)], ?_⟩
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
      · field_simp [h00]
      · field_simp [h00]
        linear_combination -hdet
    · push Not at h00
      rw [h00, zero_mul, mul_eq_zero] at hdet
      rcases hdet with h01 | h10
      · refine ⟨WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![ψ (1, 0), ψ (1, 1)], ?_⟩
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [h00, h01]
      · refine ⟨WithLp.toLp 2 ![ψ (0, 1), ψ (1, 1)], WithLp.toLp 2 ![0, 1], ?_⟩
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [h00, h10]
  · rintro ⟨u, v, rfl⟩
    exact twoQubitConcurrence_tensor_eq_zero u v

/-- **Maximal-entanglement characterization**: a normalized two-qubit pure state (`‖ψ‖ = 1`) has
concurrence `1` if and only if its reduced density matrix is the maximally mixed state `(2⁻¹) • 1`.
-/
theorem twoQubitConcurrence_eq_one_iff_partialTraceRight
    {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hψ : ‖ψ‖ = 1) :
    twoQubitConcurrence ψ = 1 ↔
      (Matrix.pureStateDensity ψ).partialTraceRight =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  set ρA := (Matrix.pureStateDensity ψ).partialTraceRight
  refine ⟨fun hconc ↦ ?_, fun hmix ↦ ?_⟩
  · have hpur : ρA.purity = 1 / 2 := by
      have hlaw := twoQubitConcurrence_sq_add_two_mul_purity ψ
      rw [hconc, hψ, one_pow, one_pow, mul_one] at hlaw
      linarith
    have htr : ρA.trace = 1 := by
      simp [ρA, Matrix.trace_partialTraceRight, Matrix.trace_pureStateDensity, hψ]
    have hHerm : ρA.IsHermitian :=
      (Matrix.pureStateDensity_posSemidef ψ).partialTraceRight.isHermitian
    set B : Matrix (Fin 2) (Fin 2) ℂ := ρA - (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hBHerm : B.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hHerm.eq, star_trivial]
    have hBB : B * Bᴴ = ρA * ρA - ρA + (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hBHerm.eq]
      simp only [B, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp [Complex.real_smul]
      ring
    have hsum0 : ∑ i : Fin 2, ∑ j : Fin 2, ‖B i j‖ ^ 2 = 0 := by
      have htrBB : ((B * Bᴴ).trace).re = 0 := by
        rw [hBB, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, htr]
        have hpur_re : ((ρA * ρA).trace).re = 1 / 2 := by
          simpa [Matrix.purity_apply] using hpur
        simp only [Complex.add_re, Complex.sub_re, hpur_re, Complex.one_re, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Nat.cast_ofNat, Complex.re_ofNat,
          Complex.im_ofNat, mul_zero, sub_zero]
        norm_num
      have htr_norm : ((B * Bᴴ).trace).re = ∑ i : Fin 2, ∑ j : Fin 2, ‖B i j‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      linarith
    have hB0 : B = 0 := by
      ext i j
      have hi : ∑ k : Fin 2, ‖B i k‖ ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) |>.mp
          hsum0 i (Finset.mem_univ i)
      have hij : ‖B i j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg _) |>.mp hi j (Finset.mem_univ j)
      simpa using hij
    exact sub_eq_zero.mp hB0
  · have hpur : ρA.purity = 1 / 2 := by
      rw [hmix]
      simp [one_div]
    have hlaw := twoQubitConcurrence_sq_add_two_mul_purity ψ
    rw [hpur, hψ, one_pow] at hlaw
    have hsq : twoQubitConcurrence ψ ^ 2 = 1 := by linarith
    nlinarith [twoQubitConcurrence_nonneg ψ]

private lemma inv_abs_sqrt_two_mul_self :
    |Real.sqrt 2|⁻¹ * |Real.sqrt 2|⁻¹ = 2⁻¹ := by
  rw [abs_of_nonneg (Real.sqrt_nonneg 2), ← mul_inv, Real.mul_self_sqrt (by norm_num)]

/-- The canonical Bell state `(|00⟩ + |11⟩) / √2` has concurrence `1`. -/
theorem twoQubitConcurrence_bellState :
    twoQubitConcurrence (WithLp.toLp 2 Matrix.bellState) = 1 := by
  rw [twoQubitConcurrence_eq]
  simp [Matrix.bellState_apply, inv_abs_sqrt_two_mul_self]

/-- The two-qubit spin singlet state `(|01⟩ - |10⟩) / √2` has concurrence `1`. -/
theorem qubitSpaceConcurrence_twoQubitSingletState :
    qubitSpaceConcurrence twoQubitSingletState = 1 := by
  rw [qubitSpaceConcurrence_apply, twoQubitConcurrence_eq]
  have h0 : finTwoEquiv 0 = false := rfl
  have h1 : finTwoEquiv 1 = true := rfl
  simp [twoQubitSingletState_def, ket_apply, h0, h1, inv_abs_sqrt_two_mul_self]

/-- The symmetric two-qubit entangled triplet state `(|01⟩ + |10⟩) / √2` has concurrence `1`. -/
theorem qubitSpaceConcurrence_twoQubitTripletState :
    qubitSpaceConcurrence twoQubitTripletState = 1 := by
  rw [qubitSpaceConcurrence_apply, twoQubitConcurrence_eq]
  have h0 : finTwoEquiv 0 = false := rfl
  have h1 : finTwoEquiv 1 = true := rfl
  simp [twoQubitTripletState_def, ket_apply, h0, h1, inv_abs_sqrt_two_mul_self]

private lemma unflattenBipartite_kronecker_toEuclideanLin (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    Matrix.unflattenBipartite ((M₁ ⊗ₖ M₂).toEuclideanLin ψ).ofLp =
      M₁ * Matrix.unflattenBipartite ψ.ofLp * M₂ᵀ := by
  ext i j
  simp only [Matrix.unflattenBipartite_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  ring

private lemma norm_det_unitaryGroup (U : Matrix.unitaryGroup (Fin 2) ℂ) : ‖U.val.det‖ = 1 := by
  have hu : U.val * U.valᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
  have hdet : U.val.det * star U.val.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hu, Matrix.det_one]
  have hsq : ‖U.val.det‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hdet
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg U.val.det]

/-- **Local unitary invariance of two-qubit concurrence**: for any single-qubit unitaries
`U₁, U₂ ∈ U(2)` and any two-qubit state `ψ`, `C((U₁ ⊗ U₂) ψ) = C(ψ)`. -/
theorem twoQubitConcurrence_kronecker_unitary (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    twoQubitConcurrence ((U₁.val ⊗ₖ U₂.val).toEuclideanLin ψ) = twoQubitConcurrence ψ := by
  rw [twoQubitConcurrence_eq_two_mul_norm_det, twoQubitConcurrence_eq_two_mul_norm_det,
    unflattenBipartite_kronecker_toEuclideanLin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, norm_mul, norm_mul, norm_det_unitaryGroup U₁,
    norm_det_unitaryGroup U₂, one_mul, mul_one]

end ExtremalAndInvariance

end QuantumInformation
