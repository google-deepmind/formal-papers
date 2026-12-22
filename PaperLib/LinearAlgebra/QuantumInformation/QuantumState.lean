module

public import PaperLib.LinearAlgebra.QuantumInformation.QubitGates
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Pure-State Operator Actions, Rank-One Projectors, and Canonical States

This module develops the linear action of `n`-qubit matrices on `QubitSpace n`, rank-one pure-state
density projectors, and canonical multi-qubit benchmark states under standard Lean axioms:

1. Matrix linear action `matAction` on `QubitSpace n`, computational-basis evaluation, adjoint
   inner-product pairing, and unitary norm preservation.
2. Rank-one outer-product projectors `ketProj`, Hermiticity, positive semidefiniteness, trace, and
   unitary equivariance.
3. Canonical multi-qubit states (`ketZero`, `ketPlus`, `tState`, `tensorKet`, `tStatePow`,
   `maxEntangledState`), normalization, and tensor-product compatibility.

## Main definitions

- `PaperLib.QuantumInformation.matAction`, `PaperLib.QuantumInformation.ketProj`.
- `PaperLib.QuantumInformation.ketZero`, `PaperLib.QuantumInformation.ketPlus`,
  `PaperLib.QuantumInformation.tState`, `PaperLib.QuantumInformation.tensorKet`,
  `PaperLib.QuantumInformation.tStatePow`, `PaperLib.QuantumInformation.maxEntangledState`.

## Main results

- `PaperLib.QuantumInformation.matAction_mul`, `PaperLib.QuantumInformation.inner_matAction_left`,
  `PaperLib.QuantumInformation.norm_matAction_of_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.isNormalizedState_matAction_of_mem_unitaryGroup`.
- `PaperLib.QuantumInformation.ketProj_isHermitian`,
  `PaperLib.QuantumInformation.ketProj_posSemidef`,
  `PaperLib.QuantumInformation.trace_ketProj`,
  `PaperLib.QuantumInformation.ketProj_matAction`,
  `PaperLib.QuantumInformation.trace_ketProj_mul`.
- `PaperLib.QuantumInformation.inner_tensorKet`, `PaperLib.QuantumInformation.norm_tensorKet`,
  `PaperLib.QuantumInformation.matAction_tensorMat_tensorKet`,
  `PaperLib.QuantumInformation.ketProj_tensorKet`,
  `PaperLib.QuantumInformation.isNormalizedState_tStatePow`,
  `PaperLib.QuantumInformation.maxEntangledState_eq_sum_tensorKet`,
  `PaperLib.QuantumInformation.isNormalizedState_maxEntangledState`.

## References

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010, ISBN 978-1-107-00217-3, Chapter 2.
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace PaperLib
namespace QuantumInformation

section StateAction

/-- Linear action of a multi-qubit matrix `M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ` on
`QubitSpace n`, defined via `Matrix.toEuclideanLin`. -/
noncomputable def matAction {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin M

/-- Definitional expansion of `matAction`. -/
lemma matAction_def {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    matAction M = Matrix.toEuclideanLin M := by rfl

/-- Coordinate evaluation of `matAction M ψ`. -/
@[simp, grind =]
lemma matAction_apply {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ : QubitSpace n) (x : Fin n → Bool) :
    (matAction M ψ).ofLp x = ∑ y, M x y * ψ.ofLp y := by
  simp [matAction_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Action of the zero matrix is the zero linear map. -/
@[simp]
lemma matAction_zero {n : ℕ} :
    matAction (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
  ext ψ x; simp

/-- Action of the identity matrix is the identity linear map on `QubitSpace n`. -/
@[simp]
theorem matAction_one {n : ℕ} :
    matAction (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = LinearMap.id :=
  Matrix.toLpLin_one 2

/-- `matAction` turns matrix multiplication into linear map composition. -/
theorem matAction_mul {n : ℕ} (M N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    matAction (M * N) = matAction M ∘ₗ matAction N :=
  Matrix.toLpLin_mul_same 2 M N

/-- Action of a matrix `M` on a computational basis ket `ket y`. -/
theorem matAction_ket {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y : Fin n → Bool) :
    matAction M (ket y) = ∑ x, M x y • ket x := by
  ext z; simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate evaluation of `matAction M (ket y)`. -/
lemma matAction_ket_apply {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y x : Fin n → Bool) :
    (matAction M (ket y)).ofLp x = M x y := by
  simp

/-- Adjoint relation on `QubitSpace n`: `⟪matAction M ψ, φ⟫_ℂ = ⟪ψ, matAction Mᴴ φ⟫_ℂ`. -/
theorem inner_matAction_left {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ φ : QubitSpace n) :
    ⟪matAction M ψ, φ⟫_ℂ = ⟪ψ, matAction Mᴴ φ⟫_ℂ := by
  simp only [PiLp.inner_apply, matAction_apply, RCLike.inner_apply, map_sum, map_mul,
    Matrix.conjTranspose_apply, Complex.star_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Right-adjoint relation on `QubitSpace n`: `⟪ψ, matAction M φ⟫_ℂ = ⟪matAction Mᴴ ψ, φ⟫_ℂ`. -/
theorem inner_matAction_right {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ φ : QubitSpace n) :
    ⟪ψ, matAction M φ⟫_ℂ = ⟪matAction Mᴴ ψ, φ⟫_ℂ := by
  simpa using (inner_matAction_left Mᴴ ψ φ).symm

/-- Unitary matrices preserve the Euclidean norm under `matAction`. -/
@[simp]
theorem norm_matAction_of_mem_unitaryGroup {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    ‖matAction U ψ‖ = ‖ψ‖ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  have hsq : ‖matAction U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_matAction_left,
      ← LinearMap.comp_apply, ← matAction_mul, hU, matAction_one, LinearMap.id_apply]
  nlinarith [norm_nonneg (matAction U ψ), norm_nonneg ψ]

/-- Unitary matrices preserve normalized quantum states under `matAction`. -/
theorem isNormalizedState_matAction_of_mem_unitaryGroup {n : ℕ}
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    IsNormalizedState (matAction U ψ) := by
  rw [isNormalizedState_iff] at hψ ⊢
  rw [norm_matAction_of_mem_unitaryGroup hU, hψ]

/-- Rank-one outer product matrix $|\psi\rangle\langle\psi|$ of a state vector
`ψ : QubitSpace n`. -/
noncomputable def ketProj {n : ℕ} (ψ : QubitSpace n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)

/-- Definitional expansion of `ketProj`. -/
lemma ketProj_def {n : ℕ} (ψ : QubitSpace n) :
    ketProj ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by rfl

/-- Entrywise evaluation of `ketProj ψ`. -/
@[simp, grind =]
lemma ketProj_apply {n : ℕ} (ψ : QubitSpace n) (x y : Fin n → Bool) :
    ketProj ψ x y = ψ.ofLp x * starRingEnd ℂ (ψ.ofLp y) := by rfl

/-- Every pure-state projector `ketProj ψ` is Hermitian. -/
theorem ketProj_isHermitian {n : ℕ} (ψ : QubitSpace n) : (ketProj ψ).IsHermitian := by
  ext x y; simp [mul_comm]

/-- Every pure-state projector `ketProj ψ` is positive semidefinite. -/
theorem ketProj_posSemidef {n : ℕ} (ψ : QubitSpace n) : (ketProj ψ).PosSemidef := by
  rw [ketProj_def]; exact Matrix.posSemidef_vecMulVec_self_star ψ.ofLp

/-- Trace of `ketProj ψ` equals $(\|\psi\| : \mathbb{C})^2$. -/
theorem trace_ketProj {n : ℕ} (ψ : QubitSpace n) : (ketProj ψ).trace = (‖ψ‖ : ℂ) ^ 2 := by
  have htr : (ketProj ψ).trace = ⟪ψ, ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [htr]
  have hre : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
    change RCLike.re ⟪ψ, ψ⟫_ℂ = ‖ψ‖ ^ 2
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have him : (⟪ψ, ψ⟫_ℂ).im = 0 := by
    change RCLike.im ⟪ψ, ψ⟫_ℂ = 0
    exact inner_self_im ψ
  apply Complex.ext
  · simp
  · simp

/-- Trace of `ketProj ψ` equals `1` when `ψ` is normalized. -/
theorem trace_ketProj_of_isNormalizedState {n : ℕ} {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) : (ketProj ψ).trace = 1 := by
  rw [isNormalizedState_iff] at hψ
  rw [trace_ketProj, hψ, Complex.ofReal_one, one_pow]

/-- Equivariance of `ketProj` under `matAction`: `ketProj (matAction M ψ) = M * ketProj ψ * Mᴴ`.
-/
theorem ketProj_matAction {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ : QubitSpace n) :
    ketProj (matAction M ψ) = M * ketProj ψ * Mᴴ := by
  ext x y
  simp only [ketProj_apply, matAction_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum, map_mul, Complex.star_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Trace pairing of `ketProj ψ` with a matrix `M`: `(ketProj ψ * M).trace = ⟪ψ, matAction M ψ⟫_ℂ`.
-/
theorem trace_ketProj_mul {n : ℕ} (ψ : QubitSpace n)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (ketProj ψ * M).trace = ⟪ψ, matAction M ψ⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketProj_apply, dotProduct,
    matAction_apply, Pi.star_apply, Complex.star_def]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Symmetric trace pairing `(M * ketProj ψ).trace = ⟪ψ, matAction M ψ⟫_ℂ`. -/
theorem trace_mul_ketProj {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ : QubitSpace n) :
    (M * ketProj ψ).trace = ⟪ψ, matAction M ψ⟫_ℂ := by
  rw [Matrix.trace_mul_comm, trace_ketProj_mul]

/-- The $n$-qubit computational zero state $|0\rangle^{\otimes n}$. -/
noncomputable def ketZero (n : ℕ) : QubitSpace n := ket fun _ ↦ false

/-- Definitional expansion of `ketZero`. -/
lemma ketZero_def (n : ℕ) : ketZero n = ket fun _ ↦ false := by rfl

/-- Coordinate evaluation of `ketZero n`. -/
@[simp, grind =]
lemma ketZero_apply (n : ℕ) (x : Fin n → Bool) :
    (ketZero n).ofLp x = if x = fun _ ↦ false then 1 else 0 := by
  rw [ketZero_def, ket_apply]

/-- `ketZero n` is a normalized state for every `n`. -/
theorem isNormalizedState_ketZero (n : ℕ) : IsNormalizedState (ketZero n) := by
  rw [isNormalizedState_iff, ketZero_def]
  simp [ket]

/-- The $n$-qubit plus state $|+\rangle^{\otimes n} = H^{\otimes n}|0\rangle^{\otimes n}$. -/
noncomputable def ketPlus (n : ℕ) : QubitSpace n :=
  matAction (piKronecker fun _ ↦ hadamardBoolMat) (ketZero n)

/-- Definitional expansion of `ketPlus`. -/
lemma ketPlus_def (n : ℕ) :
    ketPlus n = matAction (piKronecker fun _ ↦ hadamardBoolMat) (ketZero n) := by rfl

/-- Coordinate evaluation of `ketPlus n`. -/
@[simp, grind =]
lemma ketPlus_apply (n : ℕ) (x : Fin n → Bool) :
    (ketPlus n).ofLp x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n := by
  rw [ketPlus_def, matAction_apply, Finset.sum_eq_single (fun _ ↦ false)]
  · simp [ketZero_apply]
  · intro y _ hy; simp [ketZero_apply, hy]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma piKronecker_mem_unitaryGroup {n : ℕ} {U : Fin n → Matrix Bool Bool ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup Bool ℂ) :
    piKronecker U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, piKronecker_conjTranspose,
    piKronecker_mul]
  have h1 : (fun i ↦ U i * (U i)ᴴ) = fun _ ↦ 1 := by
    ext i b c
    have hi := hU i
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hi
    rw [hi]
  rw [h1]
  exact piKronecker_one

/-- `ketPlus n` is a normalized state for every `n`. -/
theorem isNormalizedState_ketPlus (n : ℕ) : IsNormalizedState (ketPlus n) := by
  rw [ketPlus_def]
  exact isNormalizedState_matAction_of_mem_unitaryGroup
    (piKronecker_mem_unitaryGroup fun _ ↦ hadamardBoolMat_mem_unitaryGroup)
    (isNormalizedState_ketZero n)

/-- Single-qubit $T$-magic state $|T\rangle = T|+\rangle \in \mathrm{QubitSpace}(1)$. -/
noncomputable def tState : QubitSpace 1 :=
  matAction (qubitEmbedMat 0 tGateMat) (ketPlus 1)

/-- Definitional expansion of `tState`. -/
lemma tState_def : tState = matAction (qubitEmbedMat 0 tGateMat) (ketPlus 1) := by rfl

/-- Coordinate evaluation of `tState`. -/
@[simp, grind =]
lemma tState_apply (x : Fin 1 → Bool) :
    tState.ofLp x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (if x 0 then Complex.exp (Complex.I * Real.pi / 4) else 1) := by
  rw [tState_def, matAction_apply, Finset.sum_eq_single x]
  · simp [Fin.fin_one_eq_zero, mul_comm]
  · intro y _ hy
    have h0 : x 0 ≠ y 0 := fun h ↦ hy (funext fun j ↦ by rw [Fin.fin_one_eq_zero j, h])
    simp [Fin.fin_one_eq_zero, h0]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `tState` is a normalized state. -/
theorem isNormalizedState_tState : IsNormalizedState tState := by
  rw [tState_def]
  exact isNormalizedState_matAction_of_mem_unitaryGroup
    (qubitEmbedMat_mem_unitaryGroup 0 tGateMat_mem_unitaryGroup)
    (isNormalizedState_ketPlus 1)

/-- Tensor product $|\psi\rangle \otimes |\varphi\rangle \in \mathrm{QubitSpace}(n + m)$ of
`ψ : QubitSpace n` and `φ : QubitSpace m`. -/
def tensorKet {n m : ℕ} (ψ : QubitSpace n) (φ : QubitSpace m) : QubitSpace (n + m) :=
  WithLp.toLp 2 fun x ↦ ψ.ofLp (splitBitEquiv n m x).1 * φ.ofLp (splitBitEquiv n m x).2

/-- Definitional expansion of `tensorKet`. -/
lemma tensorKet_def {n m : ℕ} (ψ : QubitSpace n) (φ : QubitSpace m) :
    tensorKet ψ φ =
      WithLp.toLp 2 fun x ↦ ψ.ofLp (splitBitEquiv n m x).1 * φ.ofLp (splitBitEquiv n m x).2 := by
  rfl

/-- Coordinate evaluation of `tensorKet ψ φ`. -/
@[simp, grind =]
lemma tensorKet_apply {n m : ℕ} (ψ : QubitSpace n) (φ : QubitSpace m)
    (x : Fin (n + m) → Bool) :
    (tensorKet ψ φ).ofLp x =
      ψ.ofLp (fun i ↦ x (Fin.castAdd m i)) * φ.ofLp (fun j ↦ x (Fin.natAdd n j)) := by rfl

/-- Tensor product of computational basis kets equals the ket of the appended bitstring. -/
theorem tensorKet_ket {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    tensorKet (ket x) (ket y) = ket (Fin.append x y) := by
  ext z
  rw [tensorKet_apply, ket_apply, ket_apply, ket_apply]
  have hiff : ((fun i ↦ z (Fin.castAdd m i)) = x ∧ (fun j ↦ z (Fin.natAdd n j)) = y) ↔
      z = Fin.append x y := by
    constructor
    · rintro ⟨hx, hy⟩
      change z = (splitBitEquiv n m).symm (x, y)
      rw [(splitBitEquiv n m).eq_symm_apply]
      exact Prod.ext hx hy
    · rintro rfl
      exact ⟨funext fun i ↦ Fin.append_left x y i, funext fun j ↦ Fin.append_right x y j⟩
  by_cases h : z = Fin.append x y
  · simp [h]
  · have hnot := mt hiff.mp h
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · simp [h, h1]
    · simp [h, h2]

/-- Inner product of tensor kets factors as the product of inner products. -/
theorem inner_tensorKet {n m : ℕ} (ψ₁ ψ₂ : QubitSpace n) (φ₁ φ₂ : QubitSpace m) :
    ⟪tensorKet ψ₁ φ₁, tensorKet ψ₂ φ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← Equiv.sum_comp (splitBitEquiv n m).symm]
  have hsplit : ∀ p : (Fin n → Bool) × (Fin m → Bool),
      (tensorKet ψ₂ φ₂).ofLp ((splitBitEquiv n m).symm p) *
          starRingEnd ℂ ((tensorKet ψ₁ φ₁).ofLp ((splitBitEquiv n m).symm p)) =
        (ψ₂.ofLp p.1 * starRingEnd ℂ (ψ₁.ofLp p.1)) *
          (φ₂.ofLp p.2 * starRingEnd ℂ (φ₁.ofLp p.2)) := by
    intro p
    simp only [tensorKet_apply, splitBitEquiv_symm_apply, map_mul]
    have h1 : (fun i ↦ Fin.append p.1 p.2 (Fin.castAdd m i)) = p.1 :=
      funext fun i ↦ Fin.append_left p.1 p.2 i
    have h2 : (fun j ↦ Fin.append p.1 p.2 (Fin.natAdd n j)) = p.2 :=
      funext fun j ↦ Fin.append_right p.1 p.2 j
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl fun p _ ↦ hsplit p, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Norm of `tensorKet ψ φ` is the product `‖ψ‖ * ‖φ‖`. -/
@[simp]
theorem norm_tensorKet {n m : ℕ} (ψ : QubitSpace n) (φ : QubitSpace m) :
    ‖tensorKet ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorKet ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), inner_tensorKet]
    change (⟪ψ, ψ⟫_ℂ * ⟪φ, φ⟫_ℂ).re = (⟪ψ, ψ⟫_ℂ).re * (⟪φ, φ⟫_ℂ).re
    have himψ : (⟪ψ, ψ⟫_ℂ).im = 0 := by change RCLike.im ⟪ψ, ψ⟫_ℂ = 0; exact inner_self_im ψ
    have himφ : (⟪φ, φ⟫_ℂ).im = 0 := by change RCLike.im ⟪φ, φ⟫_ℂ = 0; exact inner_self_im φ
    rw [Complex.mul_re, himψ, himφ, mul_zero, sub_zero]
  nlinarith [norm_nonneg (tensorKet ψ φ), mul_nonneg (norm_nonneg ψ) (norm_nonneg φ)]

/-- Tensor product of normalized states is a normalized state. -/
theorem isNormalizedState_tensorKet {n m : ℕ} {ψ : QubitSpace n} {φ : QubitSpace m}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    IsNormalizedState (tensorKet ψ φ) := by
  rw [isNormalizedState_iff] at hψ hφ ⊢
  rw [norm_tensorKet, hψ, hφ, mul_one]

/-- Compatibility of `matAction`, `tensorMat`, and `tensorKet`:
`(A ⊗ B)(ψ ⊗ φ) = (A ψ) ⊗ (B φ)`. -/
theorem matAction_tensorMat_tensorKet {n m : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (ψ : QubitSpace n) (φ : QubitSpace m) :
    matAction (tensorMat A B) (tensorKet ψ φ) =
      tensorKet (matAction A ψ) (matAction B φ) := by
  ext x
  rw [matAction_apply, tensorKet_apply, matAction_apply, matAction_apply,
    ← Equiv.sum_comp (splitBitEquiv n m).symm]
  have hterm : ∀ p : (Fin n → Bool) × (Fin m → Bool),
      tensorMat A B x ((splitBitEquiv n m).symm p) *
          (tensorKet ψ φ).ofLp ((splitBitEquiv n m).symm p) =
        (A (fun i ↦ x (Fin.castAdd m i)) p.1 * ψ.ofLp p.1) *
          (B (fun j ↦ x (Fin.natAdd n j)) p.2 * φ.ofLp p.2) := by
    intro p
    rw [tensorMat_apply, tensorKet_apply, splitBitEquiv_symm_apply]
    have h1 : (fun i ↦ Fin.append p.1 p.2 (Fin.castAdd m i)) = p.1 :=
      funext fun i ↦ Fin.append_left p.1 p.2 i
    have h2 : (fun j ↦ Fin.append p.1 p.2 (Fin.natAdd n j)) = p.2 :=
      funext fun j ↦ Fin.append_right p.1 p.2 j
    rw [h1, h2]
    ring
  simp_rw [hterm, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Compatibility of `ketProj`, `tensorKet`, and `tensorMat`:
`ketProj (ψ ⊗ φ) = tensorMat (ketProj ψ) (ketProj φ)`. -/
theorem ketProj_tensorKet {n m : ℕ} (ψ : QubitSpace n) (φ : QubitSpace m) :
    ketProj (tensorKet ψ φ) = tensorMat (ketProj ψ) (ketProj φ) := by
  ext x y
  simp only [ketProj_apply, tensorMat_apply, tensorKet_apply, map_mul]
  ring

/-- $s$-fold tensor power $|T\rangle^{\otimes s} \in \mathrm{QubitSpace}(s)$ of the $T$-magic
state. -/
noncomputable def tStatePow (s : ℕ) : QubitSpace s :=
  matAction (piKronecker fun _ ↦ tGateMat) (ketPlus s)

/-- Definitional expansion of `tStatePow`. -/
lemma tStatePow_def (s : ℕ) :
    tStatePow s = matAction (piKronecker fun _ ↦ tGateMat) (ketPlus s) := by rfl

/-- Coordinate evaluation of `tStatePow s`. -/
@[simp, grind =]
lemma tStatePow_apply (s : ℕ) (x : Fin s → Bool) :
    (tStatePow s).ofLp x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ s *
        ∏ i, if x i then Complex.exp (Complex.I * Real.pi / 4) else 1 := by
  rw [tStatePow_def, matAction_apply, Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hprod : (∏ j : Fin s, tGateMat (x j) (y j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) <| by simp [hi.symm]
    rw [piKronecker_apply, hprod, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Coordinate-product representation of `tStatePow s` in terms of `tState`. -/
theorem tStatePow_eq_prod_tState (s : ℕ) (x : Fin s → Bool) :
    (tStatePow s).ofLp x = ∏ i, tState.ofLp (fun _ ↦ x i) := by
  simp only [tStatePow_apply, tState_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Tensor multiplicativity of `tStatePow`. -/
theorem tStatePow_add (s t : ℕ) :
    tStatePow (s + t) = tensorKet (tStatePow s) (tStatePow t) := by
  ext x; simp only [tStatePow_apply, tensorKet_apply, pow_add, Fin.prod_univ_add]; ring

/-- `tStatePow s` is a normalized state for every `s`. -/
theorem isNormalizedState_tStatePow (s : ℕ) : IsNormalizedState (tStatePow s) := by
  rw [tStatePow_def]
  exact isNormalizedState_matAction_of_mem_unitaryGroup
    (piKronecker_mem_unitaryGroup fun _ ↦ tGateMat_mem_unitaryGroup)
    (isNormalizedState_ketPlus s)

/-- Maximally entangled $2n$-qubit state
$|\Phi^+\rangle_n = 2^{-n/2} \sum_{x \in \{0,1\}^n} |x\rangle \otimes |x\rangle$. -/
noncomputable def maxEntangledState (n : ℕ) : QubitSpace (n + n) :=
  WithLp.toLp 2 fun z ↦
    if (splitBitEquiv n n z).1 = (splitBitEquiv n n z).2 then
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n
    else 0

/-- Definitional expansion of `maxEntangledState`. -/
lemma maxEntangledState_def (n : ℕ) :
    maxEntangledState n =
      WithLp.toLp 2 fun z ↦
        if (splitBitEquiv n n z).1 = (splitBitEquiv n n z).2 then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n
        else 0 := by rfl

/-- Coordinate evaluation of `maxEntangledState n`. -/
@[simp, grind =]
lemma maxEntangledState_apply (n : ℕ) (z : Fin (n + n) → Bool) :
    (maxEntangledState n).ofLp z =
      if (fun i ↦ z (Fin.castAdd n i)) = (fun j ↦ z (Fin.natAdd n j)) then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n
      else 0 := by rfl

/-- Sum-over-basis representation of `maxEntangledState n`. -/
theorem maxEntangledState_eq_sum_tensorKet (n : ℕ) :
    maxEntangledState n =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n •
        ∑ x : Fin n → Bool, tensorKet (ket x) (ket x) := by
  ext z
  simp only [maxEntangledState_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, tensorKet_ket, ket_apply]
  let p := splitBitEquiv n n z
  have hiff (x : Fin n → Bool) : z = Fin.append x x ↔ p = (x, x) := by
    change z = (splitBitEquiv n n).symm (x, x) ↔ splitBitEquiv n n z = (x, x)
    exact (splitBitEquiv n n).eq_symm_apply
  by_cases h : (fun i ↦ z (Fin.castAdd n i)) = (fun j ↦ z (Fin.natAdd n j))
  · have hp : p.1 = p.2 := h
    simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single p.1]
    · simp [eq_true ((hiff p.1).mpr (Prod.ext rfl hp.symm))]
    · intro x _ hx
      exact ite_eq_right_iff.mpr fun hzx ↦
        absurd (congrArg Prod.fst ((hiff x).mp hzx)).symm hx
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero, mul_zero]
    intro x _
    exact ite_eq_right_iff.mpr fun hzx ↦
      absurd ((congrArg Prod.fst ((hiff x).mp hzx)).trans
        (congrArg Prod.snd ((hiff x).mp hzx)).symm) h

/-- `maxEntangledState n` is a normalized state for every `n`. -/
theorem isNormalizedState_maxEntangledState (n : ℕ) :
    IsNormalizedState (maxEntangledState n) := by
  rw [isNormalizedState_iff]
  have hsq : ‖maxEntangledState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (splitBitEquiv n n).symm]
    have hterm : ∀ p : (Fin n → Bool) × (Fin n → Bool),
        ‖(maxEntangledState n).ofLp ((splitBitEquiv n n).symm p)‖ ^ 2 =
          if p.1 = p.2 then ((1 / 2 : ℝ) ^ n) else 0 := by
      intro p
      rw [maxEntangledState_apply]
      have h1 : (fun i ↦ (splitBitEquiv n n).symm p (Fin.castAdd n i)) = p.1 :=
        funext fun i ↦ Fin.append_left p.1 p.2 i
      have h2 : (fun j ↦ (splitBitEquiv n n).symm p (Fin.natAdd n j)) = p.2 :=
        funext fun j ↦ Fin.append_right p.1 p.2 j
      rw [h1, h2]
      split_ifs
      · rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          ← pow_mul, mul_comm n 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div]
      · simp
    simp_rw [hterm, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]; norm_num
  nlinarith [norm_nonneg (maxEntangledState n)]

end StateAction

private theorem cnotMat_fin_two_witness :
    matAction (cnotMat (0 : Fin 2) 1 (by decide)) (ket ![true, false]) = ket ![true, true] ∧
      matAction (cnotMat (0 : Fin 2) 1 (by decide)) (ket ![false, true]) = ket ![false, true] := by
  constructor <;> ext x <;>
    · rw [matAction_ket_apply, cnotMat_apply, ket_apply,
        show x = ![x 0, x 1] from funext fun i ↦ by fin_cases i <;> rfl]
      cases x 0 <;> cases x 1 <;>
        simp [funext_iff, Fin.forall_fin_two, bitFlip_apply]

end QuantumInformation
end PaperLib
