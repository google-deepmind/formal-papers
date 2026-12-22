module

public import PaperLib.Optimization.Conic.Duality
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Hermitian Frobenius Space, PSD Cones, Partial-Trace Adjointness, and Hermitian SDP

Real Hilbert-space and conic-duality infrastructure for complex Hermitian semidefinite programming,
instantiating `PaperLib.Optimization.Conic.Duality` on `Matrix.HermFrobenius n` and
`ProperCone.hermPsdCone n`.

## Main declarations

- `Matrix.HermFrobenius`, `Matrix.HermFrobenius.toMatrix`, `Matrix.HermFrobenius.ofIsHermitian`,
  `Matrix.HermFrobenius.outerSelf`, `Matrix.hermTraceInner`,
  `Matrix.IsHermitian.posSemidef_iff_forall_hermTraceInner_nonneg`.
- `ProperCone.hermPsdCone`, `ProperCone.innerDual_hermPsdCone`, `ProperCone.isSelfDual_hermPsdCone`,
  `ProperCone.isRegular_hermPsdCone`, `ProperCone.mem_interior_hermPsdCone_iff`.
- `Matrix.hermTraceInner_one_kronecker_left`, `Matrix.HermFrobenius.partialTraceLeftCLM`,
  `Matrix.HermFrobenius.oneKroneckerCLM`,
  `Matrix.HermFrobenius.adjoint_partialTraceLeftCLM_eq_oneKroneckerCLM`.
- `ProperCone.piHermPsdCone`, `ProperCone.innerDual_piHermPsdCone`,
  `ProperCone.mem_interior_piHermPsdCone_iff`.
- `HermitianSDP`, `HermitianSDP.primalMap`, `HermitianSDP.dualAdjoint`,
  `HermitianSDP.dualOptVal_eq_primalOptVal_of_slater`,
  `HermitianSDP.exists_primalOptimal_of_slater`,
  `HermitianSDP.dualValue_eq_primalValue_of_slater`.

## References

* Placido Mursia, Italo Atzeni, Mari Kobayashi, David Gesbert, *D2D-Aided Multi-Antenna
  Multicasting under Generalized CSIT*, arXiv:2102.01624 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Kronecker

namespace Matrix

/-! ### Hermitian Frobenius real Hilbert space -/

/-- The real vector space of complex Hermitian `n × n` matrices $\mathbb{H}^n = \{X \in
\mathbb{C}^{n \times n} : X^* = X\}$, equipped (when `[Fintype n]`) with the real Frobenius inner
product `inner ℝ X Y = ((X.toMatrix * Y.toMatrix).trace).re`. -/
structure HermFrobenius (n : Type*) where
  /-- Underlying element of the real self-adjoint (`ℂ`-Hermitian) matrix submodule. -/
  toSubmodule : selfAdjoint.submodule ℝ (Matrix n n ℂ)

namespace HermFrobenius

section Algebraic
variable {n : Type*}

/-- `Matrix.HermFrobenius.toSubmodule` is injective. -/
theorem toSubmodule_injective : Function.Injective (toSubmodule (n := n)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- Zero Hermitian matrix. -/
noncomputable instance instZero : Zero (HermFrobenius n) := ⟨⟨0⟩⟩

/-- Entrywise addition on `Matrix.HermFrobenius n`. -/
noncomputable instance instAdd : Add (HermFrobenius n) :=
  ⟨fun X Y ↦ ⟨X.toSubmodule + Y.toSubmodule⟩⟩

/-- Entrywise negation on `Matrix.HermFrobenius n`. -/
noncomputable instance instNeg : Neg (HermFrobenius n) := ⟨fun X ↦ ⟨-X.toSubmodule⟩⟩

/-- Entrywise subtraction on `Matrix.HermFrobenius n`. -/
noncomputable instance instSub : Sub (HermFrobenius n) :=
  ⟨fun X Y ↦ ⟨X.toSubmodule - Y.toSubmodule⟩⟩

/-- Natural scalar multiplication on `Matrix.HermFrobenius n`. -/
noncomputable instance instSMulNat : SMul ℕ (HermFrobenius n) := ⟨fun k X ↦ ⟨k • X.toSubmodule⟩⟩

/-- Integer scalar multiplication on `Matrix.HermFrobenius n`. -/
noncomputable instance instSMulInt : SMul ℤ (HermFrobenius n) := ⟨fun k X ↦ ⟨k • X.toSubmodule⟩⟩

/-- Real scalar multiplication on `Matrix.HermFrobenius n`. -/
noncomputable instance instSMulReal : SMul ℝ (HermFrobenius n) := ⟨fun r X ↦ ⟨r • X.toSubmodule⟩⟩

/-- Additive commutative group structure on `Matrix.HermFrobenius n`. -/
noncomputable instance instAddCommGroup : AddCommGroup (HermFrobenius n) :=
  Function.Injective.addCommGroup toSubmodule toSubmodule_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `Matrix.HermFrobenius n`. -/
noncomputable instance instModuleReal : Module ℝ (HermFrobenius n) :=
  Function.Injective.module ℝ ⟨⟨toSubmodule, rfl⟩, fun _ _ ↦ rfl⟩ toSubmodule_injective
    fun _ _ ↦ rfl

/-- Canonical injective `ℝ`-linear embedding `Matrix.HermFrobenius n →ₗ[ℝ] Matrix n n ℂ`. -/
noncomputable def toMatrix : HermFrobenius n →ₗ[ℝ] Matrix n n ℂ where
  toFun X := (X.toSubmodule : Matrix n n ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toMatrix_def (X : HermFrobenius n) : X.toMatrix = (X.toSubmodule : Matrix n n ℂ) := rfl

/-- `Matrix.HermFrobenius.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (n := n)) :=
  fun _ _ h ↦ toSubmodule_injective (Subtype.ext h)

/-- Two elements of `Matrix.HermFrobenius n` are equal iff their matrix entries agree. -/
@[ext] theorem ext {X Y : HermFrobenius n} (h : ∀ i j, X.toMatrix i j = Y.toMatrix i j) : X = Y :=
  toMatrix_injective (Matrix.ext h)

@[simp, grind =] lemma toMatrix_inj {X Y : HermFrobenius n} : X.toMatrix = Y.toMatrix ↔ X = Y :=
  toMatrix_injective.eq_iff

@[simp, grind =] lemma toMatrix_eq_zero_iff {X : HermFrobenius n} : X.toMatrix = 0 ↔ X = 0 :=
  map_eq_zero_iff toMatrix toMatrix_injective

/-- When `n` is empty, `Matrix.HermFrobenius n` is a subsingleton. -/
instance instSubsingleton [IsEmpty n] : Subsingleton (HermFrobenius n) :=
  ⟨fun _ _ ↦ ext fun i ↦ isEmptyElim i⟩

/-- For finite `n`, `Matrix.HermFrobenius n` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional [Finite n] : FiniteDimensional ℝ (HermFrobenius n) :=
  FiniteDimensional.of_injective toMatrix toMatrix_injective

/-- Every `X : Matrix.HermFrobenius n` has Hermitian underlying matrix. -/
theorem isHermitian_toMatrix (X : HermFrobenius n) : X.toMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr X.toSubmodule.prop

@[simp, grind =] lemma conjTranspose_toMatrix (X : HermFrobenius n) : X.toMatrixᴴ = X.toMatrix :=
  X.isHermitian_toMatrix

/-- Bundles a Hermitian complex matrix `(A : Matrix n n ℂ)` as an element of `HermFrobenius n`. -/
def ofIsHermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) : HermFrobenius n :=
  ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA⟩⟩

lemma ofIsHermitian_def (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ofIsHermitian A hA = ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA⟩⟩ := rfl

@[simp, grind =] lemma toMatrix_ofIsHermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (ofIsHermitian A hA).toMatrix = A := rfl

@[simp, grind =] lemma ofIsHermitian_toMatrix (X : HermFrobenius n) :
    ofIsHermitian X.toMatrix X.isHermitian_toMatrix = X := toMatrix_injective rfl

@[simp] lemma ofIsHermitian_zero : ofIsHermitian (0 : Matrix n n ℂ) Matrix.isHermitian_zero = 0 :=
  rfl

/-- Rank-one Hermitian outer product `v v* ∈ Matrix.HermFrobenius n` of `v : EuclideanSpace ℂ n`. -/
def outerSelf (v : EuclideanSpace ℂ n) : HermFrobenius n :=
  ofIsHermitian (Matrix.vecMulVec v.ofLp (star v.ofLp)) <| by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

@[simp, grind =] lemma toMatrix_outerSelf (v : EuclideanSpace ℂ n) :
    (outerSelf v).toMatrix = Matrix.vecMulVec v.ofLp (star v.ofLp) := rfl

/-- Every rank-one Hermitian outer product `outerSelf v` is positive semidefinite. -/
theorem posSemidef_toMatrix_outerSelf (v : EuclideanSpace ℂ n) :
    (outerSelf v).toMatrix.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v.ofLp

@[simp] theorem outerSelf_eq_zero_iff {v : EuclideanSpace ℂ n} : outerSelf v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by subst hv; ext i j; simp⟩
  ext i; have hi : (outerSelf v).toMatrix i i = 0 := by rw [h, map_zero]; rfl
  simpa [Matrix.vecMulVec_apply] using hi

/-- When `n` is nonempty, `Matrix.HermFrobenius n` is nontrivial. -/
instance instNontrivial [Nonempty n] : Nontrivial (HermFrobenius n) := by
  classical
  let i₀ : n := Classical.arbitrary n
  refine ⟨⟨outerSelf (EuclideanSpace.single i₀ (1 : ℂ)), 0, ?_⟩⟩
  rw [ne_eq, outerSelf_eq_zero_iff]; intro h
  have h1 : (EuclideanSpace.single i₀ (1 : ℂ)).ofLp i₀ = 0 := by rw [h]; rfl
  simp at h1

end Algebraic

section Frobenius
variable {n : Type*} [Fintype n]

open scoped Matrix.Norms.Frobenius in
/-- Normed additive commutative group structure on `Matrix.HermFrobenius n`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HermFrobenius n) :=
  NormedAddCommGroup.induced (HermFrobenius n) (Matrix n n ℂ) toMatrix toMatrix_injective

open scoped Matrix.Norms.Frobenius in
/-- Real inner product space structure on `Matrix.HermFrobenius n`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (HermFrobenius n) where
  norm_smul_le r X := by
    change ‖(r : ℝ) • X.toMatrix‖ ≤ ‖r‖ * ‖X.toMatrix‖
    have hs : (r : ℝ) • X.toMatrix = (r : ℂ) • X.toMatrix := by ext i j; simp [Complex.real_smul]
    rw [hs, ← Complex.norm_real]; exact norm_smul_le (r : ℂ) X.toMatrix
  inner X Y := (inner ℂ X.toMatrix Y.toMatrix).re
  norm_sq_eq_re_inner X := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) X.toMatrix
  conj_inner_symm X Y := by
    simp only [conj_trivial, ← InnerProductSpace.conj_inner_symm (𝕜 := ℂ) X.toMatrix Y.toMatrix,
      Complex.conj_re]
  add_left X Y Z := by simp only [map_add, InnerProductSpace.add_left, Complex.add_re]
  smul_left X Y r := by
    have hs : (r : ℝ) • X.toMatrix = (r : ℂ) • X.toMatrix := by ext i j; simp [Complex.real_smul]
    change (inner ℂ ((r : ℝ) • X.toMatrix) Y.toMatrix).re = r * (inner ℂ X.toMatrix Y.toMatrix).re
    rw [hs, Matrix.frobenius_inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- Completeness of `Matrix.HermFrobenius n`. -/
noncomputable instance instCompleteSpace : CompleteSpace (HermFrobenius n) :=
  FiniteDimensional.completeSpace ℝ (HermFrobenius n)

open scoped Matrix.Norms.Frobenius in
/-- The real Frobenius inner product equals `((X.toMatrix * Y.toMatrix).trace).re`. -/
theorem inner_eq_re_trace_mul (X Y : HermFrobenius n) :
    inner ℝ X Y = ((X.toMatrix * Y.toMatrix).trace).re := by
  change (inner ℂ X.toMatrix Y.toMatrix).re = ((X.toMatrix * Y.toMatrix).trace).re
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, X.conjTranspose_toMatrix]

open scoped Matrix.Norms.Frobenius in
/-- Entrywise sum formula for the real Frobenius inner product on `Matrix.HermFrobenius n`. -/
theorem inner_eq_re_sum (X Y : HermFrobenius n) :
    inner ℝ X Y = ∑ i, ∑ j, (conj (X.toMatrix i j) * Y.toMatrix i j).re := by
  change (inner ℂ X.toMatrix Y.toMatrix).re = _
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.re_sum _ _

/-- Squared Frobenius norm on `Matrix.HermFrobenius n` as `((X.toMatrix * X.toMatrix).trace).re`. -/
theorem norm_sq_eq_re_trace_sq (X : HermFrobenius n) :
    ‖X‖ ^ 2 = ((X.toMatrix * X.toMatrix).trace).re := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_re_trace_mul]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm on `Matrix.HermFrobenius n` as the sum of entrywise squared moduli. -/
theorem norm_sq_eq_sum_normSq (X : HermFrobenius n) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (X.toMatrix i j) :=
  Matrix.frobenius_norm_sq_eq_sum_normSq X.toMatrix

/-- Continuity of `Matrix.HermFrobenius.toMatrix : HermFrobenius n → Matrix n n ℂ`. -/
theorem continuous_toMatrix : Continuous (toMatrix (n := n)) :=
  LinearMap.continuous_of_finiteDimensional toMatrix

/-- Real Frobenius inner product with `outerSelf v` equals `(star v.ofLp ⬝ᵥ X *ᵥ v.ofLp).re`. -/
@[simp] theorem inner_outerSelf_eq (X : HermFrobenius n) (v : EuclideanSpace ℂ n) :
    inner ℝ X (outerSelf v) = (star v.ofLp ⬝ᵥ X.toMatrix.mulVec v.ofLp).re := by
  rw [inner_eq_re_trace_mul]; congr 1
  simp only [toMatrix_outerSelf, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Frobenius
end HermFrobenius

/-! ### Complex Hermitian trace inner product and Fejér characterization -/

section HermTraceInner
variable {n : Type*} [Fintype n]

/-- Real trace pairing `((A * B).trace).re` of complex `n × n` matrices. -/
def hermTraceInner (A B : Matrix n n ℂ) : ℝ := ((A * B).trace).re

lemma hermTraceInner_def (A B : Matrix n n ℂ) : hermTraceInner A B = ((A * B).trace).re := rfl

@[simp, grind =] lemma hermTraceInner_zero_left (B : Matrix n n ℂ) : hermTraceInner 0 B = 0 := by
  simp [hermTraceInner_def]

@[simp, grind =] lemma hermTraceInner_zero_right (A : Matrix n n ℂ) : hermTraceInner A 0 = 0 := by
  simp [hermTraceInner_def]

@[simp, grind =] lemma hermTraceInner_add_left (A₁ A₂ B : Matrix n n ℂ) :
    hermTraceInner (A₁ + A₂) B = hermTraceInner A₁ B + hermTraceInner A₂ B := by
  simp [hermTraceInner_def, Matrix.add_mul]

@[simp, grind =] lemma hermTraceInner_add_right (A B₁ B₂ : Matrix n n ℂ) :
    hermTraceInner A (B₁ + B₂) = hermTraceInner A B₁ + hermTraceInner A B₂ := by
  simp [hermTraceInner_def, Matrix.mul_add]

@[simp, grind =] lemma hermTraceInner_sub_left (A₁ A₂ B : Matrix n n ℂ) :
    hermTraceInner (A₁ - A₂) B = hermTraceInner A₁ B - hermTraceInner A₂ B := by
  simp [hermTraceInner_def, Matrix.sub_mul]

@[simp, grind =] lemma hermTraceInner_sub_right (A B₁ B₂ : Matrix n n ℂ) :
    hermTraceInner A (B₁ - B₂) = hermTraceInner A B₁ - hermTraceInner A B₂ := by
  simp [hermTraceInner_def, Matrix.mul_sub]

@[simp, grind =] lemma hermTraceInner_neg_left (A B : Matrix n n ℂ) :
    hermTraceInner (-A) B = -hermTraceInner A B := by simp [hermTraceInner_def]

@[simp, grind =] lemma hermTraceInner_neg_right (A B : Matrix n n ℂ) :
    hermTraceInner A (-B) = -hermTraceInner A B := by simp [hermTraceInner_def]

@[simp, grind =] lemma hermTraceInner_smul_left (r : ℝ) (A B : Matrix n n ℂ) :
    hermTraceInner (r • A) B = r * hermTraceInner A B := by
  simp [hermTraceInner_def, Matrix.smul_mul]

@[simp, grind =] lemma hermTraceInner_smul_right (r : ℝ) (A B : Matrix n n ℂ) :
    hermTraceInner A (r • B) = r * hermTraceInner A B := by
  simp [hermTraceInner_def, Matrix.mul_smul]

lemma hermTraceInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) (B : Matrix n n ℂ) :
    hermTraceInner (∑ i ∈ s, f i) B = ∑ i ∈ s, hermTraceInner (f i) B := by
  simp [hermTraceInner_def, Finset.sum_mul]

lemma hermTraceInner_sum_right {ι : Type*} (s : Finset ι) (A : Matrix n n ℂ)
    (f : ι → Matrix n n ℂ) : hermTraceInner A (∑ i ∈ s, f i) = ∑ i ∈ s, hermTraceInner A (f i) := by
  simp [hermTraceInner_def, Finset.mul_sum]

/-- Commutativity of `Matrix.hermTraceInner` on complex matrices. -/
theorem hermTraceInner_comm (A B : Matrix n n ℂ) : hermTraceInner A B = hermTraceInner B A := by
  rw [hermTraceInner_def, hermTraceInner_def, Matrix.trace_mul_comm]

/-- Dot-notation commutativity of `Matrix.hermTraceInner` for Hermitian matrices. -/
theorem IsHermitian.hermTraceInner_comm {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : hermTraceInner A B = hermTraceInner B A := by
  rw [hermTraceInner_def, hermTraceInner_def]
  conv_lhs => rw [← hA.eq, ← hB.eq, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose]
  rw [RCLike.star_def, Complex.conj_re]

private lemma posSemidef_exists_gram_trace {X S : Matrix n n ℂ} (hX : X.PosSemidef)
    (hS : S.PosSemidef) : ∃ M : Matrix n n ℂ, (Mᴴ * M).trace = (X * S).trace ∧
      (M = 0 → X * S = 0) := by
  classical
  open scoped MatrixOrder in
  let RX := CFC.sqrt X; let RS := CFC.sqrt S
  have hRX : RX.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).isHermitian
  have hRS : RS.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  refine ⟨RX * RS, ?_, fun hM ↦ ?_⟩
  · rw [Matrix.conjTranspose_mul, hRX.eq, hRS.eq, Matrix.mul_assoc, ← Matrix.mul_assoc RX RX RS,
      CFC.sqrt_mul_sqrt_self X hX.nonneg, ← Matrix.mul_assoc RS X RS, Matrix.trace_mul_cycle,
      CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.trace_mul_comm]
  · calc X * S = (RX * RX) * (RS * RS) := by
          rw [CFC.sqrt_mul_sqrt_self X hX.nonneg, CFC.sqrt_mul_sqrt_self S hS.nonneg]
      _ = RX * (RX * RS) * RS := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hM, Matrix.mul_zero, Matrix.zero_mul]

/-- Nonnegativity of `Matrix.hermTraceInner X S` for complex PSD matrices `X, S`. -/
theorem PosSemidef.hermTraceInner_nonneg {X S : Matrix n n ℂ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) : 0 ≤ hermTraceInner X S := by
  obtain ⟨M, htr, _⟩ := posSemidef_exists_gram_trace hX hS
  rw [hermTraceInner_def, ← htr]
  exact (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg).1

/-- Zero-trace orthogonality for complex PSD matrices (`hermTraceInner X S = 0 ↔ X * S = 0`). -/
theorem PosSemidef.hermTraceInner_eq_zero_iff_mul_eq_zero {X S : Matrix n n ℂ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) : hermTraceInner X S = 0 ↔ X * S = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [hermTraceInner_def, h0, Matrix.trace_zero, Complex.zero_re]⟩
  obtain ⟨M, htr, hM0⟩ := posSemidef_exists_gram_trace hX hS
  have htr0 : (Mᴴ * M).trace = 0 := Complex.ext (by simpa [hermTraceInner_def, ← htr] using h0)
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg).2
  exact hM0 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr0)

/-- **Fejér's trace theorem** on `Matrix n n ℂ`: a Hermitian matrix `A` is PSD iff
`0 ≤ hermTraceInner A B` for every PSD matrix `B`. -/
theorem IsHermitian.posSemidef_iff_forall_hermTraceInner_nonneg {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ B : Matrix n n ℂ, B.PosSemidef → 0 ≤ hermTraceInner A B := by
  refine ⟨fun hAp B hB ↦ hAp.hermTraceInner_nonneg hB, fun h ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x ↦ ?_
  rw [← Complex.re_nonneg_iff_nonneg (hA.star_dotProduct_mulVec_comm x x)]
  have htr : hermTraceInner A (Matrix.vecMulVec x (star x)) = (star x ⬝ᵥ A *ᵥ x).re := by
    rw [hermTraceInner_def]; congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← htr]; exact h _ (Matrix.posSemidef_vecMulVec_self_star x)

end HermTraceInner

/-! ### Partial-trace / Kronecker trace adjointness -/

section PartialTraceKronecker
variable {κ α : Type*}

/-- Exact trace adjointness between `(1 : Matrix κ κ ℂ) ⊗ₖ B` and `Matrix.partialTraceLeft`. -/
theorem hermTraceInner_one_kronecker_left [Fintype κ] [DecidableEq κ] [Fintype α]
    (B : Matrix α α ℂ) (A : Matrix (κ × α) (κ × α) ℂ) :
    hermTraceInner ((1 : Matrix κ κ ℂ) ⊗ₖ B) A = hermTraceInner B A.partialTraceLeft := by
  rw [hermTraceInner_def, hermTraceInner_def, ← Matrix.trace_partialTraceLeft,
    Matrix.partialTraceLeft_one_kronecker_mul]

namespace HermFrobenius

/-- Continuous `ℝ`-linear left partial trace `HermFrobenius (κ × α) →L[ℝ] HermFrobenius α`. -/
noncomputable def partialTraceLeftCLM (κ α : Type*) [Fintype κ] [Fintype α] :
    HermFrobenius (κ × α) →L[ℝ] HermFrobenius α :=
  LinearMap.toContinuousLinearMap
    { toFun X := ofIsHermitian X.toMatrix.partialTraceLeft <| by
        rw [Matrix.IsHermitian, ← Matrix.partialTraceLeft_conjTranspose, X.conjTranspose_toMatrix]
      map_add' _ _ := toMatrix_injective (Matrix.partialTraceLeft_add _ _)
      map_smul' _ _ := toMatrix_injective (Matrix.partialTraceLeft_smul _ _) }

@[simp, grind =] lemma toMatrix_partialTraceLeftCLM [Fintype κ] [Fintype α]
    (X : HermFrobenius (κ × α)) :
    (partialTraceLeftCLM κ α X).toMatrix = X.toMatrix.partialTraceLeft := rfl

/-- Continuous `ℝ`-linear Kronecker map `Y ↦ (1 : Matrix κ κ ℂ) ⊗ₖ Y` on `HermFrobenius`. -/
noncomputable def oneKroneckerCLM (κ α : Type*) [Fintype κ] [DecidableEq κ] [Fintype α] :
    HermFrobenius α →L[ℝ] HermFrobenius (κ × α) :=
  LinearMap.toContinuousLinearMap
    { toFun Y := ofIsHermitian ((1 : Matrix κ κ ℂ) ⊗ₖ Y.toMatrix) <| by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Y.conjTranspose_toMatrix]
      map_add' _ _ := toMatrix_injective (Matrix.kronecker_add _ _ _)
      map_smul' _ _ := toMatrix_injective (Matrix.kronecker_smul _ _ _) }

@[simp, grind =] lemma toMatrix_oneKroneckerCLM [Fintype κ] [DecidableEq κ] [Fintype α]
    (Y : HermFrobenius α) :
    (oneKroneckerCLM κ α Y).toMatrix = (1 : Matrix κ κ ℂ) ⊗ₖ Y.toMatrix := rfl

/-- The Hilbert adjoint of `partialTraceLeftCLM` is `oneKroneckerCLM`. -/
@[simp] theorem adjoint_partialTraceLeftCLM_eq_oneKroneckerCLM (κ α : Type*) [Fintype κ]
    [DecidableEq κ] [Fintype α] : (partialTraceLeftCLM κ α).adjoint = oneKroneckerCLM κ α := by
  apply ContinuousLinearMap.ext; intro Y; apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, inner_eq_re_trace_mul, inner_eq_re_trace_mul,
    toMatrix_partialTraceLeftCLM, toMatrix_oneKroneckerCLM, ← hermTraceInner_def,
    ← hermTraceInner_def, hermTraceInner_comm X.toMatrix.partialTraceLeft Y.toMatrix,
    hermTraceInner_comm X.toMatrix ((1 : Matrix κ κ ℂ) ⊗ₖ Y.toMatrix),
    hermTraceInner_one_kronecker_left]

/-- The Hilbert adjoint of `oneKroneckerCLM` is `partialTraceLeftCLM`. -/
@[simp] theorem adjoint_oneKroneckerCLM_eq_partialTraceLeftCLM (κ α : Type*) [Fintype κ]
    [DecidableEq κ] [Fintype α] : (oneKroneckerCLM κ α).adjoint = partialTraceLeftCLM κ α := by
  rw [← adjoint_partialTraceLeftCLM_eq_oneKroneckerCLM, ContinuousLinearMap.adjoint_adjoint]

end HermFrobenius
end PartialTraceKronecker
end Matrix

/-! ### Hermitian PSD proper cone and finite-family product cone -/

namespace ProperCone

section HermPsdCone

/-- The complex Hermitian positive semidefinite proper cone
$\mathbb{H}_+^n = \{X \in \mathbb{H}^n : X \succeq 0\}$ in `Matrix.HermFrobenius n`. -/
noncomputable def hermPsdCone (n : Type*) [Fintype n] : ProperCone ℝ (Matrix.HermFrobenius n) where
  carrier := {X | X.toMatrix.PosSemidef}
  add_mem' {X Y} hX hY := by simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢; exact hX.add hY
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact Matrix.PosSemidef.zero
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change ((c : ℝ) • X).toMatrix.PosSemidef; rw [map_smul]; exact hX.smul c.val_nonneg
  isClosed' := isClosed_setOfPred_posSemidef.preimage Matrix.HermFrobenius.continuous_toMatrix

lemma hermPsdCone_def (n : Type*) [Fintype n] :
    (hermPsdCone n : Set (Matrix.HermFrobenius n)) = {X | X.toMatrix.PosSemidef} := rfl

@[simp, grind =] lemma mem_hermPsdCone_iff {n : Type*} [Fintype n] {X : Matrix.HermFrobenius n} :
    X ∈ hermPsdCone n ↔ X.toMatrix.PosSemidef := .rfl

/-- Nonnegativity of the real Frobenius inner product on `ProperCone.hermPsdCone n`. -/
theorem inner_nonneg_of_mem_hermPsdCone {n : Type*} [Fintype n] {X S : Matrix.HermFrobenius n}
    (hX : X ∈ hermPsdCone n) (hS : S ∈ hermPsdCone n) : 0 ≤ inner ℝ X S := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]; exact hX.hermTraceInner_nonneg hS

/-- Zero-pairing product orthogonality on `ProperCone.hermPsdCone n`. -/
theorem inner_eq_zero_iff_mul_eq_zero_of_mem_hermPsdCone {n : Type*} [Fintype n]
    {X S : Matrix.HermFrobenius n} (hX : X ∈ hermPsdCone n) (hS : S ∈ hermPsdCone n) :
    inner ℝ X S = 0 ↔ X.toMatrix * S.toMatrix = 0 := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
  exact hX.hermTraceInner_eq_zero_iff_mul_eq_zero hS

/-- **Fejér's theorem for complex Hermitian matrices**: `ProperCone.hermPsdCone n` is self-dual. -/
@[simp] theorem innerDual_hermPsdCone (n : Type*) [Fintype n] :
    ProperCone.innerDual (hermPsdCone n : Set (Matrix.HermFrobenius n)) = hermPsdCone n := by
  ext A; rw [mem_innerDual, mem_hermPsdCone_iff,
    A.isHermitian_toMatrix.posSemidef_iff_forall_hermTraceInner_nonneg]
  refine ⟨fun h B hB ↦ ?_, fun h B hB ↦ ?_⟩
  · have hBh : 0 ≤ inner ℝ (Matrix.HermFrobenius.ofIsHermitian B hB.isHermitian) A :=
      h (mem_hermPsdCone_iff.mpr hB)
    rwa [real_inner_comm, Matrix.HermFrobenius.inner_eq_re_trace_mul] at hBh
  · rw [real_inner_comm, Matrix.HermFrobenius.inner_eq_re_trace_mul]; exact h B.toMatrix hB

/-- `ProperCone.hermPsdCone n` is self-dual. -/
theorem isSelfDual_hermPsdCone (n : Type*) [Fintype n] : (hermPsdCone n).IsSelfDual :=
  isSelfDual_iff.mpr (innerDual_hermPsdCone n)

/-- `ProperCone.hermPsdCone n` is regular (salient and solid). -/
theorem isRegular_hermPsdCone (n : Type*) [Fintype n] : (hermPsdCone n).IsRegular :=
  (isSelfDual_hermPsdCone n).isRegular

/-- `ProperCone.hermPsdCone n` is salient (pointed). -/
theorem isSalient_hermPsdCone (n : Type*) [Fintype n] : (hermPsdCone n).IsSalient :=
  (isRegular_hermPsdCone n).isSalient

/-- `ProperCone.hermPsdCone n` is solid (nonempty interior). -/
theorem isSolid_hermPsdCone (n : Type*) [Fintype n] : (hermPsdCone n).IsSolid :=
  (isRegular_hermPsdCone n).isSolid

/-- Interior characterization of `ProperCone.hermPsdCone n` as positive definite matrices. -/
@[simp] theorem mem_interior_hermPsdCone_iff {n : Type*} [Fintype n] {X : Matrix.HermFrobenius n} :
    X ∈ interior (hermPsdCone n : Set (Matrix.HermFrobenius n)) ↔ X.toMatrix.PosDef := by
  rw [mem_interior_iff_forall_innerDual_pos, innerDual_hermPsdCone]
  refine ⟨fun h ↦ ?_, fun hX B hB hB0 ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos X.isHermitian_toMatrix fun x hx ↦ ?_
    rw [RCLike.pos_iff]
    refine ⟨?_, (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      (X.isHermitian_toMatrix.star_dotProduct_mulVec_comm x x)⟩
    let v : EuclideanSpace ℂ n := WithLp.toLp 2 x
    have hpos := h (Matrix.HermFrobenius.outerSelf v)
      (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf v)
      (Matrix.HermFrobenius.outerSelf_eq_zero_iff.not.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0))
    rwa [Matrix.HermFrobenius.inner_outerSelf_eq] at hpos
  · classical
    open scoped MatrixOrder in
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
    let R := CFC.sqrt B.toMatrix
    have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B.toMatrix)).isHermitian
    have hRR : R * R = B.toMatrix := CFC.sqrt_mul_sqrt_self B.toMatrix hB.nonneg
    have hRne : R ≠ 0 := fun h0 ↦ hB0 <| Matrix.HermFrobenius.toMatrix_eq_zero_iff.mp <| by
      rw [← hRR, h0, Matrix.mul_zero]
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j : n, R j i ≠ 0 := by
      by_contra! hall; exact hRne (Matrix.ext fun j i ↦ hall i j)
    have htr : ((X.toMatrix * B.toMatrix).trace).re =
        ∑ i : n, (star (fun j ↦ R j i) ⬝ᵥ X.toMatrix.mulVec (fun j ↦ R j i)).re := by
      rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_cycle X.toMatrix R R, Matrix.trace,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      simp only [Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hRik : R i k = star (R k i) := by
        simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hR.symm i) k
      rw [hRik]; ring
    rw [htr]
    exact Finset.sum_pos' (fun i _ ↦ hX.posSemidef.re_dotProduct_nonneg (fun j ↦ R j i))
      ⟨i₀, Finset.mem_univ i₀, hX.re_dotProduct_pos fun h0 ↦ hij₀ (congrFun h0 j₀)⟩

end HermPsdCone

section PiHermPsdCone

/-- Finite-family `L²` product of complex Hermitian PSD cones. -/
noncomputable def piHermPsdCone {ι : Type*} (N : ι → Type*) [∀ i, Fintype (N i)] :
    ProperCone ℝ (PiLp 2 fun i ↦ Matrix.HermFrobenius (N i)) where
  carrier := {X | ∀ i, (X i).toMatrix.PosSemidef}
  add_mem' {X Y} hX hY i := by
    change (X i + Y i).toMatrix.PosSemidef; rw [map_add]; exact (hX i).add (hY i)
  zero_mem' i := by
    change (0 : Matrix.HermFrobenius (N i)).toMatrix.PosSemidef
    rw [map_zero]; exact Matrix.PosSemidef.zero
  smul_mem' c {X} hX i := by
    change ((c : ℝ) • X i).toMatrix.PosSemidef; rw [map_smul]; exact (hX i).smul c.val_nonneg
  isClosed' := by
    have hset : {X : PiLp 2 (fun i ↦ Matrix.HermFrobenius (N i)) |
        ∀ i, (X i).toMatrix.PosSemidef} = ⋂ i : ι, {X | X i ∈ hermPsdCone (N i)} := by
      ext X; simp
    rw [hset]
    exact isClosed_iInter fun i ↦
      (hermPsdCone (N i)).isClosed.preimage (PiLp.continuous_apply 2 _ i)

lemma piHermPsdCone_def {ι : Type*} (N : ι → Type*) [∀ i, Fintype (N i)] :
    (piHermPsdCone N : Set (PiLp 2 fun i ↦ Matrix.HermFrobenius (N i))) =
      {X | ∀ i, (X i).toMatrix.PosSemidef} := rfl

@[simp, grind =] lemma mem_piHermPsdCone_iff {ι : Type*} {N : ι → Type*}
    [∀ i, Fintype (N i)] {X : PiLp 2 fun i ↦ Matrix.HermFrobenius (N i)} :
    X ∈ piHermPsdCone N ↔ ∀ i, (X i).toMatrix.PosSemidef := .rfl

/-- The inner dual of `ProperCone.piHermPsdCone N` is `ProperCone.piHermPsdCone N` itself. -/
@[simp] theorem innerDual_piHermPsdCone {ι : Type*} [Fintype ι] (N : ι → Type*)
    [∀ i, Fintype (N i)] :
    ProperCone.innerDual (piHermPsdCone N : Set (PiLp 2 fun i ↦ Matrix.HermFrobenius (N i))) =
      piHermPsdCone N := by
  classical
  ext Y; rw [mem_innerDual, mem_piHermPsdCone_iff]
  refine ⟨fun h i ↦ ?_, fun hY X hX ↦ ?_⟩
  · rw [← mem_hermPsdCone_iff, ← innerDual_hermPsdCone (N i), mem_innerDual]
    intro B hB
    let X : PiLp 2 fun j ↦ Matrix.HermFrobenius (N j) := PiLp.single 2 i B
    have hX : X ∈ piHermPsdCone N := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [X] using hB
      · simp [X, Pi.single_eq_of_ne hji, Matrix.PosSemidef.zero]
    have hpos : 0 ≤ inner ℝ X Y := h hX
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at hpos
    · simpa [X] using hpos
    · intro j _ hji; simp [X, Pi.single_eq_of_ne hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · change 0 ≤ inner ℝ X Y; rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ inner_nonneg_of_mem_hermPsdCone (hX i) (hY i)

/-- `ProperCone.piHermPsdCone N` is self-dual. -/
theorem isSelfDual_piHermPsdCone {ι : Type*} [Fintype ι] (N : ι → Type*) [∀ i, Fintype (N i)] :
    (piHermPsdCone N).IsSelfDual := isSelfDual_iff.mpr (innerDual_piHermPsdCone N)

/-- `ProperCone.piHermPsdCone N` is regular (salient and solid). -/
theorem isRegular_piHermPsdCone {ι : Type*} [Finite ι] (N : ι → Type*) [∀ i, Fintype (N i)] :
    (piHermPsdCone N).IsRegular := by
  let _ := Fintype.ofFinite ι
  exact (isSelfDual_piHermPsdCone N).isRegular

/-- Interior characterization of `ProperCone.piHermPsdCone N` as tuples of positive definite
matrices. -/
@[simp] theorem mem_interior_piHermPsdCone_iff {ι : Type*} [Finite ι] {N : ι → Type*}
    [∀ i, Fintype (N i)] {X : PiLp 2 fun i ↦ Matrix.HermFrobenius (N i)} :
    X ∈ interior (piHermPsdCone N : Set (PiLp 2 fun i ↦ Matrix.HermFrobenius (N i))) ↔
      ∀ i, (X i).toMatrix.PosDef := by
  let _ := Fintype.ofFinite ι
  let e : (PiLp 2 fun i ↦ Matrix.HermFrobenius (N i)) ≃ₜ (∀ i, Matrix.HermFrobenius (N i)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun i ↦ Matrix.HermFrobenius (N i)).toHomeomorph
  have hpre : (piHermPsdCone N : Set (PiLp 2 fun i ↦ Matrix.HermFrobenius (N i))) =
      e ⁻¹' Set.univ.pi (fun i ↦ (hermPsdCone (N i) : Set (Matrix.HermFrobenius (N i)))) := by
    ext Y; simp [e]
  rw [hpre, ← e.preimage_interior, Set.mem_preimage, interior_pi_set Set.finite_univ, Set.mem_pi]
  exact ⟨fun h i ↦ mem_interior_hermPsdCone_iff.mp (h i (Set.mem_univ i)),
    fun h i _ ↦ mem_interior_hermPsdCone_iff.mpr (h i)⟩

end PiHermPsdCone
end ProperCone

/-! ### Canonical Hermitian SDP and Slater strong duality -/

/-- A canonical complex Hermitian semidefinite program in standard primal–dual form. -/
structure HermitianSDP (L N : Type*) where
  /-- Cost matrix $C \in \mathbb{C}^{N \times N}$. -/
  cost : Matrix N N ℂ
  /-- Constraint matrices $A_\ell \in \mathbb{C}^{N \times N}$ indexed by $\ell \in L$. -/
  constraint : L → Matrix N N ℂ
  /-- Right-hand side vector $b \in \mathbb{R}^L$. -/
  rhs : L → ℝ

namespace HermitianSDP

section Basic
variable {L N : Type*}

/-- Predicate asserting that the cost matrix and all constraint matrices of `P` are Hermitian. -/
def IsHermitian (P : HermitianSDP L N) : Prop :=
  P.cost.IsHermitian ∧ ∀ l : L, (P.constraint l).IsHermitian

lemma isHermitian_def (P : HermitianSDP L N) :
    P.IsHermitian = (P.cost.IsHermitian ∧ ∀ l : L, (P.constraint l).IsHermitian) := rfl

@[simp, grind =] lemma isHermitian_iff {P : HermitianSDP L N} :
    P.IsHermitian ↔ P.cost.IsHermitian ∧ ∀ l : L, (P.constraint l).IsHermitian := .rfl

/-- Bundled Hermitian cost matrix `C ∈ Matrix.HermFrobenius N`. -/
def costHerm (P : HermitianSDP L N) (hP : P.IsHermitian) : Matrix.HermFrobenius N :=
  Matrix.HermFrobenius.ofIsHermitian P.cost hP.1

/-- Bundled right-hand side vector `b ∈ EuclideanSpace ℝ L`. -/
def rhsVec (P : HermitianSDP L N) : EuclideanSpace ℝ L := WithLp.toLp 2 P.rhs

end Basic

section PrimalDefs
variable {L N : Type*} [Fintype N]

/-- Primal objective value $\mathrm{Re}\,\mathrm{tr}(C X)$. -/
def primalObjective (P : HermitianSDP L N) (X : Matrix N N ℂ) : ℝ := Matrix.hermTraceInner P.cost X

lemma primalObjective_def (P : HermitianSDP L N) (X : Matrix N N ℂ) :
    P.primalObjective X = Matrix.hermTraceInner P.cost X := rfl

/-- Primal feasibility of `X : Matrix N N ℂ` for `P`. -/
def IsPrimalFeasible (P : HermitianSDP L N) (X : Matrix N N ℂ) : Prop :=
  X.PosSemidef ∧ ∀ l : L, Matrix.hermTraceInner (P.constraint l) X = P.rhs l

lemma isPrimalFeasible_def (P : HermitianSDP L N) (X : Matrix N N ℂ) :
    P.IsPrimalFeasible X =
      (X.PosSemidef ∧ ∀ l : L, Matrix.hermTraceInner (P.constraint l) X = P.rhs l) := rfl

@[simp, grind =] lemma isPrimalFeasible_iff {P : HermitianSDP L N} {X : Matrix N N ℂ} :
    P.IsPrimalFeasible X ↔
      X.PosSemidef ∧ ∀ l : L, Matrix.hermTraceInner (P.constraint l) X = P.rhs l := .rfl

/-- Set of primal objective values over all primal feasible matrices. -/
def primalObjectiveSet (P : HermitianSDP L N) : Set ℝ :=
  P.primalObjective '' {X : Matrix N N ℂ | P.IsPrimalFeasible X}

/-- Primal optimal value in `EReal`. -/
noncomputable def primalOptVal (P : HermitianSDP L N) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) '' P.primalObjectiveSet)

lemma primalOptVal_def (P : HermitianSDP L N) :
    P.primalOptVal = sInf ((fun r : ℝ ↦ (r : EReal)) '' P.primalObjectiveSet) := rfl

/-- Real primal optimal value `sInf P.primalObjectiveSet`. -/
noncomputable def primalValue (P : HermitianSDP L N) : ℝ := sInf P.primalObjectiveSet

lemma primalValue_def (P : HermitianSDP L N) : P.primalValue = sInf P.primalObjectiveSet := rfl

private lemma inner_costHerm_eq (P : HermitianSDP L N) (hP : P.IsHermitian)
    (X : Matrix.HermFrobenius N) : inner ℝ (P.costHerm hP) X = P.primalObjective X.toMatrix :=
  Matrix.HermFrobenius.inner_eq_re_trace_mul _ _

end PrimalDefs

section DualDefs
variable {L N : Type*} [Fintype L]

/-- Dual objective value $\sum_{\ell \in L} b_\ell y_\ell$. -/
def dualObjective (P : HermitianSDP L N) (y : L → ℝ) : ℝ := ∑ l : L, P.rhs l * y l

lemma dualObjective_def (P : HermitianSDP L N) (y : L → ℝ) :
    P.dualObjective y = ∑ l : L, P.rhs l * y l := rfl

/-- Dual slack matrix $C - \sum_{\ell \in L} y_\ell A_\ell$. -/
noncomputable def dualSlack (P : HermitianSDP L N) (y : L → ℝ) : Matrix N N ℂ :=
  P.cost - ∑ l : L, y l • P.constraint l

lemma dualSlack_def (P : HermitianSDP L N) (y : L → ℝ) :
    P.dualSlack y = P.cost - ∑ l : L, y l • P.constraint l := rfl

/-- Dual feasibility of `y : L → ℝ` for `P`. -/
def IsDualFeasible (P : HermitianSDP L N) (y : L → ℝ) : Prop := (P.dualSlack y).PosSemidef

lemma isDualFeasible_def (P : HermitianSDP L N) (y : L → ℝ) :
    P.IsDualFeasible y = (P.dualSlack y).PosSemidef := rfl

@[simp, grind =] lemma isDualFeasible_iff {P : HermitianSDP L N} {y : L → ℝ} :
    P.IsDualFeasible y ↔ (P.dualSlack y).PosSemidef := .rfl

/-- Strict dual feasibility (dual Slater point) of `y : L → ℝ` for `P`. -/
def IsStrictlyDualFeasible (P : HermitianSDP L N) (y : L → ℝ) : Prop := (P.dualSlack y).PosDef

lemma isStrictlyDualFeasible_def (P : HermitianSDP L N) (y : L → ℝ) :
    P.IsStrictlyDualFeasible y = (P.dualSlack y).PosDef := rfl

@[simp, grind =] lemma isStrictlyDualFeasible_iff {P : HermitianSDP L N} {y : L → ℝ} :
    P.IsStrictlyDualFeasible y ↔ (P.dualSlack y).PosDef := .rfl

/-- Set of dual objective values over all dual feasible vectors. -/
def dualObjectiveSet (P : HermitianSDP L N) : Set ℝ :=
  P.dualObjective '' {y : L → ℝ | P.IsDualFeasible y}

/-- Dual optimal value in `EReal`. -/
noncomputable def dualOptVal (P : HermitianSDP L N) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' P.dualObjectiveSet)

lemma dualOptVal_def (P : HermitianSDP L N) :
    P.dualOptVal = sSup ((fun r : ℝ ↦ (r : EReal)) '' P.dualObjectiveSet) := rfl

/-- Real dual optimal value `sSup P.dualObjectiveSet`. -/
noncomputable def dualValue (P : HermitianSDP L N) : ℝ := sSup P.dualObjectiveSet

lemma dualValue_def (P : HermitianSDP L N) : P.dualValue = sSup P.dualObjectiveSet := rfl

private lemma inner_rhsVec_eq (P : HermitianSDP L N) (y : EuclideanSpace ℝ L) :
    inner ℝ P.rhsVec y = P.dualObjective y.ofLp := by
  rw [PiLp.inner_apply, dualObjective_def]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [rhsVec, RCLike.inner_apply, mul_comm]

end DualDefs

section ConicForm
variable {L N : Type*} [Fintype L] [Fintype N]

/-- Continuous `ℝ`-linear primal constraint operator `HermFrobenius N →L[ℝ] EuclideanSpace ℝ L`. -/
noncomputable def primalMap (P : HermitianSDP L N) :
    Matrix.HermFrobenius N →L[ℝ] EuclideanSpace ℝ L :=
  LinearMap.toContinuousLinearMap
    { toFun X := WithLp.toLp 2 fun l ↦ Matrix.hermTraceInner (P.constraint l) X.toMatrix
      map_add' _ _ := by ext l; simp [Matrix.hermTraceInner_add_right]
      map_smul' _ _ := by ext l; simp [Matrix.hermTraceInner_smul_right] }

@[simp, grind =] lemma primalMap_apply (P : HermitianSDP L N) (X : Matrix.HermFrobenius N)
    (l : L) : (P.primalMap X).ofLp l = Matrix.hermTraceInner (P.constraint l) X.toMatrix := rfl

/-- Explicit continuous `ℝ`-linear dual adjoint operator. -/
noncomputable def dualAdjoint (P : HermitianSDP L N) (hP : P.IsHermitian) :
    EuclideanSpace ℝ L →L[ℝ] Matrix.HermFrobenius N :=
  LinearMap.toContinuousLinearMap
    { toFun y := ∑ l : L, y.ofLp l • Matrix.HermFrobenius.ofIsHermitian (P.constraint l) (hP.2 l)
      map_add' _ _ := by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }

@[simp, grind =] lemma toMatrix_dualAdjoint (P : HermitianSDP L N) (hP : P.IsHermitian)
    (y : EuclideanSpace ℝ L) :
    (P.dualAdjoint hP y).toMatrix = ∑ l : L, y.ofLp l • P.constraint l := by
  change (∑ l : L,
    y.ofLp l • Matrix.HermFrobenius.ofIsHermitian (P.constraint l) (hP.2 l)).toMatrix = _
  simp only [map_sum, map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]

/-- The Hilbert adjoint of `P.primalMap` is `P.dualAdjoint hP`. -/
theorem primalMap_adjoint_eq_dualAdjoint (P : HermitianSDP L N) (hP : P.IsHermitian) :
    P.primalMap.adjoint = P.dualAdjoint hP := by
  apply ContinuousLinearMap.ext; intro y; apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply,
    Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_dualAdjoint,
    ← Matrix.hermTraceInner_def, Matrix.hermTraceInner_sum_right]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [primalMap_apply, Matrix.hermTraceInner_smul_right,
    Matrix.hermTraceInner_comm X.toMatrix (P.constraint l), RCLike.inner_apply, conj_trivial]

/-- Exact duality gap identity for `HermitianSDP`. -/
theorem primalObjective_sub_dualObjective {P : HermitianSDP L N} {X : Matrix N N ℂ} {y : L → ℝ}
    (hX : P.IsPrimalFeasible X) :
    P.primalObjective X - P.dualObjective y = Matrix.hermTraceInner (P.dualSlack y) X := by
  rw [primalObjective_def, dualObjective_def, dualSlack_def, Matrix.hermTraceInner_sub_left,
    Matrix.hermTraceInner_sum_left]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.hermTraceInner_smul_left, hX.2 l, mul_comm]

/-- Pointwise weak duality for `HermitianSDP`. -/
theorem weak_duality {P : HermitianSDP L N} {X : Matrix N N ℂ} {y : L → ℝ}
    (hX : P.IsPrimalFeasible X) (hy : P.IsDualFeasible y) :
    P.dualObjective y ≤ P.primalObjective X :=
  sub_nonneg.mp <| (primalObjective_sub_dualObjective hX).symm ▸ hy.hermTraceInner_nonneg hX.1

/-- Any dual feasible point lower-bounds `P.primalObjectiveSet`. -/
theorem bddBelow_primalObjectiveSet {P : HermitianSDP L N} {y : L → ℝ} (hy : P.IsDualFeasible y) :
    BddBelow P.primalObjectiveSet :=
  ⟨P.dualObjective y, by rintro _ ⟨X, hX, rfl⟩; exact weak_duality hX hy⟩

/-- Any primal feasible matrix upper-bounds `P.dualObjectiveSet`. -/
theorem bddAbove_dualObjectiveSet {P : HermitianSDP L N} {X : Matrix N N ℂ}
    (hX : P.IsPrimalFeasible X) : BddAbove P.dualObjectiveSet :=
  ⟨P.primalObjective X, by rintro _ ⟨y, hy, rfl⟩; exact weak_duality hX hy⟩

private lemma primalOptVal_eq_cone (P : HermitianSDP L N) (hP : P.IsHermitian) :
    P.primalOptVal =
      (ProperCone.hermPsdCone N).primalOptVal P.primalMap P.rhsVec (P.costHerm hP) := by
  rw [primalOptVal_def, ProperCone.primalOptVal_def]; congr 1; ext v; constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨Matrix.HermFrobenius.ofIsHermitian X hX.1.isHermitian, ⟨hX.1, by ext l; exact hX.2 l⟩,
      congrArg ((↑) : ℝ → EReal) (inner_costHerm_eq P hP _)⟩
  · rintro ⟨X, ⟨hXpsd, hXeq⟩, rfl⟩
    exact ⟨P.primalObjective X.toMatrix,
      ⟨X.toMatrix, ⟨hXpsd, fun l ↦ congrArg (fun z : EuclideanSpace ℝ L ↦ z.ofLp l) hXeq⟩, rfl⟩,
      congrArg ((↑) : ℝ → EReal) (inner_costHerm_eq P hP X).symm⟩

private lemma dualOptVal_eq_cone (P : HermitianSDP L N) (hP : P.IsHermitian) :
    P.dualOptVal = (ProperCone.hermPsdCone N).dualOptVal P.primalMap P.rhsVec (P.costHerm hP) := by
  rw [dualOptVal_def, ProperCone.dualOptVal_def]; congr 1; ext v; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 y, ?_, congrArg ((↑) : ℝ → EReal) (inner_rhsVec_eq P (WithLp.toLp 2 y))⟩
    rwa [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_hermPsdCone,
      ProperCone.mem_hermPsdCone_iff, primalMap_adjoint_eq_dualAdjoint P hP, map_sub,
      toMatrix_dualAdjoint]
  · rintro ⟨y, hy, rfl⟩
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_hermPsdCone,
      ProperCone.mem_hermPsdCone_iff, primalMap_adjoint_eq_dualAdjoint P hP, map_sub,
      toMatrix_dualAdjoint] at hy
    exact ⟨P.dualObjective y.ofLp, ⟨y.ofLp, hy, rfl⟩,
      congrArg ((↑) : ℝ → EReal) (inner_rhsVec_eq P y).symm⟩

private lemma hasDualSlater_of_strictlyDualFeasible {P : HermitianSDP L N} (hP : P.IsHermitian)
    {y : L → ℝ} (hy : P.IsStrictlyDualFeasible y) :
    (ProperCone.hermPsdCone N).HasDualSlater P.primalMap (P.costHerm hP) := by
  refine ⟨WithLp.toLp 2 y, ?_⟩
  rwa [ProperCone.innerDual_hermPsdCone, ProperCone.mem_interior_hermPsdCone_iff,
    primalMap_adjoint_eq_dualAdjoint P hP, map_sub, toMatrix_dualAdjoint]

/-- **Hermitian SDP Slater strong duality** (in `EReal`). -/
theorem dualOptVal_eq_primalOptVal_of_slater {P : HermitianSDP L N} (hP : P.IsHermitian)
    {y : L → ℝ} (hy : P.IsStrictlyDualFeasible y) : P.dualOptVal = P.primalOptVal := by
  rw [dualOptVal_eq_cone P hP, primalOptVal_eq_cone P hP]
  exact (hasDualSlater_of_strictlyDualFeasible hP hy).dualOptVal_eq_primalOptVal

/-- **Hermitian SDP Slater primal attainment** under finite dual value. -/
theorem exists_primalOptimal_of_slater {P : HermitianSDP L N} (hP : P.IsHermitian)
    {y : L → ℝ} (hy : P.IsStrictlyDualFeasible y) (hfin : P.dualOptVal < ⊤) :
    ∃ X : Matrix N N ℂ, P.IsPrimalFeasible X ∧
      (∀ X' : Matrix N N ℂ, P.IsPrimalFeasible X' → P.primalObjective X ≤ P.primalObjective X') ∧
      (P.primalObjective X : EReal) = P.dualOptVal := by
  have hD := hasDualSlater_of_strictlyDualFeasible hP hy
  rw [dualOptVal_eq_cone P hP] at hfin ⊢
  obtain ⟨X, hXopt, hXeq⟩ := hD.exists_isPrimalOptimal_of_dualOptVal_lt_top hfin
  refine ⟨X.toMatrix,
    ⟨hXopt.1.1, fun l ↦ congrArg (fun z : EuclideanSpace ℝ L ↦ z.ofLp l) hXopt.1.2⟩,
    fun X' hX' ↦ ?_, (congrArg ((↑) : ℝ → EReal) (inner_costHerm_eq P hP X).symm).trans hXeq⟩
  let X'h := Matrix.HermFrobenius.ofIsHermitian X' hX'.1.isHermitian
  have hle := hXopt.2 X'h ⟨hX'.1, by ext l; exact hX'.2 l⟩
  rwa [inner_costHerm_eq P hP X, inner_costHerm_eq P hP X'h] at hle

/-- **Real-valued Hermitian SDP Slater strong duality** and primal attainment. -/
theorem dualValue_eq_primalValue_of_slater {P : HermitianSDP L N} (hP : P.IsHermitian)
    {X₀ : Matrix N N ℂ} (hX₀ : P.IsPrimalFeasible X₀)
    {y₀ : L → ℝ} (hy₀ : P.IsStrictlyDualFeasible y₀) :
    P.dualValue = P.primalValue ∧
      ∃ X : Matrix N N ℂ, P.IsPrimalFeasible X ∧ P.primalObjective X = P.primalValue := by
  have hfin : P.dualOptVal < ⊤ := lt_of_le_of_lt
    (sSup_le <| by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact EReal.coe_le_coe_iff.mpr (weak_duality hX₀ hy))
    (EReal.coe_lt_top (P.primalObjective X₀))
  obtain ⟨X, hXfeas, hXmin, hXeq⟩ := exists_primalOptimal_of_slater hP hy₀ hfin
  have hpVal : P.primalValue = P.primalObjective X :=
    le_antisymm (csInf_le (bddBelow_primalObjectiveSet hy₀.posSemidef) ⟨X, hXfeas, rfl⟩)
      (le_csInf ⟨P.primalObjective X, X, hXfeas, rfl⟩
        (by rintro _ ⟨X', hX', rfl⟩; exact hXmin X' hX'))
  have hdVal : P.dualValue = P.primalObjective X := by
    refine le_antisymm
      (csSup_le ⟨P.dualObjective y₀, y₀, hy₀.posSemidef, rfl⟩
        (by rintro _ ⟨y, hy, rfl⟩; exact weak_duality hXfeas hy)) ?_
    by_contra hlt; push Not at hlt
    have hsup : P.dualOptVal ≤ (P.dualValue : EReal) := sSup_le <| by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (le_csSup (bddAbove_dualObjectiveSet hXfeas) ⟨y, hy, rfl⟩)
    rw [← hXeq, EReal.coe_le_coe_iff] at hsup; linarith
  exact ⟨hdVal.trans hpVal.symm, X, hXfeas, hpVal.symm⟩

end ConicForm
end HermitianSDP

/-! ### Concrete `[Nontrivial]` `Fin 2` witnesses -/

namespace ProperCone

/-- Strictly positive-definite interior witness `I₂` in `ProperCone.hermPsdCone (Fin 2)`. -/
theorem exists_mem_interior_hermPsdCone_fin_two :
    ∃ X : Matrix.HermFrobenius (Fin 2),
      X ∈ interior (hermPsdCone (Fin 2) : Set (Matrix.HermFrobenius (Fin 2))) ∧ X ≠ 0 := by
  let I₂ := Matrix.HermFrobenius.ofIsHermitian (1 : Matrix (Fin 2) (Fin 2) ℂ) Matrix.isHermitian_one
  refine ⟨I₂, mem_interior_hermPsdCone_iff.mpr Matrix.PosDef.one, fun h0 ↦ ?_⟩
  have h00 : I₂.toMatrix 0 0 = 0 := by rw [h0, map_zero]; rfl
  simp [I₂] at h00

/-- Rank-one boundary witness in `ProperCone.hermPsdCone (Fin 2)` outside its interior. -/
theorem exists_mem_hermPsdCone_not_mem_interior_fin_two :
    ∃ X : Matrix.HermFrobenius (Fin 2),
      X ∈ hermPsdCone (Fin 2) ∧ X ≠ 0 ∧
        X ∉ interior (hermPsdCone (Fin 2) : Set (Matrix.HermFrobenius (Fin 2))) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  refine ⟨Matrix.HermFrobenius.outerSelf e₀,
    Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf e₀, ?_, ?_⟩
  · rw [ne_eq, Matrix.HermFrobenius.outerSelf_eq_zero_iff]; intro h0
    have h1 : e₀.ofLp 0 = 0 := by rw [h0]; rfl
    simp [e₀] at h1
  · rw [mem_interior_hermPsdCone_iff]; intro hpd
    let v₁ : Fin 2 → ℂ := ![0, 1]
    have hpos : 0 < (star v₁ ⬝ᵥ (Matrix.HermFrobenius.outerSelf e₀).toMatrix.mulVec v₁).re :=
      hpd.re_dotProduct_pos (fun h0 ↦ one_ne_zero (congrFun h0 1))
    have hzero : (star v₁ ⬝ᵥ (Matrix.HermFrobenius.outerSelf e₀).toMatrix.mulVec v₁).re = 0 := by
      simp [e₀, v₁, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
    linarith

/-- Indefinite complex Hermitian `2 × 2` witness `diag(1, -1)` outside `±hermPsdCone (Fin 2)`. -/
theorem exists_indefinite_hermFrobenius_fin_two :
    ∃ A : Matrix.HermFrobenius (Fin 2), A ∉ hermPsdCone (Fin 2) ∧ -A ∉ hermPsdCone (Fin 2) := by
  let d : Fin 2 → ℂ := ![1, -1]
  have hd : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint d (funext fun i ↦ by fin_cases i <;> simp [d])
  let A := Matrix.HermFrobenius.ofIsHermitian (Matrix.diagonal d) hd
  refine ⟨A, fun hpsd ↦ ?_, fun hpsd ↦ ?_⟩
  · have h1 : (0 : ℝ) ≤ (A.toMatrix 1 1).re := (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 1))).1
    simp [A, d] at h1; linarith
  · have h0 : (0 : ℝ) ≤ ((-A).toMatrix 0 0).re :=
      (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
    simp [A, d] at h0; linarith

end ProperCone
