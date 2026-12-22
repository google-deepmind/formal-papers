module

public import PaperLib.InformationTheory.QuantumChannel.Channel
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Partial Trace, Kronecker Products, Channel Compatibility, and No-Cloning

Tensor-product infrastructure for finite-dimensional quantum channels on matrix C⋆-algebras
`CStarMatrix n n ℂ`:

1. **Partial trace maps**: `CStarMatrix.partialTraceRightLinearMap`,
   `CStarMatrix.partialTraceRightCP`, `CStarMatrix.partialTraceLeftLinearMap`, and
   `CStarMatrix.partialTraceLeftCP`, proved completely positive via explicit Kraus
     families and
   equipped with trace, Kronecker, identity, and Heisenberg-dual identities.
2. **Kronecker tensor product of CP maps**: `CompletelyPositiveMap.kroneckerLinearMap` and
   `CompletelyPositiveMap.kronecker`, proved completely positive via tensor-product Kraus
   operators, with matrix-unit, composition, linearity, and partial-trace compatibility laws.
3. **Product channels, compatibility, and no-cloning**:
   `QuantumInformation.QuantumChannel.partialTraceRight`,
   `QuantumInformation.QuantumChannel.partialTraceLeft`,
   `QuantumInformation.QuantumChannel.kronecker`, channel compatibility
   (`QuantumInformation.AreCompatibleChannels`) with post-processing closure, an unconditional proof
   of the no-cloning theorem (`QuantumInformation.not_areCompatibleChannels_id_self`), and explicit
   compatible and incompatible `Fin 2` qubit channel witnesses.

## Main declarations

- `CStarMatrix.partialTraceRightLinearMap`, `CStarMatrix.partialTraceRightCP`,
  `CStarMatrix.partialTraceLeftLinearMap`, `CStarMatrix.partialTraceLeftCP`,
  `CStarMatrix.partialTraceRightCP_comp_dual_one`,
  `CStarMatrix.partialTraceLeftCP_comp_dual_one`,
  `CStarMatrix.dual_one_eq_of_forall_isDensityMatrix_partialTraceRight`,
  `CStarMatrix.dual_one_eq_of_forall_isDensityMatrix_partialTraceLeft`.
- `CompletelyPositiveMap.kroneckerLinearMap`, `CompletelyPositiveMap.kronecker`,
  `kronecker_comp`, `CompletelyPositiveMap.kronecker_id_id`,
  `_root_.CompletelyPositiveMap.partialTraceRightCP_comp_kronecker_of_isTracePreserving`,
  `_root_.CompletelyPositiveMap.partialTraceLeftCP_comp_kronecker_of_isTracePreserving`.
- `QuantumInformation.QuantumChannel.partialTraceRight`,
  `QuantumInformation.QuantumChannel.partialTraceLeft`,
  `QuantumInformation.QuantumChannel.kronecker`, `QuantumInformation.AreCompatibleChannels`,
  `QuantumInformation.not_areCompatibleChannels_id_self`,
  `QuantumInformation.QuantumChannel.pauliXConj`,
  `QuantumInformation.exists_compatibleChannels_fin_two`,
  `QuantumInformation.exists_distinct_incompatibleChannels_fin_two`.

## References

* Arindam Mitra, Máté Farkas, *On the compatibility of quantum instruments*, arXiv:2110.00932
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder

namespace CStarMatrix

/-! ### Partial trace linear maps and completely positive maps -/

section PartialTrace

/-- The partial trace over the second subsystem as a `ℂ`-linear map
`CStarMatrix (m × n) (m × n) ℂ →ₗ[ℂ] CStarMatrix m m ℂ`. -/
def partialTraceRightLinearMap (m n : Type*) [Fintype n] :
    CStarMatrix (m × n) (m × n) ℂ →ₗ[ℂ] CStarMatrix m m ℂ where
  toFun X := ofMatrix (Matrix.partialTraceRight (ofMatrix.symm X))
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp [Finset.mul_sum]

/-- Definitional unfolding of `CStarMatrix.partialTraceRightLinearMap`. -/
theorem partialTraceRightLinearMap_def (m n : Type*) [Fintype n]
    (X : CStarMatrix (m × n) (m × n) ℂ) :
    partialTraceRightLinearMap m n X = ofMatrix (Matrix.partialTraceRight (ofMatrix.symm X)) :=
  rfl

/-- Entrywise evaluation of `CStarMatrix.partialTraceRightLinearMap`. -/
@[simp, grind =] theorem partialTraceRightLinearMap_apply (m n : Type*) [Fintype n]
    (X : CStarMatrix (m × n) (m × n) ℂ) (i j : m) :
    partialTraceRightLinearMap m n X i j = ∑ k : n, X (i, k) (j, k) := by
  simp [partialTraceRightLinearMap_def]

/-- Action of `CStarMatrix.partialTraceRightLinearMap` on `ofMatrix X`. -/
@[simp] theorem partialTraceRightLinearMap_ofMatrix (m n : Type*) [Fintype n]
    (X : Matrix (m × n) (m × n) ℂ) :
    partialTraceRightLinearMap m n (ofMatrix X) = ofMatrix (Matrix.partialTraceRight X) := rfl

private lemma partialTraceRightLinearMap_eq_schrodingerKraus (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : CStarMatrix (m × n) (m × n) ℂ) :
    partialTraceRightLinearMap m n X =
      schrodingerKrausMap
        (fun s : n ↦ ofMatrix (Matrix.of fun i (p : m × n) ↦ if p = (i, s) then (1 : ℂ) else 0))
        X := by
  let K : n → CStarMatrix m (m × n) ℂ := fun s ↦
    ofMatrix (Matrix.of fun i p ↦ if p = (i, s) then (1 : ℂ) else 0)
  ext i j
  rw [partialTraceRightLinearMap_apply, schrodingerKrausMap_apply, sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hL (p : m × n) : (K s * X) i p = X (i, s) p := by
    rw [mul_apply, Finset.sum_eq_single (i, s)]
    · change (if (i, s) = (i, s) then (1 : ℂ) else 0) * X (i, s) p = X (i, s) p
      simp
    · intro r _ hr
      change (if r = (i, s) then (1 : ℂ) else 0) * X r p = 0
      simp [hr]
    · intro hi; exact absurd (Finset.mem_univ (i, s)) hi
  rw [mul_apply, Finset.sum_eq_single (j, s)]
  · rw [hL, conjTranspose_apply]
    change X (i, s) (j, s) = X (i, s) (j, s) * star (if (j, s) = (j, s) then (1 : ℂ) else 0)
    simp
  · intro p _ hp
    rw [hL, conjTranspose_apply]
    change X (i, s) p * star (if p = (j, s) then (1 : ℂ) else 0) = 0
    simp [hp]
  · intro hj; exact absurd (Finset.mem_univ (j, s)) hj

/-- The partial trace over the second subsystem as a completely positive map
`CStarMatrix (m × n) (m × n) ℂ →CP CStarMatrix m m ℂ`. -/
def partialTraceRightCP (m n : Type*) [Fintype m] [Fintype n] :
    CStarMatrix (m × n) (m × n) ℂ →CP CStarMatrix m m ℂ where
  toLinearMap := partialTraceRightLinearMap m n
  map_cstarMatrix_nonneg' k M hM := by
    classical
    let K : n → CStarMatrix m (m × n) ℂ := fun s ↦
      ofMatrix (Matrix.of fun i p ↦ if p = (i, s) then (1 : ℂ) else 0)
    have hmap : M.map (partialTraceRightLinearMap m n) = M.map (schrodingerKrausMap K) := by
      ext p q i j
      exact congrArg (fun Z : CStarMatrix m m ℂ ↦ Z i j)
        (partialTraceRightLinearMap_eq_schrodingerKraus m n (M p q))
    exact hmap ▸ (schrodingerKrausMap K).map_cstarMatrix_nonneg' k M hM

/-- Definitional unfolding of `CStarMatrix.partialTraceRightCP`. -/
theorem partialTraceRightCP_def (m n : Type*) [Fintype m] [Fintype n]
    (X : CStarMatrix (m × n) (m × n) ℂ) :
    partialTraceRightCP m n X = ofMatrix (Matrix.partialTraceRight (ofMatrix.symm X)) := rfl

/-- Underlying linear map of `CStarMatrix.partialTraceRightCP`. -/
@[simp] theorem toLinearMap_partialTraceRightCP (m n : Type*) [Fintype m] [Fintype n] :
    (partialTraceRightCP m n).toLinearMap = partialTraceRightLinearMap m n := rfl

/-- Entrywise evaluation of `CStarMatrix.partialTraceRightCP`. -/
@[simp, grind =] theorem partialTraceRightCP_apply (m n : Type*) [Fintype m] [Fintype n]
    (X : CStarMatrix (m × n) (m × n) ℂ) (i j : m) :
    partialTraceRightCP m n X i j = ∑ k : n, X (i, k) (j, k) := by
  simp [partialTraceRightCP_def]

/-- `CStarMatrix.partialTraceRightCP` preserves matrix trace. -/
@[simp] theorem trace_partialTraceRightCP (m n : Type*) [Fintype m] [Fintype n]
    (X : CStarMatrix (m × n) (m × n) ℂ) :
    trace (partialTraceRightCP m n X) = trace X :=
  Matrix.trace_partialTraceRight (ofMatrix.symm X)

/-- Partial trace over the second subsystem on a Kronecker product `ofMatrix (A ⊗ₖ B)`. -/
@[simp] theorem partialTraceRightCP_ofMatrix_kronecker (m n : Type*) [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceRightCP m n (ofMatrix (A ⊗ₖ B)) = ofMatrix (B.trace • A) := by
  rw [partialTraceRightCP_def]
  exact congrArg ofMatrix (Matrix.partialTraceRight_kronecker A B)

/-- Partial trace over the second subsystem on the identity matrix `1`. -/
@[simp] theorem partialTraceRightCP_one (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    partialTraceRightCP m n 1 = (Fintype.card n : ℂ) • (1 : CStarMatrix m m ℂ) := by
  rw [partialTraceRightCP_def]
  exact congrArg ofMatrix (Matrix.partialTraceRight_one (R := ℂ) (m := m) (n := n))

/-- The partial trace over the first subsystem as a `ℂ`-linear map
`CStarMatrix (m × n) (m × n) ℂ →ₗ[ℂ] CStarMatrix n n ℂ`. -/
def partialTraceLeftLinearMap (m n : Type*) [Fintype m] :
    CStarMatrix (m × n) (m × n) ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun X := ofMatrix (Matrix.partialTraceLeft (ofMatrix.symm X))
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp [Finset.mul_sum]

/-- Definitional unfolding of `CStarMatrix.partialTraceLeftLinearMap`. -/
theorem partialTraceLeftLinearMap_def (m n : Type*) [Fintype m]
    (X : CStarMatrix (m × n) (m × n) ℂ) :
    partialTraceLeftLinearMap m n X = ofMatrix (Matrix.partialTraceLeft (ofMatrix.symm X)) := rfl

/-- Entrywise evaluation of `CStarMatrix.partialTraceLeftLinearMap`. -/
@[simp, grind =] theorem partialTraceLeftLinearMap_apply (m n : Type*) [Fintype m]
    (X : CStarMatrix (m × n) (m × n) ℂ) (i j : n) :
    partialTraceLeftLinearMap m n X i j = ∑ k : m, X (k, i) (k, j) := by
  simp [partialTraceLeftLinearMap_def]

/-- Action of `CStarMatrix.partialTraceLeftLinearMap` on `ofMatrix X`. -/
@[simp] theorem partialTraceLeftLinearMap_ofMatrix (m n : Type*) [Fintype m]
    (X : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeftLinearMap m n (ofMatrix X) = ofMatrix (Matrix.partialTraceLeft X) := rfl

private lemma partialTraceLeftLinearMap_eq_schrodingerKraus (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : CStarMatrix (m × n) (m × n) ℂ) :
    partialTraceLeftLinearMap m n X =
      schrodingerKrausMap
        (fun s : m ↦ ofMatrix (Matrix.of fun j (p : m × n) ↦ if p = (s, j) then (1 : ℂ) else 0))
        X := by
  let L : m → CStarMatrix n (m × n) ℂ := fun s ↦
    ofMatrix (Matrix.of fun j p ↦ if p = (s, j) then (1 : ℂ) else 0)
  ext i j
  rw [partialTraceLeftLinearMap_apply, schrodingerKrausMap_apply, sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hL (p : m × n) : (L s * X) i p = X (s, i) p := by
    rw [mul_apply, Finset.sum_eq_single (s, i)]
    · change (if (s, i) = (s, i) then (1 : ℂ) else 0) * X (s, i) p = X (s, i) p
      simp
    · intro r _ hr
      change (if r = (s, i) then (1 : ℂ) else 0) * X r p = 0
      simp [hr]
    · intro hi; exact absurd (Finset.mem_univ (s, i)) hi
  rw [mul_apply, Finset.sum_eq_single (s, j)]
  · rw [hL, conjTranspose_apply]
    change X (s, i) (s, j) = X (s, i) (s, j) * star (if (s, j) = (s, j) then (1 : ℂ) else 0)
    simp
  · intro p _ hp
    rw [hL, conjTranspose_apply]
    change X (s, i) p * star (if p = (s, j) then (1 : ℂ) else 0) = 0
    simp [hp]
  · intro hj; exact absurd (Finset.mem_univ (s, j)) hj

/-- The partial trace over the first subsystem as a completely positive map
`CStarMatrix (m × n) (m × n) ℂ →CP CStarMatrix n n ℂ`. -/
def partialTraceLeftCP (m n : Type*) [Fintype m] [Fintype n] :
    CStarMatrix (m × n) (m × n) ℂ →CP CStarMatrix n n ℂ where
  toLinearMap := partialTraceLeftLinearMap m n
  map_cstarMatrix_nonneg' k M hM := by
    classical
    let L : m → CStarMatrix n (m × n) ℂ := fun s ↦
      ofMatrix (Matrix.of fun j p ↦ if p = (s, j) then (1 : ℂ) else 0)
    have hmap : M.map (partialTraceLeftLinearMap m n) = M.map (schrodingerKrausMap L) := by
      ext p q i j
      exact congrArg (fun Z : CStarMatrix n n ℂ ↦ Z i j)
        (partialTraceLeftLinearMap_eq_schrodingerKraus m n (M p q))
    exact hmap ▸ (schrodingerKrausMap L).map_cstarMatrix_nonneg' k M hM

/-- Definitional unfolding of `CStarMatrix.partialTraceLeftCP`. -/
theorem partialTraceLeftCP_def (m n : Type*) [Fintype m] [Fintype n]
    (X : CStarMatrix (m × n) (m × n) ℂ) :
    partialTraceLeftCP m n X = ofMatrix (Matrix.partialTraceLeft (ofMatrix.symm X)) := rfl

/-- Underlying linear map of `CStarMatrix.partialTraceLeftCP`. -/
@[simp] theorem toLinearMap_partialTraceLeftCP (m n : Type*) [Fintype m] [Fintype n] :
    (partialTraceLeftCP m n).toLinearMap = partialTraceLeftLinearMap m n := rfl

/-- Entrywise evaluation of `CStarMatrix.partialTraceLeftCP`. -/
@[simp, grind =] theorem partialTraceLeftCP_apply (m n : Type*) [Fintype m] [Fintype n]
    (X : CStarMatrix (m × n) (m × n) ℂ) (i j : n) :
    partialTraceLeftCP m n X i j = ∑ k : m, X (k, i) (k, j) := by
  simp [partialTraceLeftCP_def]

/-- `CStarMatrix.partialTraceLeftCP` preserves matrix trace. -/
@[simp] theorem trace_partialTraceLeftCP (m n : Type*) [Fintype m] [Fintype n]
    (X : CStarMatrix (m × n) (m × n) ℂ) :
    trace (partialTraceLeftCP m n X) = trace X :=
  Matrix.trace_partialTraceLeft (ofMatrix.symm X)

/-- Partial trace over the first subsystem on a Kronecker product `ofMatrix (A ⊗ₖ B)`. -/
@[simp] theorem partialTraceLeftCP_ofMatrix_kronecker (m n : Type*) [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceLeftCP m n (ofMatrix (A ⊗ₖ B)) = ofMatrix (A.trace • B) := by
  rw [partialTraceLeftCP_def]
  exact congrArg ofMatrix (Matrix.partialTraceLeft_kronecker A B)

/-- Partial trace over the first subsystem on the identity matrix `1`. -/
@[simp] theorem partialTraceLeftCP_one (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    partialTraceLeftCP m n 1 = (Fintype.card m : ℂ) • (1 : CStarMatrix n n ℂ) := by
  rw [partialTraceLeftCP_def]
  exact congrArg ofMatrix (Matrix.partialTraceLeft_one (R := ℂ) (m := m) (n := n))

/-- The Heisenberg dual of `_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
  (partialTraceRightCP k₁ k₂) Γ` at `1` equals `Γ.dual 1`. -/
@[simp] theorem partialTraceRightCP_comp_dual_one {n k₁ k₂ : Type*} [Fintype n] [Fintype k₁]
    [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    (Γ : CStarMatrix n n ℂ →CP CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ) :
    (_root_.CompletelyPositiveMap.dual
      (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (partialTraceRightCP k₁ k₂) Γ))
        1 = Γ.dual 1 := by
  rw [ext_iff_trace_mul_left]
  intro ρ
  calc trace (ρ * (_root_.CompletelyPositiveMap.dual
    (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (partialTraceRightCP k₁ k₂) Γ)) 1)
      = trace ((_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (partialTraceRightCP k₁
        k₂) Γ) ρ * 1) :=
        CompletelyPositiveMap.trace_mul_dual _ ρ 1
    _ = trace (partialTraceRightCP k₁ k₂ (Γ ρ)) := by rw [mul_one]; rfl
    _ = trace (Γ ρ) := trace_partialTraceRightCP k₁ k₂ (Γ ρ)
    _ = trace (Γ ρ * 1) := by rw [mul_one]
    _ = trace (ρ * Γ.dual 1) := (CompletelyPositiveMap.trace_mul_dual Γ ρ 1).symm

/-- The Heisenberg dual of `_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
  (partialTraceLeftCP k₁ k₂) Γ` at `1` equals `Γ.dual 1`. -/
@[simp] theorem partialTraceLeftCP_comp_dual_one {n k₁ k₂ : Type*} [Fintype n] [Fintype k₁]
    [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    (Γ : CStarMatrix n n ℂ →CP CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ) :
    (_root_.CompletelyPositiveMap.dual
      (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (partialTraceLeftCP k₁ k₂) Γ)) 1
        = Γ.dual 1 := by
  rw [ext_iff_trace_mul_left]
  intro ρ
  calc trace (ρ * (_root_.CompletelyPositiveMap.dual
    (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (partialTraceLeftCP k₁ k₂) Γ)) 1)
      = trace ((_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (partialTraceLeftCP k₁
        k₂) Γ) ρ * 1) :=
        CompletelyPositiveMap.trace_mul_dual _ ρ 1
    _ = trace (partialTraceLeftCP k₁ k₂ (Γ ρ)) := by rw [mul_one]; rfl
    _ = trace (Γ ρ) := trace_partialTraceLeftCP k₁ k₂ (Γ ρ)
    _ = trace (Γ ρ * 1) := by rw [mul_one]
    _ = trace (ρ * Γ.dual 1) := (CompletelyPositiveMap.trace_mul_dual Γ ρ 1).symm

/-- If `Λ` agrees with the right partial trace of `Γ` on all density matrices, then `Λ.dual 1 =
Γ.dual 1`. -/
theorem dual_one_eq_of_forall_isDensityMatrix_partialTraceRight {n k₁ k₂ : Type*} [Fintype n]
    [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {Λ : CStarMatrix n n ℂ →CP CStarMatrix k₁ k₁ ℂ}
    {Γ : CStarMatrix n n ℂ →CP CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ}
    (h : ∀ ρ, IsDensityMatrix ρ → Λ ρ = partialTraceRightCP k₁ k₂ (Γ ρ)) :
    Λ.dual 1 = Γ.dual 1 := by
  refine eq_of_forall_isDensityMatrix_trace_mul_eq fun ρ hρ ↦ ?_
  calc trace (ρ * Λ.dual 1)
      = trace (Λ ρ * 1) := CompletelyPositiveMap.trace_mul_dual Λ ρ 1
    _ = trace (Λ ρ) := by rw [mul_one]
    _ = trace (partialTraceRightCP k₁ k₂ (Γ ρ)) := congrArg trace (h ρ hρ)
    _ = trace (Γ ρ) := trace_partialTraceRightCP k₁ k₂ (Γ ρ)
    _ = trace (Γ ρ * 1) := by rw [mul_one]
    _ = trace (ρ * Γ.dual 1) := (CompletelyPositiveMap.trace_mul_dual Γ ρ 1).symm

/-- If `Λ` agrees with the left partial trace of `Γ` on all density matrices, then `Λ.dual 1 =
Γ.dual 1`. -/
theorem dual_one_eq_of_forall_isDensityMatrix_partialTraceLeft {n k₁ k₂ : Type*} [Fintype n]
    [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]
    {Λ : CStarMatrix n n ℂ →CP CStarMatrix k₂ k₂ ℂ}
    {Γ : CStarMatrix n n ℂ →CP CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ}
    (h : ∀ ρ, IsDensityMatrix ρ → Λ ρ = partialTraceLeftCP k₁ k₂ (Γ ρ)) :
    Λ.dual 1 = Γ.dual 1 := by
  refine eq_of_forall_isDensityMatrix_trace_mul_eq fun ρ hρ ↦ ?_
  calc trace (ρ * Λ.dual 1)
      = trace (Λ ρ * 1) := CompletelyPositiveMap.trace_mul_dual Λ ρ 1
    _ = trace (Λ ρ) := by rw [mul_one]
    _ = trace (partialTraceLeftCP k₁ k₂ (Γ ρ)) := congrArg trace (h ρ hρ)
    _ = trace (Γ ρ) := trace_partialTraceLeftCP k₁ k₂ (Γ ρ)
    _ = trace (Γ ρ * 1) := by rw [mul_one]
    _ = trace (ρ * Γ.dual 1) := (CompletelyPositiveMap.trace_mul_dual Γ ρ 1).symm

end PartialTrace

end CStarMatrix

/-! ### Kronecker tensor product of completely positive maps -/

namespace CompletelyPositiveMap

section Kronecker

private lemma kroneckerLinearMap_add_aux {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ)
    (X Y : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ) (a b : k₁ × k₂) :
    (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, (X + Y) (i₁, i₂) (j₁, j₂) *
        Φ₁ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
        Φ₂ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2) =
      (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, X (i₁, i₂) (j₁, j₂) *
          Φ₁ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
          Φ₂ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2) +
        (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, Y (i₁, i₂) (j₁, j₂) *
          Φ₁ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
          Φ₂ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2) := by
  simp only [CStarMatrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma kroneckerLinearMap_smul_aux {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ)
    (c : ℂ) (X : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ) (a b : k₁ × k₂) :
    (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, (c • X) (i₁, i₂) (j₁, j₂) *
        Φ₁ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
        Φ₂ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2) =
      c * (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, X (i₁, i₂) (j₁, j₂) *
        Φ₁ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
        Φ₂ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2) := by
  simp only [CStarMatrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The Kronecker tensor product `Φ₁ ⊗ Φ₂` of two completely positive maps on matrix C⋆-algebras,
as a `ℂ`-linear map. -/
def kroneckerLinearMap {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ →ₗ[ℂ] CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ where
  toFun X := CStarMatrix.ofMatrix (Matrix.of fun a b ↦
    ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, X (i₁, i₂) (j₁, j₂) *
      Φ₁ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
      Φ₂ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2)
  map_add' X Y := by
    ext a b
    exact kroneckerLinearMap_add_aux Φ₁ Φ₂ X Y a b
  map_smul' c X := by
    ext a b
    exact kroneckerLinearMap_smul_aux Φ₁ Φ₂ c X a b

/-- Definitional unfolding of `CompletelyPositiveMap.kroneckerLinearMap`. -/
theorem kroneckerLinearMap_def {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ)
    (X : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ) :
    kroneckerLinearMap Φ₁ Φ₂ X = CStarMatrix.ofMatrix (Matrix.of fun a b ↦
      ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, X (i₁, i₂) (j₁, j₂) *
        Φ₁ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
        Φ₂ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2) :=
  rfl

/-- Entrywise evaluation of `CompletelyPositiveMap.kroneckerLinearMap`. -/
@[simp, grind =] theorem kroneckerLinearMap_apply {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂] [DecidableEq n₁] [DecidableEq n₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ)
    (X : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ) (a b : k₁ × k₂) :
    kroneckerLinearMap Φ₁ Φ₂ X a b =
      ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, X (i₁, i₂) (j₁, j₂) *
        Φ₁ (CStarMatrix.stdBasis i₁ j₁) a.1 b.1 *
        Φ₂ (CStarMatrix.stdBasis i₂ j₂) a.2 b.2 := by
  rw [kroneckerLinearMap_def]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Subsingleton.elim (Classical.decEq n₁) ‹DecidableEq n₁›,
    Subsingleton.elim (Classical.decEq n₂) ‹DecidableEq n₂›]

private lemma kroneckerLinearMap_ofMatrix_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ)
    (A₁ : Matrix n₁ n₁ ℂ) (A₂ : Matrix n₂ n₂ ℂ) :
    kroneckerLinearMap Φ₁ Φ₂ (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) =
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (Φ₁ (CStarMatrix.ofMatrix A₁)) ⊗ₖ
        CStarMatrix.ofMatrix.symm (Φ₂ (CStarMatrix.ofMatrix A₂))) := by
  classical
  have h₁ : CStarMatrix.ofMatrix A₁ =
      ∑ i₁, ∑ j₁, A₁ i₁ j₁ • CStarMatrix.stdBasis i₁ j₁ := by
    simpa using CStarMatrix.matrix_eq_sum_stdBasis (CStarMatrix.ofMatrix A₁)
  have h₂ : CStarMatrix.ofMatrix A₂ =
      ∑ i₂, ∑ j₂, A₂ i₂ j₂ • CStarMatrix.stdBasis i₂ j₂ := by
    simpa using CStarMatrix.matrix_eq_sum_stdBasis (CStarMatrix.ofMatrix A₂)
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [kroneckerLinearMap_apply]
  change (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, (A₁ i₁ j₁ * A₂ i₂ j₂) *
      Φ₁ (CStarMatrix.stdBasis i₁ j₁) a₁ b₁ * Φ₂ (CStarMatrix.stdBasis i₂ j₂) a₂ b₂) =
    Φ₁ (CStarMatrix.ofMatrix A₁) a₁ b₁ * Φ₂ (CStarMatrix.ofMatrix A₂) a₂ b₂
  conv_rhs =>
    rw [h₁, h₂, map_sum, map_sum]
    simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

private lemma kroneckerLinearMap_eq_schrodingerKraus {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    ∃ K : ((n₁ × k₁) × (n₂ × k₂)) → CStarMatrix (k₁ × k₂) (n₁ × n₂) ℂ,
      ∀ X, kroneckerLinearMap Φ₁ Φ₂ X = CStarMatrix.schrodingerKrausMap K X := by
  classical
  obtain ⟨K₁, hK₁⟩ := Φ₁.exists_schrodingerKraus
  obtain ⟨K₂, hK₂⟩ := Φ₂.exists_schrodingerKraus
  let K : ((n₁ × k₁) × (n₂ × k₂)) → CStarMatrix (k₁ × k₂) (n₁ × n₂) ℂ := fun s ↦
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (K₁ s.1) ⊗ₖ
      CStarMatrix.ofMatrix.symm (K₂ s.2))
  refine ⟨K, fun X ↦ ?_⟩
  have hstd (i₁ j₁ : n₁) (i₂ j₂ : n₂) :
      kroneckerLinearMap Φ₁ Φ₂ (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂)) =
        CStarMatrix.schrodingerKrausMap K (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂)) := by
    have hbasis : CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂) =
        CStarMatrix.ofMatrix (Matrix.single i₁ j₁ (1 : ℂ) ⊗ₖ Matrix.single i₂ j₂ (1 : ℂ)) := by
      rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
    rw [hbasis, kroneckerLinearMap_ofMatrix_kronecker]
    rw [CStarMatrix.schrodingerKrausMap_apply, Fintype.sum_prod_type]
    have hterm (s₁ : n₁ × k₁) (s₂ : n₂ × k₂) :
        K (s₁, s₂) *
            CStarMatrix.ofMatrix (Matrix.single i₁ j₁ (1 : ℂ) ⊗ₖ Matrix.single i₂ j₂ (1 : ℂ)) *
            (K (s₁, s₂)).conjTranspose =
          CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm
                (K₁ s₁ * CStarMatrix.stdBasis i₁ j₁ * (K₁ s₁).conjTranspose) ⊗ₖ
              CStarMatrix.ofMatrix.symm
                (K₂ s₂ * CStarMatrix.stdBasis i₂ j₂ * (K₂ s₂).conjTranspose)) := by
      apply CStarMatrix.ofMatrix.symm.injective
      change (CStarMatrix.ofMatrix.symm (K₁ s₁) ⊗ₖ CStarMatrix.ofMatrix.symm (K₂ s₂)) *
          (Matrix.single i₁ j₁ (1 : ℂ) ⊗ₖ Matrix.single i₂ j₂ (1 : ℂ)) *
          (CStarMatrix.ofMatrix.symm (K₁ s₁) ⊗ₖ CStarMatrix.ofMatrix.symm (K₂ s₂)).conjTranspose =
        (CStarMatrix.ofMatrix.symm (K₁ s₁) * Matrix.single i₁ j₁ (1 : ℂ) *
            (CStarMatrix.ofMatrix.symm (K₁ s₁)).conjTranspose) ⊗ₖ
          (CStarMatrix.ofMatrix.symm (K₂ s₂) * Matrix.single i₂ j₂ (1 : ℂ) *
            (CStarMatrix.ofMatrix.symm (K₂ s₂)).conjTranspose)
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp_rw [hterm]
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [CStarMatrix.sum_apply, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
      CStarMatrix.ofMatrix_symm_apply]
    have he₁ := congrArg (fun Z : CStarMatrix k₁ k₁ ℂ ↦ Z a₁ b₁)
      (hK₁ (CStarMatrix.stdBasis i₁ j₁))
    have he₂ := congrArg (fun Z : CStarMatrix k₂ k₂ ℂ ↦ Z a₂ b₂)
      (hK₂ (CStarMatrix.stdBasis i₂ j₂))
    simp only [CStarMatrix.sum_apply] at he₁ he₂
    change Φ₁ (CStarMatrix.stdBasis i₁ j₁) a₁ b₁ * Φ₂ (CStarMatrix.stdBasis i₂ j₂) a₂ b₂ = _
    rw [he₁, he₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul, hstd p.1 q.1 p.2 q.2]

/-- The Kronecker tensor product `Φ₁.kronecker Φ₂ : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ →CP
CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ` of two completely positive maps on matrix C⋆-algebras. -/
def kronecker {n₁ k₁ n₂ k₂ : Type*} [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ →CP CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ where
  toLinearMap := kroneckerLinearMap Φ₁ Φ₂
  map_cstarMatrix_nonneg' k M hM := by
    obtain ⟨K, hK⟩ := kroneckerLinearMap_eq_schrodingerKraus Φ₁ Φ₂
    have hmap : M.map (kroneckerLinearMap Φ₁ Φ₂) = M.map (CStarMatrix.schrodingerKrausMap K) := by
      ext p q i j
      exact congrArg (fun Z : CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ ↦ Z i j) (hK (M p q))
    exact hmap ▸ (CStarMatrix.schrodingerKrausMap K).map_cstarMatrix_nonneg' k M hM

/-- Definitional unfolding of `CompletelyPositiveMap.kronecker`. -/
theorem kronecker_def {n₁ k₁ n₂ k₂ : Type*} [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ)
    (X : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ) :
    Φ₁.kronecker Φ₂ X = kroneckerLinearMap Φ₁ Φ₂ X := rfl

/-- Underlying linear map of `CompletelyPositiveMap.kronecker`. -/
@[simp] theorem toLinearMap_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    (Φ₁.kronecker Φ₂).toLinearMap = kroneckerLinearMap Φ₁ Φ₂ := rfl

/-- Action of `Φ₁.kronecker Φ₂` on a Kronecker product `ofMatrix (A₁ ⊗ₖ A₂)`. -/
@[simp] theorem kronecker_ofMatrix_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ)
    (A₁ : Matrix n₁ n₁ ℂ) (A₂ : Matrix n₂ n₂ ℂ) :
    Φ₁.kronecker Φ₂ (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) =
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (Φ₁ (CStarMatrix.ofMatrix A₁)) ⊗ₖ
        CStarMatrix.ofMatrix.symm (Φ₂ (CStarMatrix.ofMatrix A₂))) :=
  kroneckerLinearMap_ofMatrix_kronecker Φ₁ Φ₂ A₁ A₂

/-- Action of `Φ₁.kronecker Φ₂` on a product matrix unit `stdBasis (i₁, i₂) (j₁, j₂)`. -/
@[simp] theorem kronecker_stdBasis {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂] [DecidableEq n₁] [DecidableEq n₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ)
    (i₁ j₁ : n₁) (i₂ j₂ : n₂) :
    Φ₁.kronecker Φ₂ (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂)) =
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (Φ₁ (CStarMatrix.stdBasis i₁ j₁)) ⊗ₖ
        CStarMatrix.ofMatrix.symm (Φ₂ (CStarMatrix.stdBasis i₂ j₂))) := by
  have hbasis : CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂) =
      CStarMatrix.ofMatrix (Matrix.single i₁ j₁ (1 : ℂ) ⊗ₖ Matrix.single i₂ j₂ (1 : ℂ)) := by
    rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
  rw [hbasis, kronecker_ofMatrix_kronecker]
  rfl

private lemma ext_kronecker {n₁ n₂ M : Type*} [Fintype n₁] [Fintype n₂]
    [NonUnitalCStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    {Φ Ψ : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ →CP M}
    (h : ∀ (A₁ : Matrix n₁ n₁ ℂ) (A₂ : Matrix n₂ n₂ ℂ),
      Φ (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) = Ψ (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂))) :
    Φ = Ψ := by
  classical
  refine _root_.PaperLib.Analysis.OperatorAlgebraClassification.ext fun X ↦ ?_
  rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  have hbasis : CStarMatrix.stdBasis p q =
      CStarMatrix.ofMatrix (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
  rw [hbasis]
  exact h _ _

/-- Kronecker product of identity CP maps is the identity CP map. -/
theorem kronecker_id_id (n₁ n₂ : Type*) [Fintype n₁] [Fintype n₂] :
    (_root_.PaperLib.Analysis.OperatorAlgebraClassification.id (CStarMatrix n₁ n₁ ℂ)).kronecker
        (_root_.PaperLib.Analysis.OperatorAlgebraClassification.id (CStarMatrix n₂ n₂ ℂ)) =
      _root_.PaperLib.Analysis.OperatorAlgebraClassification.id (CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ)
        := by
  refine ext_kronecker fun A₁ A₂ ↦ ?_
  simp

/-- Functoriality of `CompletelyPositiveMap.kronecker` with respect to composition. -/
theorem kronecker_comp {n₁ k₁ m₁ n₂ k₂ m₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype m₁] [Fintype n₂] [Fintype k₂] [Fintype m₂]
    (Ψ₁ : CStarMatrix k₁ k₁ ℂ →CP CStarMatrix m₁ m₁ ℂ)
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Ψ₂ : CStarMatrix k₂ k₂ ℂ →CP CStarMatrix m₂ m₂ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp Ψ₁ Φ₁).kronecker
      (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp Ψ₂ Φ₂) =
        _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (Ψ₁.kronecker Ψ₂) (Φ₁.kronecker
          Φ₂) := by
  refine ext_kronecker fun A₁ A₂ ↦ ?_
  simp

/-- Left additivity of `CompletelyPositiveMap.kronecker` with respect to `addCP`. -/
theorem kronecker_addCP_left {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ Ψ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    (addCP Φ₁ Ψ₁).kronecker Φ₂ = addCP (Φ₁.kronecker Φ₂) (Ψ₁.kronecker Φ₂) := by
  refine ext_kronecker fun A₁ A₂ ↦ ?_
  simp only [kronecker_ofMatrix_kronecker, addCP_apply]
  exact congrArg CStarMatrix.ofMatrix (Matrix.add_kronecker _ _ _)

/-- Right additivity of `CompletelyPositiveMap.kronecker` with respect to `addCP`. -/
theorem kronecker_addCP_right {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ Ψ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    Φ₁.kronecker (addCP Φ₂ Ψ₂) = addCP (Φ₁.kronecker Φ₂) (Φ₁.kronecker Ψ₂) := by
  refine ext_kronecker fun A₁ A₂ ↦ ?_
  simp only [kronecker_ofMatrix_kronecker, addCP_apply]
  exact congrArg CStarMatrix.ofMatrix (Matrix.kronecker_add _ _ _)

/-- Left equivariance of `CompletelyPositiveMap.kronecker` with respect to `smulNonneg`. -/
theorem kronecker_smulNonneg_left {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (c : ℝ) (hc : 0 ≤ c) (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    (smulNonneg c hc Φ₁).kronecker Φ₂ = smulNonneg c hc (Φ₁.kronecker Φ₂) := by
  refine ext_kronecker fun A₁ A₂ ↦ ?_
  simp only [kronecker_ofMatrix_kronecker, smulNonneg_apply, CStarMatrix.smul_of]
  exact congrArg CStarMatrix.ofMatrix (Matrix.smul_kronecker (c : ℂ) _ _)

/-- Right equivariance of `CompletelyPositiveMap.kronecker` with respect to `smulNonneg`. -/
theorem kronecker_smulNonneg_right {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (c : ℝ) (hc : 0 ≤ c) (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    Φ₁.kronecker (smulNonneg c hc Φ₂) = smulNonneg c hc (Φ₁.kronecker Φ₂) := by
  refine ext_kronecker fun A₁ A₂ ↦ ?_
  simp only [kronecker_ofMatrix_kronecker, smulNonneg_apply, CStarMatrix.smul_of]
  exact congrArg CStarMatrix.ofMatrix (Matrix.kronecker_smul (c : ℂ) _ _)

/-- Left distributivity of `CompletelyPositiveMap.kronecker` over `sumCP`. -/
theorem kronecker_sumCP_left {ι n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (s : Finset ι) (f : ι → CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    (sumCP s f).kronecker Φ₂ = sumCP s fun i ↦ (f i).kronecker Φ₂ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ext_kronecker fun A₁ A₂ ↦ ?_
      simp only [kronecker_ofMatrix_kronecker, sumCP_apply, Finset.sum_empty]
      change CStarMatrix.ofMatrix
        (0 ⊗ₖ CStarMatrix.ofMatrix.symm (Φ₂ (CStarMatrix.ofMatrix A₂))) = 0
      rw [Matrix.zero_kronecker, CStarMatrix.of_zero]
  | insert a s ha ih =>
      have h1 : sumCP (insert a s) f = addCP (f a) (sumCP s f) := by
        refine _root_.PaperLib.Analysis.OperatorAlgebraClassification.ext fun X ↦ ?_
        simp [Finset.sum_insert ha]
      have h2 : sumCP (insert a s) (fun i ↦ (f i).kronecker Φ₂) =
          addCP ((f a).kronecker Φ₂) (sumCP s fun i ↦ (f i).kronecker Φ₂) := by
        refine _root_.PaperLib.Analysis.OperatorAlgebraClassification.ext fun X ↦ ?_
        simp [Finset.sum_insert ha]
      rw [h1, h2, kronecker_addCP_left, ih]

/-- Right distributivity of `CompletelyPositiveMap.kronecker` over `sumCP`. -/
theorem kronecker_sumCP_right {ι n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    (s : Finset ι) (f : ι → CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    Φ₁.kronecker (sumCP s f) = sumCP s fun i ↦ Φ₁.kronecker (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ext_kronecker fun A₁ A₂ ↦ ?_
      simp only [kronecker_ofMatrix_kronecker, sumCP_apply, Finset.sum_empty]
      change CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (Φ₁ (CStarMatrix.ofMatrix A₁)) ⊗ₖ 0) = 0
      rw [Matrix.kronecker_zero, CStarMatrix.of_zero]
  | insert a s ha ih =>
      have h1 : sumCP (insert a s) f = addCP (f a) (sumCP s f) := by
        refine _root_.PaperLib.Analysis.OperatorAlgebraClassification.ext fun X ↦ ?_
        simp [Finset.sum_insert ha]
      have h2 : sumCP (insert a s) (fun i ↦ Φ₁.kronecker (f i)) =
          addCP (Φ₁.kronecker (f a)) (sumCP s fun i ↦ Φ₁.kronecker (f i)) := by
        refine _root_.PaperLib.Analysis.OperatorAlgebraClassification.ext fun X ↦ ?_
        simp [Finset.sum_insert ha]
      rw [h1, h2, kronecker_addCP_right, ih]

/-- Right partial trace intertwines `Φ₁.kronecker Φ₂` with `Φ₁` whenever `Φ₂` is
trace-preserving. -/
theorem _root_.CompletelyPositiveMap.partialTraceRightCP_comp_kronecker_of_isTracePreserving {n₁ k₁
  n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ)
    {Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ}
    (hΦ₂ : QuantumInformation.IsTracePreserving Φ₂.toLinearMap) :
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (CStarMatrix.partialTraceRightCP k₁
      k₂) (Φ₁.kronecker Φ₂) =
      _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp Φ₁
        (CStarMatrix.partialTraceRightCP n₁ n₂) := by
  refine ext_kronecker fun A₁ A₂ ↦ ?_
  have htr : (CStarMatrix.ofMatrix.symm (Φ₂ (CStarMatrix.ofMatrix A₂))).trace = A₂.trace :=
    hΦ₂ (CStarMatrix.ofMatrix A₂)
  simp only [_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp_apply,
    kronecker_ofMatrix_kronecker,
    CStarMatrix.partialTraceRightCP_ofMatrix_kronecker, htr]
  change A₂.trace • Φ₁ (CStarMatrix.ofMatrix A₁) = Φ₁ (A₂.trace • CStarMatrix.ofMatrix A₁)
  exact (map_smul Φ₁ A₂.trace (CStarMatrix.ofMatrix A₁)).symm

/-- Left partial trace intertwines `Φ₁.kronecker Φ₂` with `Φ₂` whenever `Φ₁` is
trace-preserving. -/
theorem _root_.CompletelyPositiveMap.partialTraceLeftCP_comp_kronecker_of_isTracePreserving {n₁ k₁
  n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    {Φ₁ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ}
    (hΦ₁ : QuantumInformation.IsTracePreserving Φ₁.toLinearMap)
    (Φ₂ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ) :
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (CStarMatrix.partialTraceLeftCP k₁
      k₂) (Φ₁.kronecker Φ₂) =
      _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp Φ₂
        (CStarMatrix.partialTraceLeftCP n₁ n₂) := by
  refine ext_kronecker fun A₁ A₂ ↦ ?_
  have htr : (CStarMatrix.ofMatrix.symm (Φ₁ (CStarMatrix.ofMatrix A₁))).trace = A₁.trace :=
    hΦ₁ (CStarMatrix.ofMatrix A₁)
  simp only [_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp_apply,
    kronecker_ofMatrix_kronecker,
    CStarMatrix.partialTraceLeftCP_ofMatrix_kronecker, htr]
  change A₁.trace • Φ₂ (CStarMatrix.ofMatrix A₂) = Φ₂ (A₁.trace • CStarMatrix.ofMatrix A₂)
  exact (map_smul Φ₂ A₁.trace (CStarMatrix.ofMatrix A₂)).symm

end Kronecker

end CompletelyPositiveMap

/-! ### Product channels, channel compatibility, and the no-cloning theorem -/

namespace QuantumInformation

section ChannelTensor

/-- The partial trace channel over the second subsystem `(m × n) → m`. -/
def QuantumChannel.partialTraceRight (m n : Type*) [Fintype m] [Fintype n] :
    QuantumChannel (m × n) m :=
  ⟨CStarMatrix.partialTraceRightCP m n, fun X ↦ CStarMatrix.trace_partialTraceRightCP m n X⟩

/-- Underlying completely positive map of `QuantumChannel.partialTraceRight`. -/
@[simp] theorem QuantumChannel.toCP_partialTraceRight (m n : Type*) [Fintype m] [Fintype n] :
    (QuantumChannel.partialTraceRight m n).toCP = CStarMatrix.partialTraceRightCP m n := rfl

/-- Pointwise evaluation of `QuantumChannel.partialTraceRight`. -/
@[simp, grind =] theorem QuantumChannel.partialTraceRight_apply (m n : Type*)
    [Fintype m] [Fintype n] (X : CStarMatrix (m × n) (m × n) ℂ) :
    QuantumChannel.partialTraceRight m n X = CStarMatrix.partialTraceRightCP m n X := rfl

/-- The partial trace channel over the first subsystem `(m × n) → n`. -/
def QuantumChannel.partialTraceLeft (m n : Type*) [Fintype m] [Fintype n] :
    QuantumChannel (m × n) n :=
  ⟨CStarMatrix.partialTraceLeftCP m n, fun X ↦ CStarMatrix.trace_partialTraceLeftCP m n X⟩

/-- Underlying completely positive map of `QuantumChannel.partialTraceLeft`. -/
@[simp] theorem QuantumChannel.toCP_partialTraceLeft (m n : Type*) [Fintype m] [Fintype n] :
    (QuantumChannel.partialTraceLeft m n).toCP = CStarMatrix.partialTraceLeftCP m n := rfl

/-- Pointwise evaluation of `QuantumChannel.partialTraceLeft`. -/
@[simp, grind =] theorem QuantumChannel.partialTraceLeft_apply (m n : Type*)
    [Fintype m] [Fintype n] (X : CStarMatrix (m × n) (m × n) ℂ) :
    QuantumChannel.partialTraceLeft m n X = CStarMatrix.partialTraceLeftCP m n X := rfl

/-- The Kronecker tensor product channel `Φ₁.kronecker Φ₂ : QuantumChannel (n₁ × n₂) (k₁ × k₂)`
of two quantum channels `Φ₁` and `Φ₂`. -/
def QuantumChannel.kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂) :
    QuantumChannel (n₁ × n₂) (k₁ × k₂) :=
  ⟨Φ₁.toCP.kronecker Φ₂.toCP, fun X ↦ by
    have hcomp :=
      _root_.CompletelyPositiveMap.partialTraceRightCP_comp_kronecker_of_isTracePreserving
        Φ₁.toCP Φ₂.isTracePreserving
    calc CStarMatrix.trace ((Φ₁.toCP.kronecker Φ₂.toCP) X)
        = CStarMatrix.trace (CStarMatrix.partialTraceRightCP k₁ k₂
            ((Φ₁.toCP.kronecker Φ₂.toCP) X)) :=
          (CStarMatrix.trace_partialTraceRightCP k₁ k₂ _).symm
      _ = CStarMatrix.trace ((_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp
        (CStarMatrix.partialTraceRightCP k₁ k₂)
            (Φ₁.toCP.kronecker Φ₂.toCP)) X) := rfl
      _ = CStarMatrix.trace ((_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp Φ₁.toCP
        (CStarMatrix.partialTraceRightCP n₁ n₂)) X) := by
          rw [hcomp]
      _ = CStarMatrix.trace (Φ₁ (CStarMatrix.partialTraceRightCP n₁ n₂ X)) := rfl
      _ = CStarMatrix.trace (CStarMatrix.partialTraceRightCP n₁ n₂ X) := Φ₁.trace_map _
      _ = CStarMatrix.trace X := CStarMatrix.trace_partialTraceRightCP n₁ n₂ X⟩

/-- Underlying completely positive map of `QuantumChannel.kronecker`. -/
@[simp] theorem QuantumChannel.toCP_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂) :
    (Φ₁.kronecker Φ₂).toCP = Φ₁.toCP.kronecker Φ₂.toCP := rfl

/-- Action of `Φ₁.kronecker Φ₂` on a Kronecker product `ofMatrix (A₁ ⊗ₖ A₂)`. -/
theorem QuantumChannel.kronecker_ofMatrix_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂)
    (A₁ : Matrix n₁ n₁ ℂ) (A₂ : Matrix n₂ n₂ ℂ) :
    Φ₁.kronecker Φ₂ (CStarMatrix.ofMatrix (A₁ ⊗ₖ A₂)) =
      CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (Φ₁ (CStarMatrix.ofMatrix A₁)) ⊗ₖ
        CStarMatrix.ofMatrix.symm (Φ₂ (CStarMatrix.ofMatrix A₂))) :=
  CompletelyPositiveMap.kronecker_ofMatrix_kronecker Φ₁.toCP Φ₂.toCP A₁ A₂

/-- Functoriality of `QuantumChannel.kronecker` under channel composition. -/
theorem QuantumChannel.kronecker_comp {n₁ k₁ m₁ n₂ k₂ m₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype m₁] [Fintype n₂] [Fintype k₂] [Fintype m₂]
    (Ψ₁ : QuantumChannel k₁ m₁) (Φ₁ : QuantumChannel n₁ k₁)
    (Ψ₂ : QuantumChannel k₂ m₂) (Φ₂ : QuantumChannel n₂ k₂) :
    (Ψ₁.comp Φ₁).kronecker
      (Ψ₂.comp Φ₂) =
        (Ψ₁.kronecker Ψ₂).comp (Φ₁.kronecker Φ₂) :=
  QuantumChannel.toCP_injective
    (CompletelyPositiveMap.kronecker_comp Ψ₁.toCP Φ₁.toCP Ψ₂.toCP Φ₂.toCP)

/-- Tensor product of identity quantum channels is the identity quantum channel. -/
theorem QuantumChannel.kronecker_id_id (n₁ n₂ : Type*) [Fintype n₁] [Fintype n₂] :
    (QuantumChannel.id n₁).kronecker (QuantumChannel.id n₂) = QuantumChannel.id (n₁ × n₂) :=
  QuantumChannel.toCP_injective (CompletelyPositiveMap.kronecker_id_id n₁ n₂)

/-- Right partial trace intertwines `Φ₁.kronecker Φ₂` with `Φ₁`. -/
theorem QuantumChannel.partialTraceRight_comp_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂) :
    (QuantumChannel.partialTraceRight k₁ k₂).comp (Φ₁.kronecker Φ₂) =
      Φ₁.comp
        (QuantumChannel.partialTraceRight n₁ n₂) :=
  QuantumChannel.toCP_injective
    (_root_.CompletelyPositiveMap.partialTraceRightCP_comp_kronecker_of_isTracePreserving
      Φ₁.toCP Φ₂.isTracePreserving)

/-- Left partial trace intertwines `Φ₁.kronecker Φ₂` with `Φ₂`. -/
theorem QuantumChannel.partialTraceLeft_comp_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    (Φ₁ : QuantumChannel n₁ k₁) (Φ₂ : QuantumChannel n₂ k₂) :
    (QuantumChannel.partialTraceLeft k₁ k₂).comp (Φ₁.kronecker Φ₂) =
      Φ₂.comp
        (QuantumChannel.partialTraceLeft n₁ n₂) :=
  QuantumChannel.toCP_injective
    (_root_.CompletelyPositiveMap.partialTraceLeftCP_comp_kronecker_of_isTracePreserving
      Φ₁.isTracePreserving Φ₂.toCP)

/-- Right partial trace is invariant under post-processing the second subsystem of a bipartite
channel. -/
theorem QuantumChannel.partialTraceRight_comp_id_kronecker_comp
    {n k₁ k₂ m₂ : Type*} [Fintype n] [Fintype k₁] [Fintype k₂] [Fintype m₂]
    (Ψ : QuantumChannel k₂ m₂) (Λ : QuantumChannel n (k₁ × k₂)) :
    (QuantumChannel.partialTraceRight k₁ m₂).comp
        (((QuantumChannel.id k₁).kronecker Ψ).comp Λ) =
      (QuantumChannel.partialTraceRight k₁ k₂).comp Λ := by
  refine QuantumChannel.ext fun X ↦ ?_
  have h := congrArg (fun Γ : QuantumChannel (k₁ × k₂) k₁ ↦ Γ (Λ X))
    (QuantumChannel.partialTraceRight_comp_kronecker (QuantumChannel.id k₁) Ψ)
  simpa using h

/-- Left partial trace is invariant under post-processing the first subsystem of a bipartite
channel. -/
theorem QuantumChannel.partialTraceLeft_comp_kronecker_id_comp
    {n k₁ k₂ m₁ : Type*} [Fintype n] [Fintype k₁] [Fintype k₂] [Fintype m₁]
    (Ψ : QuantumChannel k₁ m₁) (Λ : QuantumChannel n (k₁ × k₂)) :
    (QuantumChannel.partialTraceLeft m₁ k₂).comp
        ((Ψ.kronecker (QuantumChannel.id k₂)).comp Λ) =
      (QuantumChannel.partialTraceLeft k₁ k₂).comp Λ := by
  refine QuantumChannel.ext fun X ↦ ?_
  have h := congrArg (fun Γ : QuantumChannel (k₁ × k₂) k₂ ↦ Γ (Λ X))
    (QuantumChannel.partialTraceLeft_comp_kronecker Ψ (QuantumChannel.id k₂))
  simpa using h

end ChannelTensor

/-! ### Channel compatibility -/

section Compatibility

/-- Two quantum channels `Λ₁ : QuantumChannel n k₁` and `Λ₂ : QuantumChannel n k₂` are
*compatible* if they arise as the two marginals of a single bipartite channel
`Λ : QuantumChannel n (k₁ × k₂)`. -/
def AreCompatibleChannels {n k₁ k₂ : Type*} [Fintype n] [Fintype k₁] [Fintype k₂]
    (Λ₁ : QuantumChannel n k₁) (Λ₂ : QuantumChannel n k₂) : Prop :=
  ∃ Λ : QuantumChannel n (k₁ × k₂),
    (QuantumChannel.partialTraceRight k₁ k₂).comp Λ = Λ₁ ∧
      (QuantumChannel.partialTraceLeft k₁ k₂).comp Λ = Λ₂
/-- Definitional unfolding of `QuantumInformation.AreCompatibleChannels`. -/
theorem areCompatibleChannels_def {n k₁ k₂ : Type*} [Fintype n] [Fintype k₁] [Fintype k₂]
    (Λ₁ : QuantumChannel n k₁) (Λ₂ : QuantumChannel n k₂) :
    AreCompatibleChannels Λ₁ Λ₂ =
      ∃ Λ : QuantumChannel n (k₁ × k₂),
        (QuantumChannel.partialTraceRight k₁ k₂).comp Λ = Λ₁ ∧
          (QuantumChannel.partialTraceLeft k₁ k₂).comp Λ = Λ₂ :=
  rfl
/-- Characterization of `QuantumInformation.AreCompatibleChannels`. -/
theorem areCompatibleChannels_iff {n k₁ k₂ : Type*} [Fintype n] [Fintype k₁] [Fintype k₂]
    (Λ₁ : QuantumChannel n k₁) (Λ₂ : QuantumChannel n k₂) :
    AreCompatibleChannels Λ₁ Λ₂ ↔
      ∃ Λ : QuantumChannel n (k₁ × k₂),
        (QuantumChannel.partialTraceRight k₁ k₂).comp Λ = Λ₁ ∧
          (QuantumChannel.partialTraceLeft k₁ k₂).comp Λ = Λ₂ :=
  Iff.rfl
/-- Density-matrix characterization of channel compatibility: `Λ₁` and `Λ₂` are compatible iff a
joint channel `Λ` recovers `Λ₁ ρ` and `Λ₂ ρ` on every density matrix `ρ`. -/
theorem areCompatibleChannels_iff_forall_isDensityMatrix {n k₁ k₂ : Type*}
    [Fintype n] [Fintype k₁] [Fintype k₂]
    (Λ₁ : QuantumChannel n k₁) (Λ₂ : QuantumChannel n k₂) :
    AreCompatibleChannels Λ₁ Λ₂ ↔
      ∃ Λ : QuantumChannel n (k₁ × k₂),
        (∀ ρ, CStarMatrix.IsDensityMatrix ρ →
          CStarMatrix.partialTraceRightCP k₁ k₂ (Λ ρ) = Λ₁ ρ) ∧
        (∀ ρ, CStarMatrix.IsDensityMatrix ρ →
          CStarMatrix.partialTraceLeftCP k₁ k₂ (Λ ρ) = Λ₂ ρ) := by
  refine ⟨fun ⟨Λ, h₁, h₂⟩ ↦ ⟨Λ, fun ρ _ ↦ by rw [← h₁]; rfl,
      fun ρ _ ↦ by rw [← h₂]; rfl⟩,
    fun ⟨Λ, h₁, h₂⟩ ↦ ⟨Λ, ?_, ?_⟩⟩
  · exact QuantumChannel.toCP_injective
      (_root_.PaperLib.Analysis.OperatorAlgebraClassification.ext fun X ↦
      DFunLike.congr_fun (CStarMatrix.linearMap_eq_of_forall_isDensityMatrix_apply_eq
        (f := ((QuantumChannel.partialTraceRight k₁ k₂).comp Λ).toCP.toLinearMap) (g :=
          Λ₁.toCP.toLinearMap) h₁) X)
  · exact QuantumChannel.toCP_injective
      (_root_.PaperLib.Analysis.OperatorAlgebraClassification.ext fun X ↦
      DFunLike.congr_fun (CStarMatrix.linearMap_eq_of_forall_isDensityMatrix_apply_eq
        (f := ((QuantumChannel.partialTraceLeft k₁ k₂).comp Λ).toCP.toLinearMap)
        (g := Λ₂.toCP.toLinearMap) h₂) X)
private def swapMatrix (k₁ k₂ : Type*) [DecidableEq k₁] [DecidableEq k₂] :
    CStarMatrix (k₂ × k₁) (k₁ × k₂) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun p q ↦ if p = (q.2, q.1) then (1 : ℂ) else 0)
private lemma swapMatrix_conj_apply {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    [DecidableEq k₁] [DecidableEq k₂] (Y : CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ)
    (b : k₂) (a : k₁) (b' : k₂) (a' : k₁) :
    (swapMatrix k₁ k₂ * Y * (swapMatrix k₁ k₂).conjTranspose) (b, a) (b', a') =
      Y (a, b) (a', b') := by
  have hL (q : k₁ × k₂) : (swapMatrix k₁ k₂ * Y) (b, a) q = Y (a, b) q := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single (a, b)]
    · change (if (b, a) = (b, a) then (1 : ℂ) else 0) * Y (a, b) q = Y (a, b) q
      simp
    · intro r _ hr
      have hne : (b, a) ≠ (r.2, r.1) := fun heq ↦
        hr (Prod.ext (congrArg Prod.snd heq).symm (congrArg Prod.fst heq).symm)
      change (if (b, a) = (r.2, r.1) then (1 : ℂ) else 0) * Y r q = 0
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ (a, b)) hm
  rw [CStarMatrix.mul_apply]
  simp_rw [hL, CStarMatrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (a', b')]
  · change Y (a, b) (a', b') * star (if (b', a') = (b', a') then (1 : ℂ) else 0) =
      Y (a, b) (a', b')
    simp
  · intro r _ hr
    have hne : (b', a') ≠ (r.2, r.1) := fun heq ↦
      hr (Prod.ext (congrArg Prod.snd heq).symm (congrArg Prod.fst heq).symm)
    change Y (a, b) r * star (if (b', a') = (r.2, r.1) then (1 : ℂ) else 0) = 0
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ (a', b')) hm
private def swapChannel (k₁ k₂ : Type*) [Fintype k₁] [Fintype k₂]
    [DecidableEq k₁] [DecidableEq k₂] :
    QuantumChannel (k₁ × k₂) (k₂ × k₁) :=
  ⟨CStarMatrix.schrodingerKrausMap (fun _ : Unit ↦ swapMatrix k₁ k₂), fun X ↦ by
    change CStarMatrix.trace (CStarMatrix.schrodingerKrausMap (fun _ : Unit ↦ swapMatrix k₁ k₂) X) =
      CStarMatrix.trace X
    simp only [CStarMatrix.schrodingerKrausMap_apply, Fintype.sum_unique, CStarMatrix.trace_def,
      Matrix.trace, Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      swapMatrix_conj_apply X b a b a⟩
/-- Symmetry of channel compatibility: if `Λ₁` and `Λ₂` are compatible, then `Λ₂` and `Λ₁` are
compatible. -/
theorem AreCompatibleChannels.symm {n k₁ k₂ : Type*} [Fintype n] [Fintype k₁] [Fintype k₂]
    {Λ₁ : QuantumChannel n k₁} {Λ₂ : QuantumChannel n k₂}
    (h : AreCompatibleChannels Λ₁ Λ₂) : AreCompatibleChannels Λ₂ Λ₁ := by
  classical
  obtain ⟨Λ, h₁, h₂⟩ := h
  refine ⟨(swapChannel k₁ k₂).comp Λ, ?_, ?_⟩
  · refine QuantumChannel.ext fun X ↦ ?_
    ext b b'
    calc ((QuantumChannel.partialTraceRight k₂ k₁).comp ((swapChannel k₁ k₂).comp Λ)) X b b'
        = ∑ a : k₁, swapChannel k₁ k₂ (Λ X) (b, a) (b', a) := by
          simp [QuantumChannel.comp_apply, QuantumChannel.partialTraceRight_apply]
      _ = ∑ a : k₁, (Λ X) (a, b) (a, b') := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (CStarMatrix.schrodingerKrausMap (fun _ : Unit ↦ swapMatrix k₁ k₂) (Λ X))
            (b, a) (b', a) = _
          rw [CStarMatrix.schrodingerKrausMap_apply, Fintype.sum_unique]
          exact swapMatrix_conj_apply (Λ X) b a b' a
      _ = ((QuantumChannel.partialTraceLeft k₁ k₂).comp Λ) X b b' := by
          simp [QuantumChannel.comp_apply, QuantumChannel.partialTraceLeft_apply]
      _ = Λ₂ X b b' := by rw [h₂]
  · refine QuantumChannel.ext fun X ↦ ?_
    ext a a'
    calc ((QuantumChannel.partialTraceLeft k₂ k₁).comp ((swapChannel k₁ k₂).comp Λ)) X a a'
        = ∑ b : k₂, swapChannel k₁ k₂ (Λ X) (b, a) (b, a') := by
          simp [QuantumChannel.comp_apply, QuantumChannel.partialTraceLeft_apply]
      _ = ∑ b : k₂, (Λ X) (a, b) (a', b) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          change (CStarMatrix.schrodingerKrausMap (fun _ : Unit ↦ swapMatrix k₁ k₂) (Λ X))
            (b, a) (b, a') = _
          rw [CStarMatrix.schrodingerKrausMap_apply, Fintype.sum_unique]
          exact swapMatrix_conj_apply (Λ X) b a b a'
      _ = ((QuantumChannel.partialTraceRight k₁ k₂).comp Λ) X a a' := by
          simp [QuantumChannel.comp_apply, QuantumChannel.partialTraceRight_apply]
      _ = Λ₁ X a a' := by rw [h₁]
/-- Post-processing the first channel preserves compatibility. -/
theorem AreCompatibleChannels.comp_left {n k₁ k₂ m₁ : Type*}
    [Fintype n] [Fintype k₁] [Fintype k₂] [Fintype m₁]
    {Λ₁ : QuantumChannel n k₁} {Λ₂ : QuantumChannel n k₂}
    (h : AreCompatibleChannels Λ₁ Λ₂) (Ψ : QuantumChannel k₁ m₁) :
    AreCompatibleChannels (Ψ.comp Λ₁) Λ₂ :=
      by
  obtain ⟨Λ, h₁, h₂⟩ := h
  refine ⟨(Ψ.kronecker (QuantumChannel.id k₂)).comp Λ, ?_, ?_⟩
  · refine QuantumChannel.ext fun X ↦ ?_
    have hint := congrArg (fun Γ : QuantumChannel (k₁ × k₂) m₁ ↦ Γ (Λ X))
      (QuantumChannel.partialTraceRight_comp_kronecker Ψ (QuantumChannel.id k₂))
    simpa [QuantumChannel.comp_apply, ← h₁] using hint
  · rw [QuantumChannel.partialTraceLeft_comp_kronecker_id_comp Ψ Λ, h₂]
/-- Post-processing the second channel preserves compatibility. -/
theorem AreCompatibleChannels.comp_right {n k₁ k₂ m₂ : Type*}
    [Fintype n] [Fintype k₁] [Fintype k₂] [Fintype m₂]
    {Λ₁ : QuantumChannel n k₁} {Λ₂ : QuantumChannel n k₂}
    (h : AreCompatibleChannels Λ₁ Λ₂) (Ψ : QuantumChannel k₂ m₂) :
    AreCompatibleChannels Λ₁ (Ψ.comp Λ₂) :=
      by
  obtain ⟨Λ, h₁, h₂⟩ := h
  refine ⟨((QuantumChannel.id k₁).kronecker Ψ).comp Λ, ?_, ?_⟩
  · rw [QuantumChannel.partialTraceRight_comp_id_kronecker_comp Ψ Λ, h₁]
  · refine QuantumChannel.ext fun X ↦ ?_
    have hint := congrArg (fun Γ : QuantumChannel (k₁ × k₂) m₂ ↦ Γ (Λ X))
      (QuantumChannel.partialTraceLeft_comp_kronecker (QuantumChannel.id k₁) Ψ)
    simpa [QuantumChannel.comp_apply, ← h₂] using hint
end Compatibility
/-! ### No-cloning theorem and `Fin 2` witnesses -/
section NoCloning
private lemma eq_zero_of_trace_star_mul_self_eq_zero {m : Type*} [Fintype m]
    {A : CStarMatrix m m ℂ} (hA : CStarMatrix.trace (star A * A) = 0) : A = 0 := by
  have hre : (CStarMatrix.trace (star A * A)).re = 0 := by rw [hA]; rfl
  have hsum : ∑ j : m, ∑ i : m, Complex.normSq (A i j) = 0 := by
    have hrewrite : (CStarMatrix.trace (star A * A)).re =
        ∑ j : m, ∑ i : m, Complex.normSq (A i j) := by
      change (∑ j : m, ∑ i : m, star (A i j) * A i j).re = _
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact hrewrite.symm.trans hre
  have hall : ∀ j ∈ (Finset.univ : Finset m), ∀ i ∈ (Finset.univ : Finset m),
      Complex.normSq (A i j) = 0 := by
    intro j hj i hi
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ Complex.normSq_nonneg (A l k)).mp hsum j hj
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      Complex.normSq_nonneg (A l j)).mp houter i hi
  ext i j
  exact Complex.normSq_eq_zero.mp (hall j (Finset.mem_univ j) i (Finset.mem_univ i))
private lemma proj_mul_eq_self_of_trace_compl_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {M P Q : CStarMatrix m m ℂ} (hM : 0 ≤ M) (hPQ : P + Q = 1) (hQstar : star Q = Q)
    (hQsq : Q * Q = Q) (htr : CStarMatrix.trace (Q * M) = 0) :
    P * M = M ∧ M * P = M := by
  have hQM : Q * M = 0 := by
    obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    have htr' : CStarMatrix.trace (star (S * Q) * (S * Q)) = 0 := by
      calc CStarMatrix.trace (star (S * Q) * (S * Q))
          = CStarMatrix.trace ((Q * (star S * S)) * Q) := by
            rw [star_mul, hQstar]
            congr 1
            noncomm_ring
        _ = CStarMatrix.trace (Q * (Q * (star S * S))) := CStarMatrix.trace_mul_comm _ Q
        _ = CStarMatrix.trace (Q * (star S * S)) := by rw [← mul_assoc, hQsq]
        _ = 0 := htr
    have hSQ : S * Q = 0 := eq_zero_of_trace_star_mul_self_eq_zero htr'
    have hQSs : Q * star S = 0 := by
      calc Q * star S = star Q * star S := by rw [hQstar]
        _ = star (S * Q) := (star_mul S Q).symm
        _ = star 0 := by rw [hSQ]
        _ = 0 := star_zero _
    calc Q * (star S * S) = (Q * star S) * S := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hQSs, zero_mul]
  have hMsa : star M = M := (IsSelfAdjoint.of_nonneg hM).star_eq
  have hMQ : M * Q = 0 := by
    calc M * Q = star M * star Q := by rw [hMsa, hQstar]
      _ = star (Q * M) := (star_mul Q M).symm
      _ = 0 := by rw [hQM, star_zero]
  refine ⟨?_, ?_⟩
  · calc P * M = P * M + Q * M := by rw [hQM, add_zero]
      _ = (P + Q) * M := (add_mul P Q M).symm
      _ = M := by rw [hPQ, one_mul]
  · calc M * P = M * P + M * Q := by rw [hMQ, add_zero]
      _ = M * (P + Q) := (mul_add M P Q).symm
      _ = M := by rw [hPQ, mul_one]
private lemma eq_kronecker_pureState_of_partialTrace {n : Type*} [Fintype n]
    {v : n → ℂ} (hv : ∑ i, v i * star (v i) = 1)
    {M : CStarMatrix (n × n) (n × n) ℂ} (hM : 0 ≤ M)
    (hMR : CStarMatrix.partialTraceRightCP n n M = CStarMatrix.pureState v)
    (hML : CStarMatrix.partialTraceLeftCP n n M = CStarMatrix.pureState v) :
    M = CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState v) ⊗ₖ
        CStarMatrix.ofMatrix.symm (CStarMatrix.pureState v)) := by
  classical
  let P : CStarMatrix n n ℂ := CStarMatrix.pureState v
  have hPstar : star P = P := by
    ext i j
    simp [P, CStarMatrix.star_apply, mul_comm]
  have hPsq : P * P = P := by
    ext i j
    simp only [CStarMatrix.mul_apply, P, CStarMatrix.pureState_apply]
    calc (∑ k : n, v i * star (v k) * (v k * star (v j)))
        = v i * (∑ k : n, v k * star (v k)) * star (v j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = v i * 1 * star (v j) := by rw [hv]
      _ = v i * star (v j) := by ring
  have hP1sq : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hPsq]; abel
  have hP1star : star (1 - P) = 1 - P := by rw [star_sub, star_one, hPstar]
  have hP1P : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hPsq, sub_self]
  let P₁ : CStarMatrix (n × n) (n × n) ℂ :=
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix n n ℂ))
  let Q₁ : CStarMatrix (n × n) (n × n) ℂ :=
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (1 - P) ⊗ₖ (1 : Matrix n n ℂ))
  have hPQ₁ : P₁ + Q₁ = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    change CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix n n ℂ) +
        CStarMatrix.ofMatrix.symm (1 - P) ⊗ₖ (1 : Matrix n n ℂ) = 1
    rw [← Matrix.add_kronecker]
    have hadd : CStarMatrix.ofMatrix.symm P + CStarMatrix.ofMatrix.symm (1 - P) = 1 := by
      change CStarMatrix.ofMatrix.symm (P + (1 - P)) = 1
      rw [add_sub_cancel]
      rfl
    rw [hadd, Matrix.one_kronecker_one]
  have h1Pstar : (CStarMatrix.ofMatrix.symm (1 - P)).conjTranspose =
      CStarMatrix.ofMatrix.symm (1 - P) := by
    rw [← CStarMatrix.ofMatrix_symm_star, hP1star]
  have h1Psq : CStarMatrix.ofMatrix.symm (1 - P) * CStarMatrix.ofMatrix.symm (1 - P) =
      CStarMatrix.ofMatrix.symm (1 - P) := by
    rw [← CStarMatrix.ofMatrix_symm_mul, hP1sq]
  have h1PP : CStarMatrix.ofMatrix.symm (1 - P) * CStarMatrix.ofMatrix.symm P = 0 := by
    rw [← CStarMatrix.ofMatrix_symm_mul, hP1P]
    rfl
  have hQ₁star : star Q₁ = Q₁ := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_star]
    change (CStarMatrix.ofMatrix.symm (1 - P) ⊗ₖ (1 : Matrix n n ℂ)).conjTranspose =
      CStarMatrix.ofMatrix.symm (1 - P) ⊗ₖ (1 : Matrix n n ℂ)
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, h1Pstar]
  have hQ₁sq : Q₁ * Q₁ = Q₁ := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul]
    change (CStarMatrix.ofMatrix.symm (1 - P) ⊗ₖ (1 : Matrix n n ℂ)) *
        (CStarMatrix.ofMatrix.symm (1 - P) ⊗ₖ (1 : Matrix n n ℂ)) =
      CStarMatrix.ofMatrix.symm (1 - P) ⊗ₖ (1 : Matrix n n ℂ)
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, h1Psq]
  have hQ₁M_tr : CStarMatrix.trace (Q₁ * M) = 0 := by
    rw [← CStarMatrix.trace_partialTraceRightCP n n (Q₁ * M)]
    have hpt : CStarMatrix.partialTraceRightCP n n (Q₁ * M) = 0 := by
      apply CStarMatrix.ofMatrix.symm.injective
      change Matrix.partialTraceRight
          ((CStarMatrix.ofMatrix.symm (1 - P) ⊗ₖ (1 : Matrix n n ℂ)) *
            CStarMatrix.ofMatrix.symm M) = 0
      rw [Matrix.partialTraceRight_kronecker_one_mul]
      have hR' : Matrix.partialTraceRight (CStarMatrix.ofMatrix.symm M) =
          CStarMatrix.ofMatrix.symm P :=
        congrArg CStarMatrix.ofMatrix.symm hMR
      rw [hR', h1PP]
    rw [hpt, CStarMatrix.trace_zero]
  obtain ⟨hP₁M, hMP₁⟩ :=
    proj_mul_eq_self_of_trace_compl_eq_zero hM hPQ₁ hQ₁star hQ₁sq hQ₁M_tr
  let P₂ : CStarMatrix (n × n) (n × n) ℂ :=
    CStarMatrix.ofMatrix ((1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm P)
  let Q₂ : CStarMatrix (n × n) (n × n) ℂ :=
    CStarMatrix.ofMatrix ((1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm (1 - P))
  have hPQ₂ : P₂ + Q₂ = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    change (1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm P +
        (1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm (1 - P) = 1
    rw [← Matrix.kronecker_add]
    have hadd : CStarMatrix.ofMatrix.symm P + CStarMatrix.ofMatrix.symm (1 - P) = 1 := by
      change CStarMatrix.ofMatrix.symm (P + (1 - P)) = 1
      rw [add_sub_cancel]
      rfl
    rw [hadd, Matrix.one_kronecker_one]
  have hQ₂star : star Q₂ = Q₂ := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_star]
    change ((1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm (1 - P)).conjTranspose =
      (1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm (1 - P)
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, h1Pstar]
  have hQ₂sq : Q₂ * Q₂ = Q₂ := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul]
    change ((1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm (1 - P)) *
        ((1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm (1 - P)) =
      (1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm (1 - P)
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, h1Psq]
  have hQ₂M_tr : CStarMatrix.trace (Q₂ * M) = 0 := by
    rw [← CStarMatrix.trace_partialTraceLeftCP n n (Q₂ * M)]
    have hpt : CStarMatrix.partialTraceLeftCP n n (Q₂ * M) = 0 := by
      apply CStarMatrix.ofMatrix.symm.injective
      change Matrix.partialTraceLeft
          (((1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm (1 - P)) *
            CStarMatrix.ofMatrix.symm M) = 0
      rw [Matrix.partialTraceLeft_one_kronecker_mul]
      have hL' : Matrix.partialTraceLeft (CStarMatrix.ofMatrix.symm M) =
          CStarMatrix.ofMatrix.symm P :=
        congrArg CStarMatrix.ofMatrix.symm hML
      rw [hL', h1PP]
    rw [hpt, CStarMatrix.trace_zero]
  obtain ⟨hP₂M, hMP₂⟩ :=
    proj_mul_eq_self_of_trace_compl_eq_zero hM hPQ₂ hQ₂star hQ₂sq hQ₂M_tr
  let PP : CStarMatrix (n × n) (n × n) ℂ :=
    CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P ⊗ₖ CStarMatrix.ofMatrix.symm P)
  have hP₁₂ : P₁ * P₂ = PP := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul]
    change (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix n n ℂ)) *
        ((1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm P) =
      CStarMatrix.ofMatrix.symm P ⊗ₖ CStarMatrix.ofMatrix.symm P
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hP₂₁ : P₂ * P₁ = PP := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul]
    change ((1 : Matrix n n ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm P) *
        (CStarMatrix.ofMatrix.symm P ⊗ₖ (1 : Matrix n n ℂ)) =
      CStarMatrix.ofMatrix.symm P ⊗ₖ CStarMatrix.ofMatrix.symm P
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hM_sandwich : PP * M * PP = M := by
    calc PP * M * PP = (P₁ * P₂) * M * (P₂ * P₁) := by rw [hP₁₂, hP₂₁]
      _ = P₁ * (P₂ * M) * P₂ * P₁ := by noncomm_ring
      _ = P₁ * M * P₂ * P₁ := by rw [hP₂M]
      _ = (P₁ * M) * P₂ * P₁ := rfl
      _ = M * P₂ * P₁ := by rw [hP₁M]
      _ = M * P₁ := by rw [hMP₂]
      _ = M := hMP₁
  let w : (n × n) → ℂ := fun p ↦ v p.1 * v p.2
  have hPP_pure : PP = CStarMatrix.pureState w := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [PP, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
      CStarMatrix.ofMatrix_symm_apply, P, CStarMatrix.pureState_apply, w, star_mul]
    ring
  let c : ℂ := ∑ r : n × n, ∑ s : n × n, star (w r) * M r s * w s
  have hMc : M = c • PP := by
    rw [← hM_sandwich, hPP_pure]
    ext p q
    simp only [CStarMatrix.mul_apply, CStarMatrix.smul_apply, smul_eq_mul,
      CStarMatrix.pureState_apply]
    calc (∑ s : n × n, (∑ r : n × n, w p * star (w r) * M r s) * (w s * star (w q)))
        = (∑ r : n × n, ∑ s : n × n, star (w r) * M r s * w s) * (w p * star (w q)) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      _ = c * (w p * star (w q)) := rfl
  have htrM : CStarMatrix.trace M = 1 := by
    calc CStarMatrix.trace M = CStarMatrix.trace (CStarMatrix.partialTraceRightCP n n M) :=
          (CStarMatrix.trace_partialTraceRightCP n n M).symm
      _ = CStarMatrix.trace P := by rw [hMR]
      _ = 1 := hv
  have htrPP : CStarMatrix.trace PP = 1 := by
    change (CStarMatrix.ofMatrix.symm P ⊗ₖ CStarMatrix.ofMatrix.symm P).trace = 1
    rw [Matrix.trace_kronecker]
    have htrP : (CStarMatrix.ofMatrix.symm P).trace = 1 := hv
    rw [htrP, mul_one]
  have hc : c = 1 := by
    have htr : CStarMatrix.trace (c • PP) = c * CStarMatrix.trace PP := by
      simp [CStarMatrix.trace_smul, smul_eq_mul]
    rw [← hMc, htrM, htrPP, mul_one] at htr
    exact htr.symm
  rw [hMc, hc, one_smul]
private lemma inv_sqrt_two_mul_star_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [hstar, ← mul_inv, hsq, one_div]
/-- **Quantum No-Cloning Theorem**: on any nontrivial finite-dimensional quantum system, the
identity channel is incompatible with itself (`¬ AreCompatibleChannels (id n) (id n)`). -/
theorem not_areCompatibleChannels_id_self (n : Type*) [Fintype n] [Nontrivial n] :
    ¬ AreCompatibleChannels (QuantumChannel.id n) (QuantumChannel.id n) := by
  classical
  rintro ⟨Λ, hR, hL⟩
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne n
  let e₀ : n → ℂ := Pi.single i₀ 1
  let e₁ : n → ℂ := Pi.single i₁ 1
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let vp : n → ℂ := c • (e₀ + e₁)
  let vm : n → ℂ := c • (e₀ - e₁)
  have he₀ : ∑ k : n, e₀ k * star (e₀ k) = 1 := by
    rw [Fintype.sum_eq_single i₀]
    · simp [e₀]
    · intro k hk; simp [e₀, hk]
  have he₁ : ∑ k : n, e₁ k * star (e₁ k) = 1 := by
    rw [Fintype.sum_eq_single i₁]
    · simp [e₁]
    · intro k hk; simp [e₁, hk]
  have hvp : ∑ k : n, vp k * star (vp k) = 1 := by
    have hvi₀ : vp i₀ = c := by simp [vp, e₀, e₁, hne]
    have hvi₁ : vp i₁ = c := by simp [vp, e₀, e₁, hne.symm]
    have hvk (k : n) (hk : k ≠ i₀ ∧ k ≠ i₁) : vp k = 0 := by
      simp [vp, e₀, e₁, hk.1, hk.2]
    rw [Fintype.sum_eq_add i₀ i₁ hne (fun k hk ↦ by simp [hvk k hk]), hvi₀, hvi₁,
      inv_sqrt_two_mul_star_self]
    norm_num
  have hvm : ∑ k : n, vm k * star (vm k) = 1 := by
    have hvi₀ : vm i₀ = c := by simp [vm, e₀, e₁, hne]
    have hvi₁ : vm i₁ = -c := by simp [vm, e₀, e₁, hne.symm]
    have hvk (k : n) (hk : k ≠ i₀ ∧ k ≠ i₁) : vm k = 0 := by
      simp [vm, e₀, e₁, hk.1, hk.2]
    rw [Fintype.sum_eq_add i₀ i₁ hne (fun k hk ↦ by simp [hvk k hk]), hvi₀, hvi₁, star_neg,
      neg_mul_neg, inv_sqrt_two_mul_star_self]
    norm_num
  let P₀ := CStarMatrix.pureState e₀
  let P₁ := CStarMatrix.pureState e₁
  let Pp := CStarMatrix.pureState vp
  let Pm := CStarMatrix.pureState vm
  have hclone {v : n → ℂ} (hv : ∑ k, v k * star (v k) = 1) :
      Λ (CStarMatrix.pureState v) =
        CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState v) ⊗ₖ
            CStarMatrix.ofMatrix.symm (CStarMatrix.pureState v)) := by
    refine eq_kronecker_pureState_of_partialTrace hv
      (Λ.map_nonneg (CStarMatrix.pureState_nonneg v)) ?_ ?_
    · have h := congrArg (fun Γ : QuantumChannel n n ↦ Γ (CStarMatrix.pureState v)) hR
      simpa using h
    · have h := congrArg (fun Γ : QuantumChannel n n ↦ Γ (CStarMatrix.pureState v)) hL
      simpa using h
  have hsum : Pp + Pm = P₀ + P₁ := by
    ext i j
    have he₀star : star (e₀ j) = e₀ j := by by_cases hj : j = i₀ <;> simp [e₀, hj]
    have he₁star : star (e₁ j) = e₁ j := by by_cases hj : j = i₁ <;> simp [e₁, hj]
    simp only [CStarMatrix.add_apply, Pp, Pm, P₀, P₁, CStarMatrix.pureState_apply, vp, vm,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, star_mul, star_add, star_sub,
      he₀star, he₁star]
    calc c * (e₀ i + e₁ i) * ((e₀ j + e₁ j) * star c) +
          c * (e₀ i - e₁ i) * ((e₀ j - e₁ j) * star c)
        = (c * star c) * (2 * (e₀ i * e₀ j + e₁ i * e₁ j)) := by ring
      _ = (1 / 2 : ℂ) * (2 * (e₀ i * e₀ j + e₁ i * e₁ j)) := by
          rw [inv_sqrt_two_mul_star_self]
      _ = e₀ i * e₀ j + e₁ i * e₁ j := by ring
  have hlin : Λ Pp + Λ Pm = Λ P₀ + Λ P₁ := by
    rw [← map_add, hsum, map_add]
  have hentry := congrArg (fun Z : CStarMatrix (n × n) (n × n) ℂ ↦ Z (i₀, i₁) (i₀, i₁)) hlin
  rw [hclone hvp, hclone hvm, hclone he₀, hclone he₁] at hentry
  simp only [CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.pureState_apply] at hentry
  have h0_i₀ : e₀ i₀ = 1 := by simp [e₀]
  have h0_i₁ : e₀ i₁ = 0 := by simp [e₀, hne.symm]
  have h1_i₀ : e₁ i₀ = 0 := by simp [e₁, hne]
  have h1_i₁ : e₁ i₁ = 1 := by simp [e₁]
  have hp_i₀ : vp i₀ = c := by simp [vp, e₀, e₁, hne]
  have hp_i₁ : vp i₁ = c := by simp [vp, e₀, e₁, hne.symm]
  have hm_i₀ : vm i₀ = c := by simp [vm, e₀, e₁, hne]
  have hm_i₁ : vm i₁ = -c := by simp [vm, e₀, e₁, hne.symm]
  rw [hp_i₀, hp_i₁, hm_i₀, hm_i₁, h0_i₀, h0_i₁, h1_i₀, h1_i₁] at hentry
  have hlhs : c * star c * (c * star c) + c * star c * (-c * star (-c)) = (1 / 2 : ℂ) := by
    rw [star_neg, neg_mul_neg, inv_sqrt_two_mul_star_self]
    norm_num
  have hrhs : (1 : ℂ) * star 1 * (0 * star 0) + 0 * star 0 * (1 * star 1) = 0 := by
    norm_num
  rw [hlhs, hrhs] at hentry
  norm_num at hentry
/-- The Pauli-X unitary matrix on `Fin 2`. -/
def pauliXMatrix : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0)
private lemma pauliXMatrix_conjTranspose : pauliXMatrix.conjTranspose = pauliXMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMatrix]
private lemma pauliXMatrix_mul_self : pauliXMatrix * pauliXMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMatrix, CStarMatrix.mul_apply]
/-- The Pauli-X unitary conjugation channel `X ↦ pauliXMatrix * X * pauliXMatrix` on `Fin 2`. -/
def QuantumChannel.pauliXConj : QuantumChannel (Fin 2) (Fin 2) :=
  QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ pauliXMatrix) (by
    rw [Fintype.sum_unique, pauliXMatrix_conjTranspose, pauliXMatrix_mul_self])
/-- Pointwise evaluation of `QuantumChannel.pauliXConj`. -/
@[simp, grind =] theorem QuantumChannel.pauliXConj_apply
    (X : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    QuantumChannel.pauliXConj X = pauliXMatrix * X * pauliXMatrix := by
  change (∑ _ : Unit, pauliXMatrix * X * pauliXMatrix.conjTranspose) = _
  rw [Fintype.sum_unique, pauliXMatrix_conjTranspose]
/-- The Pauli-X conjugation channel is involutive: `pauliXConj.comp pauliXConj = id (Fin 2)`. -/
@[simp] theorem QuantumChannel.pauliXConj_comp_pauliXConj :
    QuantumChannel.pauliXConj.comp QuantumChannel.pauliXConj = QuantumChannel.id (Fin 2) := by
  refine QuantumChannel.ext fun X ↦ ?_
  simp only [QuantumChannel.comp_apply, QuantumChannel.pauliXConj_apply, QuantumChannel.id_apply]
  calc pauliXMatrix * (pauliXMatrix * X * pauliXMatrix) * pauliXMatrix
      = (pauliXMatrix * pauliXMatrix) * X * (pauliXMatrix * pauliXMatrix) := by noncomm_ring
    _ = 1 * X * 1 := by rw [pauliXMatrix_mul_self]
    _ = X := by rw [one_mul, mul_one]
/-- `QuantumChannel.pauliXConj` is distinct from `QuantumChannel.id (Fin 2)`. -/
theorem QuantumChannel.pauliXConj_ne_id :
    QuantumChannel.pauliXConj ≠ QuantumChannel.id (Fin 2) := by
  intro h
  have hval := congrArg (fun Φ : QuantumChannel (Fin 2) (Fin 2) ↦
    Φ (CStarMatrix.stdBasis 0 0) 0 0) h
  have hL : QuantumChannel.pauliXConj (CStarMatrix.stdBasis 0 0) 0 0 = 0 := by
    simp [QuantumChannel.pauliXConj_apply, pauliXMatrix, CStarMatrix.mul_apply]
  have hR : QuantumChannel.id (Fin 2) (CStarMatrix.stdBasis 0 0) 0 0 = 1 := by
    simp
  rw [hL, hR] at hval
  exact zero_ne_one hval
/-- Non-vacuity witness on `Fin 2`: existence of two distinct compatible qubit channels. -/
theorem exists_compatibleChannels_fin_two :
    ∃ Φ₁ Φ₂ : QuantumChannel (Fin 2) (Fin 2),
      Φ₁ ≠ Φ₂ ∧ AreCompatibleChannels Φ₁ Φ₂ := by
  let Φ₁ : QuantumChannel (Fin 2) (Fin 2) :=
    QuantumChannel.replace (CStarMatrix.stdBasis 0 0) (CStarMatrix.isDensityMatrix_pure_stdBasis 0)
  let Φ₂ : QuantumChannel (Fin 2) (Fin 2) :=
    QuantumChannel.replace (CStarMatrix.stdBasis 1 1) (CStarMatrix.isDensityMatrix_pure_stdBasis 1)
  let Λ : QuantumChannel (Fin 2) (Fin 2 × Fin 2) :=
    QuantumChannel.replace (CStarMatrix.stdBasis ((0 : Fin 2), (1 : Fin 2)) (0, 1))
      (CStarMatrix.isDensityMatrix_pure_stdBasis (0, 1))
  refine ⟨Φ₁, Φ₂, fun h ↦ ?_, ⟨Λ, ?_, ?_⟩⟩
  · have hval := congrArg (fun Φ : QuantumChannel (Fin 2) (Fin 2) ↦
      Φ (CStarMatrix.stdBasis 0 0) 0 0) h
    simp [Φ₁, Φ₂] at hval
  · refine QuantumChannel.ext fun X ↦ ?_
    have hstd : CStarMatrix.stdBasis ((0 : Fin 2), (1 : Fin 2)) (0, 1) =
        CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ
          Matrix.single (1 : Fin 2) 1 (1 : ℂ)) := by
      rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
    have hpt : CStarMatrix.partialTraceRightCP (Fin 2) (Fin 2)
        (CStarMatrix.stdBasis ((0 : Fin 2), (1 : Fin 2)) (0, 1)) =
        CStarMatrix.stdBasis (0 : Fin 2) 0 := by
      rw [hstd, CStarMatrix.partialTraceRightCP_ofMatrix_kronecker]
      have htr : (Matrix.single (1 : Fin 2) 1 (1 : ℂ)).trace = 1 := by simp
      rw [htr, one_smul]
      rfl
    change CStarMatrix.partialTraceRightCP (Fin 2) (Fin 2)
        (CStarMatrix.trace X • CStarMatrix.stdBasis ((0 : Fin 2), (1 : Fin 2)) (0, 1)) =
      CStarMatrix.trace X • CStarMatrix.stdBasis (0 : Fin 2) 0
    rw [map_smul, hpt]
  · refine QuantumChannel.ext fun X ↦ ?_
    have hstd : CStarMatrix.stdBasis ((0 : Fin 2), (1 : Fin 2)) (0, 1) =
        CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ
          Matrix.single (1 : Fin 2) 1 (1 : ℂ)) := by
      rw [CStarMatrix.stdBasis_def, Matrix.single_kronecker_single, mul_one]
    have hpt : CStarMatrix.partialTraceLeftCP (Fin 2) (Fin 2)
        (CStarMatrix.stdBasis ((0 : Fin 2), (1 : Fin 2)) (0, 1)) =
        CStarMatrix.stdBasis (1 : Fin 2) 1 := by
      rw [hstd, CStarMatrix.partialTraceLeftCP_ofMatrix_kronecker]
      have htr : (Matrix.single (0 : Fin 2) 0 (1 : ℂ)).trace = 1 := by simp
      rw [htr, one_smul]
      rfl
    change CStarMatrix.partialTraceLeftCP (Fin 2) (Fin 2)
        (CStarMatrix.trace X • CStarMatrix.stdBasis ((0 : Fin 2), (1 : Fin 2)) (0, 1)) =
      CStarMatrix.trace X • CStarMatrix.stdBasis (1 : Fin 2) 1
    rw [map_smul, hpt]
/-- Non-vacuity and sharpness witness on `Fin 2`: existence of two distinct incompatible qubit
channels (the identity channel and the Pauli-X conjugation channel). -/
theorem exists_distinct_incompatibleChannels_fin_two :
    ∃ Φ₁ Φ₂ : QuantumChannel (Fin 2) (Fin 2),
      Φ₁ ≠ Φ₂ ∧ ¬ AreCompatibleChannels Φ₁ Φ₂ := by
  refine ⟨QuantumChannel.id (Fin 2), QuantumChannel.pauliXConj,
    QuantumChannel.pauliXConj_ne_id.symm, fun h ↦ ?_⟩
  have hid := h.comp_right QuantumChannel.pauliXConj
  rw [QuantumChannel.pauliXConj_comp_pauliXConj] at hid
  exact not_areCompatibleChannels_id_self (Fin 2) hid
end NoCloning
end QuantumInformation
