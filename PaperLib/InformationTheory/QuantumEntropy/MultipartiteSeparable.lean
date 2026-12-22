module

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.SeparableDimension

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multipartite Separable State-Effect Spaces and Subsystem Lifting

This module constructs multipartite separable state-effect spaces on
`Matrix.HermFrobenius (∀ j, α j)` and proves that both single-site quantum measurements and
two-site separable-theory measurements lift canonically to multipartite separable-theory
measurements under standard Lean axioms:

1. **Multipartite separable state-effect space** (`QuantumInformation.hermPiKronecker`,
   `QuantumInformation.multiSepConvexCone`, `QuantumInformation.multiSepProperCone`,
   `QuantumInformation.multiSepTheory`): multi-factor Kronecker products on `Matrix.HermFrobenius`,
   multiplicativity of the real Frobenius inner product, bipolar proper cone closure, and state-
   effect space construction.
2. **Single-site and pair-site measurement lifting** (`QuantumInformation.hermSubsystemLift`,
   `QuantumInformation.piPairSplit`, `QuantumInformation.hermPairSubsystemLift`): exact inner-
   product factorizations against `hermPiKronecker A` and lifting of effects and measurements from
   `quantumTheory (α i)` and `sepTheory (α i) (α j)` (`i ≠ j`) to `multiSepTheory ι α`.

## Main declarations

- `QuantumInformation.hermPiKronecker`, `QuantumInformation.multiSepConvexCone`,
  `QuantumInformation.multiSepProperCone`, `QuantumInformation.multiSepTheory`.
- `QuantumInformation.hermSubsystemLift`,
  `QuantumInformation.inner_hermPiKronecker_hermSubsystemLift`,
  `QuantumInformation.liftSingleSiteEffect_isEffect`,
  `QuantumInformation.liftSingleSiteMeasurement_isMeasurement`.
- `QuantumInformation.piPairSplit`, `QuantumInformation.hermPairSubsystemLift`,
  `QuantumInformation.inner_hermPiKronecker_hermPairSubsystemLift`,
  `QuantumInformation.liftPairSepEffect_isEffect`,
  `QuantumInformation.liftPairSepMeasurement_isMeasurement`.

## References

* Sahil Gopalkrishna Naik, Edwin Peter Lobo, Samrat Sen, Ramkrishna Patra, Mir Alimuddin, et
  al., *Composition of multipartite quantum systems: perspective from time-like paradigm*,
  arXiv:2107.08675 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Kronecker

namespace QuantumInformation

private lemma im_trace_eq_zero {p : Type*} [Fintype p] {X : Matrix p p ℂ}
    (hX : X.IsHermitian) : X.trace.im = 0 := by
  have hconj : star X.trace = X.trace := by
    rw [← Matrix.trace_conjTranspose, hX.eq]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

private lemma im_trace_mul_eq_zero {p : Type*} [Fintype p] {X Y : Matrix p p ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : (X * Y).trace.im = 0 := by
  have hconj : star (X * Y).trace = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

private def nonnegLeftInnerCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : E) : ConvexCone ℝ E where
  carrier := {Z | 0 ≤ ⟪Z, X⟫_ℝ}
  smul_mem' c hc Z hZ := by
    dsimp only [Set.mem_ofPred_eq] at hZ ⊢
    rw [inner_smul_left]
    exact mul_nonneg hc.le hZ
  add_mem' Z₁ hZ₁ Z₂ hZ₂ := by
    dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
    rw [inner_add_left]
    exact add_nonneg hZ₁ hZ₂

/-! ### 1. Multipartite separable cone and state-effect space -/

/-- Multi-factor Kronecker product `⨂ j, A j` bundled on `Matrix.HermFrobenius (∀ j, α j)`. -/
def hermPiKronecker {ι : Type*} [Fintype ι] {α : ι → Type*}
    (A : ∀ j, Matrix.HermFrobenius (α j)) :
    Matrix.HermFrobenius (∀ j, α j) :=
  Matrix.HermFrobenius.ofIsHermitian
    (Matrix.piKronecker fun j => (A j).toMatrix)
    (Matrix.IsHermitian.piKronecker fun j => (A j).isHermitian_toMatrix)

/-- Definitional expansion of `QuantumInformation.hermPiKronecker`. -/
theorem hermPiKronecker_def {ι : Type*} [Fintype ι] {α : ι → Type*}
    (A : ∀ j, Matrix.HermFrobenius (α j)) :
    hermPiKronecker A = Matrix.HermFrobenius.ofIsHermitian
      (Matrix.piKronecker fun j => (A j).toMatrix)
      (Matrix.IsHermitian.piKronecker fun j => (A j).isHermitian_toMatrix) := by
  rfl

/-- Underlying matrix of `QuantumInformation.hermPiKronecker A`. -/
@[simp, grind =]
theorem toMatrix_hermPiKronecker {ι : Type*} [Fintype ι] {α : ι → Type*}
    (A : ∀ j, Matrix.HermFrobenius (α j)) :
    (hermPiKronecker A).toMatrix = Matrix.piKronecker fun j => (A j).toMatrix := by
  rfl

/-- Multi-factor Kronecker product of single-site identity units equals `hermUnit (∀ j, α j)`. -/
@[simp]
theorem hermPiKronecker_unit (ι : Type*) [Fintype ι]
    (α : ι → Type*) [∀ j, DecidableEq (α j)] :
    hermPiKronecker (fun j => hermUnit (α j)) = hermUnit (∀ j, α j) := by
  classical
  apply Matrix.HermFrobenius.toMatrix_injective
  simp [Matrix.piKronecker_one]

/-- Multiplicativity of the real Frobenius inner product under `hermPiKronecker`. -/
theorem inner_hermPiKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)]
    (A B : ∀ j, Matrix.HermFrobenius (α j)) :
    ⟪hermPiKronecker A, hermPiKronecker B⟫_ℝ = ∏ j, ⟪A j, B j⟫_ℝ := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermPiKronecker,
    toMatrix_hermPiKronecker, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  have hreal : ∀ j : ι, ((A j).toMatrix * (B j).toMatrix).trace =
      ((((A j).toMatrix * (B j).toMatrix).trace).re : ℂ) := fun j =>
    Complex.ext rfl (im_trace_mul_eq_zero (A j).isHermitian_toMatrix (B j).isHermitian_toMatrix)
  conv_lhs =>
    arg 1; arg 2; ext j; rw [hreal j]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_congr rfl fun j _ => by rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]

/-- The multi-factor Kronecker product of Hermitian PSD operators is Hermitian PSD. -/
theorem hermPiKronecker_mem_hermPsdCone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)]
    {A : ∀ j, Matrix.HermFrobenius (α j)} (hA : ∀ j, A j ∈ ProperCone.hermPsdCone (α j)) :
    hermPiKronecker A ∈ ProperCone.hermPsdCone (∀ j, α j) := by
  rw [ProperCone.mem_hermPsdCone_iff, toMatrix_hermPiKronecker]
  exact Matrix.PosSemidef.piKronecker hA

/-- The convex cone of unnormalized multipartite separable operators on `∀ j, α j`, generated by
product operators `hermPiKronecker A` with `∀ j, A j ∈ ProperCone.hermPsdCone (α j)`. -/
def multiSepConvexCone (ι : Type*) [Fintype ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] :
    ConvexCone ℝ (Matrix.HermFrobenius (∀ j, α j)) :=
  ConvexCone.hull ℝ
    {X | ∃ A : ∀ j, Matrix.HermFrobenius (α j),
      (∀ j, A j ∈ ProperCone.hermPsdCone (α j)) ∧ X = hermPiKronecker A}

/-- Definitional expansion of `QuantumInformation.multiSepConvexCone`. -/
theorem multiSepConvexCone_def (ι : Type*) [Fintype ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] :
    multiSepConvexCone ι α = ConvexCone.hull ℝ
      {X | ∃ A : ∀ j, Matrix.HermFrobenius (α j),
        (∀ j, A j ∈ ProperCone.hermPsdCone (α j)) ∧ X = hermPiKronecker A} := by
  rfl

/-- Every multi-factor product of Hermitian PSD operators lies in `multiSepConvexCone ι α`. -/
theorem hermPiKronecker_mem_multiSepConvexCone {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ j, Fintype (α j)]
    {A : ∀ j, Matrix.HermFrobenius (α j)} (hA : ∀ j, A j ∈ ProperCone.hermPsdCone (α j)) :
    hermPiKronecker A ∈ multiSepConvexCone ι α := by
  rw [multiSepConvexCone_def]
  exact ConvexCone.subset_hull ⟨A, hA, rfl⟩

/-- When `ι` is nonempty, the zero operator belongs to `multiSepConvexCone ι α`. -/
theorem zero_mem_multiSepConvexCone (ι : Type*) [Fintype ι] [Nonempty ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] :
    (0 : Matrix.HermFrobenius (∀ j, α j)) ∈ multiSepConvexCone ι α := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hzero : hermPiKronecker (fun j : ι => (0 : Matrix.HermFrobenius (α j))) = 0 := by
    apply Matrix.HermFrobenius.toMatrix_injective
    ext σ τ
    simp only [toMatrix_hermPiKronecker, Matrix.piKronecker_apply, map_zero, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) rfl
  rw [← hzero]
  exact hermPiKronecker_mem_multiSepConvexCone fun j => (ProperCone.hermPsdCone (α j)).zero_mem

/-- The bipolar proper cone `multiSepProperCone ι α`, defined as the double inner dual of
`multiSepConvexCone ι α`. -/
def multiSepProperCone (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] :
    ProperCone ℝ (Matrix.HermFrobenius (∀ j, α j)) :=
  ProperCone.innerDual
    (ProperCone.innerDual (multiSepConvexCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) :
      Set (Matrix.HermFrobenius (∀ j, α j)))

/-- Definitional expansion of `QuantumInformation.multiSepProperCone`. -/
theorem multiSepProperCone_def (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] :
    multiSepProperCone ι α = ProperCone.innerDual
      (ProperCone.innerDual (multiSepConvexCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) :
        Set (Matrix.HermFrobenius (∀ j, α j))) := by
  rfl

/-- Every element of `multiSepConvexCone ι α` lies in `multiSepProperCone ι α`. -/
theorem subset_multiSepProperCone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)]
    {X : Matrix.HermFrobenius (∀ j, α j)} (hX : X ∈ multiSepConvexCone ι α) :
    X ∈ multiSepProperCone ι α := by
  rw [multiSepProperCone_def, ProperCone.mem_innerDual]
  intro Y hY
  rw [real_inner_comm]
  exact hY hX

/-- The inner dual of `multiSepProperCone ι α` equals
`ProperCone.innerDual (multiSepConvexCone ι α)`. -/
@[simp]
theorem innerDual_multiSepProperCone (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] :
    ProperCone.innerDual (multiSepProperCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) =
      ProperCone.innerDual (multiSepConvexCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) := by
  apply le_antisymm
  · exact ProperCone.innerDual_le_innerDual fun X hX => subset_multiSepProperCone hX
  · intro Y hY
    rw [ProperCone.mem_innerDual]
    intro X hX
    rw [SetLike.mem_coe, multiSepProperCone_def, ProperCone.mem_innerDual] at hX
    rw [real_inner_comm]
    exact hX hY

private lemma hermUnit_mem_innerDual_multiSepProperCone (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] :
    hermUnit (∀ j, α j) ∈
      ProperCone.innerDual (multiSepProperCone ι α : Set (Matrix.HermFrobenius (∀ j, α j))) := by
  rw [innerDual_multiSepProperCone, ProperCone.mem_innerDual, multiSepConvexCone_def]
  refine ConvexCone.hull_min (C := nonnegLeftInnerCone (hermUnit (∀ j, α j))) ?_
  rintro _ ⟨A, hA, rfl⟩
  change 0 ≤ ⟪hermPiKronecker A, hermUnit (∀ j, α j)⟫_ℝ
  rw [← hermPiKronecker_unit, inner_hermPiKronecker]
  exact Finset.prod_nonneg fun j _ => by
    rw [real_inner_comm]
    exact ProperCone.inner_nonneg_of_mem_hermPsdCone (hermUnit_mem_hermPsdCone (α j)) (hA j)

/-- The multipartite separable state-effect space on `Matrix.HermFrobenius (∀ j, α j)`. -/
def multiSepTheory (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] :
    StateEffectSpace (Matrix.HermFrobenius (∀ j, α j)) :=
  StateEffectSpace.ofProperCone (multiSepProperCone ι α) (hermUnit (∀ j, α j))
    (hermUnit_mem_innerDual_multiSepProperCone ι α)

/-- Definitional expansion of `QuantumInformation.multiSepTheory`. -/
theorem multiSepTheory_def (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (h : hermUnit (∀ j, α j) ∈
      ProperCone.innerDual (multiSepProperCone ι α : Set (Matrix.HermFrobenius (∀ j, α j)))) :
    multiSepTheory ι α = StateEffectSpace.ofProperCone (multiSepProperCone ι α)
      (hermUnit (∀ j, α j)) h := by
  rfl

/-- The state cone of `multiSepTheory ι α` is `multiSepProperCone ι α`. -/
@[simp]
theorem multiSepTheory_stateCone (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] :
    (multiSepTheory ι α).stateCone = multiSepProperCone ι α := by
  rw [multiSepTheory_def _ _ (hermUnit_mem_innerDual_multiSepProperCone ι α),
    StateEffectSpace.ofProperCone_stateCone]

/-- The unit effect of `multiSepTheory ι α` is `hermUnit (∀ j, α j)`. -/
@[simp]
theorem multiSepTheory_unit (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] :
    (multiSepTheory ι α).unit = hermUnit (∀ j, α j) := by
  rw [multiSepTheory_def _ _ (hermUnit_mem_innerDual_multiSepProperCone ι α),
    StateEffectSpace.ofProperCone_unit]

/-! ### 2. Single-site quantum measurement lifting -/

/-- Lift a single-site Hermitian operator `A` at site `i` to `Matrix.HermFrobenius (∀ j, α j)`
via `I_{-i} ⊗ A`. -/
def hermSubsystemLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, DecidableEq (α j)]
    (i : ι) (A : Matrix.HermFrobenius (α i)) :
    Matrix.HermFrobenius (∀ j, α j) :=
  Matrix.HermFrobenius.ofIsHermitian
    (Matrix.subsystemLift i A.toMatrix)
    (A.isHermitian_toMatrix.subsystemLift i)

/-- Definitional expansion of `QuantumInformation.hermSubsystemLift`. -/
theorem hermSubsystemLift_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, DecidableEq (α j)]
    (i : ι) (A : Matrix.HermFrobenius (α i)) :
    hermSubsystemLift i A = Matrix.HermFrobenius.ofIsHermitian
      (Matrix.subsystemLift i A.toMatrix)
      (A.isHermitian_toMatrix.subsystemLift i) := by
  rfl

/-- Underlying matrix of `QuantumInformation.hermSubsystemLift i A`. -/
@[simp, grind =]
theorem toMatrix_hermSubsystemLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, DecidableEq (α j)]
    (i : ι) (A : Matrix.HermFrobenius (α i)) :
    (hermSubsystemLift i A).toMatrix = Matrix.subsystemLift i A.toMatrix := by
  rfl

/-- Lifting the single-site unit `hermUnit (α i)` yields the multipartite unit
`hermUnit (∀ j, α j)`. -/
@[simp]
theorem hermSubsystemLift_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ j, DecidableEq (α j)] (i : ι) :
    hermSubsystemLift i (hermUnit (α i)) = hermUnit (∀ j, α j) := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp [Matrix.subsystemLift_one]

/-- Additivity of `QuantumInformation.hermSubsystemLift`. -/
@[simp]
theorem hermSubsystemLift_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, DecidableEq (α j)]
    (i : ι) (A B : Matrix.HermFrobenius (α i)) :
    hermSubsystemLift i (A + B) = hermSubsystemLift i A + hermSubsystemLift i B := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp

/-- Subtraction compatibility of `QuantumInformation.hermSubsystemLift`. -/
@[simp]
theorem hermSubsystemLift_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, DecidableEq (α j)]
    (i : ι) (A B : Matrix.HermFrobenius (α i)) :
    hermSubsystemLift i (A - B) = hermSubsystemLift i A - hermSubsystemLift i B := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp

/-- Real scalar compatibility of `QuantumInformation.hermSubsystemLift`. -/
@[simp]
theorem hermSubsystemLift_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, DecidableEq (α j)]
    (i : ι) (r : ℝ) (A : Matrix.HermFrobenius (α i)) :
    hermSubsystemLift i (r • A) = r • hermSubsystemLift i A := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp

/-- Pairing of `hermPiKronecker A` against a single-site lift `hermSubsystemLift i E`. -/
theorem inner_hermPiKronecker_hermSubsystemLift
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (i : ι) (A : ∀ j, Matrix.HermFrobenius (α j)) (E : Matrix.HermFrobenius (α i)) :
    ⟪hermPiKronecker A, hermSubsystemLift i E⟫_ℝ =
      (∏ j : {j : ι // j ≠ i}, ⟪hermUnit (α j.val), A j.val⟫_ℝ) * ⟪A i, E⟫_ℝ := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermPiKronecker,
    toMatrix_hermSubsystemLift, ← Matrix.trace_marginal_mul, Matrix.marginal_piKronecker,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hprod_re : (∏ j : {j : ι // j ≠ i}, ((A j.val).toMatrix).trace) =
      (((∏ j : {j : ι // j ≠ i}, ⟪hermUnit (α j.val), A j.val⟫_ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [inner_hermUnit_left]
    exact Complex.ext rfl (im_trace_eq_zero (A j.val).isHermitian_toMatrix)
  rw [hprod_re, Complex.re_ofReal_mul, Matrix.HermFrobenius.inner_eq_re_trace_mul]

/-- Lifting an element of `(quantumTheory (α i)).effectCone` to site `i` produces an element of
`(multiSepTheory ι α).effectCone`. -/
theorem liftSingleSiteEffect_mem_multiSepEffectCone
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (i : ι) {E : Matrix.HermFrobenius (α i)}
    (hE : E ∈ (quantumTheory (α i)).effectCone) :
    hermSubsystemLift i E ∈ (multiSepTheory ι α).effectCone := by
  rw [mem_quantumTheory_effectCone_iff] at hE
  rw [multiSepTheory_def _ _ (hermUnit_mem_innerDual_multiSepProperCone ι α),
    StateEffectSpace.mem_ofProperCone_effectCone_iff,
    innerDual_multiSepProperCone, ProperCone.mem_innerDual, multiSepConvexCone_def]
  refine ConvexCone.hull_min (C := nonnegLeftInnerCone (hermSubsystemLift i E)) ?_
  rintro _ ⟨A, hA, rfl⟩
  change 0 ≤ ⟪hermPiKronecker A, hermSubsystemLift i E⟫_ℝ
  rw [inner_hermPiKronecker_hermSubsystemLift]
  refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) ?_
  · exact ProperCone.inner_nonneg_of_mem_hermPsdCone (hermUnit_mem_hermPsdCone (α j.val)) (hA j.val)
  · rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
    exact (ProperCone.mem_hermPsdCone_iff.mp (hA i)).hermTraceInner_nonneg hE

/-- Lifting a single-site effect `(quantumTheory (α i)).IsEffect E` to site `i` produces a valid
effect in `multiSepTheory ι α`. -/
theorem liftSingleSiteEffect_isEffect
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (i : ι) {E : Matrix.HermFrobenius (α i)}
    (hE : (quantumTheory (α i)).IsEffect E) :
    (multiSepTheory ι α).IsEffect (hermSubsystemLift i E) := by
  rw [StateEffectSpace.isEffect_iff] at hE ⊢
  refine ⟨liftSingleSiteEffect_mem_multiSepEffectCone i hE.1, ?_⟩
  rw [quantumTheory_unit] at hE
  rw [multiSepTheory_unit, ← hermSubsystemLift_unit α i, ← hermSubsystemLift_sub]
  exact liftSingleSiteEffect_mem_multiSepEffectCone i hE.2

/-- Lifting a single-site measurement `E : κ → Matrix.HermFrobenius (α i)` in `quantumTheory (α i)`
to site `i` produces a valid measurement in `multiSepTheory ι α`. -/
theorem liftSingleSiteMeasurement_isMeasurement
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (i : ι) {E : κ → Matrix.HermFrobenius (α i)}
    (hE : (quantumTheory (α i)).IsMeasurement E) :
    (multiSepTheory ι α).IsMeasurement (fun k => hermSubsystemLift i (E k)) := by
  rw [StateEffectSpace.isMeasurement_iff] at hE ⊢
  refine ⟨fun k => liftSingleSiteEffect_isEffect i (hE.1 k), ?_⟩
  rw [quantumTheory_unit] at hE
  rw [multiSepTheory_unit, ← hermSubsystemLift_unit α i, ← hE.2]
  apply Matrix.HermFrobenius.toMatrix_injective
  simp only [map_sum, toMatrix_hermSubsystemLift]
  ext σ τ
  simp [Matrix.sum_apply, Matrix.subsystemLift_apply]

/-! ### 3. Pair-site separable-theory lifting -/

/-- Canonical equivalence isolating two distinct sites `i ≠ j` of `∀ k : ι, α k` on the right. -/
def piPairSplit {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) (α : ι → Type*) :
    (∀ k, α k) ≃ (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) × (α i × α j) where
  toFun σ := (fun k => σ k.val, (σ i, σ j))
  invFun p k :=
    if hki : k = i then hki ▸ p.2.1
    else if hkj : k = j then hkj ▸ p.2.2
    else p.1 ⟨k, ⟨hki, hkj⟩⟩
  left_inv σ := by
    ext k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  right_inv := by
    rintro ⟨τ, a, b⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext ⟨k, hk⟩; simp [hk.1, hk.2]
    · simp
    · simp [hij.symm]

private lemma piPairSplit_symm_rest {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {α : ι → Type*} (τ : ∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) (a : α i) (b : α j)
    (k : {k : ι // k ≠ i ∧ k ≠ j}) :
    (piPairSplit hij α).symm (τ, (a, b)) k.val = τ k := by
  simp [piPairSplit, k.property.1, k.property.2]

private lemma piPairSplit_symm_left {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {α : ι → Type*} (τ : ∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) (a : α i) (b : α j) :
    (piPairSplit hij α).symm (τ, (a, b)) i = a := by
  simp [piPairSplit]

private lemma piPairSplit_symm_right {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {α : ι → Type*} (τ : ∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) (a : α i) (b : α j) :
    (piPairSplit hij α).symm (τ, (a, b)) j = b := by
  simp [piPairSplit, hij.symm]

private lemma prod_split_pair {ι β : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid β]
    {i j : ι} (hij : i ≠ j) (f : ι → β) :
    ∏ k : ι, f k = (∏ k : {k : ι // k ≠ i ∧ k ≠ j}, f k.val) * (f i * f j) := by
  let eqSub : {k : {k : ι // k ≠ i} // k ≠ ⟨j, hij.symm⟩} ≃ {k : ι // k ≠ i ∧ k ≠ j} := {
    toFun := fun k => ⟨k.val.val, ⟨k.val.property, fun h => k.property (Subtype.ext h)⟩⟩
    invFun := fun k => ⟨⟨k.val, k.property.1⟩, fun h => k.property.2 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Fintype.prod_eq_mul_prod_subtype_ne f i,
    Fintype.prod_eq_mul_prod_subtype_ne (fun k : {k : ι // k ≠ i} => f k.val) ⟨j, hij.symm⟩]
  have hrest : (∏ k : {k : {k : ι // k ≠ i} // k ≠ ⟨j, hij.symm⟩}, f k.val.val) =
      ∏ k : {k : ι // k ≠ i ∧ k ≠ j}, f k.val :=
    Equiv.prod_comp eqSub (fun k : {k : ι // k ≠ i ∧ k ≠ j} => f k.val)
  rw [hrest, ← mul_assoc, mul_comm (f i * f j)]

/-- Lift a two-site Hermitian operator `E : Matrix.HermFrobenius (α i × α j)` at distinct sites
`i ≠ j` to `Matrix.HermFrobenius (∀ k, α k)` via `I_{-{i, j}} ⊗ E`. -/
def hermPairSubsystemLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j) (E : Matrix.HermFrobenius (α i × α j)) :
    Matrix.HermFrobenius (∀ k, α k) :=
  Matrix.HermFrobenius.ofIsHermitian
    (((1 : Matrix (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k)
        (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) ℂ) ⊗ₖ E.toMatrix).submatrix
      (piPairSplit hij α) (piPairSplit hij α))
    (by
      have h1E : ((1 : Matrix (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k)
          (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) ℂ) ⊗ₖ E.toMatrix).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          E.conjTranspose_toMatrix]
      exact h1E.submatrix (piPairSplit hij α))

/-- Definitional expansion of `QuantumInformation.hermPairSubsystemLift`. -/
theorem hermPairSubsystemLift_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j) (E : Matrix.HermFrobenius (α i × α j)) :
    hermPairSubsystemLift hij E = Matrix.HermFrobenius.ofIsHermitian
      (((1 : Matrix (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k)
          (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) ℂ) ⊗ₖ E.toMatrix).submatrix
        (piPairSplit hij α) (piPairSplit hij α))
      (by
        have h1E : ((1 : Matrix (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k)
            (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) ℂ) ⊗ₖ E.toMatrix).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            E.conjTranspose_toMatrix]
        exact h1E.submatrix (piPairSplit hij α)) := by
  rfl

/-- Underlying matrix of `QuantumInformation.hermPairSubsystemLift hij E`. -/
@[simp, grind =]
theorem toMatrix_hermPairSubsystemLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j) (E : Matrix.HermFrobenius (α i × α j)) :
    (hermPairSubsystemLift hij E).toMatrix =
      (((1 : Matrix (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k)
          (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) ℂ) ⊗ₖ E.toMatrix).submatrix
        (piPairSplit hij α) (piPairSplit hij α)) := by
  rfl

/-- Lifting the two-site unit `hermUnit (α i × α j)` yields `hermUnit (∀ k, α k)`. -/
@[simp]
theorem hermPairSubsystemLift_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ k, DecidableEq (α k)] {i j : ι} (hij : i ≠ j) :
    hermPairSubsystemLift hij (hermUnit (α i × α j)) = hermUnit (∀ k, α k) := by
  apply Matrix.HermFrobenius.toMatrix_injective
  rw [toMatrix_hermPairSubsystemLift, toMatrix_hermUnit, toMatrix_hermUnit,
    Matrix.one_kronecker_one]
  ext σ τ
  simp [Matrix.one_apply, (piPairSplit hij α).injective.eq_iff]

/-- Additivity of `QuantumInformation.hermPairSubsystemLift`. -/
@[simp]
theorem hermPairSubsystemLift_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j) (E₁ E₂ : Matrix.HermFrobenius (α i × α j)) :
    hermPairSubsystemLift hij (E₁ + E₂) =
      hermPairSubsystemLift hij E₁ + hermPairSubsystemLift hij E₂ := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext σ τ
  simp [Matrix.kroneckerMap_apply, mul_add]

/-- Subtraction compatibility of `QuantumInformation.hermPairSubsystemLift`. -/
@[simp]
theorem hermPairSubsystemLift_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j) (E₁ E₂ : Matrix.HermFrobenius (α i × α j)) :
    hermPairSubsystemLift hij (E₁ - E₂) =
      hermPairSubsystemLift hij E₁ - hermPairSubsystemLift hij E₂ := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext σ τ
  simp [Matrix.kroneckerMap_apply, mul_sub]

/-- Real scalar compatibility of `QuantumInformation.hermPairSubsystemLift`. -/
@[simp]
theorem hermPairSubsystemLift_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j) (r : ℝ) (E : Matrix.HermFrobenius (α i × α j)) :
    hermPairSubsystemLift hij (r • E) = r • hermPairSubsystemLift hij E := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext σ τ
  simp [Matrix.kroneckerMap_apply, Complex.real_smul, mul_left_comm]

/-- Pairing of `hermPiKronecker A` against a pair-site lift `hermPairSubsystemLift hij E`. -/
theorem inner_hermPiKronecker_hermPairSubsystemLift
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j)
    (A : ∀ k, Matrix.HermFrobenius (α k)) (E : Matrix.HermFrobenius (α i × α j)) :
    ⟪hermPiKronecker A, hermPairSubsystemLift hij E⟫_ℝ =
      (∏ k : {k : ι // k ≠ i ∧ k ≠ j}, ⟪hermUnit (α k.val), A k.val⟫_ℝ) *
        ⟪hermKronecker (A i) (A j), E⟫_ℝ := by
  let e := piPairSplit hij α
  have hsub_pi : (Matrix.piKronecker fun k => (A k).toMatrix).submatrix e.symm e.symm =
      (Matrix.piKronecker fun k : {k : ι // k ≠ i ∧ k ≠ j} => (A k.val).toMatrix) ⊗ₖ
        ((A i).toMatrix ⊗ₖ (A j).toMatrix) := by
    ext ⟨τ₁, a₁, b₁⟩ ⟨τ₂, a₂, b₂⟩
    simp only [Matrix.submatrix_apply, Matrix.piKronecker_apply, Matrix.kroneckerMap_apply]
    rw [prod_split_pair hij]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [piPairSplit_symm_rest hij, piPairSplit_symm_rest hij]
    · rw [piPairSplit_symm_left hij, piPairSplit_symm_left hij,
        piPairSplit_symm_right hij, piPairSplit_symm_right hij]
  have hsub_lift : (hermPairSubsystemLift hij E).toMatrix.submatrix e.symm e.symm =
      (1 : Matrix (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k)
        (∀ k : {k : ι // k ≠ i ∧ k ≠ j}, α k) ℂ) ⊗ₖ E.toMatrix := by
    rw [toMatrix_hermPairSubsystemLift, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  have htr_eq : ((hermPiKronecker A).toMatrix * (hermPairSubsystemLift hij E).toMatrix).trace =
      (((hermPiKronecker A).toMatrix.submatrix e.symm e.symm) *
        ((hermPairSubsystemLift hij E).toMatrix.submatrix e.symm e.symm)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    refine (Equiv.sum_comp e.symm _).symm.trans ?_
    exact Finset.sum_congr rfl fun p _ => (Equiv.sum_comp e.symm _).symm
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, htr_eq, toMatrix_hermPiKronecker, hsub_pi,
    hsub_lift, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
    Matrix.trace_piKronecker]
  have hprod_re : (∏ k : {k : ι // k ≠ i ∧ k ≠ j}, ((A k.val).toMatrix).trace) =
      (((∏ k : {k : ι // k ≠ i ∧ k ≠ j}, ⟪hermUnit (α k.val), A k.val⟫_ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [inner_hermUnit_left]
    exact Complex.ext rfl (im_trace_eq_zero (A k.val).isHermitian_toMatrix)
  rw [hprod_re, Complex.re_ofReal_mul, Matrix.HermFrobenius.inner_eq_re_trace_mul,
    toMatrix_hermKronecker]

/-- Lifting an element of `(sepTheory (α i) (α j)).effectCone` to distinct sites `i ≠ j` produces
an element of `(multiSepTheory ι α).effectCone`. -/
theorem liftPairSepEffect_mem_multiSepEffectCone
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j) {E : Matrix.HermFrobenius (α i × α j)}
    (hE : E ∈ (sepTheory (α i) (α j)).effectCone) :
    hermPairSubsystemLift hij E ∈ (multiSepTheory ι α).effectCone := by
  rw [mem_sepTheory_effectCone_iff, mem_maxSepProperCone_iff] at hE
  rw [multiSepTheory_def _ _ (hermUnit_mem_innerDual_multiSepProperCone ι α),
    StateEffectSpace.mem_ofProperCone_effectCone_iff,
    innerDual_multiSepProperCone, ProperCone.mem_innerDual, multiSepConvexCone_def]
  refine ConvexCone.hull_min (C := nonnegLeftInnerCone (hermPairSubsystemLift hij E)) ?_
  rintro _ ⟨A, hA, rfl⟩
  change 0 ≤ ⟪hermPiKronecker A, hermPairSubsystemLift hij E⟫_ℝ
  rw [inner_hermPiKronecker_hermPairSubsystemLift]
  refine mul_nonneg (Finset.prod_nonneg fun k _ => ?_) ?_
  · exact ProperCone.inner_nonneg_of_mem_hermPsdCone (hermUnit_mem_hermPsdCone (α k.val)) (hA k.val)
  · exact hE (mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone (hA i) (hA j)))

/-- Lifting a two-site effect `(sepTheory (α i) (α j)).IsEffect E` to distinct sites `i ≠ j`
produces a valid effect in `multiSepTheory ι α`. -/
theorem liftPairSepEffect_isEffect
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j) {E : Matrix.HermFrobenius (α i × α j)}
    (hE : (sepTheory (α i) (α j)).IsEffect E) :
    (multiSepTheory ι α).IsEffect (hermPairSubsystemLift hij E) := by
  rw [StateEffectSpace.isEffect_iff] at hE ⊢
  refine ⟨liftPairSepEffect_mem_multiSepEffectCone hij hE.1, ?_⟩
  rw [sepTheory_unit] at hE
  rw [multiSepTheory_unit, ← hermPairSubsystemLift_unit α hij, ← hermPairSubsystemLift_sub]
  exact liftPairSepEffect_mem_multiSepEffectCone hij hE.2

/-- Lifting a two-site measurement `E : κ → Matrix.HermFrobenius (α i × α j)` in
`sepTheory (α i) (α j)` to distinct sites `i ≠ j` produces a valid measurement in
`multiSepTheory ι α`. -/
theorem liftPairSepMeasurement_isMeasurement
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {i j : ι} (hij : i ≠ j) {E : κ → Matrix.HermFrobenius (α i × α j)}
    (hE : (sepTheory (α i) (α j)).IsMeasurement E) :
    (multiSepTheory ι α).IsMeasurement (fun r => hermPairSubsystemLift hij (E r)) := by
  rw [StateEffectSpace.isMeasurement_iff] at hE ⊢
  refine ⟨fun r => liftPairSepEffect_isEffect hij (hE.1 r), ?_⟩
  rw [sepTheory_unit] at hE
  rw [multiSepTheory_unit, ← hermPairSubsystemLift_unit α hij, ← hE.2]
  apply Matrix.HermFrobenius.toMatrix_injective
  simp only [map_sum, toMatrix_hermPairSubsystemLift]
  ext σ τ
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

end QuantumInformation
