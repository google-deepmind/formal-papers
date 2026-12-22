/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.HolomorphicCalculus
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Analytic Polyhedra, Agler Operators, and Finite-Set Agler Decomposition

Defines analytic polyhedra `aglerPolyhedron U γ = {z ∈ U | ∀ j : Fin m, ‖γ j z‖ < 1}`,
Agler operators `IsAglerOperator`, generic finite-dimensional Agler operators `IsGenericAglerOp`,
the Agler–$\Gamma$ and generic matrix supremum seminorms (`aglerGammaNorm`, `aglerGenericNorm`),
and the finite-set Agler kernel decomposition (`exists_posSemidef_agler_decomposition`) via
Hahn–Banach proper-cone separation and Stein telescoping:

1. **Setup**: `polydisc`, `aglerPolyhedron`, `IsAglerOperator`, `diagOp`, `IsGenericAglerOp`,
   `aglerGammaNorm`, `aglerGenericNorm`, and `aglerGenericNorm_le_aglerGammaNorm`.
2. **Finite-set Agler decomposition**: Hahn–Banach proper-cone separation on Hermitian matrices
   with Stein telescoping (`exists_posSemidef_agler_decomposition_matrix`,
   `exists_posSemidef_agler_decomposition`).

## Main declarations

- `OperatorDilation.polydisc`, `OperatorDilation.aglerPolyhedron`
- `OperatorDilation.IsAglerOperator`, `OperatorDilation.diagOp`,
  `OperatorDilation.IsGenericAglerOp`
- `OperatorDilation.aglerGammaNorm`, `OperatorDilation.aglerGenericNorm`,
  `OperatorDilation.aglerGenericNorm_le_aglerGammaNorm`
- `OperatorDilation.exists_posSemidef_agler_decomposition_matrix`,
  `OperatorDilation.exists_posSemidef_agler_decomposition`

## References

* Jim Agler, Zinaida A. Lykova, N. J. Young, *On the Operators with Numerical Range in an
  Ellipse*, arXiv:2311.00680 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology ContinuousLinearMap Matrix
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder
open scoped Matrix.Norms.L2Operator

namespace OperatorDilation

universe u

/-! ### Section 1: Analytic Polyhedra, Agler Operators, and Supremum Seminorms -/

section Setup

/-- The open unit polydisc `{w : Fin m → ℂ | ∀ j, ‖w j‖ < 1}` in `ℂ^m`. -/
def polydisc (m : ℕ) : Set (Fin m → ℂ) := {w | ∀ j, ‖w j‖ < 1}

/-- Definitional formula for `OperatorDilation.polydisc`. -/
theorem polydisc_def (m : ℕ) : polydisc m = {w : Fin m → ℂ | ∀ j, ‖w j‖ < 1} := rfl

@[simp, grind =]
theorem mem_polydisc {m : ℕ} {w : Fin m → ℂ} :
    w ∈ polydisc m ↔ ∀ j, ‖w j‖ < 1 := Iff.rfl

/-- The origin belongs to `polydisc m`. -/
theorem zero_mem_polydisc (m : ℕ) : (0 : Fin m → ℂ) ∈ polydisc m := by simp

/-- The unit polydisc `polydisc m` is open in `Fin m → ℂ`. -/
theorem isOpen_polydisc (m : ℕ) : IsOpen (polydisc m) := by
  rw [show polydisc m = ⋂ j : Fin m, {w : Fin m → ℂ | ‖w j‖ < 1} by ext w; simp]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt (continuous_norm.comp (continuous_apply j)) continuous_const

/-- The analytic polyhedron `{z ∈ U | ∀ j : Fin m, ‖γ j z‖ < 1}` defined by `γ` on `U`. -/
def aglerPolyhedron (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ) : Set ℂ :=
  {z ∈ U | ∀ j, ‖γ j z‖ < 1}

/-- Definitional formula for `OperatorDilation.aglerPolyhedron`. -/
theorem aglerPolyhedron_def (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ) :
    aglerPolyhedron U γ = {z ∈ U | ∀ j, ‖γ j z‖ < 1} := rfl

@[simp, grind =]
theorem mem_aglerPolyhedron {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ} {z : ℂ} :
    z ∈ aglerPolyhedron U γ ↔ z ∈ U ∧ ∀ j, ‖γ j z‖ < 1 := Iff.rfl

/-- `aglerPolyhedron U γ` is a subset of `U`. -/
theorem aglerPolyhedron_subset (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ) :
    aglerPolyhedron U γ ⊆ U := fun _ hz ↦ hz.1

/-- If `U` is open and each `γ j` is continuous on `U`, then `aglerPolyhedron U γ` is open. -/
theorem isOpen_aglerPolyhedron_of_continuousOn {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ}
    (hU : IsOpen U) (hγ : ∀ j, ContinuousOn (γ j) U) : IsOpen (aglerPolyhedron U γ) := by
  have heq : aglerPolyhedron U γ = U ∩ ⋂ j : Fin m, U ∩ (γ j) ⁻¹' Metric.ball 0 1 := by
    ext z
    simp only [mem_aglerPolyhedron, mem_inter_iff, mem_iInter, mem_preimage,
      Metric.mem_ball, dist_zero_right]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ ⟨h1, h2 j⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).2⟩⟩
  rw [heq]; exact hU.inter (isOpen_iInter_of_finite fun j ↦
    (hγ j).isOpen_inter_preimage hU isOpen_ball)

/-- If `U` is open and each `γ j` is holomorphic on `U`, then `aglerPolyhedron U γ` is open. -/
theorem isOpen_aglerPolyhedron {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ}
    (hU : IsOpen U) (hγ : ∀ j, DifferentiableOn ℂ (γ j) U) : IsOpen (aglerPolyhedron U γ) :=
  isOpen_aglerPolyhedron_of_continuousOn hU fun j ↦ (hγ j).continuousOn

/-- An operator `T : H →L[ℂ] H` is an **Agler operator** for `(U, γ)` if
`spectrum ℂ T ⊆ aglerPolyhedron U γ` and `‖holoCalc U (γ j) T‖ ≤ 1` for every `j`. -/
def IsAglerOperator (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) : Prop :=
  spectrum ℂ T ⊆ aglerPolyhedron U γ ∧ ∀ j, ‖holoCalc U (γ j) T‖ ≤ 1

/-- Definitional characterization of `OperatorDilation.IsAglerOperator`. -/
theorem isAglerOperator_def (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    IsAglerOperator U γ T ↔
      spectrum ℂ T ⊆ aglerPolyhedron U γ ∧ ∀ j, ‖holoCalc U (γ j) T‖ ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isAglerOperator_iff {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} :
    IsAglerOperator U γ T ↔
      spectrum ℂ T ⊆ aglerPolyhedron U γ ∧ ∀ j, ‖holoCalc U (γ j) T‖ ≤ 1 := Iff.rfl

/-- Unitary equivalence preserves `IsAglerOperator`. -/
theorem IsAglerOperator.conj {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ} {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : H →L[ℂ] H} (hT : IsAglerOperator U γ T) (S : H ≃ₗᵢ[ℂ] K)
    (hU : IsOpen U) (hγ : ∀ j, DifferentiableOn ℂ (γ j) U) :
    IsAglerOperator U γ (S.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        S.toContinuousLinearEquiv.symm.toContinuousLinearMap) := by
  let e := S.toContinuousLinearEquiv
  refine ⟨?_, fun j ↦ ?_⟩
  · change spectrum ℂ (e.conjContinuousAlgEquiv.toAlgEquiv T) ⊆ _
    rw [AlgEquiv.spectrum_eq]; exact hT.1
  · rw [holoCalc_conj e hU (hT.1.trans (aglerPolyhedron_subset U γ)) (hγ j)]
    refine (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_).trans (hT.2 j)
    change ‖S (holoCalc U (γ j) T (S.symm x))‖ ≤ _
    rw [S.norm_map]; exact (le_opNorm _ _).trans_eq (by rw [S.symm.norm_map])

/-- The diagonal operator on `EuclideanSpace ℂ (Fin n)` with eigenvalues `z : Fin n → ℂ`. -/
def diagOp {n : ℕ} (z : Fin n → ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal z)

/-- Definitional formula for `OperatorDilation.diagOp`. -/
theorem diagOp_def {n : ℕ} (z : Fin n → ℂ) :
    diagOp z = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal z) := rfl

@[simp, grind =]
theorem diagOp_apply {n : ℕ} (z : Fin n → ℂ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    diagOp z x i = z i * x i := by
  rw [diagOp_def, Matrix.toEuclideanCLM_apply]
  change (Matrix.diagonal z *ᵥ x.ofLp) i = z i * x i; simp [Matrix.mulVec_diagonal]

/-- The spectrum of `diagOp z` is `Set.range z`. -/
@[simp]
theorem spectrum_diagOp {n : ℕ} (z : Fin n → ℂ) : spectrum ℂ (diagOp z) = Set.range z := by
  rw [diagOp_def]
  change spectrum ℂ
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAlgEquiv (Matrix.diagonal z)) = _
  rw [AlgEquiv.spectrum_eq]; ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_range]
  rw [show μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal z =
      Matrix.diagonal (fun i ↦ μ - z i) by ext i j; by_cases h : i = j <;> simp [h],
    Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- `holoCalc U φ (diagOp z) = diagOp (φ ∘ z)` when `range z ⊆ U` and `φ` is holomorphic. -/
theorem holoCalc_diagOp {U : Set ℂ} {φ : ℂ → ℂ} {n : ℕ} {z : Fin n → ℂ}
    (hU : IsOpen U) (hz : ∀ a, z a ∈ U) (hφ : DifferentiableOn ℂ φ U) :
    holoCalc U φ (diagOp z) = diagOp (φ ∘ z) := by
  have hTU : spectrum ℂ (diagOp z) ⊆ U := by
    rw [spectrum_diagOp]; rintro _ ⟨a, rfl⟩; exact hz a
  ext x i
  have hx : x = ∑ a : Fin n, x a • EuclideanSpace.single a (1 : ℂ) := by
    ext b; simp [EuclideanSpace.single, Pi.single_apply]
  have heig : ∀ a : Fin n, diagOp z (EuclideanSpace.single a (1 : ℂ)) =
      z a • EuclideanSpace.single a (1 : ℂ) := fun a ↦ by
    ext b; simp [diagOp_apply, EuclideanSpace.single]; split_ifs with h <;> simp [h]
  conv_lhs => rw [hx, map_sum]
  simp_rw [map_smul, holoCalc_apply_eigenvector hU hTU hφ (heig _)]
  simp [EuclideanSpace.single, Pi.single_apply, mul_comm]

/-- A finite-dimensional operator `T` on `EuclideanSpace ℂ (Fin n)` is a **generic Agler
operator** for `(U, γ)` if `IsAglerOperator U γ T` and `T` is similar to `diagOp z` for an
injective tuple `z : Fin n ↪ ℂ` taking values in `aglerPolyhedron U γ`. -/
def IsGenericAglerOp (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ) {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) : Prop :=
  IsAglerOperator U γ T ∧
    ∃ (z : Fin n ↪ ℂ) (S : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)),
      (∀ a, z a ∈ aglerPolyhedron U γ) ∧
        T = S.toContinuousLinearMap ∘L diagOp z ∘L S.symm.toContinuousLinearMap

/-- Definitional characterization of `OperatorDilation.IsGenericAglerOp`. -/
theorem isGenericAglerOp_def (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ) {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    IsGenericAglerOp U γ T ↔ IsAglerOperator U γ T ∧
      ∃ (z : Fin n ↪ ℂ) (S : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)),
        (∀ a, z a ∈ aglerPolyhedron U γ) ∧
          T = S.toContinuousLinearMap ∘L diagOp z ∘L S.symm.toContinuousLinearMap := Iff.rfl

@[simp, grind =]
theorem isGenericAglerOp_iff {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ} {n : ℕ}
    {T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} :
    IsGenericAglerOp U γ T ↔ IsAglerOperator U γ T ∧
      ∃ (z : Fin n ↪ ℂ) (S : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)),
        (∀ a, z a ∈ aglerPolyhedron U γ) ∧
          T = S.toContinuousLinearMap ∘L diagOp z ∘L S.symm.toContinuousLinearMap := Iff.rfl

/-- Every generic Agler operator is an Agler operator. -/
theorem IsGenericAglerOp.isAglerOperator {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ}
    {n : ℕ} {T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hT : IsGenericAglerOp U γ T) : IsAglerOperator U γ T := hT.1

/-- The **Agler–$\Gamma$ supremum seminorm** of `φ` on `(U, γ)` over all `H : Type u` and
`T : H →L[ℂ] H` satisfying `IsAglerOperator U γ T`. -/
def aglerGammaNorm (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ)
    (φ : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (T : H →L[ℂ] H) (_ : IsAglerOperator U γ T),
      ENNReal.ofReal ‖holoCalc (aglerPolyhedron U γ) φ T‖

/-- Definitional formula for `OperatorDilation.aglerGammaNorm`. -/
theorem aglerGammaNorm_def (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ) (φ : ℂ → ℂ) :
    aglerGammaNorm.{u} U γ φ =
      ⨆ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (T : H →L[ℂ] H) (_ : IsAglerOperator U γ T),
          ENNReal.ofReal ‖holoCalc (aglerPolyhedron U γ) φ T‖ := rfl

/-- Characterization of `aglerGammaNorm.{u} U γ φ ≤ ENNReal.ofReal M` for `0 ≤ M`. -/
theorem aglerGammaNorm_le_iff {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ}
    {φ : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M) :
    aglerGammaNorm.{u} U γ φ ≤ ENNReal.ofReal M ↔
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (T : H →L[ℂ] H), IsAglerOperator U γ T →
          ‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ M := by
  simp only [aglerGammaNorm_def, iSup_le_iff]
  exact ⟨fun h H _ _ _ T hT ↦ (ENNReal.ofReal_le_ofReal_iff hM).mp (h H _ _ _ T hT),
    fun h H _ _ _ T hT ↦ ENNReal.ofReal_le_ofReal (h T hT)⟩

/-- The **generic matrix supremum seminorm** of `φ` on `(U, γ)` over all `n : ℕ` and
`T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)` with `IsGenericAglerOp`. -/
def aglerGenericNorm (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ)
    (φ : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (_ : IsGenericAglerOp U γ T),
      ENNReal.ofReal ‖holoCalc (aglerPolyhedron U γ) φ T‖

/-- Definitional formula for `OperatorDilation.aglerGenericNorm`. -/
theorem aglerGenericNorm_def (U : Set ℂ) {m : ℕ} (γ : Fin m → ℂ → ℂ)
    (φ : ℂ → ℂ) : aglerGenericNorm U γ φ =
      ⨆ (n : ℕ) (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
        (_ : IsGenericAglerOp U γ T),
          ENNReal.ofReal ‖holoCalc (aglerPolyhedron U γ) φ T‖ := rfl

/-- Characterization of `aglerGenericNorm U γ φ ≤ ENNReal.ofReal M` for `0 ≤ M`. -/
theorem aglerGenericNorm_le_iff {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ}
    {φ : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M) :
    aglerGenericNorm U γ φ ≤ ENNReal.ofReal M ↔
      ∀ {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
        IsGenericAglerOp U γ T → ‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ M := by
  simp only [aglerGenericNorm_def, iSup_le_iff]
  exact ⟨fun h n T hT ↦ (ENNReal.ofReal_le_ofReal_iff hM).mp (h n T hT),
    fun h n T hT ↦ ENNReal.ofReal_le_ofReal (h T hT)⟩

private noncomputable def punitLpEquiv
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    E ≃ₗᵢ[ℂ] lp (fun _ : PUnit.{u + 1} ↦ E) 2 where
  toFun x := lp.single 2 PUnit.unit x
  map_add' _ _ := by ext i; cases i; simp
  map_smul' _ _ := by ext i; cases i; simp
  invFun f := f PUnit.unit
  left_inv _ := by simp
  right_inv _ := by ext i; cases i; simp
  norm_map' _ := by simp

/-- The generic matrix supremum norm is always at most `aglerGammaNorm.{u}` when `φ` is
holomorphic on `aglerPolyhedron U γ`. -/
theorem aglerGenericNorm_le_aglerGammaNorm {U : Set ℂ} {m : ℕ} {γ : Fin m → ℂ → ℂ}
    {φ : ℂ → ℂ} (hU : IsOpen U) (hγ : ∀ j, DifferentiableOn ℂ (γ j) U)
    (hφ : DifferentiableOn ℂ φ (aglerPolyhedron U γ)) :
    aglerGenericNorm U γ φ ≤ aglerGammaNorm.{u} U γ φ := by
  rw [aglerGenericNorm_def]
  refine iSup_le fun n ↦ iSup_le fun T ↦ iSup_le fun hT ↦ ?_
  let S := punitLpEquiv.{u} (EuclideanSpace ℂ (Fin n))
  let T' := S.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    S.toContinuousLinearEquiv.symm.toContinuousLinearMap
  have hT' : IsAglerOperator U γ T' := hT.isAglerOperator.conj S hU hγ
  have hconj := holoCalc_conj S.toContinuousLinearEquiv
    (isOpen_aglerPolyhedron hU hγ) hT.isAglerOperator.1 hφ
  have hnorm : ‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤
      ‖holoCalc (aglerPolyhedron U γ) φ T'‖ := opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    have h1 : S (holoCalc (aglerPolyhedron U γ) φ T x) =
        holoCalc (aglerPolyhedron U γ) φ T' (S x) := by rw [hconj]; simp
    rw [← S.norm_map, h1]; exact (le_opNorm _ _).trans_eq (by rw [S.norm_map])
  rw [aglerGammaNorm_def]
  exact (ENNReal.ofReal_le_ofReal hnorm).trans (le_iSup_of_le _ (le_iSup_of_le inferInstance
    (le_iSup_of_le inferInstance (le_iSup_of_le inferInstance (le_iSup_of_le T'
      (le_iSup_of_le hT' le_rfl))))))

end Setup

/-! ### Section 2: Finite-Set Agler Decomposition via Hahn–Banach and Stein Telescoping -/

section FiniteDecomposition

private lemma isClosed_posSemidef (n : ℕ) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A.PosSemidef} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ x : Fin n → ℂ, {A | 0 ≤ RCLike.re (star x ⬝ᵥ A *ᵥ x)} := by
    ext A; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun hA ↦ ⟨hA.isHermitian.eq, fun x ↦ by
        simpa using (RCLike.le_iff_re_im.mp (hA.dotProduct_mulVec_nonneg x)).1⟩,
      fun ⟨hH, hpos⟩ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦
        RCLike.le_iff_re_im.mpr ⟨hpos x, by
          simpa using (Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH x).symm⟩⟩
  rw [heq]; refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
  simp only [dotProduct, Matrix.mulVec]; fun_prop

private lemma posSemidef_rankOne_conj {n : ℕ} (x : Fin n → ℂ) :
    (Matrix.of fun i j ↦ star (x i) * x j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [mul_comm]) fun y ↦ ?_
  have hsum : star y ⬝ᵥ (Matrix.of fun i j ↦ star (x i) * x j) *ᵥ y =
      star (∑ i, x i * y i) * (∑ i, x i * y i) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul, star_sum, star_mul']
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; exact star_mul_self_nonneg _

private def aglerMatrixConeCarrier {n m : ℕ} (w : Fin m → Fin n → ℂ) :
    Set (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :=
  {Y | ∃ Γ : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (Γ j).PosSemidef) ∧
    (Y : Matrix (Fin n) (Fin n) ℂ) =
      ∑ j, (Matrix.of fun a b ↦ (1 : ℂ) - star (w j a) * w j b) ⊙ Γ j}

private lemma isClosed_aglerMatrixConeCarrier {n m : ℕ} (hm : 0 < m)
    {w : Fin m → Fin n → ℂ} (hw : ∀ j a, ‖w j a‖ < 1) :
    IsClosed (aglerMatrixConeCarrier w) := by
  by_cases hn : n = 0
  · subst hn
    have hU : aglerMatrixConeCarrier w = Set.univ := Set.eq_univ_of_forall fun _ ↦
      ⟨0, fun _ ↦ Matrix.PosSemidef.zero, by ext i; exact i.elim0⟩
    rw [hU]; exact isClosed_univ
  have : NeZero m := ⟨hm.ne'⟩; have : NeZero n := ⟨hn⟩
  let K : Fin m → Matrix (Fin n) (Fin n) ℂ :=
    fun j ↦ Matrix.of fun a b ↦ (1 : ℂ) - star (w j a) * w j b
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun p : Fin m × Fin n ↦ 1 - ‖w p.1 p.2‖ ^ 2
  have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun p _ ↦ by
    have := hw p.1 p.2; nlinarith [norm_nonneg (w p.1 p.2)]
  have hc_le : ∀ j a, c ≤ 1 - ‖w j a‖ ^ 2 := fun j a ↦ Finset.inf'_le
    (f := fun p : Fin m × Fin n ↦ 1 - ‖w p.1 p.2‖ ^ 2) (Finset.mem_univ (j, a))
  rw [← isSeqClosed_iff_isClosed]; intro Y X hY hlim
  obtain ⟨B, hB⟩ := (((by fun_prop : Continuous fun Z : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) ↦
    RCLike.re (Z : Matrix (Fin n) (Fin n) ℂ).trace).tendsto X).comp hlim).bddAbove_range
  choose Γ hΓ_psd hΓ_eq using hY
  have htr_eq : ∀ k, RCLike.re (Y k : Matrix (Fin n) (Fin n) ℂ).trace =
      ∑ j', ∑ a', (1 - ‖w j' a'‖ ^ 2) * (Γ k j' a' a').re := fun k ↦ by
    rw [hΓ_eq k, Matrix.trace_sum, map_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Matrix.trace, map_sum]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    have hp : (1 : ℂ) - star (w j' a') * w j' a' = ((1 - ‖w j' a'‖ ^ 2 : ℝ) : ℂ) := by
      simp [RCLike.star_def, RCLike.conj_mul]
    rw [Matrix.diag_apply, Matrix.hadamard_apply, Matrix.of_apply, hp, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
  have hw_nn : ∀ k j' a', 0 ≤ (1 - ‖w j' a'‖ ^ 2) * (Γ k j' a' a').re := fun k j' a' ↦
    mul_nonneg (by have := hw j' a'; nlinarith [norm_nonneg (w j' a')])
      (by simpa using (RCLike.le_iff_re_im.mp ((hΓ_psd k j').diag_nonneg (i := a'))).1)
  have hentry_le : ∀ k j a b, ‖Γ k j a b‖ ≤ B / c := fun k j a b ↦
    (hΓ_psd k j).norm_le_of_norm_apply_self_le (fun d ↦ by
      have hd := RCLike.le_iff_re_im.mp ((hΓ_psd k j).diag_nonneg (i := d))
      have hre_d : 0 ≤ (Γ k j d d).re := by simpa using hd.1
      have him_d : (Γ k j d d).im = 0 := by simpa using hd.2.symm
      rw [Complex.norm_eq_sqrt_sq_add_sq, him_d, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq hre_d, le_div_iff₀ hc_pos, mul_comm]
      calc c * (Γ k j d d).re ≤ (1 - ‖w j d‖ ^ 2) * (Γ k j d d).re :=
            mul_le_mul_of_nonneg_right (hc_le j d) hre_d
        _ ≤ ∑ a', (1 - ‖w j a'‖ ^ 2) * (Γ k j a' a').re :=
            Finset.single_le_sum (fun a' _ ↦ hw_nn k j a') (Finset.mem_univ d)
        _ ≤ ∑ j', ∑ a', (1 - ‖w j' a'‖ ^ 2) * (Γ k j' a' a').re :=
            Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun a' _ ↦ hw_nn k j' a')
              (Finset.mem_univ j)
        _ = RCLike.re (Y k : Matrix (Fin n) (Fin n) ℂ).trace := (htr_eq k).symm
        _ ≤ B := hB ⟨k, rfl⟩) a b
  let S : Set (Fin m → Matrix (Fin n) (Fin n) ℂ) :=
    {M | (∀ j, (M j).PosSemidef) ∧ ∀ j a b, ‖M j a b‖ ≤ B / c}
  have hS_compact : IsCompact S := (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) (B / c)).of_isClosed_subset
    (by rw [show S = (⋂ j, {M | (M j).PosSemidef}) ∩
            ⋂ j, ⋂ a, ⋂ b, {M | ‖M j a b‖ ≤ B / c} by ext M; simp [S]]
        exact (isClosed_iInter fun j ↦ (isClosed_posSemidef n).preimage (continuous_apply j)).inter
          (isClosed_iInter fun j ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_le
            (continuous_norm.comp (by fun_prop : Continuous fun M : Fin m →
              Matrix (Fin n) (Fin n) ℂ ↦ M j a b)) continuous_const))
    fun M hM j _ a _ b _ ↦ by simpa [mem_closedBall, dist_zero_right] using hM.2 j a b
  obtain ⟨Γ₀, hΓ₀_mem, σ, hσ_mono, hσ_lim⟩ := hS_compact.tendsto_subseq fun k ↦
    ⟨hΓ_psd k, hentry_le k⟩
  have hL_cont : Continuous (fun M : Fin m → Matrix (Fin n) (Fin n) ℂ ↦ ∑ j, K j ⊙ M j) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ by
      simp only [Matrix.sum_apply, Matrix.hadamard_apply]; fun_prop
  exact ⟨Γ₀, hΓ₀_mem.1, tendsto_nhds_unique
    ((continuous_subtypeVal.tendsto X).comp (hlim.comp hσ_mono.tendsto_atTop))
    (((hL_cont.tendsto Γ₀).comp hσ_lim).congr fun k ↦ (hΓ_eq (σ k)).symm)⟩

private lemma exists_hermitian_re_trace_eq {n : ℕ}
    (f : StrongDual ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ))) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
      ∀ Y : selfAdjoint (Matrix (Fin n) (Fin n) ℂ),
        RCLike.re (H * (Y : Matrix (Fin n) (Fin n) ℂ)).trace = f Y := by
  classical
  let bM (a b : Fin n) (c : ℂ) := Matrix.of fun i j ↦ if i = a ∧ j = b then c else 0
  let E_re (a b : Fin n) : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨bM a b 1 + bM b a 1, by
      change star (bM a b 1 + bM b a 1) = _; rw [Matrix.star_eq_conjTranspose]; ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, bM, Matrix.of_apply]
      by_cases hi : i = a <;> by_cases hj : j = b <;>
        by_cases hi' : i = b <;> by_cases hj' : j = a <;> simp_all [add_comm]⟩
  let E_im (a b : Fin n) : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨bM a b I + bM b a (-I), by
      change star (bM a b I + bM b a (-I)) = _; rw [Matrix.star_eq_conjTranspose]; ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, bM, Matrix.of_apply, RCLike.star_def]
      by_cases hi : i = a <;> by_cases hj : j = b <;>
        by_cases hi' : i = b <;> by_cases hj' : j = a <;> simp_all [conj_I, add_comm]⟩
  let H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦
    ((1 / 2 : ℝ) * f (E_re a b) : ℂ) + I * ((1 / 2 : ℝ) * f (E_im a b) : ℂ)
  have hEre_symm (a b : Fin n) : E_re b a = E_re a b := by ext i j; simp [E_re, add_comm]
  have hEim_neg (a b : Fin n) : E_im b a = -E_im a b := by
    ext i j; simp only [E_im, AddSubgroup.coe_neg, Matrix.add_apply, Matrix.neg_apply, bM,
      Matrix.of_apply]
    by_cases h1 : i = b ∧ j = a <;> by_cases h2 : i = a ∧ j = b <;>
      simp [h1, h2, and_comm, eq_comm] <;> split_ifs <;> ring
  refine ⟨H, by ext a b; simp [H, conj_I, hEre_symm a b, hEim_neg a b], fun Y ↦ ?_⟩
  have hY_herm : (Y : Matrix (Fin n) (Fin n) ℂ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.property
  have hre : ∀ a b, (Y.val b a).re = (Y.val a b).re := fun a b ↦ by
    simpa using (congrArg Complex.re (hY_herm.apply b a)).symm
  have him : ∀ a b, (Y.val b a).im = -(Y.val a b).im := fun a b ↦ by
    simpa using (congrArg Complex.im (hY_herm.apply b a)).symm
  have hY_decomp : Y = ∑ a : Fin n, ∑ b : Fin n,
      (1 / 2 : ℝ) • ((Y.val a b).re • E_re a b + (Y.val a b).im • E_im a b) := by
    apply Subtype.ext; ext i j
    have hcoe : ∀ (s : Finset (Fin n)) (g : Fin n → selfAdjoint (Matrix (Fin n) (Fin n) ℂ)),
        ((∑ x ∈ s, g x : selfAdjoint _) : Matrix (Fin n) (Fin n) ℂ) =
          ∑ x ∈ s, (g x : Matrix (Fin n) (Fin n) ℂ) :=
      fun s g ↦ map_sum (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)).subtype g s
    simp only [hcoe, AddSubgroup.coe_add, selfAdjoint.val_smul, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.add_apply, E_re, E_im, bM, Matrix.of_apply, Complex.real_smul]
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, mul_ite, mul_zero, ite_and, one_div,
      ofReal_inv, ofReal_ofNat, mul_one, mul_neg, Finset.sum_ite_irrel, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
    apply Complex.ext <;> simp [hre j i, him j i] <;> ring
  conv_rhs => rw [hY_decomp]
  simp only [map_sum, map_smul, map_add, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp [H, RCLike.re_to_complex, hre a b, him a b]; ring

private lemma stein_telescoping_posSemidef {n : ℕ} {P D : Matrix (Fin n) (Fin n) ℂ}
    (hP_herm : P.IsHermitian) (hstep : (P - Dᴴ * P * D).PosSemidef)
    (hconv : ∀ x : Fin n → ℂ, Tendsto (fun k : ℕ ↦ (D ^ k) *ᵥ x) atTop (𝓝 0)) :
    P.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hP_herm.eq fun x ↦ ?_
  have hdiff : ∀ k : ℕ, (star ((D ^ k) *ᵥ x) ⬝ᵥ P *ᵥ ((D ^ k) *ᵥ x)).re ≤
      (star x ⬝ᵥ P *ᵥ x).re := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 : 0 ≤ (star ((D ^ k) *ᵥ x) ⬝ᵥ (P - Dᴴ * P * D) *ᵥ ((D ^ k) *ᵥ x)).re := by
        simpa using (RCLike.le_iff_re_im.mp (hstep.dotProduct_mulVec_nonneg ((D ^ k) *ᵥ x))).1
      have hid : star ((D ^ k) *ᵥ x) ⬝ᵥ (P - Dᴴ * P * D) *ᵥ ((D ^ k) *ᵥ x) =
          star ((D ^ k) *ᵥ x) ⬝ᵥ P *ᵥ ((D ^ k) *ᵥ x) -
            star ((D ^ (k + 1)) *ᵥ x) ⬝ᵥ P *ᵥ ((D ^ (k + 1)) *ᵥ x) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]; congr 1
        simp only [pow_succ', Matrix.star_mulVec, Matrix.conjTranspose_mul,
          Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      rw [hid, Complex.sub_re] at h0; linarith
  have hlim : Tendsto (fun k : ℕ ↦ (star ((D ^ k) *ᵥ x) ⬝ᵥ P *ᵥ ((D ^ k) *ᵥ x)).re)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, star_zero, Matrix.mulVec_zero, dotProduct_zero, zero_re] using
      ((by fun_prop : Continuous fun y : Fin n → ℂ ↦
        (star y ⬝ᵥ P *ᵥ y).re).tendsto 0).comp (hconv x)
  exact RCLike.le_iff_re_im.mpr ⟨le_of_tendsto hlim (Eventually.of_forall hdiff),
    by simpa using (hP_herm.im_star_dotProduct_mulVec_self x).symm⟩

/-- **Finite-set Agler decomposition (matrix form):** given `0 < m`, `w : Fin m → Fin n → ℂ`
with `∀ j a, ‖w j a‖ < 1`, and `v : Fin n → ℂ`, if `‖S * diagonal v * S⁻¹‖ ≤ 1` whenever
`∀ j, ‖S * diagonal (w j) * S⁻¹‖ ≤ 1`, then there exist `Γ j ≥ 0` with
`1 - star (v a) * v b = ∑ j, (1 - star (w j a) * w j b) * Γ j a b` for all `a, b : Fin n`. -/
theorem exists_posSemidef_agler_decomposition_matrix {n m : ℕ} (hm : 0 < m)
    {w : Fin m → Fin n → ℂ} (hw : ∀ j a, ‖w j a‖ < 1) {v : Fin n → ℂ}
    (hle : ∀ S : GL (Fin n) ℂ,
      (∀ j, ‖(S : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (w j) *
        (S⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1) →
      ‖(S : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal v *
        (S⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1) :
    ∃ Γ : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (Γ j).PosSemidef) ∧
      ∀ a b : Fin n,
        1 - star (v a) * v b = ∑ j, (1 - star (w j a) * w j b) * Γ j a b := by
  by_cases hn : n = 0
  · subst hn; exact ⟨0, fun _ ↦ Matrix.PosSemidef.zero, fun a ↦ a.elim0⟩
  have : NeZero m := ⟨hm.ne'⟩; have : NeZero n := ⟨hn⟩
  let K : Fin m → Matrix (Fin n) (Fin n) ℂ :=
    fun j ↦ Matrix.of fun a b ↦ (1 : ℂ) - star (w j a) * w j b
  let Kv_mat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦ (1 : ℂ) - star (v a) * v b
  let Kv : selfAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨Kv_mat, by ext i j; simp [Kv_mat, mul_comm]⟩
  let C : ProperCone ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :=
    { carrier := aglerMatrixConeCarrier w
      smul_mem' := fun c _ ⟨Γ, hΓ_psd, hΓ_eq⟩ ↦
        ⟨fun j ↦ ((c : ℝ) : ℂ) • Γ j, fun j ↦ (hΓ_psd j).smul (by exact_mod_cast c.val_nonneg), by
          have hsmul : ∀ Y : selfAdjoint (Matrix (Fin n) (Fin n) ℂ),
              ((c • Y : selfAdjoint _) : Matrix (Fin n) (Fin n) ℂ) =
                ((c : ℝ) : ℂ) • (Y : Matrix (Fin n) (Fin n) ℂ) := fun Y ↦ by
            ext a b; change (c : ℝ) • Y.val a b = ((c : ℝ) : ℂ) * Y.val a b; rw [real_smul]
          rw [hsmul, hΓ_eq, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (Matrix.hadamard_smul _ _ _).symm⟩
      add_mem' := fun {Y₁ Y₂} h₁ h₂ ↦ by
        obtain ⟨Γ₁, hΓ₁_psd, hΓ₁_eq⟩ := h₁; obtain ⟨Γ₂, hΓ₂_psd, hΓ₂_eq⟩ := h₂
        exact ⟨fun j ↦ Γ₁ j + Γ₂ j, fun j ↦ (hΓ₁_psd j).add (hΓ₂_psd j), by
          rw [AddSubgroup.coe_add, hΓ₁_eq, hΓ₂_eq, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ (Matrix.hadamard_add _ _ _).symm⟩
      zero_mem' := ⟨0, fun _ ↦ Matrix.PosSemidef.zero, by simp⟩
      isClosed' := isClosed_aglerMatrixConeCarrier hm hw }
  by_cases hKv_mem : Kv ∈ C
  · change ∃ Γ, _ at hKv_mem; obtain ⟨Γ, hΓ_psd, hΓ_eq⟩ := hKv_mem
    exact ⟨Γ, hΓ_psd, fun a b ↦ by
      simpa [Kv, Kv_mat, K, Matrix.sum_apply, Matrix.hadamard_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) hΓ_eq⟩
  exfalso
  obtain ⟨f, hf_nonneg, hf_neg⟩ := C.hyperplane_separation_point hKv_mem
  obtain ⟨H, hH_herm, hf_eq⟩ := exists_hermitian_re_trace_eq f
  let P : Matrix (Fin n) (Fin n) ℂ := Hᵀ
  have hP_herm : P.IsHermitian := by ext i j; simp [P, ← hH_herm.apply j i]
  have htr_diag : ∀ (d x : Fin n → ℂ),
      (H * ((Matrix.of fun a b ↦ (1 : ℂ) - star (d a) * d b) ⊙
        (Matrix.of fun a b ↦ star (x a) * x b))).trace =
        star x ⬝ᵥ (P - (Matrix.diagonal d)ᴴ * P * Matrix.diagonal d) *ᵥ x := fun d x ↦ by
    have hDPD : ∀ b a, ((Matrix.diagonal d)ᴴ * P * Matrix.diagonal d) b a =
        star (d b) * H a b * d a := fun b a ↦ by
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp [P, mul_assoc]
    rw [Matrix.trace, Matrix.sub_mulVec, dotProduct_sub]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.hadamard_apply, Matrix.of_apply,
      dotProduct, Matrix.mulVec, hDPD, P, Matrix.transpose_apply, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hstep : ∀ j : Fin m,
      (P - (Matrix.diagonal (w j))ᴴ * P * Matrix.diagonal (w j)).PosSemidef := fun j ↦ by
    have hH2 : (P - (Matrix.diagonal (w j))ᴴ * P * Matrix.diagonal (w j)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hP_herm.eq, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP_herm.eq, Matrix.mul_assoc]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH2.eq fun x ↦ ?_
    let Γ : Fin m → Matrix (Fin n) (Fin n) ℂ :=
      fun j' ↦ if j' = j then Matrix.of fun a b ↦ star (x a) * x b else 0
    have hΓ_psd : ∀ j', (Γ j').PosSemidef := fun j' ↦ by
      by_cases hj : j' = j
      · simpa [Γ, hj] using posSemidef_rankOne_conj x
      · simp [Γ, hj, Matrix.PosSemidef.zero]
    have hY_herm : (∑ j', K j' ⊙ Γ j').IsHermitian := by
      ext i k; simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hKi : (K j').IsHermitian := by ext a b; simp [K, mul_comm]
      simpa [Matrix.hadamard_apply] using (hKi.hadamard (hΓ_psd j').isHermitian).apply i k
    have hnonneg := hf_nonneg ⟨∑ j', K j' ⊙ Γ j', hY_herm.eq⟩
      (show (⟨∑ j', K j' ⊙ Γ j', hY_herm.eq⟩ : selfAdjoint _) ∈ aglerMatrixConeCarrier w from
        ⟨Γ, hΓ_psd, rfl⟩)
    rw [← hf_eq] at hnonneg
    have hY_eq : (∑ j', K j' ⊙ Γ j') = K j ⊙ (Matrix.of fun a b ↦ star (x a) * x b) := by
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Γ, hj'])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [Γ]
    change ((H * (∑ j', K j' ⊙ Γ j')).trace).re ≥ 0 at hnonneg
    rw [hY_eq, htr_diag (w j) x] at hnonneg
    exact RCLike.le_iff_re_im.mpr ⟨hnonneg, (hH2.im_star_dotProduct_mulVec_self x).symm.trans rfl⟩
  have hP_psd : P.PosSemidef :=
    stein_telescoping_posSemidef hP_herm (hstep ⟨0, hm⟩) fun x ↦ tendsto_pi_nhds.mpr fun a ↦ by
      simpa [Matrix.diagonal_pow, Matrix.mulVec_diagonal] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hw ⟨0, hm⟩ a)).mul_const (x a)
  let e : Fin n → ℂ := fun _ ↦ 1
  have hKv_id : (H * Kv_mat).trace =
      star e ⬝ᵥ (P - (Matrix.diagonal v)ᴴ * P * Matrix.diagonal v) *ᵥ e := by
    have hKv_eq : Kv_mat = (Matrix.of fun a b ↦ (1 : ℂ) - star (v a) * v b) ⊙
        (Matrix.of fun a b ↦ star (e a) * e b) := by ext a b; simp [Kv_mat, e]
    rw [hKv_eq, htr_diag v e]
  rw [← hf_eq Kv] at hf_neg; change (H * Kv_mat).trace.re < 0 at hf_neg; rw [hKv_id] at hf_neg
  set gap : ℝ := -(star e ⬝ᵥ (P - (Matrix.diagonal v)ᴴ * P * Matrix.diagonal v) *ᵥ e).re
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  let rhs_norm : ℝ := ‖(star e ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) -
    (Matrix.diagonal v)ᴴ * Matrix.diagonal v) *ᵥ e).re‖
  let ε : ℝ := gap / (2 * (rhs_norm + 1))
  have hε_pos : 0 < ε := by positivity
  let Pε : Matrix (Fin n) (Fin n) ℂ := P + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hPε_herm : Pε.IsHermitian := hP_herm.add (by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp_all)
  have hPε_posDef : Pε.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hPε_herm.eq fun x hx ↦ by
    have hP_re : 0 ≤ (star x ⬝ᵥ P *ᵥ x).re := by
      simpa using (RCLike.le_iff_re_im.mp (hP_psd.dotProduct_mulVec_nonneg x)).1
    have h1_re : 0 < (star x ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x).re := by
      simpa using (RCLike.pos_iff.mp (Matrix.PosDef.one.dotProduct_mulVec_pos hx)).1
    have hsum : star x ⬝ᵥ Pε *ᵥ x =
        star x ⬝ᵥ P *ᵥ x + (ε : ℂ) • (star x ⬝ᵥ 1 *ᵥ x) := by
      simp [Pε, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [hsum]; refine RCLike.pos_iff.mpr ⟨?_, hsum ▸ hPε_herm.im_star_dotProduct_mulVec_self x⟩
    rw [RCLike.re_to_complex, Complex.add_re, smul_eq_mul, re_ofReal_mul]; nlinarith
  let S_mat : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt Pε
  have hS_sq : S_mat * S_mat = Pε := CFC.sqrt_mul_sqrt_self Pε hPε_posDef.posSemidef.nonneg
  have hS_herm : S_mat.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Pε)).isHermitian
  have hS_det : S_mat.det ≠ 0 := fun hdet ↦ by
    have hpos := hPε_posDef.det_pos; rw [← hS_sq, Matrix.det_mul, hdet, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  let S : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero S_mat hS_det
  have hS_val : (S : Matrix (Fin n) (Fin n) ℂ) = S_mat := rfl
  have hS_mul_inv : S_mat * (S⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    hS_val ▸ Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS_det)
  have hinv_mul_S : (S⁻¹ : Matrix (Fin n) (Fin n) ℂ) * S_mat = 1 :=
    hS_val ▸ Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS_det)
  let M (d : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
    (S : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d * (S⁻¹ : Matrix (Fin n) (Fin n) ℂ)
  let toE := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hdot_norm : ∀ u : EuclideanSpace ℂ (Fin n),
      ‖u‖ ^ 2 = (star u.ofLp ⬝ᵥ u.ofLp).re := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, re_sum, sq]
  have hnorm_diff : ∀ (d : Fin n → ℂ) (y : EuclideanSpace ℂ (Fin n)),
      ∃ x : Fin n → ℂ, y.ofLp = S_mat *ᵥ x ∧
        ‖y‖ ^ 2 - ‖toE (M d) y‖ ^ 2 =
          (star x ⬝ᵥ (P - (Matrix.diagonal d)ᴴ * P * Matrix.diagonal d) *ᵥ x).re +
            ε * (star x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) -
              (Matrix.diagonal d)ᴴ * Matrix.diagonal d) *ᵥ x).re := fun d y ↦ by
    let x : Fin n → ℂ := (S⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ y.ofLp
    have hy_eq : y.ofLp = S_mat *ᵥ x := by simp [x, Matrix.mulVec_mulVec, hS_mul_inv]
    have hquad : ∀ u : Fin n → ℂ,
        (star (S_mat *ᵥ u) ⬝ᵥ (S_mat *ᵥ u)).re = (star u ⬝ᵥ Pε *ᵥ u).re := fun u ↦ by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hS_herm.eq, hS_sq,
        ← Matrix.dotProduct_mulVec]
    have hAy_eq : (toE (M d) y).ofLp = S_mat *ᵥ (Matrix.diagonal d *ᵥ x) := by
      rw [Matrix.toEuclideanCLM_apply]
      change M d *ᵥ y.ofLp = _; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl
    have hAy_sq : ‖toE (M d) y‖ ^ 2 =
        (star x ⬝ᵥ ((Matrix.diagonal d)ᴴ * Pε * Matrix.diagonal d) *ᵥ x).re := by
      rw [hdot_norm, hAy_eq, hquad]
      exact congrArg Complex.re (by
        simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.mul_assoc])
    have hPε_d : Pε - (Matrix.diagonal d)ᴴ * Pε * Matrix.diagonal d =
        (P - (Matrix.diagonal d)ᴴ * P * Matrix.diagonal d) +
          (ε : ℂ) • (1 - (Matrix.diagonal d)ᴴ * Matrix.diagonal d) := by
      simp only [Pε, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, smul_sub]; abel
    refine ⟨x, hy_eq, ?_⟩
    rw [hdot_norm y, hy_eq, hquad x, hAy_sq, ← Complex.sub_re, ← dotProduct_sub,
      ← Matrix.sub_mulVec, hPε_d, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, add_re, smul_eq_mul, re_ofReal_mul]
  have hS_contr : ∀ j : Fin m, ‖M (w j)‖ ≤ 1 := fun j ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
    refine opNorm_le_bound _ zero_le_one fun y ↦ ?_; rw [one_mul]
    obtain ⟨x, _, hdiff⟩ := hnorm_diff (w j) y
    have hdiag_psd : ((1 : Matrix (Fin n) (Fin n) ℂ) -
        (Matrix.diagonal (w j))ᴴ * Matrix.diagonal (w j)).PosSemidef := by
      rw [show (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.diagonal (w j))ᴴ * Matrix.diagonal (w j) =
          Matrix.diagonal fun a ↦ ((1 - ‖w j a‖ ^ 2 : ℝ) : ℂ) by
        ext a b; by_cases hab : a = b <;> simp [hab, RCLike.star_def, RCLike.conj_mul]]
      refine Matrix.PosSemidef.diagonal fun a ↦ RCLike.le_iff_re_im.mpr ⟨?_, ?_⟩
      · have := hw j a; simp only [Pi.zero_apply, RCLike.re_to_complex, ofReal_re, zero_re]
        nlinarith [norm_nonneg (w j a)]
      · simp only [Pi.zero_apply, RCLike.im_to_complex, ofReal_im, zero_im]
    have h1 := (RCLike.le_iff_re_im.mp ((hstep j).dotProduct_mulVec_nonneg x)).1
    have h2 := (RCLike.le_iff_re_im.mp (hdiag_psd.dotProduct_mulVec_nonneg x)).1
    simp only [RCLike.re_to_complex, zero_re] at h1 h2; dsimp only [toE] at hdiff
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [mul_nonneg hε_pos.le h2])
  have hS_viol : 1 < ‖M v‖ := by
    let y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (S_mat *ᵥ e)
    obtain ⟨x, hx_eq, hdiff⟩ := hnorm_diff v y
    have hx_e : x = e := by
      have hmul := congrArg ((S⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ ·) hx_eq
      change (S⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ (S_mat *ᵥ e) =
        (S⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ (S_mat *ᵥ x) at hmul
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv_mul_S, Matrix.one_mulVec,
        Matrix.one_mulVec] at hmul; exact hmul.symm
    rw [hx_e] at hdiff
    have hbound : ε * (star e ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) -
        (Matrix.diagonal v)ᴴ * Matrix.diagonal v) *ᵥ e).re ≤ gap / 2 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le).trans
        (by calc ε * rhs_norm = gap / 2 * (rhs_norm / (rhs_norm + 1)) := by dsimp [ε]; field_simp
          _ ≤ gap / 2 * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = gap / 2 := mul_one _)
    have hlt_sq : ‖y‖ ^ 2 < ‖toE (M v) y‖ ^ 2 := by dsimp [gap] at hbound; linarith
    have hy_pos : 0 < ‖y‖ := by
      by_contra h0
      have hy0 : S_mat *ᵥ e = 0 := congrArg WithLp.ofLp
        (norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _)))
      have he0 : e = 0 := by
        simpa [Matrix.mulVec_mulVec, hinv_mul_S] using
          congrArg ((S⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ ·) hy0
      exact one_ne_zero (congrFun he0 ⟨0, Nat.pos_of_ne_zero hn⟩)
    have hlt : ‖y‖ < ‖toE (M v) y‖ := lt_of_not_ge fun hle' ↦
      not_le_of_gt hlt_sq (pow_le_pow_left₀ (norm_nonneg _) hle' 2)
    have hle_op := (toE (M v)).le_opNorm y
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hle_op; nlinarith
  exact absurd (hle S hS_contr) (not_le_of_gt hS_viol)

/-- **Finite-set Agler decomposition (generic-operator form):** if `U` is open, `0 < m`,
`γ : Fin m → ℂ → ℂ` is holomorphic on `U`, `φ` is holomorphic on `aglerPolyhedron U γ`,
`z : Fin n ↪ ℂ` takes values in `aglerPolyhedron U γ`, and every generic Agler operator
`T` similar to `diagOp z` satisfies `‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ 1`, then there
exist positive semidefinite matrices `Γ : Fin m → Matrix (Fin n) (Fin n) ℂ` such that
`1 - star (φ (z a)) * φ (z b) = ∑ j, (1 - star (γ j (z a)) * γ j (z b)) * Γ j a b`. -/
theorem exists_posSemidef_agler_decomposition {U : Set ℂ} {m n : ℕ} (hU : IsOpen U) (hm : 0 < m)
    {γ : Fin m → ℂ → ℂ} (hγ : ∀ j, DifferentiableOn ℂ (γ j) U)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (aglerPolyhedron U γ))
    (z : Fin n ↪ ℂ) (hz : ∀ a, z a ∈ aglerPolyhedron U γ)
    (hle : ∀ S : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      let T := S.toContinuousLinearMap ∘L diagOp z ∘L S.symm.toContinuousLinearMap
      IsGenericAglerOp U γ T → ‖holoCalc (aglerPolyhedron U γ) φ T‖ ≤ 1) :
    ∃ Γ : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (Γ j).PosSemidef) ∧
      ∀ a b : Fin n, 1 - star (φ (z a)) * φ (z b) =
        ∑ j, (1 - star (γ j (z a)) * γ j (z b)) * Γ j a b := by
  have hΩ := isOpen_aglerPolyhedron hU hγ
  have hspec_diag : spectrum ℂ (diagOp z) ⊆ aglerPolyhedron U γ := by
    rw [spectrum_diagOp]; rintro _ ⟨a, rfl⟩; exact hz a
  refine exists_posSemidef_agler_decomposition_matrix hm
    (w := fun j a ↦ γ j (z a)) (fun j a ↦ (mem_aglerPolyhedron.mp (hz a)).2 j)
    (v := fun a ↦ φ (z a)) fun S hS ↦ ?_
  let S_clm := (S : Matrix (Fin n) (Fin n) ℂ).toEuclideanCLE S.det_ne_zero
  let T := S_clm.toContinuousLinearMap ∘L diagOp z ∘L S_clm.symm.toContinuousLinearMap
  have hspec_T : spectrum ℂ T ⊆ aglerPolyhedron U γ := by
    change spectrum ℂ (S_clm.conjContinuousAlgEquiv.toAlgEquiv (diagOp z)) ⊆ _
    rw [AlgEquiv.spectrum_eq]; exact hspec_diag
  have h_conj_mat : ∀ d : Fin n → ℂ,
      S_clm.toContinuousLinearMap ∘L diagOp d ∘L S_clm.symm.toContinuousLinearMap =
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
          ((S : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
            (S⁻¹ : Matrix (Fin n) (Fin n) ℂ)) := fun d ↦ by
    have hS_clm : S_clm.toContinuousLinearMap =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (S : Matrix (Fin n) (Fin n) ℂ) :=
      Matrix.coe_toEuclideanCLE _ _
    have hS_symm : S_clm.symm.toContinuousLinearMap =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (S⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
      ext x i; simp [S_clm]
    rw [hS_clm, hS_symm, diagOp_def, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul, Matrix.mul_assoc]
  have hT_agler : IsAglerOperator U γ T := ⟨hspec_T, fun j ↦ by
    rw [holoCalc_conj S_clm hU (hspec_diag.trans (aglerPolyhedron_subset U γ)) (hγ j),
      holoCalc_diagOp hU (fun a ↦ (hz a).1) (hγ j), h_conj_mat _,
      Matrix.l2_opNorm_toEuclideanCLM]
    exact hS j⟩
  have hbound := hle S_clm ⟨hT_agler, z, S_clm, hz, rfl⟩
  rwa [holoCalc_conj S_clm hΩ hspec_diag hφ, holoCalc_diagOp hΩ hz hφ, h_conj_mat _,
    Matrix.l2_opNorm_toEuclideanCLM] at hbound

end FiniteDecomposition

end OperatorDilation

end
