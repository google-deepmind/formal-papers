/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Trace-Class Bimodule Superoperators and Bochner Integration

This module develops the Banach `ℬ(H)`-bimodule calculus of bounded superoperators on the
trace-class endomorphism space `PaperLib.OperatorIdeal.TraceClassEnd H` of an arbitrary complete
complex Hilbert space `H`, without finite-dimensionality or separability assumptions, under
standard Lean axioms: rank-one trace-class operators, left/right multiplication and Kraus sandwich
superoperators, isometric adjoint involution, unitary conjugation, exact superoperator norms,
cyclic and unitary trace identities, contraction Lipschitz bounds, and Bochner `intervalIntegral`
commutation.

## Main declarations

- `PaperLib.OperatorIdeal.TraceClassEnd`: Banach space of trace-class bounded `ℂ`-linear
  endomorphisms of `H`.
- `PaperLib.OperatorIdeal.traceClassRankOne`, `PaperLib.OperatorIdeal.norm_traceClassRankOne`,
  `PaperLib.OperatorIdeal.traceClassTraceCLM_traceClassRankOne`: rank-one operators `|v⟩⟨u|` in
  `TraceClassEnd H`.
- `PaperLib.OperatorIdeal.mulLeftCLM`, `PaperLib.OperatorIdeal.mulRightCLM`,
  `PaperLib.OperatorIdeal.sandwichCLM`, `PaperLib.OperatorIdeal.norm_mulLeftCLM`,
  `PaperLib.OperatorIdeal.norm_mulRightCLM`, `PaperLib.OperatorIdeal.norm_sandwichCLM_le`: left,
  right, and two-sided multiplication superoperators and their operator norms.
- `PaperLib.OperatorIdeal.traceClassAdjointLIE`,
  `PaperLib.OperatorIdeal.traceClassTraceCLM_adjoint`,
  `PaperLib.OperatorIdeal.traceClassTraceCLM_mulLeft_eq_mulRight`,
  `PaperLib.OperatorIdeal.traceClassTraceCLM_sandwichCLM`: isometric conjugate-linear adjoint
  involution and cyclic trace identities.
- `PaperLib.OperatorIdeal.unitaryConjCLM`, `PaperLib.OperatorIdeal.unitaryConjLIE`,
  `PaperLib.OperatorIdeal.norm_unitaryConjCLM_apply_of_mem_unitary`,
  `PaperLib.OperatorIdeal.unitaryConjCLM_comp_adjoint_of_mem_unitary`,
  `PaperLib.OperatorIdeal.unitaryConjCLM_adjoint_comp_of_mem_unitary`,
  `PaperLib.OperatorIdeal.traceClassTraceCLM_unitaryConjCLM_of_mem_unitary`,
  `PaperLib.OperatorIdeal.norm_unitaryConjCLM_sub_le`: Kraus / unitary conjugation superoperator,
  isometric equivalence and trace invariance for unitary operators, and contraction Lipschitz bound.
- `PaperLib.OperatorIdeal.toContinuousLinearMap_intervalIntegral`,
  `PaperLib.OperatorIdeal.traceClassTraceCLM_intervalIntegral`,
  `PaperLib.OperatorIdeal.mulLeftCLM_intervalIntegral`,
  `PaperLib.OperatorIdeal.mulRightCLM_intervalIntegral`,
  `PaperLib.OperatorIdeal.sandwichCLM_intervalIntegral`,
  `PaperLib.OperatorIdeal.unitaryConjCLM_intervalIntegral`: Bochner `intervalIntegral` commutation
  lemmas.

## References

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics*,
  Springer, 1997, doi:10.1007/978-3-662-03444-6.
- B. Simon, *Trace Ideals and Their Applications*, 2nd ed., AMS, 2010, doi:10.1090/surv/120.
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Comm. Math. Phys. **48**
  (1976), 119–130, doi:10.1007/bf01608499.
- E. B. Davies, *Quantum dynamical semigroups and the neutron diffusion equation*, Rep. Math.
  Phys. **11** (1977), 169–188, doi:10.1016/0034-4877(77)90059-3.
- V. Gorini, A. Kossakowski, and E. C. G. Sudarshan, *Completely positive dynamical semigroups
  of N-level systems*, J. Math. Phys. **17** (1976), 821–825, doi:10.1063/1.522979.
* Robert Salzmann, *Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology*,
  arXiv:2409.06469 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open InnerProductSpace MeasureTheory intervalIntegral
open scoped ComplexOrder ENNReal InnerProductSpace
open TauCeti

namespace PaperLib.OperatorIdeal

universe u

/-- The Banach space of trace-class bounded linear endomorphisms of a complete complex Hilbert
space `H`, normed by the singular-value nuclear gauge `‖ρ‖₁ = ∑' n, aₙ(ρ)`. -/
abbrev TraceClassEnd (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :=
  ((OperatorIdealFamily.traceClass.{0, u, u} ℂ).operatorGauge H H).Carrier

section TraceClassBimodule

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Underlying real normed space structure on `TraceClassEnd H` via scalar restriction. -/
scoped instance instNormedSpaceRealTraceClassEnd :
    NormedSpace ℝ (TraceClassEnd H) :=
  NormedSpace.restrictScalars ℝ ℂ (TraceClassEnd H)

/-- Scalar tower compatibility between `ℝ` and `ℂ` actions on `TraceClassEnd H`. -/
scoped instance instIsScalarTowerRealTraceClassEnd :
    IsScalarTower ℝ ℂ (TraceClassEnd H) where
  smul_assoc r c T := OperatorGauge.Carrier.ext (smul_assoc r c T.toContinuousLinearMap)

/-- Construct a trace-class endomorphism from a rank-one operator `|v⟩⟨u|`. -/
def traceClassRankOne (v u : H) : TraceClassEnd H :=
  ⟨rankOne ℂ v u, ContinuousLinearMap.rankOne_mem_traceClass v u⟩

/-- Definitional characterization of `PaperLib.OperatorIdeal.traceClassRankOne`. -/
theorem traceClassRankOne_def (v u : H) :
    traceClassRankOne v u =
      ⟨rankOne ℂ v u, ContinuousLinearMap.rankOne_mem_traceClass v u⟩ := (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_traceClassRankOne (v u : H) :
    (traceClassRankOne v u).toContinuousLinearMap = rankOne ℂ v u := (rfl)

/-- Exact trace norm `‖|v⟩⟨u|‖₁ = ‖v‖ * ‖u‖` of a rank-one trace-class operator. -/
@[simp]
theorem norm_traceClassRankOne (v u : H) : ‖traceClassRankOne v u‖ = ‖v‖ * ‖u‖ := by
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, toContinuousLinearMap_traceClassRankOne,
    ContinuousLinearMap.nuclearENorm_rankOne, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

/-- Canonical trace `tr (|v⟩⟨u|) = ⟪u, v⟫_ℂ` of a rank-one trace-class operator. -/
theorem traceClassTraceCLM_traceClassRankOne (v u : H) :
    traceClassTraceCLM ℂ H (traceClassRankOne v u) = ⟪u, v⟫_ℂ := by simp

/-- Left multiplication `ρ ↦ A ∘L ρ` as a continuous `ℂ`-linear superoperator on
`TraceClassEnd H`. -/
def mulLeftCLM (A : H →L[ℂ] H) : TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  LinearMap.mkContinuous
    { toFun ρ := ⟨A ∘L ρ.toContinuousLinearMap,
        OperatorIdealFamily.comp_left_mem_finiteSubmodule A ρ.mem_finiteSubmodule⟩
      map_add' ρ σ := OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add A _ _)
      map_smul' c ρ := OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_smul A c _) }
    ‖A‖ fun ρ ↦ by
      rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
        OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.operatorGauge_apply]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hle :=
        (OperatorIdealFamily.traceClass ℂ).gauge_comp_left_le A ρ.toContinuousLinearMap
      have hρ_ne : (OperatorIdealFamily.traceClass ℂ).gauge ρ.toContinuousLinearMap ≠ ∞ := by
        simpa [OperatorIdealFamily.operatorGauge_apply] using ρ.gauge_lt_top.ne
      rw [← ofReal_norm A] at hle
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hρ_ne) hle).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg A)])

/-- Definitional evaluation of `PaperLib.OperatorIdeal.mulLeftCLM` on `TraceClassEnd H`. -/
theorem mulLeftCLM_def (A : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    mulLeftCLM A ρ = ⟨A ∘L ρ.toContinuousLinearMap,
      OperatorIdealFamily.comp_left_mem_finiteSubmodule A ρ.mem_finiteSubmodule⟩ := (rfl)

/-- Right multiplication `ρ ↦ ρ ∘L B` as a continuous `ℂ`-linear superoperator on
`TraceClassEnd H`. -/
def mulRightCLM (B : H →L[ℂ] H) : TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  LinearMap.mkContinuous
    { toFun ρ := ⟨ρ.toContinuousLinearMap ∘L B,
        OperatorIdealFamily.comp_right_mem_finiteSubmodule ρ.mem_finiteSubmodule B⟩
      map_add' ρ σ := OperatorGauge.Carrier.ext (ContinuousLinearMap.add_comp _ _ B)
      map_smul' c ρ := OperatorGauge.Carrier.ext (ContinuousLinearMap.smul_comp c _ B) }
    ‖B‖ fun ρ ↦ by
      rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
        OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.operatorGauge_apply]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hle :=
        (OperatorIdealFamily.traceClass ℂ).gauge_comp_right_le ρ.toContinuousLinearMap B
      have hρ_ne : (OperatorIdealFamily.traceClass ℂ).gauge ρ.toContinuousLinearMap ≠ ∞ := by
        simpa [OperatorIdealFamily.operatorGauge_apply] using ρ.gauge_lt_top.ne
      rw [← ofReal_norm B] at hle
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hρ_ne ENNReal.ofReal_ne_top) hle).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg B), mul_comm])

/-- Definitional evaluation of `PaperLib.OperatorIdeal.mulRightCLM` on `TraceClassEnd H`. -/
theorem mulRightCLM_def (B : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    mulRightCLM B ρ = ⟨ρ.toContinuousLinearMap ∘L B,
      OperatorIdealFamily.comp_right_mem_finiteSubmodule ρ.mem_finiteSubmodule B⟩ := (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_mulLeftCLM (A : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    (mulLeftCLM A ρ).toContinuousLinearMap = A ∘L ρ.toContinuousLinearMap := (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_mulRightCLM (B : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    (mulRightCLM B ρ).toContinuousLinearMap = ρ.toContinuousLinearMap ∘L B := (rfl)

@[simp]
theorem mulLeftCLM_one :
    mulLeftCLM (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  ext ρ x; simp

/-- Superoperator norm bound `‖mulLeftCLM A‖ ≤ ‖A‖`. -/
theorem norm_mulLeftCLM_le (A : H →L[ℂ] H) : ‖mulLeftCLM A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

/-- Superoperator norm bound `‖mulRightCLM B‖ ≤ ‖B‖`. -/
theorem norm_mulRightCLM_le (B : H →L[ℂ] H) : ‖mulRightCLM B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _

/-- Exact superoperator norm `‖mulLeftCLM A‖ = ‖A‖` on a nontrivial Hilbert space `H`. -/
@[simp]
theorem norm_mulLeftCLM [Nontrivial H] (A : H →L[ℂ] H) : ‖mulLeftCLM A‖ = ‖A‖ := by
  refine le_antisymm (norm_mulLeftCLM_le A) ?_
  obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : H)
  let u : H := ((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.2 hu₀_ne]
  refine A.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  have hcomp : mulLeftCLM A (traceClassRankOne x u) = traceClassRankOne (A x) u := by
    ext v; simp [rankOne_apply]
  have hle := (mulLeftCLM A).le_opNorm (traceClassRankOne x u)
  rwa [hcomp, norm_traceClassRankOne, norm_traceClassRankOne, hu, mul_one, mul_one] at hle

/-- Exact superoperator norm `‖mulRightCLM B‖ = ‖B‖` on a nontrivial Hilbert space `H`. -/
@[simp]
theorem norm_mulRightCLM [Nontrivial H] (B : H →L[ℂ] H) : ‖mulRightCLM B‖ = ‖B‖ := by
  refine le_antisymm (norm_mulRightCLM_le B) ?_
  obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : H)
  let u : H := ((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.2 hu₀_ne]
  rw [← ContinuousLinearMap.adjoint.norm_map B]
  refine (ContinuousLinearMap.adjoint B).opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
  have hcomp : mulRightCLM B (traceClassRankOne u y) =
      traceClassRankOne u (ContinuousLinearMap.adjoint B y) := by
    ext v; simp [rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  have hle := (mulRightCLM B).le_opNorm (traceClassRankOne u y)
  rwa [hcomp, norm_traceClassRankOne, norm_traceClassRankOne, hu, one_mul, one_mul] at hle

/-- Two-sided Kraus sandwich superoperator `ρ ↦ A ∘L ρ ∘L B` on `TraceClassEnd H`. -/
def sandwichCLM (A B : H →L[ℂ] H) : TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  (mulLeftCLM A).comp (mulRightCLM B)

/-- Definitional characterization of `PaperLib.OperatorIdeal.sandwichCLM`. -/
theorem sandwichCLM_def (A B : H →L[ℂ] H) :
    sandwichCLM A B = (mulLeftCLM A).comp (mulRightCLM B) :=
  (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_sandwichCLM (A B : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    (sandwichCLM A B ρ).toContinuousLinearMap = A ∘L ρ.toContinuousLinearMap ∘L B := by
  simp [sandwichCLM_def]

@[simp]
theorem sandwichCLM_one_one :
    sandwichCLM (1 : H →L[ℂ] H) 1 = ContinuousLinearMap.id ℂ (TraceClassEnd H) := by ext ρ x; simp

/-- Bimodule composition law `(sandwichCLM A₁ B₁) ∘L (sandwichCLM A₂ B₂) =
sandwichCLM (A₁ ∘L A₂) (B₂ ∘L B₁)`. -/
theorem sandwichCLM_comp (A₁ B₁ A₂ B₂ : H →L[ℂ] H) :
    (sandwichCLM A₁ B₁).comp (sandwichCLM A₂ B₂) = sandwichCLM (A₁ ∘L A₂) (B₂ ∘L B₁) := by
  ext ρ x; simp

/-- Superoperator norm bound `‖sandwichCLM A B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_sandwichCLM_le (A B : H →L[ℂ] H) : ‖sandwichCLM A B‖ ≤ ‖A‖ * ‖B‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_mulLeftCLM_le A) (norm_mulRightCLM_le B) (norm_nonneg _) (norm_nonneg _))

/-- Membership in the trace-class ideal is preserved by the Hilbert-space adjoint. -/
theorem adjoint_mem_traceClass {T : H →L[ℂ] H}
    (hT : T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    ContinuousLinearMap.adjoint T ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  simpa [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_adjoint] using hT

/-- Isometric conjugate-linear adjoint involution `ρ ↦ ρ†` on `TraceClassEnd H`. -/
def traceClassAdjointLIE : TraceClassEnd H ≃ₗᵢ⋆[ℂ] TraceClassEnd H where
  toFun ρ := ⟨ContinuousLinearMap.adjoint ρ.toContinuousLinearMap,
    adjoint_mem_traceClass ρ.mem_finiteSubmodule⟩
  invFun ρ := ⟨ContinuousLinearMap.adjoint ρ.toContinuousLinearMap,
    adjoint_mem_traceClass ρ.mem_finiteSubmodule⟩
  map_add' ρ σ := OperatorGauge.Carrier.ext (map_add ContinuousLinearMap.adjoint _ _)
  map_smul' c ρ := OperatorGauge.Carrier.ext (map_smulₛₗ ContinuousLinearMap.adjoint c _)
  left_inv ρ := OperatorGauge.Carrier.ext (ContinuousLinearMap.adjoint_adjoint _)
  right_inv ρ := OperatorGauge.Carrier.ext (ContinuousLinearMap.adjoint_adjoint _)
  norm_map' ρ := by
    simp [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_adjoint]

/-- Definitional evaluation of `PaperLib.OperatorIdeal.traceClassAdjointLIE` on
`TraceClassEnd H`. -/
theorem traceClassAdjointLIE_def (ρ : TraceClassEnd H) :
    traceClassAdjointLIE ρ = ⟨ContinuousLinearMap.adjoint ρ.toContinuousLinearMap,
      adjoint_mem_traceClass ρ.mem_finiteSubmodule⟩ := (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_traceClassAdjointLIE (ρ : TraceClassEnd H) :
    (traceClassAdjointLIE ρ).toContinuousLinearMap =
      ContinuousLinearMap.adjoint ρ.toContinuousLinearMap := (rfl)

@[simp]
theorem traceClassAdjointLIE_symm :
    (traceClassAdjointLIE (H := H)).symm = traceClassAdjointLIE := (rfl)

/-- Involutivity `(ρ†)† = ρ` of `PaperLib.OperatorIdeal.traceClassAdjointLIE`. -/
@[simp]
theorem traceClassAdjointLIE_apply_apply (ρ : TraceClassEnd H) :
    traceClassAdjointLIE (traceClassAdjointLIE ρ) = ρ :=
  traceClassAdjointLIE.symm_apply_apply ρ

/-- Adjoint conjugation of the canonical trace: `tr (ρ†) = star (tr ρ)`. -/
theorem traceClassTraceCLM_adjoint (ρ : TraceClassEnd H) :
    traceClassTraceCLM ℂ H (traceClassAdjointLIE ρ) = star (traceClassTraceCLM ℂ H ρ) := by simp

/-- Cyclic trace identity `tr (A ρ) = tr (ρ A)` on `TraceClassEnd H`. -/
theorem traceClassTraceCLM_mulLeft_eq_mulRight (A : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    traceClassTraceCLM ℂ H (mulLeftCLM A ρ) = traceClassTraceCLM ℂ H (mulRightCLM A ρ) := by
  simp only [traceClassTraceCLM_apply, toContinuousLinearMap_mulLeftCLM,
    toContinuousLinearMap_mulRightCLM]
  exact ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass ρ.mem_finiteSubmodule A

/-- Cyclic trace identity `tr (A ρ B) = tr ((B A) ρ)` on `TraceClassEnd H`. -/
theorem traceClassTraceCLM_sandwichCLM (A B : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    traceClassTraceCLM ℂ H (sandwichCLM A B ρ) =
      traceClassTraceCLM ℂ H (mulLeftCLM (B ∘L A) ρ) := by
  rw [sandwichCLM_def, ContinuousLinearMap.comp_apply, traceClassTraceCLM_mulLeft_eq_mulRight]
  simpa only [traceClassTraceCLM_apply, toContinuousLinearMap_mulRightCLM,
    toContinuousLinearMap_mulLeftCLM, ContinuousLinearMap.comp_assoc] using
    (ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass ρ.mem_finiteSubmodule
      (B ∘L A)).symm

/-- Kraus / unitary conjugation superoperator `ρ ↦ U ∘L ρ ∘L U†` on `TraceClassEnd H`. -/
def unitaryConjCLM (U : H →L[ℂ] H) : TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  sandwichCLM U (ContinuousLinearMap.adjoint U)

/-- Definitional characterization of `PaperLib.OperatorIdeal.unitaryConjCLM`. -/
theorem unitaryConjCLM_def (U : H →L[ℂ] H) :
    unitaryConjCLM U = sandwichCLM U (ContinuousLinearMap.adjoint U) := (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_unitaryConjCLM (U : H →L[ℂ] H) (ρ : TraceClassEnd H) :
    (unitaryConjCLM U ρ).toContinuousLinearMap =
      U ∘L ρ.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint U := by simp [unitaryConjCLM_def]

/-- For unitary `U ∈ unitary (H →L[ℂ] H)`, `unitaryConjCLM U ∘L unitaryConjCLM U† = id` on
`TraceClassEnd H`. -/
theorem unitaryConjCLM_comp_adjoint_of_mem_unitary {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) :
    (unitaryConjCLM U).comp (unitaryConjCLM (ContinuousLinearMap.adjoint U)) =
      ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  have hright : U ∘L ContinuousLinearMap.adjoint U = 1 := (Unitary.mem_iff.1 hU).2
  rw [unitaryConjCLM_def, unitaryConjCLM_def, sandwichCLM_comp,
    ContinuousLinearMap.adjoint_adjoint, hright, sandwichCLM_one_one]

/-- For unitary `U ∈ unitary (H →L[ℂ] H)`, `unitaryConjCLM U† ∘L unitaryConjCLM U = id` on
`TraceClassEnd H`. -/
theorem unitaryConjCLM_adjoint_comp_of_mem_unitary {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) :
    (unitaryConjCLM (ContinuousLinearMap.adjoint U)).comp (unitaryConjCLM U) =
      ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  have hleft : ContinuousLinearMap.adjoint U ∘L U = 1 := (Unitary.mem_iff.1 hU).1
  rw [unitaryConjCLM_def, unitaryConjCLM_def, sandwichCLM_comp,
    ContinuousLinearMap.adjoint_adjoint, hleft, sandwichCLM_one_one]

/-- Unitary conjugation preserves the canonical trace: `tr (U ρ U†) = tr ρ` when
`U ∈ unitary (H →L[ℂ] H)`. -/
theorem traceClassTraceCLM_unitaryConjCLM_of_mem_unitary {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (ρ : TraceClassEnd H) :
    traceClassTraceCLM ℂ H (unitaryConjCLM U ρ) = traceClassTraceCLM ℂ H ρ := by
  have hleft : ContinuousLinearMap.adjoint U ∘L U = 1 := (Unitary.mem_iff.1 hU).1
  rw [unitaryConjCLM_def, traceClassTraceCLM_sandwichCLM, hleft, mulLeftCLM_one,
    ContinuousLinearMap.id_apply]

/-- When `U ∈ unitary (H →L[ℂ] H)` is unitary, `unitaryConjCLM U` preserves the trace norm. -/
theorem norm_unitaryConjCLM_apply_of_mem_unitary {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (ρ : TraceClassEnd H) :
    ‖unitaryConjCLM U ρ‖ = ‖ρ‖ := by
  have hnormU : ‖U‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial H with hsub | hnt
    · simp [Subsingleton.elim U 0]
    · exact (CStarRing.norm_coe_unitary ⟨U, hU⟩).le
  have hbound (V : H →L[ℂ] H) (hV : ‖V‖ ≤ 1) (σ : TraceClassEnd H) :
      ‖unitaryConjCLM V σ‖ ≤ ‖σ‖ := by
    have hV' : ‖ContinuousLinearMap.adjoint V‖ ≤ 1 := by
      simpa only [ContinuousLinearMap.adjoint.norm_map] using hV
    calc ‖unitaryConjCLM V σ‖ ≤ (‖V‖ * ‖ContinuousLinearMap.adjoint V‖) * ‖σ‖ :=
          ((unitaryConjCLM V).le_opNorm σ).trans
            (mul_le_mul_of_nonneg_right (norm_sandwichCLM_le _ _) (norm_nonneg σ))
      _ ≤ (1 * 1) * ‖σ‖ := by gcongr
      _ = ‖σ‖ := by ring
  refine le_antisymm (hbound U hnormU ρ) ?_
  have hinv := DFunLike.congr_fun (unitaryConjCLM_adjoint_comp_of_mem_unitary hU) ρ
  calc ‖ρ‖ = ‖unitaryConjCLM (ContinuousLinearMap.adjoint U) (unitaryConjCLM U ρ)‖ :=
        congrArg norm hinv.symm
    _ ≤ ‖unitaryConjCLM U ρ‖ := hbound _ (by simpa using hnormU) _

/-- Unitary conjugation bundled as a surjective `ℂ`-linear isometric equivalence on
`TraceClassEnd H`. -/
def unitaryConjLIE (U : unitary (H →L[ℂ] H)) : TraceClassEnd H ≃ₗᵢ[ℂ] TraceClassEnd H where
  toLinearEquiv :=
    { toFun := unitaryConjCLM (U : H →L[ℂ] H)
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := unitaryConjCLM (ContinuousLinearMap.adjoint (U : H →L[ℂ] H))
      left_inv ρ := DFunLike.congr_fun (unitaryConjCLM_adjoint_comp_of_mem_unitary U.property) ρ
      right_inv ρ := DFunLike.congr_fun (unitaryConjCLM_comp_adjoint_of_mem_unitary U.property) ρ }
  norm_map' := norm_unitaryConjCLM_apply_of_mem_unitary U.property

/-- Definitional evaluation of `PaperLib.OperatorIdeal.unitaryConjLIE` on `TraceClassEnd H`. -/
theorem unitaryConjLIE_def (U : unitary (H →L[ℂ] H)) (ρ : TraceClassEnd H) :
    unitaryConjLIE U ρ = unitaryConjCLM (U : H →L[ℂ] H) ρ := (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_unitaryConjLIE (U : unitary (H →L[ℂ] H)) (ρ : TraceClassEnd H) :
    (unitaryConjLIE U ρ).toContinuousLinearMap =
      (U : H →L[ℂ] H) ∘L ρ.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (U : H →L[ℂ] H) := by
  simp [unitaryConjLIE_def]

@[simp]
theorem unitaryConjLIE_symm_apply (U : unitary (H →L[ℂ] H)) (ρ : TraceClassEnd H) :
    (unitaryConjLIE U).symm ρ =
      unitaryConjCLM (ContinuousLinearMap.adjoint (U : H →L[ℂ] H)) ρ := (rfl)

/-- Lipschitz bound `‖unitaryConjCLM U - unitaryConjCLM V‖ ≤ 2 * ‖U - V‖` for contractions
`‖U‖ ≤ 1` and `‖V‖ ≤ 1`. -/
theorem norm_unitaryConjCLM_sub_le {U V : H →L[ℂ] H} (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖unitaryConjCLM U - unitaryConjCLM V‖ ≤ 2 * ‖U - V‖ := by
  have hdecomp : unitaryConjCLM U - unitaryConjCLM V =
      sandwichCLM (U - V) (ContinuousLinearMap.adjoint U) +
      sandwichCLM V (ContinuousLinearMap.adjoint (U - V)) := by
    ext ρ x
    simp [toContinuousLinearMap_unitaryConjCLM, toContinuousLinearMap_sandwichCLM,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, map_sub]
  rw [hdecomp]
  calc ‖sandwichCLM (U - V) (ContinuousLinearMap.adjoint U) +
          sandwichCLM V (ContinuousLinearMap.adjoint (U - V))‖
      ≤ ‖U - V‖ * ‖ContinuousLinearMap.adjoint U‖ +
          ‖V‖ * ‖ContinuousLinearMap.adjoint (U - V)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sandwichCLM_le _ _) (norm_sandwichCLM_le _ _))
    _ = ‖U - V‖ * ‖U‖ + ‖V‖ * ‖U - V‖ := by simp only [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ ‖U - V‖ * 1 + 1 * ‖U - V‖ := by gcongr
    _ = 2 * ‖U - V‖ := by ring

/-- Bochner `intervalIntegral` commutes with `TraceClassEnd H → H →L[ℂ] H`. -/
theorem toContinuousLinearMap_intervalIntegral {f : ℝ → TraceClassEnd H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, f s).toContinuousLinearMap = ∫ s in a..b, (f s).toContinuousLinearMap := by
  simpa only [ContinuousLinearMap.coe_restrictScalars',
    OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
    (((OperatorGauge.Carrier.toContinuousLinearMapL _).restrictScalars
      ℝ).intervalIntegral_comp_comm hf).symm

/-- Bochner `intervalIntegral` commutes with `traceClassTraceCLM ℂ H`. -/
theorem traceClassTraceCLM_intervalIntegral {f : ℝ → TraceClassEnd H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    traceClassTraceCLM ℂ H (∫ s in a..b, f s) = ∫ s in a..b, traceClassTraceCLM ℂ H (f s) :=
  (((traceClassTraceCLM ℂ H).restrictScalars ℝ).intervalIntegral_comp_comm hf).symm

/-- Bochner `intervalIntegral` commutes with `mulLeftCLM A`. -/
theorem mulLeftCLM_intervalIntegral (A : H →L[ℂ] H) {f : ℝ → TraceClassEnd H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    mulLeftCLM A (∫ s in a..b, f s) = ∫ s in a..b, mulLeftCLM A (f s) :=
  (((mulLeftCLM A).restrictScalars ℝ).intervalIntegral_comp_comm hf).symm

/-- Bochner `intervalIntegral` commutes with `mulRightCLM B`. -/
theorem mulRightCLM_intervalIntegral (B : H →L[ℂ] H) {f : ℝ → TraceClassEnd H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    mulRightCLM B (∫ s in a..b, f s) = ∫ s in a..b, mulRightCLM B (f s) :=
  (((mulRightCLM B).restrictScalars ℝ).intervalIntegral_comp_comm hf).symm

/-- Bochner `intervalIntegral` commutes with `sandwichCLM A B`. -/
theorem sandwichCLM_intervalIntegral (A B : H →L[ℂ] H) {f : ℝ → TraceClassEnd H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    sandwichCLM A B (∫ s in a..b, f s) = ∫ s in a..b, sandwichCLM A B (f s) :=
  (((sandwichCLM A B).restrictScalars ℝ).intervalIntegral_comp_comm hf).symm

/-- Bochner `intervalIntegral` commutes with `unitaryConjCLM U`. -/
theorem unitaryConjCLM_intervalIntegral (U : H →L[ℂ] H) {f : ℝ → TraceClassEnd H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    unitaryConjCLM U (∫ s in a..b, f s) = ∫ s in a..b, unitaryConjCLM U (f s) :=
  sandwichCLM_intervalIntegral U (ContinuousLinearMap.adjoint U) hf

/-- Concrete non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` exhibiting orthonormal vectors
`e₀, e₁` whose rank-one trace-class operators satisfy `traceClassRankOne e₀ e₁ ≠ 0`,
`‖traceClassRankOne e₀ e₁‖ = 1`, `tr (|e₀⟩⟨e₀|) = 1`, `tr (|e₀⟩⟨e₁|) = 0`, and
`(|e₀⟩⟨e₁|)† ≠ |e₀⟩⟨e₁|`. -/
private theorem exists_traceClassRankOne_euclidFinTwo_witness :
    ∃ e₀ e₁ : EuclideanSpace ℂ (Fin 2),
      traceClassRankOne e₀ e₁ ≠ 0 ∧
      ‖traceClassRankOne e₀ e₁‖ = 1 ∧
      traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin 2)) (traceClassRankOne e₀ e₀) = 1 ∧
      traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin 2)) (traceClassRankOne e₀ e₁) = 0 ∧
      traceClassAdjointLIE (traceClassRankOne e₀ e₁) ≠ traceClassRankOne e₀ e₁ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hnorm₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hnorm_rk : ‖traceClassRankOne e₀ e₁‖ = 1 := by
    rw [norm_traceClassRankOne, hnorm₀, hnorm₁, mul_one]
  refine ⟨e₀, e₁, ?_, hnorm_rk, ?_, ?_, ?_⟩
  · intro hzero
    have : (1 : ℝ) = 0 := by rw [← hnorm_rk, hzero, norm_zero]
    norm_num at this
  · simp [e₀]
  · simp [e₀, e₁, EuclideanSpace.inner_single_left]
  · intro heq
    have happ := congrArg (fun ρ : TraceClassEnd (EuclideanSpace ℂ (Fin 2)) ↦
      (ρ.toContinuousLinearMap e₁).ofLp 0) heq
    simp [e₀, e₁, rankOne_apply, EuclideanSpace.inner_single_left] at happ

end TraceClassBimodule

end PaperLib.OperatorIdeal
