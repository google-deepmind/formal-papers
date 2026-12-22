module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Probability.Independence.Integration

/-!
# Instrumental Variables, Principal Stratification, and Local Average Treatment Effects

This module develops instrumental-variable causal identification in linear constant-effect
structural equations and in the nonparametric Angrist–Imbens–Rubin principal-stratification
framework for heterogeneous binary treatment effects, together with a six-atom sign-reversal
witness under defiance and Manski's nonparametric bounds on the average treatment effect.

## Main declarations

- `ProbabilityTheory.memLp_structuralOutcome`, `ProbabilityTheory.covariance_structuralOutcome`,
  `ProbabilityTheory.covariance_structuralOutcome_div_sub`,
  `ProbabilityTheory.covariance_structuralOutcome_div_eq_iff`,
  `ProbabilityTheory.IndepFun.covariance_structuralOutcome_div_eq`: square-integrability,
  structural covariance identity, endogeneity-bias decomposition, and Wald covariance ratio
  identification for linear structural outcomes `ω ↦ α + β * X ω + ε ω`.
- `ProbabilityTheory.complierSet`, `ProbabilityTheory.defierSet`,
  `ProbabilityTheory.alwaysTakerSet`, `ProbabilityTheory.neverTakerSet`,
  `ProbabilityTheory.IsMonotoneInstrument`: principal compliance strata of binary potential
  treatments `D : Bool → Ω → Bool` and almost-everywhere instrument monotonicity, with
  measurability, pairwise disjointness, exhaustiveness, ENNReal and real measure first-stage
  identities, and `ProbabilityTheory.isMonotoneInstrument_iff_measure_defierSet_eq_zero`.
- `ProbabilityTheory.reducedFormOutcome`, `ProbabilityTheory.waldRatio`,
  `ProbabilityTheory.localAvgTreatmentEffect`,
  `ProbabilityTheory.integral_reducedFormOutcome_true_sub_false`,
  `ProbabilityTheory.waldRatio_eq_localAvgTreatmentEffect`,
  `ProbabilityTheory.waldRatio_ite_eq_localAvgTreatmentEffect`: reduced-form potential outcomes,
  observable Wald ratio, complier local average treatment effect, the intent-to-treat
  complier–defier decomposition, and the Angrist–Imbens–Rubin LATE theorem.
- `ProbabilityTheory.defianceSignReversalMeasure`, `ProbabilityTheory.defiancePotentialTreatment`,
  `ProbabilityTheory.defiancePotentialOutcome`,
  `ProbabilityTheory.waldRatio_defianceSignReversal_eq_neg_two`,
  `ProbabilityTheory.exists_waldRatio_lt_zero_of_not_isMonotoneInstrument`: six-atom product
  probability witness on `Bool × Fin 3` where unit causal effects are at least `1` everywhere and
  the first stage is strictly positive, yet defiance drives the Wald ratio to `-2`.
- `ProbabilityTheory.manskiLowerBound`, `ProbabilityTheory.manskiUpperBound`,
  `ProbabilityTheory.manskiLowerBound_le_integral_sub`,
  `ProbabilityTheory.integral_sub_le_manskiUpperBound`,
  `ProbabilityTheory.manskiUpperBound_sub_manskiLowerBound`: Manski's nonparametric lower and upper
  bounds on `∫ ω, (Y₁ ω - Y₀ ω) ∂μ` for bounded outcomes and their exact interval width `b - a`.

## References

* Ang Li, Scott Mueller, Xin Shu, Judea Pearl, *Epsilon-Identifiability of Causal Quantities*,
  arXiv:2301.12022 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Linear structural equations and Wald covariance identification -/

section LinearStructuralCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a finite measure space, if `X` and `ε` belong to `L^2(μ)`, then for any `α, β : ℝ` the
linear structural outcome `ω ↦ α + β * X ω + ε ω` belongs to `L^2(μ)`. -/
theorem memLp_structuralOutcome [IsFiniteMeasure μ] {X ε : Ω → ℝ}
    (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ) (α β : ℝ) :
    MemLp (fun ω ↦ α + β * X ω + ε ω) 2 μ :=
  ((memLp_const α).add (hX.const_mul β)).add hε

/-- Structural covariance identity: on a probability space, for `Z, X, ε ∈ L^2(μ)` and `α, β : ℝ`,
the covariance of `Z` with `ω ↦ α + β * X ω + ε ω` equals `β * cov[Z, X; μ] + cov[Z, ε; μ]`. -/
theorem covariance_structuralOutcome [IsProbabilityMeasure μ] {Z X ε : Ω → ℝ}
    (hZ : MemLp Z 2 μ) (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ) (α β : ℝ) :
    cov[Z, fun ω ↦ α + β * X ω + ε ω; μ] = β * cov[Z, X; μ] + cov[Z, ε; μ] := by
  have hβX : MemLp (fun ω ↦ β * X ω) 2 μ := hX.const_mul β
  have hαβX : MemLp (fun ω ↦ α + β * X ω) 2 μ := (memLp_const α).add hβX
  change cov[Z, (fun ω ↦ α + β * X ω) + ε; μ] = _
  rw [covariance_add_right hZ hαβX hε,
    covariance_const_add_right (hβX.integrable (by simp)) α, covariance_const_mul_right β]

/-- Endogeneity-bias formula for the Wald covariance ratio under `cov[Z, X; μ] ≠ 0`. -/
theorem covariance_structuralOutcome_div_sub [IsProbabilityMeasure μ] {Z X ε : Ω → ℝ}
    (hZ : MemLp Z 2 μ) (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ)
    (hZX : cov[Z, X; μ] ≠ 0) (α β : ℝ) :
    cov[Z, fun ω ↦ α + β * X ω + ε ω; μ] / cov[Z, X; μ] - β = cov[Z, ε; μ] / cov[Z, X; μ] := by
  rw [covariance_structuralOutcome hZ hX hε α β, add_div, mul_div_cancel_right₀ β hZX,
    add_sub_cancel_left]

/-- Sharp identification criterion for the linear Wald covariance ratio under `cov[Z, X; μ] ≠ 0`:
the covariance ratio equals `β` if and only if `cov[Z, ε; μ] = 0`. -/
theorem covariance_structuralOutcome_div_eq_iff [IsProbabilityMeasure μ] {Z X ε : Ω → ℝ}
    (hZ : MemLp Z 2 μ) (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ)
    (hZX : cov[Z, X; μ] ≠ 0) (α β : ℝ) :
    cov[Z, fun ω ↦ α + β * X ω + ε ω; μ] / cov[Z, X; μ] = β ↔ cov[Z, ε; μ] = 0 := by
  rw [← sub_eq_zero, covariance_structuralOutcome_div_sub hZ hX hε hZX α β,
    div_eq_zero_iff, or_iff_left hZX]

/-- Linear IV identification under `IndepFun Z ε μ` and `cov[Z, X; μ] ≠ 0`. -/
theorem IndepFun.covariance_structuralOutcome_div_eq [IsProbabilityMeasure μ] {Z X ε : Ω → ℝ}
    (hZε : IndepFun Z ε μ) (hZ : MemLp Z 2 μ) (hX : MemLp X 2 μ) (hε : MemLp ε 2 μ)
    (hZX : cov[Z, X; μ] ≠ 0) (α β : ℝ) :
    cov[Z, fun ω ↦ α + β * X ω + ε ω; μ] / cov[Z, X; μ] = β :=
  (covariance_structuralOutcome_div_eq_iff hZ hX hε hZX α β).mpr (hZε.covariance_eq_zero hZ hε)

end LinearStructuralCovariance

/-! ### Principal compliance strata and instrument monotonicity -/

section ComplianceStrataSet

variable {Ω : Type*}

/-- The **complier stratum** `{ω | D false ω = false ∧ D true ω = true}` of `D`. -/
def complierSet (D : Bool → Ω → Bool) : Set Ω := {ω | D false ω = false ∧ D true ω = true}

/-- Definitional equation for `complierSet`. -/
theorem complierSet_def (D : Bool → Ω → Bool) :
    complierSet D = {ω | D false ω = false ∧ D true ω = true} := rfl

/-- Membership characterization for `complierSet D`. -/
@[simp, grind =]
theorem mem_complierSet_iff {D : Bool → Ω → Bool} {ω : Ω} :
    ω ∈ complierSet D ↔ D false ω = false ∧ D true ω = true := Iff.rfl

/-- The **defier stratum** `{ω | D false ω = true ∧ D true ω = false}` of `D`. -/
def defierSet (D : Bool → Ω → Bool) : Set Ω := {ω | D false ω = true ∧ D true ω = false}

/-- Definitional equation for `defierSet`. -/
theorem defierSet_def (D : Bool → Ω → Bool) :
    defierSet D = {ω | D false ω = true ∧ D true ω = false} := rfl

/-- Membership characterization for `defierSet D`. -/
@[simp, grind =]
theorem mem_defierSet_iff {D : Bool → Ω → Bool} {ω : Ω} :
    ω ∈ defierSet D ↔ D false ω = true ∧ D true ω = false := Iff.rfl

/-- The **always-taker stratum** `{ω | D false ω = true ∧ D true ω = true}` of `D`. -/
def alwaysTakerSet (D : Bool → Ω → Bool) : Set Ω := {ω | D false ω = true ∧ D true ω = true}

/-- Definitional equation for `alwaysTakerSet`. -/
theorem alwaysTakerSet_def (D : Bool → Ω → Bool) :
    alwaysTakerSet D = {ω | D false ω = true ∧ D true ω = true} := rfl

/-- Membership characterization for `alwaysTakerSet D`. -/
@[simp, grind =]
theorem mem_alwaysTakerSet_iff {D : Bool → Ω → Bool} {ω : Ω} :
    ω ∈ alwaysTakerSet D ↔ D false ω = true ∧ D true ω = true := Iff.rfl

/-- The **never-taker stratum** `{ω | D false ω = false ∧ D true ω = false}` of `D`. -/
def neverTakerSet (D : Bool → Ω → Bool) : Set Ω := {ω | D false ω = false ∧ D true ω = false}

/-- Definitional equation for `neverTakerSet`. -/
theorem neverTakerSet_def (D : Bool → Ω → Bool) :
    neverTakerSet D = {ω | D false ω = false ∧ D true ω = false} := rfl

/-- Membership characterization for `neverTakerSet D`. -/
@[simp, grind =]
theorem mem_neverTakerSet_iff {D : Bool → Ω → Bool} {ω : Ω} :
    ω ∈ neverTakerSet D ↔ D false ω = false ∧ D true ω = false := Iff.rfl

/-- Compliers and defiers are disjoint for any potential binary treatments `D`. -/
theorem disjoint_complierSet_defierSet (D : Bool → Ω → Bool) :
    Disjoint (complierSet D) (defierSet D) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp [h1.1] at h2

/-- Compliers and always-takers are disjoint for any potential binary treatments `D`. -/
theorem disjoint_complierSet_alwaysTakerSet (D : Bool → Ω → Bool) :
    Disjoint (complierSet D) (alwaysTakerSet D) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp [h1.1] at h2

/-- Compliers and never-takers are disjoint for any potential binary treatments `D`. -/
theorem disjoint_complierSet_neverTakerSet (D : Bool → Ω → Bool) :
    Disjoint (complierSet D) (neverTakerSet D) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp [h1.2] at h2

/-- Defiers and always-takers are disjoint for any potential binary treatments `D`. -/
theorem disjoint_defierSet_alwaysTakerSet (D : Bool → Ω → Bool) :
    Disjoint (defierSet D) (alwaysTakerSet D) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp [h1.2] at h2

/-- Defiers and never-takers are disjoint for any potential binary treatments `D`. -/
theorem disjoint_defierSet_neverTakerSet (D : Bool → Ω → Bool) :
    Disjoint (defierSet D) (neverTakerSet D) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp [h1.1] at h2

/-- Always-takers and never-takers are disjoint for any potential binary treatments `D`. -/
theorem disjoint_alwaysTakerSet_neverTakerSet (D : Bool → Ω → Bool) :
    Disjoint (alwaysTakerSet D) (neverTakerSet D) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp [h1.1] at h2

/-- The four principal compliance strata exhaust `Set.univ`. -/
theorem complierSet_union_defierSet_union_alwaysTakerSet_union_neverTakerSet
    (D : Bool → Ω → Bool) :
    complierSet D ∪ defierSet D ∪ alwaysTakerSet D ∪ neverTakerSet D = Set.univ := by
  ext ω
  simp only [Set.mem_union, mem_complierSet_iff, mem_defierSet_iff, mem_alwaysTakerSet_iff,
    mem_neverTakerSet_iff, Set.mem_univ, iff_true]
  cases D false ω <;> cases D true ω <;> simp

/-- `{ω | D true ω = true}` decomposes into `complierSet D ∪ alwaysTakerSet D`. -/
theorem setOf_apply_true_eq_complierSet_union_alwaysTakerSet (D : Bool → Ω → Bool) :
    {ω | D true ω = true} = complierSet D ∪ alwaysTakerSet D := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_complierSet_iff, mem_alwaysTakerSet_iff]
  cases D false ω <;> cases D true ω <;> simp

/-- `{ω | D false ω = true}` decomposes into `defierSet D ∪ alwaysTakerSet D`. -/
theorem setOf_apply_false_eq_defierSet_union_alwaysTakerSet (D : Bool → Ω → Bool) :
    {ω | D false ω = true} = defierSet D ∪ alwaysTakerSet D := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_defierSet_iff, mem_alwaysTakerSet_iff]
  cases D false ω <;> cases D true ω <;> simp

end ComplianceStrataSet

section ComplianceStrataMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Instrument monotonicity**: `D false ω ≤ D true ω` for `μ`-almost every `ω`. -/
def IsMonotoneInstrument (D : Bool → Ω → Bool) (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, D false ω ≤ D true ω

/-- Definitional equation for `IsMonotoneInstrument`. -/
theorem isMonotoneInstrument_def (D : Bool → Ω → Bool) (μ : Measure Ω) :
    IsMonotoneInstrument D μ = ∀ᵐ ω ∂μ, D false ω ≤ D true ω := rfl

/-- Characterization of `IsMonotoneInstrument D μ` as `∀ᵐ ω ∂μ, D false ω ≤ D true ω`. -/
@[simp, grind =]
theorem isMonotoneInstrument_iff {D : Bool → Ω → Bool} {μ : Measure Ω} :
    IsMonotoneInstrument D μ ↔ ∀ᵐ ω ∂μ, D false ω ≤ D true ω := Iff.rfl

/-- Measurability of `complierSet D` when `D false` and `D true` are measurable. -/
theorem measurableSet_complierSet {D : Bool → Ω → Bool}
    (h0 : Measurable (D false)) (h1 : Measurable (D true)) : MeasurableSet (complierSet D) :=
  (h0 (MeasurableSingletonClass.measurableSet_singleton false)).inter
    (h1 (MeasurableSingletonClass.measurableSet_singleton true))

/-- Measurability of `defierSet D` when `D false` and `D true` are measurable. -/
theorem measurableSet_defierSet {D : Bool → Ω → Bool}
    (h0 : Measurable (D false)) (h1 : Measurable (D true)) : MeasurableSet (defierSet D) :=
  (h0 (MeasurableSingletonClass.measurableSet_singleton true)).inter
    (h1 (MeasurableSingletonClass.measurableSet_singleton false))

/-- Measurability of `alwaysTakerSet D` when `D false` and `D true` are measurable. -/
theorem measurableSet_alwaysTakerSet {D : Bool → Ω → Bool}
    (h0 : Measurable (D false)) (h1 : Measurable (D true)) : MeasurableSet (alwaysTakerSet D) :=
  (h0 (MeasurableSingletonClass.measurableSet_singleton true)).inter
    (h1 (MeasurableSingletonClass.measurableSet_singleton true))

/-- Measurability of `neverTakerSet D` when `D false` and `D true` are measurable. -/
theorem measurableSet_neverTakerSet {D : Bool → Ω → Bool}
    (h0 : Measurable (D false)) (h1 : Measurable (D true)) : MeasurableSet (neverTakerSet D) :=
  (h0 (MeasurableSingletonClass.measurableSet_singleton false)).inter
    (h1 (MeasurableSingletonClass.measurableSet_singleton false))

/-- Additivity of `μ` across `{ω | D true ω = true} = complierSet D ∪ alwaysTakerSet D`. -/
theorem measure_setOf_apply_true {D : Bool → Ω → Bool} {μ : Measure Ω}
    (h0 : Measurable (D false)) (h1 : Measurable (D true)) :
    μ {ω | D true ω = true} = μ (complierSet D) + μ (alwaysTakerSet D) := by
  rw [setOf_apply_true_eq_complierSet_union_alwaysTakerSet,
    measure_union (disjoint_complierSet_alwaysTakerSet D) (measurableSet_alwaysTakerSet h0 h1)]

/-- Additivity of `μ` across `{ω | D false ω = true} = defierSet D ∪ alwaysTakerSet D`. -/
theorem measure_setOf_apply_false {D : Bool → Ω → Bool} {μ : Measure Ω}
    (h0 : Measurable (D false)) (h1 : Measurable (D true)) :
    μ {ω | D false ω = true} = μ (defierSet D) + μ (alwaysTakerSet D) := by
  rw [setOf_apply_false_eq_defierSet_union_alwaysTakerSet,
    measure_union (disjoint_defierSet_alwaysTakerSet D) (measurableSet_alwaysTakerSet h0 h1)]

/-- First-stage complier–defier real-measure identity on a finite measure space. -/
theorem measureReal_setOf_apply_true_sub_false {D : Bool → Ω → Bool} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h0 : Measurable (D false)) (h1 : Measurable (D true)) :
    μ.real {ω | D true ω = true} - μ.real {ω | D false ω = true} =
      μ.real (complierSet D) - μ.real (defierSet D) := by
  rw [setOf_apply_true_eq_complierSet_union_alwaysTakerSet,
    setOf_apply_false_eq_defierSet_union_alwaysTakerSet,
    measureReal_union (disjoint_complierSet_alwaysTakerSet D) (measurableSet_alwaysTakerSet h0 h1),
    measureReal_union (disjoint_defierSet_alwaysTakerSet D) (measurableSet_alwaysTakerSet h0 h1)]
  ring

/-- `IsMonotoneInstrument D μ` holds if and only if `μ (defierSet D) = 0`. -/
theorem isMonotoneInstrument_iff_measure_defierSet_eq_zero {D : Bool → Ω → Bool} {μ : Measure Ω} :
    IsMonotoneInstrument D μ ↔ μ (defierSet D) = 0 := by
  rw [isMonotoneInstrument_iff, Filter.Eventually, MeasureTheory.mem_ae_iff]
  have heq : {ω | D false ω ≤ D true ω}ᶜ = defierSet D := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_defierSet_iff]
    cases D false ω <;> cases D true ω <;> decide
  rw [heq]

/-- Under `IsMonotoneInstrument D μ` on a finite measure space, the first-stage real-measure
contrast equals `μ.real (complierSet D)`. -/
theorem IsMonotoneInstrument.measureReal_setOf_apply_true_sub_false {D : Bool → Ω → Bool}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hmono : IsMonotoneInstrument D μ)
    (h0 : Measurable (D false)) (h1 : Measurable (D true)) :
    μ.real {ω | D true ω = true} - μ.real {ω | D false ω = true} = μ.real (complierSet D) := by
  rw [ProbabilityTheory.measureReal_setOf_apply_true_sub_false h0 h1,
    measureReal_def (μ := μ) (s := defierSet D),
    isMonotoneInstrument_iff_measure_defierSet_eq_zero.mp hmono, ENNReal.toReal_zero, sub_zero]

end ComplianceStrataMeasure

/-! ### Intent-to-treat decomposition and the Angrist–Imbens–Rubin LATE theorem -/

section LateIdentification

/-- The **reduced-form potential outcome** `R_z(ω) := Y z (D z ω) ω`. -/
def reducedFormOutcome {Ω α : Type*} (D : Bool → Ω → Bool) (Y : Bool → Bool → Ω → α)
    (z : Bool) (ω : Ω) : α := Y z (D z ω) ω

/-- Definitional equation for `reducedFormOutcome`. -/
theorem reducedFormOutcome_def {Ω α : Type*} (D : Bool → Ω → Bool)
    (Y : Bool → Bool → Ω → α) (z : Bool) :
    reducedFormOutcome D Y z = fun ω ↦ Y z (D z ω) ω := rfl

/-- Pointwise evaluation of `reducedFormOutcome D Y z ω`. -/
@[simp, grind =]
theorem reducedFormOutcome_apply {Ω α : Type*} (D : Bool → Ω → Bool) (Y : Bool → Bool → Ω → α)
    (z : Bool) (ω : Ω) : reducedFormOutcome D Y z ω = Y z (D z ω) ω := rfl

/-- The observable **Wald ratio** of conditional set-average contrasts across instrument arms
`{Z = true}` and `{Z = false}`. -/
noncomputable def waldRatio {Ω : Type*} [MeasurableSpace Ω]
    (Z Dobs : Ω → Bool) (Yobs : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ((⨍ ω in {ω | Z ω = true}, Yobs ω ∂μ) - (⨍ ω in {ω | Z ω = false}, Yobs ω ∂μ)) /
    ((⨍ ω in {ω | Z ω = true}, {ω' | Dobs ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) -
      (⨍ ω in {ω | Z ω = false}, {ω' | Dobs ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ))

/-- Definitional equation for `waldRatio`. -/
theorem waldRatio_def {Ω : Type*} [MeasurableSpace Ω]
    (Z Dobs : Ω → Bool) (Yobs : Ω → ℝ) (μ : Measure Ω) :
    waldRatio Z Dobs Yobs μ =
      ((⨍ ω in {ω | Z ω = true}, Yobs ω ∂μ) - (⨍ ω in {ω | Z ω = false}, Yobs ω ∂μ)) /
        ((⨍ ω in {ω | Z ω = true}, {ω' | Dobs ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) -
          (⨍ ω in {ω | Z ω = false}, {ω' | Dobs ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)) :=
  rfl

/-- The **local average treatment effect** (`LATE`) `⨍ ω in complierSet D, (Y₁ ω - Y₀ ω) ∂μ`. -/
noncomputable def localAvgTreatmentEffect {Ω : Type*} [MeasurableSpace Ω]
    (D : Bool → Ω → Bool) (Y₀ Y₁ : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ⨍ ω in complierSet D, (Y₁ ω - Y₀ ω) ∂μ

/-- Definitional equation for `localAvgTreatmentEffect`. -/
theorem localAvgTreatmentEffect_def {Ω : Type*} [MeasurableSpace Ω]
    (D : Bool → Ω → Bool) (Y₀ Y₁ : Ω → ℝ) (μ : Measure Ω) :
    localAvgTreatmentEffect D Y₀ Y₁ μ = ⨍ ω in complierSet D, (Y₁ ω - Y₀ ω) ∂μ := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_ite_bool {A : Ω → Bool} {Y₀ Y₁ : Ω → ℝ} (hA : Measurable A)
    (hY0 : Integrable Y₀ μ) (hY1 : Integrable Y₁ μ) :
    Integrable (fun ω ↦ if A ω then Y₁ ω else Y₀ ω) μ := by
  have heq : (fun ω ↦ if A ω then Y₁ ω else Y₀ ω) =
      {ω | A ω = true}.indicator Y₁ + {ω | A ω = false}.indicator Y₀ := by
    ext ω; cases h : A ω <;> simp [h]
  rw [heq]
  exact (hY1.indicator (hA (MeasurableSingletonClass.measurableSet_singleton true))).add
    (hY0.indicator (hA (MeasurableSingletonClass.measurableSet_singleton false)))

/-- Integrability of `reducedFormOutcome D Y false` when `D false` is measurable and
`Y false false`, `Y false true` are `μ`-integrable. -/
theorem integrable_reducedFormOutcome_false {D : Bool → Ω → Bool} {Y : Bool → Bool → Ω → ℝ}
    (hD0 : Measurable (D false))
    (hY00 : Integrable (Y false false) μ) (hY01 : Integrable (Y false true) μ) :
    Integrable (reducedFormOutcome D Y false) μ := by
  have heq : reducedFormOutcome D Y false =
      fun ω ↦ if D false ω then Y false true ω else Y false false ω := by
    ext ω; cases h : D false ω <;> simp [h]
  rw [heq]
  exact integrable_ite_bool hD0 hY00 hY01

/-- Integrability of `reducedFormOutcome D Y true` under the almost-everywhere exclusion
restriction `∀ d, Y true d =ᵐ[μ] Y false d`. -/
theorem integrable_reducedFormOutcome_true {D : Bool → Ω → Bool} {Y : Bool → Bool → Ω → ℝ}
    (hD1 : Measurable (D true))
    (hY00 : Integrable (Y false false) μ) (hY01 : Integrable (Y false true) μ)
    (hexcl : ∀ d, Y true d =ᵐ[μ] Y false d) :
    Integrable (reducedFormOutcome D Y true) μ := by
  refine (integrable_ite_bool hD1 hY00 hY01).congr ?_
  filter_upwards [hexcl false, hexcl true] with ω h0 h1
  cases h : D true ω <;> simp [h, h0, h1]

/-- **Intent-to-treat complier–defier integral decomposition**: under `∀ d, Y true d =ᵐ[μ] Y false
d`, measurability of `D false` and `D true`, and integrability of `Y false false` and
`Y false true`, `∫ (R_1 - R_0) ∂μ` equals the complier integral minus the defier integral. -/
theorem integral_reducedFormOutcome_true_sub_false {D : Bool → Ω → Bool}
    {Y : Bool → Bool → Ω → ℝ} (hD0 : Measurable (D false)) (hD1 : Measurable (D true))
    (hY00 : Integrable (Y false false) μ) (hY01 : Integrable (Y false true) μ)
    (hexcl : ∀ d, Y true d =ᵐ[μ] Y false d) :
    ∫ ω, (reducedFormOutcome D Y true ω - reducedFormOutcome D Y false ω) ∂μ =
      (∫ ω in complierSet D, (Y false true ω - Y false false ω) ∂μ) -
        (∫ ω in defierSet D, (Y false true ω - Y false false ω) ∂μ) := by
  have hae : (fun ω ↦ reducedFormOutcome D Y true ω - reducedFormOutcome D Y false ω) =ᵐ[μ]
      fun ω ↦ (complierSet D).indicator (fun ω' ↦ Y false true ω' - Y false false ω') ω -
        (defierSet D).indicator (fun ω' ↦ Y false true ω' - Y false false ω') ω := by
    filter_upwards [hexcl false, hexcl true] with ω h0 h1
    simp only [reducedFormOutcome_apply]
    cases hD0ω : D false ω <;> cases hD1ω : D true ω <;>
      simp [complierSet, defierSet, hD0ω, hD1ω, h0, h1]
  rw [integral_congr_ae hae]
  have hdiff : Integrable (fun ω ↦ Y false true ω - Y false false ω) μ := hY01.sub hY00
  have hC : MeasurableSet (complierSet D) := measurableSet_complierSet hD0 hD1
  have hD : MeasurableSet (defierSet D) := measurableSet_defierSet hD0 hD1
  rw [integral_sub (hdiff.indicator hC) (hdiff.indicator hD),
    integral_indicator hC, integral_indicator hD]

private lemma setAverage_realized_eq_integral [IsProbabilityMeasure μ] {Z : Ω → Bool}
    {U : Bool → Ω → ℝ} (hZ : Measurable Z) (z : Bool) (hz : μ {ω | Z ω = z} ≠ 0)
    (hZU : IndepFun Z (U z) μ) (hU : Integrable (U z) μ) :
    (⨍ ω in {ω | Z ω = z}, U (Z ω) ω ∂μ) = ∫ ω, U z ω ∂μ := by
  have hZm : MeasurableSet {ω | Z ω = z} := hZ (MeasurableSingletonClass.measurableSet_singleton z)
  have hcongr : (⨍ ω in {ω | Z ω = z}, U (Z ω) ω ∂μ) = ⨍ ω in {ω | Z ω = z}, U z ω ∂μ :=
    setAverage_congr_fun hZm (Filter.Eventually.of_forall fun ω hω ↦ by rw [hω])
  have hind : IndepFun ({ω | Z ω = z}.indicator (fun _ ↦ (1 : ℝ))) (U z) μ := by
    have heq : ({ω | Z ω = z}.indicator (fun _ ↦ (1 : ℝ))) =
        (fun b : Bool ↦ if b = z then (1 : ℝ) else 0) ∘ Z := by
      ext ω; by_cases h : Z ω = z <;> simp [h]
    rw [heq]
    exact hZU.comp (measurable_of_finite _) measurable_id
  have hmul : (fun ω ↦ {ω' | Z ω' = z}.indicator (U z) ω) =
      (fun ω ↦ {ω' | Z ω' = z}.indicator (fun _ ↦ (1 : ℝ)) ω * U z ω) := by
    ext ω; by_cases h : Z ω = z <;> simp [h]
  rw [hcongr, setAverage_eq, smul_eq_mul, ← integral_indicator hZm, hmul,
    hind.integral_fun_mul_eq_mul_integral (measurable_const.indicator hZm).aestronglyMeasurable
      hU.aestronglyMeasurable,
    integral_indicator_const _ hZm, smul_eq_mul, mul_one]
  exact inv_mul_cancel_left₀ (ENNReal.toReal_pos hz (measure_ne_top μ _)).ne' _

/-- Under independence of `Z` and `(D false, D true)` on a probability space with non-null
instrument arms, the observable first-stage contrast equals
`μ.real {ω | D true ω = true} - μ.real {ω | D false ω = true}`. -/
theorem setAverage_indicator_firstStage_sub_eq [IsProbabilityMeasure μ] {Z : Ω → Bool}
    {D : Bool → Ω → Bool} (hZ : Measurable Z) (hZ1 : μ {ω | Z ω = true} ≠ 0)
    (hZ0 : μ {ω | Z ω = false} ≠ 0) (hD0 : Measurable (D false)) (hD1 : Measurable (D true))
    (hindD : IndepFun Z (fun ω ↦ (D false ω, D true ω)) μ) :
    (⨍ ω in {ω | Z ω = true}, {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) -
      (⨍ ω in {ω | Z ω = false}, {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      μ.real {ω | D true ω = true} - μ.real {ω | D false ω = true} := by
  let U : Bool → Ω → ℝ := fun z ω ↦ {ω' | D z ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω
  have hobs : (fun ω ↦ {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω) =
      fun ω ↦ U (Z ω) ω := by ext ω; cases h : D (Z ω) ω <;> simp [U, h]
  simp_rw [hobs]
  let g1 : Bool × Bool → ℝ := fun p ↦ if p.2 = true then 1 else 0
  let g0 : Bool × Bool → ℝ := fun p ↦ if p.1 = true then 1 else 0
  have hg1 : U true = g1 ∘ fun ω ↦ (D false ω, D true ω) := by
    ext ω; cases h : D true ω <;> simp [U, g1, h]
  have hg0 : U false = g0 ∘ fun ω ↦ (D false ω, D true ω) := by
    ext ω; cases h : D false ω <;> simp [U, g0, h]
  have hind1 : IndepFun Z (U true) μ := hg1 ▸ hindD.comp measurable_id (measurable_of_finite g1)
  have hind0 : IndepFun Z (U false) μ := hg0 ▸ hindD.comp measurable_id (measurable_of_finite g0)
  have hm1 : MeasurableSet {ω | D true ω = true} :=
    hD1 (MeasurableSingletonClass.measurableSet_singleton true)
  have hm0 : MeasurableSet {ω | D false ω = true} :=
    hD0 (MeasurableSingletonClass.measurableSet_singleton true)
  rw [setAverage_realized_eq_integral hZ true hZ1 hind1 ((integrable_const 1).indicator hm1),
    setAverage_realized_eq_integral hZ false hZ0 hind0 ((integrable_const 1).indicator hm0)]
  simp [U, integral_indicator_const, hm1, hm0]

/-- Under independence of `Z` and `(R_0, R_1)` on a probability space with non-null instrument
arms, the observable outcome arm-average contrast equals `∫ (R_1 - R_0) ∂μ`. -/
theorem setAverage_reducedFormOutcome_sub_eq [IsProbabilityMeasure μ] {Z : Ω → Bool}
    {D : Bool → Ω → Bool} {Y : Bool → Bool → Ω → ℝ} (hZ : Measurable Z)
    (hZ1 : μ {ω | Z ω = true} ≠ 0) (hZ0 : μ {ω | Z ω = false} ≠ 0)
    (hR0 : Integrable (reducedFormOutcome D Y false) μ)
    (hR1 : Integrable (reducedFormOutcome D Y true) μ)
    (hindR : IndepFun Z
      (fun ω ↦ (reducedFormOutcome D Y false ω, reducedFormOutcome D Y true ω)) μ) :
    (⨍ ω in {ω | Z ω = true}, Y (Z ω) (D (Z ω) ω) ω ∂μ) -
      (⨍ ω in {ω | Z ω = false}, Y (Z ω) (D (Z ω) ω) ω ∂μ) =
      ∫ ω, (reducedFormOutcome D Y true ω - reducedFormOutcome D Y false ω) ∂μ := by
  change (⨍ ω in {ω | Z ω = true}, reducedFormOutcome D Y (Z ω) ω ∂μ) -
      (⨍ ω in {ω | Z ω = false}, reducedFormOutcome D Y (Z ω) ω ∂μ) = _
  have hind1 : IndepFun Z (reducedFormOutcome D Y true) μ :=
    hindR.comp measurable_id measurable_snd
  have hind0 : IndepFun Z (reducedFormOutcome D Y false) μ :=
    hindR.comp measurable_id measurable_fst
  rw [setAverage_realized_eq_integral hZ true hZ1 hind1 hR1,
    setAverage_realized_eq_integral hZ false hZ0 hind0 hR0, ← integral_sub hR1 hR0]

/-- Under independence and monotonicity, the first stage equals `μ.real (complierSet D)`. -/
theorem firstStage_eq_measureReal_complierSet [IsProbabilityMeasure μ] {Z : Ω → Bool}
    {D : Bool → Ω → Bool} {Y : Bool → Bool → Ω → ℝ} (hZ : Measurable Z)
    (hZ1 : μ {ω | Z ω = true} ≠ 0) (hZ0 : μ {ω | Z ω = false} ≠ 0)
    (hD0 : Measurable (D false)) (hD1 : Measurable (D true))
    (hind : IndepFun Z
      (fun ω ↦ (D false ω, D true ω, reducedFormOutcome D Y false ω,
        reducedFormOutcome D Y true ω)) μ)
    (hmono : IsMonotoneInstrument D μ) :
    (⨍ ω in {ω | Z ω = true}, {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) -
      (⨍ ω in {ω | Z ω = false}, {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      μ.real (complierSet D) := by
  have hprojD : Measurable (fun p : Bool × Bool × ℝ × ℝ ↦ (p.1, p.2.1)) :=
    Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd)
  rw [setAverage_indicator_firstStage_sub_eq hZ hZ1 hZ0 hD0 hD1 (hind.comp measurable_id hprojD),
    hmono.measureReal_setOf_apply_true_sub_false hD0 hD1]

/-- Under independence, monotonicity, and first-stage relevance, `0 < μ.real (complierSet D)`. -/
theorem measureReal_complierSet_pos_of_firstStage [IsProbabilityMeasure μ] {Z : Ω → Bool}
    {D : Bool → Ω → Bool} {Y : Bool → Bool → Ω → ℝ} (hZ : Measurable Z)
    (hZ1 : μ {ω | Z ω = true} ≠ 0) (hZ0 : μ {ω | Z ω = false} ≠ 0)
    (hD0 : Measurable (D false)) (hD1 : Measurable (D true))
    (hind : IndepFun Z
      (fun ω ↦ (D false ω, D true ω, reducedFormOutcome D Y false ω,
        reducedFormOutcome D Y true ω)) μ)
    (hmono : IsMonotoneInstrument D μ)
    (hrel : (⨍ ω in {ω | Z ω = true},
        {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) ≠
      (⨍ ω in {ω | Z ω = false},
        {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)) :
    0 < μ.real (complierSet D) := by
  have hne : μ.real (complierSet D) ≠ 0 :=
    firstStage_eq_measureReal_complierSet hZ hZ1 hZ0 hD0 hD1 hind hmono ▸ sub_ne_zero.mpr hrel
  exact lt_of_le_of_ne measureReal_nonneg hne.symm

/-- Under independence, monotonicity, and first-stage relevance, `μ (complierSet D) ≠ 0`. -/
theorem measure_complierSet_ne_zero_of_firstStage [IsProbabilityMeasure μ] {Z : Ω → Bool}
    {D : Bool → Ω → Bool} {Y : Bool → Bool → Ω → ℝ} (hZ : Measurable Z)
    (hZ1 : μ {ω | Z ω = true} ≠ 0) (hZ0 : μ {ω | Z ω = false} ≠ 0)
    (hD0 : Measurable (D false)) (hD1 : Measurable (D true))
    (hind : IndepFun Z
      (fun ω ↦ (D false ω, D true ω, reducedFormOutcome D Y false ω,
        reducedFormOutcome D Y true ω)) μ)
    (hmono : IsMonotoneInstrument D μ)
    (hrel : (⨍ ω in {ω | Z ω = true},
        {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) ≠
      (⨍ ω in {ω | Z ω = false},
        {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)) :
    μ (complierSet D) ≠ 0 := by
  have hpos := measureReal_complierSet_pos_of_firstStage hZ hZ1 hZ0 hD0 hD1 hind hmono hrel
  intro h0
  simp [measureReal_def, h0] at hpos

/-- **Angrist–Imbens–Rubin (1994) LATE Theorem**: under non-null instrument arms, measurability of
`Z`, `D false`, `D true`, integrability of `Y false false` and `Y false true`, exclusion
`∀ d, Y true d =ᵐ[μ] Y false d`, independence of `Z` from `(D false, D true, R_0, R_1)`,
monotonicity `IsMonotoneInstrument D μ`, and first-stage relevance, the observable Wald ratio
identifies `localAvgTreatmentEffect D (Y false false) (Y false true) μ`. -/
theorem waldRatio_eq_localAvgTreatmentEffect [IsProbabilityMeasure μ] {Z : Ω → Bool}
    {D : Bool → Ω → Bool} {Y : Bool → Bool → Ω → ℝ} (hZ : Measurable Z)
    (hZ1 : μ {ω | Z ω = true} ≠ 0) (hZ0 : μ {ω | Z ω = false} ≠ 0)
    (hD0 : Measurable (D false)) (hD1 : Measurable (D true))
    (hY00 : Integrable (Y false false) μ) (hY01 : Integrable (Y false true) μ)
    (hexcl : ∀ d, Y true d =ᵐ[μ] Y false d)
    (hind : IndepFun Z
      (fun ω ↦ (D false ω, D true ω, reducedFormOutcome D Y false ω,
        reducedFormOutcome D Y true ω)) μ)
    (hmono : IsMonotoneInstrument D μ)
    (hrel : (⨍ ω in {ω | Z ω = true},
        {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) ≠
      (⨍ ω in {ω | Z ω = false},
        {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)) :
    waldRatio Z (fun ω ↦ D (Z ω) ω) (fun ω ↦ Y (Z ω) (D (Z ω) ω) ω) μ =
      localAvgTreatmentEffect D (Y false false) (Y false true) μ := by
  have hR0 : Integrable (reducedFormOutcome D Y false) μ :=
    integrable_reducedFormOutcome_false hD0 hY00 hY01
  have hR1 : Integrable (reducedFormOutcome D Y true) μ :=
    integrable_reducedFormOutcome_true hD1 hY00 hY01 hexcl
  have hindR : IndepFun Z
      (fun ω ↦ (reducedFormOutcome D Y false ω, reducedFormOutcome D Y true ω)) μ :=
    hind.comp measurable_id (measurable_snd.comp measurable_snd)
  have hfs := firstStage_eq_measureReal_complierSet hZ hZ1 hZ0 hD0 hD1 hind hmono
  have hCne : μ.real (complierSet D) ≠ 0 := hfs ▸ sub_ne_zero.mpr hrel
  rw [waldRatio_def, div_eq_iff (sub_ne_zero.mpr hrel), hfs,
    setAverage_reducedFormOutcome_sub_eq hZ hZ1 hZ0 hR0 hR1 hindR,
    integral_reducedFormOutcome_true_sub_false hD0 hD1 hY00 hY01 hexcl]
  have hdefInt : (∫ ω in defierSet D, (Y false true ω - Y false false ω) ∂μ) = 0 := by
    simp [Measure.restrict_eq_zero.mpr
      (isMonotoneInstrument_iff_measure_defierSet_eq_zero.mp hmono)]
  rw [hdefInt, sub_zero, localAvgTreatmentEffect_def, setAverage_eq, smul_eq_mul,
    mul_right_comm, inv_mul_cancel₀ hCne, one_mul]

/-- Specialization of the **Angrist–Imbens–Rubin LATE Theorem** to single-indexed outcomes `Y₀, Y₁`
under `IndepFun Z (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) μ`. -/
theorem waldRatio_ite_eq_localAvgTreatmentEffect [IsProbabilityMeasure μ] {Z : Ω → Bool}
    {D : Bool → Ω → Bool} {Y₀ Y₁ : Ω → ℝ} (hZ : Measurable Z)
    (hZ1 : μ {ω | Z ω = true} ≠ 0) (hZ0 : μ {ω | Z ω = false} ≠ 0)
    (hD0 : Measurable (D false)) (hD1 : Measurable (D true))
    (hY0 : Integrable Y₀ μ) (hY1 : Integrable Y₁ μ)
    (hind : IndepFun Z (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) μ)
    (hmono : IsMonotoneInstrument D μ)
    (hrel : (⨍ ω in {ω | Z ω = true},
        {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) ≠
      (⨍ ω in {ω | Z ω = false},
        {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ)) :
    waldRatio Z (fun ω ↦ D (Z ω) ω) (fun ω ↦ if D (Z ω) ω then Y₁ ω else Y₀ ω) μ =
      localAvgTreatmentEffect D Y₀ Y₁ μ := by
  let Y : Bool → Bool → Ω → ℝ := fun _ d ω ↦ if d then Y₁ ω else Y₀ ω
  let φ : Bool × Bool × ℝ × ℝ → Bool × Bool × ℝ × ℝ :=
    fun p ↦ (p.1, p.2.1, if p.1 then p.2.2.2 else p.2.2.1, if p.2.1 then p.2.2.2 else p.2.2.1)
  have hφ : Measurable φ := by
    refine Measurable.prodMk measurable_fst (Measurable.prodMk (measurable_fst.comp measurable_snd)
      (Measurable.prodMk ?_ ?_))
    · exact Measurable.ite (measurable_fst (MeasurableSingletonClass.measurableSet_singleton true))
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    · exact Measurable.ite
        ((measurable_fst.comp measurable_snd)
          (MeasurableSingletonClass.measurableSet_singleton true))
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hind' : IndepFun Z
      (fun ω ↦ (D false ω, D true ω, reducedFormOutcome D Y false ω,
        reducedFormOutcome D Y true ω)) μ := by
    have heq : (fun ω ↦ (D false ω, D true ω, reducedFormOutcome D Y false ω,
          reducedFormOutcome D Y true ω)) =
        φ ∘ fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω) := by
      ext ω <;> cases h0 : D false ω <;> cases h1 : D true ω <;>
        simp [φ, Y, reducedFormOutcome, h0, h1]
    exact heq ▸ hind.comp measurable_id hφ
  simpa [Y] using waldRatio_eq_localAvgTreatmentEffect hZ hZ1 hZ0 hD0 hD1 hY0 hY1
    (fun _ ↦ Filter.EventuallyEq.rfl) hind' hmono hrel

end LateIdentification

/-! ### Defiance sign-reversal phenomenon and non-vacuity witnesses -/

section DefianceSignReversal

/-- Uniform product probability measure on `Bool × Fin 3` with mass `1 / 6` per atom. -/
noncomputable def defianceSignReversalMeasure : Measure (Bool × Fin 3) :=
  (uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set (Fin 3)))

/-- Definitional equation for `defianceSignReversalMeasure`. -/
theorem defianceSignReversalMeasure_def :
    defianceSignReversalMeasure =
      (uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set (Fin 3))) := rfl

/-- `defianceSignReversalMeasure` is a probability measure on `Bool × Fin 3`. -/
scoped instance instIsProbabilityMeasureDefianceSignReversalMeasure :
    IsProbabilityMeasure defianceSignReversalMeasure := by
  rw [defianceSignReversalMeasure_def]; infer_instance

/-- Potential binary treatments on `Bool × Fin 3` with compliers at `{0, 1}` and a defier at `2`. -/
def defiancePotentialTreatment (z : Bool) (ω : Bool × Fin 3) : Bool :=
  match ω.2 with | 0 => z | 1 => z | 2 => !z

/-- Definitional equation for `defiancePotentialTreatment`. -/
theorem defiancePotentialTreatment_def (z : Bool) (ω : Bool × Fin 3) :
    defiancePotentialTreatment z ω = match ω.2 with | 0 => z | 1 => z | 2 => !z := rfl

/-- Pointwise evaluation of `defiancePotentialTreatment` at `(b, i)`. -/
@[simp, grind =]
theorem defiancePotentialTreatment_apply (z : Bool) (b : Bool) (i : Fin 3) :
    defiancePotentialTreatment z (b, i) = if i = 2 then !z else z := by
  fin_cases i <;> rfl

/-- Potential outcomes on `Bool × Fin 3`: `Y_0 = 0`, `Y_1 = 1` on `{0, 1}`, and `Y_1 = 4` on `2`. -/
def defiancePotentialOutcome (d : Bool) (ω : Bool × Fin 3) : ℝ :=
  if d then (if ω.2 = 2 then 4 else 1) else 0

/-- Definitional equation for `defiancePotentialOutcome`. -/
theorem defiancePotentialOutcome_def (d : Bool) (ω : Bool × Fin 3) :
    defiancePotentialOutcome d ω = if d then (if ω.2 = 2 then 4 else 1) else 0 := rfl

/-- Pointwise evaluation of `defiancePotentialOutcome` at `(b, i)`. -/
@[simp, grind =]
theorem defiancePotentialOutcome_apply (d : Bool) (b : Bool) (i : Fin 3) :
    defiancePotentialOutcome d (b, i) = if d then (if i = 2 then 4 else 1) else 0 := rfl

/-- Each singleton atom `(b, i) : Bool × Fin 3` has probability `1 / 6`. -/
theorem defianceSignReversalMeasure_singleton (b : Bool) (i : Fin 3) :
    defianceSignReversalMeasure {(b, i)} = 1 / 6 := by
  have heq : ({(b, i)} : Set (Bool × Fin 3)) = ({b} : Set Bool) ×ˢ ({i} : Set (Fin 3)) := by
    ext ⟨b', i'⟩; simp [Prod.ext_iff]
  rw [heq, defianceSignReversalMeasure_def, Measure.prod_prod, uniformOn_univ, uniformOn_univ]
  simp [← ENNReal.mul_inv]
  norm_num

private lemma defianceSignReversalMeasure_fst_eq (b : Bool) :
    defianceSignReversalMeasure {ω : Bool × Fin 3 | ω.1 = b} = 1 / 2 := by
  have heq : {ω : Bool × Fin 3 | ω.1 = b} = ({b} : Set Bool) ×ˢ (Set.univ : Set (Fin 3)) := by
    ext ⟨b', i'⟩; simp
  rw [heq, defianceSignReversalMeasure_def, Measure.prod_prod, measure_univ, mul_one,
    uniformOn_univ]
  simp

/-- `{ω | ω.1 = true}` has probability `1 / 2` under `defianceSignReversalMeasure`. -/
theorem defianceSignReversalMeasure_fst_true :
    defianceSignReversalMeasure {ω : Bool × Fin 3 | ω.1 = true} = 1 / 2 :=
  defianceSignReversalMeasure_fst_eq true

/-- `{ω | ω.1 = false}` has probability `1 / 2` under `defianceSignReversalMeasure`. -/
theorem defianceSignReversalMeasure_fst_false :
    defianceSignReversalMeasure {ω : Bool × Fin 3 | ω.1 = false} = 1 / 2 :=
  defianceSignReversalMeasure_fst_eq false

/-- Under `defianceSignReversalMeasure`, `Prod.fst` is independent of `(D_0, D_1, Y_0, Y_1)`. -/
theorem indepFun_fst_defianceSignReversal :
    IndepFun Prod.fst
      (fun ω : Bool × Fin 3 ↦
        (defiancePotentialTreatment false ω, defiancePotentialTreatment true ω,
          defiancePotentialOutcome false ω, defiancePotentialOutcome true ω))
      defianceSignReversalMeasure := by
  let g : Fin 3 → Bool × Bool × ℝ × ℝ := fun i ↦
    (if i = 2 then true else false, if i = 2 then false else true, 0, if i = 2 then 4 else 1)
  have hg : (fun ω : Bool × Fin 3 ↦
        (defiancePotentialTreatment false ω, defiancePotentialTreatment true ω,
          defiancePotentialOutcome false ω, defiancePotentialOutcome true ω)) =
      fun ω : Bool × Fin 3 ↦ g ω.2 := by
    ext ⟨b, i⟩ <;> fin_cases i <;> simp [g]
  rw [hg, defianceSignReversalMeasure_def]
  exact indepFun_prod measurable_id (measurable_of_finite g)

/-- Every unit in `Bool × Fin 3` has individual treatment effect at least `1`. -/
theorem one_le_defiancePotentialOutcome_sub (ω : Bool × Fin 3) :
    1 ≤ defiancePotentialOutcome true ω - defiancePotentialOutcome false ω := by
  rcases ω with ⟨b, i⟩; fin_cases i <;> simp

/-- `defiancePotentialTreatment` violates `IsMonotoneInstrument` on `Bool × Fin 3`. -/
theorem not_isMonotoneInstrument_defiancePotentialTreatment :
    ¬ IsMonotoneInstrument defiancePotentialTreatment defianceSignReversalMeasure := by
  rw [isMonotoneInstrument_iff_measure_defierSet_eq_zero]
  have hmem : {(false, (2 : Fin 3))} ⊆ defierSet defiancePotentialTreatment := by
    intro ω hω; rcases Set.mem_singleton_iff.mp hω with rfl; simp
  intro h0
  have h1 := measure_mono_null hmem h0
  rw [defianceSignReversalMeasure_singleton] at h1
  norm_num at h1

private lemma setAverage_defianceSignReversal_fst (b : Bool) (f : Bool × Fin 3 → ℝ) :
    (⨍ ω in {ω : Bool × Fin 3 | ω.1 = b}, f ω ∂defianceSignReversalMeasure) =
      (f (b, 0) + f (b, 1) + f (b, 2)) / 3 := by
  have hm : MeasurableSet {ω : Bool × Fin 3 | ω.1 = b} :=
    measurable_fst (MeasurableSingletonClass.measurableSet_singleton b)
  rw [setAverage_eq, measureReal_def, defianceSignReversalMeasure_fst_eq b, ← integral_indicator hm,
    integral_fintype Integrable.of_finite]
  have hreal : ∀ b' : Bool, ∀ i : Fin 3, defianceSignReversalMeasure.real {(b', i)} = 1 / 6 := by
    intro b' i; rw [measureReal_def, defianceSignReversalMeasure_singleton]; norm_num
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> · simp [Fin.sum_univ_three, hreal]; ring

/-- The observable first-stage contrast of the defiance witness equals `1 / 3`. -/
theorem firstStage_defianceSignReversal_eq :
    (⨍ ω in {ω : Bool × Fin 3 | ω.1 = true},
        {ω' : Bool × Fin 3 | defiancePotentialTreatment ω'.1 ω' = true}.indicator
          (fun _ ↦ (1 : ℝ)) ω ∂defianceSignReversalMeasure) -
      (⨍ ω in {ω : Bool × Fin 3 | ω.1 = false},
        {ω' : Bool × Fin 3 | defiancePotentialTreatment ω'.1 ω' = true}.indicator
          (fun _ ↦ (1 : ℝ)) ω ∂defianceSignReversalMeasure) = 1 / 3 := by
  rw [setAverage_defianceSignReversal_fst, setAverage_defianceSignReversal_fst]; simp; norm_num

/-- The observable first-stage contrast of the defiance witness is strictly positive. -/
theorem firstStage_defianceSignReversal_pos :
    0 < (⨍ ω in {ω : Bool × Fin 3 | ω.1 = true},
        {ω' : Bool × Fin 3 | defiancePotentialTreatment ω'.1 ω' = true}.indicator
          (fun _ ↦ (1 : ℝ)) ω ∂defianceSignReversalMeasure) -
      (⨍ ω in {ω : Bool × Fin 3 | ω.1 = false},
        {ω' : Bool × Fin 3 | defiancePotentialTreatment ω'.1 ω' = true}.indicator
          (fun _ ↦ (1 : ℝ)) ω ∂defianceSignReversalMeasure) := by
  rw [firstStage_defianceSignReversal_eq]; norm_num

/-- On `(Bool × Fin 3, defianceSignReversalMeasure)`, the observable Wald ratio equals `-2`. -/
theorem waldRatio_defianceSignReversal_eq_neg_two :
    waldRatio Prod.fst (fun ω ↦ defiancePotentialTreatment ω.1 ω)
      (fun ω ↦ if defiancePotentialTreatment ω.1 ω then
        defiancePotentialOutcome true ω else defiancePotentialOutcome false ω)
      defianceSignReversalMeasure = -2 := by
  rw [waldRatio_def, setAverage_defianceSignReversal_fst, setAverage_defianceSignReversal_fst,
    setAverage_defianceSignReversal_fst, setAverage_defianceSignReversal_fst]; simp; norm_num

/-- Despite `1 ≤ Y_1 - Y_0` everywhere and positive first stage, the Wald ratio is negative. -/
theorem waldRatio_defianceSignReversal_lt_zero :
    waldRatio Prod.fst (fun ω ↦ defiancePotentialTreatment ω.1 ω)
      (fun ω ↦ if defiancePotentialTreatment ω.1 ω then
        defiancePotentialOutcome true ω else defiancePotentialOutcome false ω)
      defianceSignReversalMeasure < 0 := by
  rw [waldRatio_defianceSignReversal_eq_neg_two]; norm_num

/-- **Defiance sign-reversal phenomenon**: on `Bool × Fin 3`, there exist `μ`, balanced `Z`,
`D`, and bounded `Y₀, Y₁` independent of `Z` with `1 ≤ Y₁ - Y₀` and positive first stage, yet
`¬ IsMonotoneInstrument D μ` and negative Wald ratio. -/
theorem exists_waldRatio_lt_zero_of_not_isMonotoneInstrument :
    ∃ (μ : Measure (Bool × Fin 3)) (_ : IsProbabilityMeasure μ)
      (Z : Bool × Fin 3 → Bool) (D : Bool → Bool × Fin 3 → Bool)
      (Y₀ Y₁ : Bool × Fin 3 → ℝ),
      Measurable Z ∧ μ {ω | Z ω = true} = 1 / 2 ∧ μ {ω | Z ω = false} = 1 / 2 ∧
      Measurable (D false) ∧ Measurable (D true) ∧ Measurable Y₀ ∧ Measurable Y₁ ∧
      (∃ M : ℝ, ∀ ω, |Y₀ ω| ≤ M ∧ |Y₁ ω| ≤ M) ∧
      IndepFun Z (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) μ ∧
      (∀ ω, 1 ≤ Y₁ ω - Y₀ ω) ∧
      0 < (⨍ ω in {ω | Z ω = true}, {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) -
        (⨍ ω in {ω | Z ω = false}, {ω' | D (Z ω') ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) ∧
      ¬ IsMonotoneInstrument D μ ∧
      waldRatio Z (fun ω ↦ D (Z ω) ω)
        (fun ω ↦ if D (Z ω) ω then Y₁ ω else Y₀ ω) μ < 0 := by
  refine ⟨defianceSignReversalMeasure, inferInstance, Prod.fst, defiancePotentialTreatment,
    defiancePotentialOutcome false, defiancePotentialOutcome true, measurable_fst,
    defianceSignReversalMeasure_fst_true, defianceSignReversalMeasure_fst_false,
    measurable_of_finite _, measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    ⟨4, ?_⟩, indepFun_fst_defianceSignReversal, one_le_defiancePotentialOutcome_sub,
    firstStage_defianceSignReversal_pos, not_isMonotoneInstrument_defiancePotentialTreatment,
    waldRatio_defianceSignReversal_lt_zero⟩
  rintro ⟨b, i⟩; fin_cases i <;> simp

/-- Pure compliance `z ↦ z` on `Bool × Fin 3` satisfies `IsMonotoneInstrument` under any `μ`. -/
theorem isMonotoneInstrument_id_fst (μ : Measure (Bool × Fin 3)) :
    IsMonotoneInstrument (fun z _ ↦ z) μ :=
  Filter.Eventually.of_forall fun _ ↦ Bool.false_le _

/-- Positive witness for `IsMonotoneInstrument` on `Bool × Fin 3` with positive complier mass. -/
theorem exists_isMonotoneInstrument :
    ∃ D : Bool → Bool × Fin 3 → Bool,
      IsMonotoneInstrument D defianceSignReversalMeasure ∧
        0 < defianceSignReversalMeasure.real (complierSet D) := by
  refine ⟨fun z _ ↦ z, isMonotoneInstrument_id_fst defianceSignReversalMeasure, ?_⟩
  have hcomp : complierSet (fun z (_ : Bool × Fin 3) ↦ z) = Set.univ := by ext ω; simp
  rw [hcomp, probReal_univ]
  exact one_pos

/-- Negative witness for `IsMonotoneInstrument` on `Bool × Fin 3`. -/
theorem exists_not_isMonotoneInstrument :
    ∃ D : Bool → Bool × Fin 3 → Bool,
      ¬ IsMonotoneInstrument D defianceSignReversalMeasure :=
  ⟨defiancePotentialTreatment, not_isMonotoneInstrument_defiancePotentialTreatment⟩

end DefianceSignReversal

/-! ### Manski's assumption-free nonparametric bounds for bounded outcomes -/

section ManskiBounds

/-- **Manski's nonparametric worst-case lower bound** for outcomes bounded in `[a, b]`. -/
noncomputable def manskiLowerBound {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Bool) (Yobs : Ω → ℝ) (a b : ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, ({ω' | A ω' = true}.indicator Yobs ω + {ω' | A ω' = false}.indicator (fun _ ↦ a) ω -
    {ω' | A ω' = true}.indicator (fun _ ↦ b) ω - {ω' | A ω' = false}.indicator Yobs ω) ∂μ

/-- Definitional equation for `manskiLowerBound`. -/
theorem manskiLowerBound_def {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Bool) (Yobs : Ω → ℝ) (a b : ℝ) (μ : Measure Ω) :
    manskiLowerBound A Yobs a b μ =
      ∫ ω, ({ω' | A ω' = true}.indicator Yobs ω + {ω' | A ω' = false}.indicator (fun _ ↦ a) ω -
        {ω' | A ω' = true}.indicator (fun _ ↦ b) ω - {ω' | A ω' = false}.indicator Yobs ω) ∂μ := rfl

/-- **Manski's nonparametric worst-case upper bound** for outcomes bounded in `[a, b]`. -/
noncomputable def manskiUpperBound {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Bool) (Yobs : Ω → ℝ) (a b : ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, ({ω' | A ω' = true}.indicator Yobs ω + {ω' | A ω' = false}.indicator (fun _ ↦ b) ω -
    {ω' | A ω' = true}.indicator (fun _ ↦ a) ω - {ω' | A ω' = false}.indicator Yobs ω) ∂μ

/-- Definitional equation for `manskiUpperBound`. -/
theorem manskiUpperBound_def {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Bool) (Yobs : Ω → ℝ) (a b : ℝ) (μ : Measure Ω) :
    manskiUpperBound A Yobs a b μ =
      ∫ ω, ({ω' | A ω' = true}.indicator Yobs ω + {ω' | A ω' = false}.indicator (fun _ ↦ b) ω -
        {ω' | A ω' = true}.indicator (fun _ ↦ a) ω - {ω' | A ω' = false}.indicator Yobs ω) ∂μ := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_manskiIntegrand [IsFiniteMeasure μ] {A : Ω → Bool} {Yobs : Ω → ℝ}
    (hA : Measurable A) (hYobs : Integrable Yobs μ) (c₁ c₂ : ℝ) :
    Integrable (fun ω ↦ {ω' | A ω' = true}.indicator Yobs ω +
      {ω' | A ω' = false}.indicator (fun _ ↦ c₁) ω -
      {ω' | A ω' = true}.indicator (fun _ ↦ c₂) ω -
      {ω' | A ω' = false}.indicator Yobs ω) μ := by
  have hAt : MeasurableSet {ω | A ω = true} :=
    hA (MeasurableSingletonClass.measurableSet_singleton true)
  have hAf : MeasurableSet {ω | A ω = false} :=
    hA (MeasurableSingletonClass.measurableSet_singleton false)
  exact (((hYobs.indicator hAt).add ((integrable_const c₁).indicator hAf)).sub
    ((integrable_const c₂).indicator hAt)).sub (hYobs.indicator hAf)

/-- **Manski lower bound inequality** for `μ`-almost-everywhere `[a, b]`-bounded potential outcomes
`Y₀, Y₁ ∈ L^1(μ)` on a finite measure space. -/
theorem manskiLowerBound_le_integral_sub [IsFiniteMeasure μ] {A : Ω → Bool} {Y₀ Y₁ : Ω → ℝ}
    {a b : ℝ} (hA : Measurable A) (hY0 : Integrable Y₀ μ) (hY1 : Integrable Y₁ μ)
    (h0 : ∀ᵐ ω ∂μ, a ≤ Y₀ ω ∧ Y₀ ω ≤ b) (h1 : ∀ᵐ ω ∂μ, a ≤ Y₁ ω ∧ Y₁ ω ≤ b) :
    manskiLowerBound A (fun ω ↦ if A ω then Y₁ ω else Y₀ ω) a b μ ≤
      ∫ ω, (Y₁ ω - Y₀ ω) ∂μ := by
  rw [manskiLowerBound_def]
  have hYobs : Integrable (fun ω ↦ if A ω then Y₁ ω else Y₀ ω) μ :=
    integrable_ite_bool hA hY0 hY1
  refine integral_mono_ae (integrable_manskiIntegrand hA hYobs a b) (hY1.sub hY0) ?_
  filter_upwards [h0, h1] with ω h0ω h1ω
  cases h : A ω <;> simp [h] <;> linarith

/-- **Manski upper bound inequality** for `μ`-almost-everywhere `[a, b]`-bounded potential outcomes
`Y₀, Y₁ ∈ L^1(μ)` on a finite measure space. -/
theorem integral_sub_le_manskiUpperBound [IsFiniteMeasure μ] {A : Ω → Bool} {Y₀ Y₁ : Ω → ℝ}
    {a b : ℝ} (hA : Measurable A) (hY0 : Integrable Y₀ μ) (hY1 : Integrable Y₁ μ)
    (h0 : ∀ᵐ ω ∂μ, a ≤ Y₀ ω ∧ Y₀ ω ≤ b) (h1 : ∀ᵐ ω ∂μ, a ≤ Y₁ ω ∧ Y₁ ω ≤ b) :
    ∫ ω, (Y₁ ω - Y₀ ω) ∂μ ≤
      manskiUpperBound A (fun ω ↦ if A ω then Y₁ ω else Y₀ ω) a b μ := by
  rw [manskiUpperBound_def]
  have hYobs : Integrable (fun ω ↦ if A ω then Y₁ ω else Y₀ ω) μ :=
    integrable_ite_bool hA hY0 hY1
  refine integral_mono_ae (hY1.sub hY0) (integrable_manskiIntegrand hA hYobs b a) ?_
  filter_upwards [h0, h1] with ω h0ω h1ω
  cases h : A ω <;> simp [h] <;> linarith

/-- **Exact width of the Manski identification interval** on a probability space:
`manskiUpperBound A Yobs a b μ - manskiLowerBound A Yobs a b μ = b - a`. -/
theorem manskiUpperBound_sub_manskiLowerBound [IsProbabilityMeasure μ] {A : Ω → Bool}
    {Yobs : Ω → ℝ} (hA : Measurable A) (hYobs : Integrable Yobs μ) (a b : ℝ) :
    manskiUpperBound A Yobs a b μ - manskiLowerBound A Yobs a b μ = b - a := by
  rw [manskiUpperBound_def, manskiLowerBound_def,
    ← integral_sub (integrable_manskiIntegrand hA hYobs b a)
      (integrable_manskiIntegrand hA hYobs a b)]
  have hpt : (fun ω ↦ ({ω' | A ω' = true}.indicator Yobs ω +
        {ω' | A ω' = false}.indicator (fun _ ↦ b) ω -
        {ω' | A ω' = true}.indicator (fun _ ↦ a) ω -
        {ω' | A ω' = false}.indicator Yobs ω) -
      ({ω' | A ω' = true}.indicator Yobs ω +
        {ω' | A ω' = false}.indicator (fun _ ↦ a) ω -
        {ω' | A ω' = true}.indicator (fun _ ↦ b) ω -
        {ω' | A ω' = false}.indicator Yobs ω)) = fun _ ↦ b - a := by
    ext ω; cases h : A ω <;> simp [h]
  rw [hpt, integral_const, probReal_univ, one_smul]

/-- Specialization of `manskiUpperBound_sub_manskiLowerBound` to realized potential outcomes
`ω ↦ if A ω then Y₁ ω else Y₀ ω` for `Y₀, Y₁ ∈ L^1(μ)`. -/
theorem manskiUpperBound_ite_sub_manskiLowerBound_ite [IsProbabilityMeasure μ] {A : Ω → Bool}
    {Y₀ Y₁ : Ω → ℝ} (hA : Measurable A) (hY0 : Integrable Y₀ μ) (hY1 : Integrable Y₁ μ)
    (a b : ℝ) :
    manskiUpperBound A (fun ω ↦ if A ω then Y₁ ω else Y₀ ω) a b μ -
      manskiLowerBound A (fun ω ↦ if A ω then Y₁ ω else Y₀ ω) a b μ = b - a :=
  manskiUpperBound_sub_manskiLowerBound hA (integrable_ite_bool hA hY0 hY1) a b

end ManskiBounds

end ProbabilityTheory
