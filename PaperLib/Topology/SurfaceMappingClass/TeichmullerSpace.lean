module

public import PaperLib.Analysis.Complex.Fuchsian.LengthSpectrum
public import PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCuffs
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import PaperLib.NumberTheory.ArithmeticHyperbolic.QuaternionTrace
import PaperLib.Topology.SurfaceMappingClass.EquivariantNonLinking
import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon
import PaperLib.Topology.SurfaceMappingClass.HyperbolicPants
import Mathlib.Analysis.SpecialFunctions.Arcosh
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

/-!
# Fuchsian Surface Representations and Teichmüller Space

This module develops even `PSL(2, ℝ)` trace invariants, geodesic axis intersection angles, marked
cocompact Fuchsian surface representations, and the Teichmüller space `Fuchsian.TeichmullerSpace`
for closed orientable hyperbolic surfaces of genus `g ≥ 2`.

## Main declarations

* **Even `PSL(2, ℝ)` trace and commutator invariants (`namespace Fuchsian`)**:
  `pslTraceSq`, `pslAbsTrace`, `pslCommutator`, `pslCommutatorTrace`, and
  `two_mul_pslCommutatorTrace_eq`.
* **Geodesic axis intersection angles and trace formulas (`namespace Fuchsian`)**:
  `AxesIntersect`, `geodesicAxisAngle`, `geodesicAxisIntersectionAngle`,
  `geodesicAxisUnorientedAngle`, `sin_sq_geodesicAxisAngle_eq_commutator_trace`, and
  `cos_geodesicAxisAngle_eq_traceSq_diff`.
* **Marked Fuchsian surface representations and Teichmüller space**:
  `IsFuchsianSurfaceRep`, `basepointRep`, `isFuchsianSurfaceRep_basepoint`,
  `not_isFuchsianSurfaceRep_pslConjJ_basepoint`, `TeichmullerSpace`, and its quotient topology.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix Matrix.ProjectiveSpecialLinearGroup MulAction OnePoint Real Set Subgroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real commutatorElement

namespace Fuchsian

open Matrix.SpecialLinearGroup (dilation rotation)

/-! ### 1. Even `PSL(2, ℝ)` Trace and Commutator Invariants -/

section TraceInvariants

private lemma sl_trace_sq_eq_of_mk_eq {A B : SL(2, ℝ)} (h : (A : PSL(2, ℝ)) = (B : PSL(2, ℝ))) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
      Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp h with rfl | rfl <;>
    simp [Matrix.trace_neg]

/-- The squared trace `tr(A)^2` of an element `g = ±A ∈ PSL(2, ℝ)`. -/
def pslTraceSq (g : PSL(2, ℝ)) : ℝ :=
  Quotient.liftOn g (fun A : SL(2, ℝ) ↦ Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2)
    fun _ _ h ↦ sl_trace_sq_eq_of_mk_eq (Quotient.sound h)

/-- Evaluation of `pslTraceSq` on an `SL(2, ℝ)` representative. -/
@[simp, grind =]
theorem pslTraceSq_mk (A : SL(2, ℝ)) :
    pslTraceSq (A : PSL(2, ℝ)) = Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by rfl

/-- `pslTraceSq g` is nonnegative. -/
theorem pslTraceSq_nonneg (g : PSL(2, ℝ)) : 0 ≤ pslTraceSq g := by
  induction g using QuotientGroup.induction_on with | _ A =>
  rw [pslTraceSq_mk]; exact sq_nonneg _

/-- `pslTraceSq (1 : PSL(2, ℝ)) = 4`. -/
@[simp, grind =]
theorem pslTraceSq_one : pslTraceSq (1 : PSL(2, ℝ)) = 4 := by
  rw [← QuotientGroup.mk_one, pslTraceSq_mk]; norm_num

/-- `pslTraceSq` is invariant under inversion. -/
@[simp, grind =]
theorem pslTraceSq_inv (g : PSL(2, ℝ)) : pslTraceSq g⁻¹ = pslTraceSq g := by
  induction g using QuotientGroup.induction_on with | _ A =>
  rw [← QuotientGroup.mk_inv, pslTraceSq_mk, pslTraceSq_mk, Matrix.SpecialLinearGroup.trace_inv]

/-- `pslTraceSq` is invariant under conjugation in `PSL(2, ℝ)`. -/
@[simp, grind =]
theorem pslTraceSq_conj (h g : PSL(2, ℝ)) : pslTraceSq (h * g * h⁻¹) = pslTraceSq g := by
  induction h using QuotientGroup.induction_on with | _ H =>
  induction g using QuotientGroup.induction_on with | _ A =>
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, pslTraceSq_mk,
    pslTraceSq_mk, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- `pslTraceSq (g₁ * g₂) = pslTraceSq (g₂ * g₁)`. -/
theorem pslTraceSq_mul_comm (g₁ g₂ : PSL(2, ℝ)) :
    pslTraceSq (g₁ * g₂) = pslTraceSq (g₂ * g₁) := by
  simpa [mul_assoc] using pslTraceSq_conj g₁ (g₂ * g₁)

/-- `g : PSL(2, ℝ)` is hyperbolic iff `4 < pslTraceSq g`. -/
theorem four_lt_pslTraceSq_iff_isHyperbolic (g : PSL(2, ℝ)) :
    4 < pslTraceSq g ↔ TauCeti.UpperHalfPlane.IsHyperbolic g := by
  rw [TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic]
  induction g using QuotientGroup.induction_on with | _ A =>
  rw [pslTraceSq_mk, isHyperbolic_mk_iff_two_lt_abs_trace, ← sq_abs]
  refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith⟩
  nlinarith [sq_nonneg (|Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| - 2),
    abs_nonneg (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ))]

/-- Continuity of `pslTraceSq : PSL(2, ℝ) → ℝ`. -/
theorem continuous_pslTraceSq : Continuous pslTraceSq := by
  refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
  have hentry : ∀ a b : Fin 2,
      Continuous (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) a b) := fun a b ↦
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtypeVal)
  have htr : Continuous (fun A : SL(2, ℝ) ↦ Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have heq : (fun A : SL(2, ℝ) ↦ Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun A : SL(2, ℝ) ↦
          (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
      funext fun A ↦ Matrix.trace_fin_two _
    rw [heq]
    exact (hentry 0 0).add (hentry 1 1)
  change Continuous (fun A : SL(2, ℝ) ↦ pslTraceSq (A : PSL(2, ℝ)))
  rw [show (fun A : SL(2, ℝ) ↦ pslTraceSq (A : PSL(2, ℝ))) =
      fun A : SL(2, ℝ) ↦ Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 from
    funext pslTraceSq_mk]
  exact htr.pow 2

/-- The absolute trace `|tr A|` of an element `g = ±A ∈ PSL(2, ℝ)`. -/
def pslAbsTrace (g : PSL(2, ℝ)) : ℝ := Real.sqrt (pslTraceSq g)

/-- Definitional unfolding of `pslAbsTrace`. -/
theorem pslAbsTrace_def (g : PSL(2, ℝ)) : pslAbsTrace g = Real.sqrt (pslTraceSq g) := by rfl

/-- Evaluation of `pslAbsTrace` on an `SL(2, ℝ)` representative. -/
@[simp, grind =]
theorem pslAbsTrace_mk (A : SL(2, ℝ)) :
    pslAbsTrace (A : PSL(2, ℝ)) = |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| := by
  rw [pslAbsTrace_def, pslTraceSq_mk, Real.sqrt_sq_eq_abs]

/-- `pslAbsTrace g ^ 2 = pslTraceSq g`. -/
@[simp, grind =]
theorem pslAbsTrace_sq (g : PSL(2, ℝ)) : pslAbsTrace g ^ 2 = pslTraceSq g := by
  rw [pslAbsTrace_def, Real.sq_sqrt (pslTraceSq_nonneg g)]

/-- `pslAbsTrace g` is nonnegative. -/
theorem pslAbsTrace_nonneg (g : PSL(2, ℝ)) : 0 ≤ pslAbsTrace g := by
  rw [pslAbsTrace_def]; exact Real.sqrt_nonneg _

/-- `pslAbsTrace (1 : PSL(2, ℝ)) = 2`. -/
@[simp, grind =]
theorem pslAbsTrace_one : pslAbsTrace (1 : PSL(2, ℝ)) = 2 := by
  rw [← QuotientGroup.mk_one, pslAbsTrace_mk]; norm_num

/-- `pslAbsTrace` is invariant under inversion. -/
@[simp, grind =]
theorem pslAbsTrace_inv (g : PSL(2, ℝ)) : pslAbsTrace g⁻¹ = pslAbsTrace g := by
  rw [pslAbsTrace_def, pslTraceSq_inv, ← pslAbsTrace_def]

/-- `pslAbsTrace` is invariant under conjugation. -/
@[simp, grind =]
theorem pslAbsTrace_conj (h g : PSL(2, ℝ)) : pslAbsTrace (h * g * h⁻¹) = pslAbsTrace g := by
  rw [pslAbsTrace_def, pslTraceSq_conj, ← pslAbsTrace_def]

/-- `g : PSL(2, ℝ)` is hyperbolic iff `2 < pslAbsTrace g`. -/
theorem two_lt_pslAbsTrace_iff_isHyperbolic (g : PSL(2, ℝ)) :
    2 < pslAbsTrace g ↔ TauCeti.UpperHalfPlane.IsHyperbolic g := by
  rw [← four_lt_pslTraceSq_iff_isHyperbolic, ← pslAbsTrace_sq]
  have hnn := pslAbsTrace_nonneg g
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Continuity of `pslAbsTrace : PSL(2, ℝ) → ℝ`. -/
theorem continuous_pslAbsTrace : Continuous pslAbsTrace := by
  rw [show pslAbsTrace = fun g ↦ Real.sqrt (pslTraceSq g) from funext pslAbsTrace_def]
  exact continuous_pslTraceSq.sqrt

/-- For hyperbolic `g : PSL(2, ℝ)`, `ProjectiveSpecialLinearGroup.translationLength g` equals
`TauCeti.UpperHalfPlane.translationLength hg`. -/
theorem pslTranslationLength_eq_translationLength {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) :
    Matrix.ProjectiveSpecialLinearGroup.translationLength g =
      TauCeti.UpperHalfPlane.translationLength hg := by
  conv_lhs => rw [eq_conj_dilation_translationLength hg]
  rw [translationLength_conj_dilation, abs_of_pos (translationLength_pos hg)]

/-- For hyperbolic `g : PSL(2, ℝ)`,
`pslAbsTrace g = 2 * Real.cosh (translationLength hg / 2)`. -/
theorem pslAbsTrace_eq_two_mul_cosh_half_translationLength {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) :
    pslAbsTrace g = 2 * Real.cosh (TauCeti.UpperHalfPlane.translationLength hg / 2) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g
  calc pslAbsTrace g = pslAbsTrace (A : PSL(2, ℝ)) := congrArg pslAbsTrace hA.symm
    _ = |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| := pslAbsTrace_mk A
    _ = 2 * Real.cosh (Matrix.ProjectiveSpecialLinearGroup.translationLength g / 2) :=
      TauCeti.UpperHalfPlane.abs_trace_eq_two_mul_cosh_half_translationLength hg hA
    _ = 2 * Real.cosh (TauCeti.UpperHalfPlane.translationLength hg / 2) := by
      rw [pslTranslationLength_eq_translationLength hg]

/-- `pslTraceSq g = 4 * Real.cosh (translationLength hg / 2) ^ 2` for hyperbolic `g`. -/
theorem pslTraceSq_eq_four_mul_cosh_sq_half_translationLength {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) :
    pslTraceSq g = 4 * Real.cosh (TauCeti.UpperHalfPlane.translationLength hg / 2) ^ 2 := by
  rw [← pslAbsTrace_sq, pslAbsTrace_eq_two_mul_cosh_half_translationLength hg]; ring

/-- `pslTraceSq g - 4 = 4 * Real.sinh (translationLength hg / 2) ^ 2` for hyperbolic `g`. -/
theorem pslTraceSq_sub_four_eq_four_mul_sinh_sq_half_translationLength {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) :
    pslTraceSq g - 4 = 4 * Real.sinh (TauCeti.UpperHalfPlane.translationLength hg / 2) ^ 2 := by
  rw [pslTraceSq_eq_four_mul_cosh_sq_half_translationLength hg]
  linear_combination 4 * Real.cosh_sq_sub_sinh_sq (TauCeti.UpperHalfPlane.translationLength hg / 2)

private lemma sl_commutator_eq_of_mk_eq {A₁ B₁ A₂ B₂ : SL(2, ℝ)}
    (h₁ : (A₁ : PSL(2, ℝ)) = (B₁ : PSL(2, ℝ))) (h₂ : (A₂ : PSL(2, ℝ)) = (B₂ : PSL(2, ℝ))) :
    ⁅A₁, A₂⁆ = ⁅B₁, B₂⁆ := by
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp h₁ with rfl | rfl <;>
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp h₂ with rfl | rfl <;>
    simp [commutatorElement_def]

/-- The well-defined commutator lift `[g₁, g₂] ∈ SL(2, ℝ)` of `g₁, g₂ ∈ PSL(2, ℝ)`. -/
def pslCommutator (g₁ g₂ : PSL(2, ℝ)) : SL(2, ℝ) :=
  Quotient.liftOn₂ g₁ g₂ (fun A₁ A₂ : SL(2, ℝ) ↦ ⁅A₁, A₂⁆)
    fun _ _ _ _ h₁ h₂ ↦ sl_commutator_eq_of_mk_eq (Quotient.sound h₁) (Quotient.sound h₂)

/-- Evaluation of `pslCommutator` on `SL(2, ℝ)` lifts. -/
@[simp, grind =]
theorem pslCommutator_mk (A₁ A₂ : SL(2, ℝ)) :
    pslCommutator (A₁ : PSL(2, ℝ)) (A₂ : PSL(2, ℝ)) = ⁅A₁, A₂⁆ := by rfl

/-- `pslCommutator g₁ g₂` projects to `⁅g₁, g₂⁆` in `PSL(2, ℝ)`. -/
@[simp, grind =]
theorem coe_pslCommutator (g₁ g₂ : PSL(2, ℝ)) : (pslCommutator g₁ g₂ : PSL(2, ℝ)) = ⁅g₁, g₂⁆ := by
  induction g₁ using QuotientGroup.induction_on with | _ A₁ =>
  induction g₂ using QuotientGroup.induction_on with | _ A₂ =>
  rw [pslCommutator_mk]; simp [commutatorElement_def]

/-- The commutator trace `tr([g₁, g₂])` of `g₁, g₂ ∈ PSL(2, ℝ)`. -/
def pslCommutatorTrace (g₁ g₂ : PSL(2, ℝ)) : ℝ :=
  Matrix.trace (pslCommutator g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `pslCommutatorTrace`. -/
theorem pslCommutatorTrace_def (g₁ g₂ : PSL(2, ℝ)) :
    pslCommutatorTrace g₁ g₂ = Matrix.trace (pslCommutator g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- Evaluation of `pslCommutatorTrace` on `SL(2, ℝ)` lifts. -/
@[simp, grind =]
theorem pslCommutatorTrace_mk (A₁ A₂ : SL(2, ℝ)) :
    pslCommutatorTrace (A₁ : PSL(2, ℝ)) (A₂ : PSL(2, ℝ)) =
      Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- `pslCommutatorTrace` is invariant under simultaneous conjugation in `PSL(2, ℝ)`. -/
@[simp, grind =]
theorem pslCommutatorTrace_conj (h g₁ g₂ : PSL(2, ℝ)) :
    pslCommutatorTrace (h * g₁ * h⁻¹) (h * g₂ * h⁻¹) = pslCommutatorTrace g₁ g₂ := by
  induction h using QuotientGroup.induction_on with | _ H =>
  induction g₁ using QuotientGroup.induction_on with | _ A₁ =>
  induction g₂ using QuotientGroup.induction_on with | _ A₂ =>
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, pslCommutatorTrace_mk, pslCommutatorTrace_mk,
    show ⁅H * A₁ * H⁻¹, H * A₂ * H⁻¹⁆ = H * ⁅A₁, A₂⁆ * H⁻¹ by
      simp only [commutatorElement_def]; group,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- `pslCommutatorTrace g₂ g₁ = pslCommutatorTrace g₁ g₂`. -/
theorem pslCommutatorTrace_swap (g₁ g₂ : PSL(2, ℝ)) :
    pslCommutatorTrace g₂ g₁ = pslCommutatorTrace g₁ g₂ := by
  induction g₁ using QuotientGroup.induction_on with | _ A₁ =>
  induction g₂ using QuotientGroup.induction_on with | _ A₂ =>
  rw [pslCommutatorTrace_mk, pslCommutatorTrace_mk,
    show ⁅A₂, A₁⁆ = ⁅A₁, A₂⁆⁻¹ by simp only [commutatorElement_def]; group,
    Matrix.SpecialLinearGroup.trace_inv]

/-- `pslCommutatorTrace g₁ g₂⁻¹ = pslCommutatorTrace g₁ g₂`. -/
theorem pslCommutatorTrace_inv_right (g₁ g₂ : PSL(2, ℝ)) :
    pslCommutatorTrace g₁ g₂⁻¹ = pslCommutatorTrace g₁ g₂ := by
  induction g₁ using QuotientGroup.induction_on with | _ A₁ =>
  induction g₂ using QuotientGroup.induction_on with | _ A₂ =>
  rw [← QuotientGroup.mk_inv, pslCommutatorTrace_mk, pslCommutatorTrace_mk,
    show ⁅A₁, A₂⁻¹⁆ = A₂⁻¹ * ⁅A₁, A₂⁆⁻¹ * A₂ by simp only [commutatorElement_def]; group,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.SpecialLinearGroup.trace_inv]

/-- `pslCommutatorTrace g₁⁻¹ g₂ = pslCommutatorTrace g₁ g₂`. -/
theorem pslCommutatorTrace_inv_left (g₁ g₂ : PSL(2, ℝ)) :
    pslCommutatorTrace g₁⁻¹ g₂ = pslCommutatorTrace g₁ g₂ := by
  rw [pslCommutatorTrace_swap, pslCommutatorTrace_inv_right, pslCommutatorTrace_swap]

/-- Fricke trace identity on `SL(2, ℝ)` lifts of `g₁, g₂ ∈ PSL(2, ℝ)`. -/
theorem pslCommutatorTrace_eq_of_lifts {g₁ g₂ : PSL(2, ℝ)} {A₁ A₂ : SL(2, ℝ)}
    (h₁ : (A₁ : PSL(2, ℝ)) = g₁) (h₂ : (A₂ : PSL(2, ℝ)) = g₂) :
    pslCommutatorTrace g₁ g₂ =
      Matrix.trace (A₁ : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 +
        Matrix.trace (A₂ : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 +
        Matrix.trace (↑(A₁ * A₂) : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 -
        Matrix.trace (A₁ : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.trace (A₂ : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.trace (↑(A₁ * A₂) : Matrix (Fin 2) (Fin 2) ℝ) - 2 := by
  subst h₁; subst h₂; rw [pslCommutatorTrace_mk]
  exact Matrix.SpecialLinearGroup.trace_commutator_eq A₁ A₂

/-- Purely projective Fricke commutator trace identity in `PSL(2, ℝ)`. -/
theorem two_mul_pslCommutatorTrace_eq (g₁ g₂ : PSL(2, ℝ)) :
    2 * pslCommutatorTrace g₁ g₂ = 2 * pslTraceSq g₁ + 2 * pslTraceSq g₂ +
      pslTraceSq (g₁ * g₂) + pslTraceSq (g₁ * g₂⁻¹) - pslTraceSq g₁ * pslTraceSq g₂ - 4 := by
  induction g₁ using QuotientGroup.induction_on with | _ A₁ =>
  induction g₂ using QuotientGroup.induction_on with | _ A₂ =>
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    pslCommutatorTrace_mk, pslTraceSq_mk, pslTraceSq_mk, pslTraceSq_mk, pslTraceSq_mk,
    Matrix.SpecialLinearGroup.trace_commutator_eq]
  linear_combination (Matrix.trace (↑(A₁ * A₂) : Matrix (Fin 2) (Fin 2) ℝ) -
    Matrix.trace (↑(A₁ * A₂⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) -
    Matrix.trace (A₁ : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.trace (A₂ : Matrix (Fin 2) (Fin 2) ℝ)) *
    Matrix.SpecialLinearGroup.trace_mul_add_trace_mul_inv A₁ A₂

/-- Continuity of `pslCommutatorTrace` on `PSL(2, ℝ) × PSL(2, ℝ)`. -/
theorem continuous_pslCommutatorTrace :
    Continuous (fun p : PSL(2, ℝ) × PSL(2, ℝ) ↦ pslCommutatorTrace p.1 p.2) := by
  have hrew : (fun p : PSL(2, ℝ) × PSL(2, ℝ) ↦ pslCommutatorTrace p.1 p.2) = fun p ↦
      pslTraceSq p.1 + pslTraceSq p.2 + (pslTraceSq (p.1 * p.2) + pslTraceSq (p.1 * p.2⁻¹) -
        pslTraceSq p.1 * pslTraceSq p.2) / 2 - 2 := by
    funext p; have h := two_mul_pslCommutatorTrace_eq p.1 p.2; linarith
  rw [hrew]
  exact ((continuous_pslTraceSq.comp continuous_fst |>.add
      (continuous_pslTraceSq.comp continuous_snd)).add
    (((continuous_pslTraceSq.comp (continuous_fst.mul continuous_snd)).add
        (continuous_pslTraceSq.comp (continuous_fst.mul continuous_snd.inv)) |>.sub
      ((continuous_pslTraceSq.comp continuous_fst).mul
        (continuous_pslTraceSq.comp continuous_snd))).div_const 2)).sub continuous_const

end TraceInvariants

/-! ### 2. Geodesic Axis Intersections, Angles, and Trace-Angle Formulas -/

section AxisAngles

/-- Two elements `g₁, g₂ ∈ PSL(2, ℝ)` have **uniquely intersecting hyperbolic axes** if both are
hyperbolic and their invariant geodesic axes are distinct and intersect in `ℍ`. -/
def AxesIntersect (g₁ g₂ : PSL(2, ℝ)) : Prop :=
  ∃ (hg₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁)
    (hg₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂),
    Set.range (geodesicLine (hyperbolicAxis hg₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis hg₂)) ∧
    (Set.range (geodesicLine (hyperbolicAxis hg₁)) ∩
      Set.range (geodesicLine (hyperbolicAxis hg₂))).Nonempty

/-- Definitional unfolding of `AxesIntersect`. -/
theorem axesIntersect_def (g₁ g₂ : PSL(2, ℝ)) :
    AxesIntersect g₁ g₂ ↔ ∃ (hg₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁)
      (hg₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂),
      Set.range (geodesicLine (hyperbolicAxis hg₁)) ≠
        Set.range (geodesicLine (hyperbolicAxis hg₂)) ∧
      (Set.range (geodesicLine (hyperbolicAxis hg₁)) ∩
        Set.range (geodesicLine (hyperbolicAxis hg₂))).Nonempty := by rfl

/-- Unfolding `AxesIntersect` given explicit hyperbolicity proofs. -/
theorem axesIntersect_iff {g₁ g₂ : PSL(2, ℝ)}
    (hg₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁)
    (hg₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂) :
    AxesIntersect g₁ g₂ ↔
      Set.range (geodesicLine (hyperbolicAxis hg₁)) ≠
        Set.range (geodesicLine (hyperbolicAxis hg₂)) ∧
      (Set.range (geodesicLine (hyperbolicAxis hg₁)) ∩
        Set.range (geodesicLine (hyperbolicAxis hg₂))).Nonempty :=
  ⟨fun ⟨_, _, hne, hint⟩ ↦ ⟨hne, hint⟩, fun ⟨hne, hint⟩ ↦ ⟨hg₁, hg₂, hne, hint⟩⟩

/-- Symmetry of `AxesIntersect`. -/
theorem AxesIntersect.symm {g₁ g₂ : PSL(2, ℝ)} (h : AxesIntersect g₁ g₂) :
    AxesIntersect g₂ g₁ := by
  obtain ⟨hg₁, hg₂, hne, z, hz₁, hz₂⟩ := h
  exact ⟨hg₂, hg₁, hne.symm, z, hz₂, hz₁⟩

/-- `AxesIntersect` is symmetric in its two arguments. -/
theorem axesIntersect_comm (g₁ g₂ : PSL(2, ℝ)) : AxesIntersect g₁ g₂ ↔ AxesIntersect g₂ g₁ :=
  ⟨AxesIntersect.symm, AxesIntersect.symm⟩

/-- When `AxesIntersect g₁ g₂` holds, the two axes intersect at a unique point of `ℍ`. -/
theorem existsUnique_of_axesIntersect {g₁ g₂ : PSL(2, ℝ)}
    (hg₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁)
    (hg₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂) (h : AxesIntersect g₁ g₂) :
    ∃! z : ℍ, z ∈ Set.range (geodesicLine (hyperbolicAxis hg₁)) ∩
      Set.range (geodesicLine (hyperbolicAxis hg₂)) := by
  obtain ⟨hne, z, hz₁, hz₂⟩ := (axesIntersect_iff hg₁ hg₂).mp h
  refine ⟨z, ⟨hz₁, hz₂⟩, fun w ⟨hw₁, hw₂⟩ ↦ ?_⟩
  by_contra hwz
  exact hne (TauCeti.UpperHalfPlane.range_geodesicLine_eq_of_mem hwz hw₁ hz₁ hw₂ hz₂)

/-- Conjugation invariance of `AxesIntersect`. -/
@[simp, grind =]
theorem axesIntersect_conj (h g₁ g₂ : PSL(2, ℝ)) :
    AxesIntersect (h * g₁ * h⁻¹) (h * g₂ * h⁻¹) ↔ AxesIntersect g₁ g₂ := by
  have hfwd : ∀ a x y : PSL(2, ℝ), AxesIntersect x y →
      AxesIntersect (a * x * a⁻¹) (a * y * a⁻¹) := by
    rintro a x y ⟨hx, hy, hne, z, hz₁, hz₂⟩
    refine ⟨isHyperbolic_conj a hx, isHyperbolic_conj a hy, ?_, a • z, ?_, ?_⟩
    · rw [range_geodesicLine_hyperbolicAxis_conj a hx,
        range_geodesicLine_hyperbolicAxis_conj a hy]
      exact fun heq ↦ hne (by simpa [smul_smul] using congrArg (a⁻¹ • ·) heq)
    · rw [range_geodesicLine_hyperbolicAxis_conj a hx]; exact Set.smul_mem_smul_set hz₁
    · rw [range_geodesicLine_hyperbolicAxis_conj a hy]; exact Set.smul_mem_smul_set hz₂
  exact ⟨fun h' ↦ by simpa [mul_assoc] using hfwd h⁻¹ (h * g₁ * h⁻¹) (h * g₂ * h⁻¹) h',
    hfwd h g₁ g₂⟩

/-- `AxesIntersect g₁⁻¹ g₂ ↔ AxesIntersect g₁ g₂`. -/
theorem axesIntersect_inv_left (g₁ g₂ : PSL(2, ℝ)) :
    AxesIntersect g₁⁻¹ g₂ ↔ AxesIntersect g₁ g₂ := by
  have hfwd : ∀ {x y : PSL(2, ℝ)}, AxesIntersect x y → AxesIntersect x⁻¹ y := by
    rintro x y ⟨hx, hy, hne, hint⟩
    exact ⟨isHyperbolic_inv_iff.mpr hx, hy, by
      rwa [range_geodesicLine_hyperbolicAxis_inv hx], by
      rwa [range_geodesicLine_hyperbolicAxis_inv hx]⟩
  exact ⟨fun h' ↦ inv_inv g₁ ▸ hfwd h', hfwd⟩

/-- `AxesIntersect g₁ g₂⁻¹ ↔ AxesIntersect g₁ g₂`. -/
theorem axesIntersect_inv_right (g₁ g₂ : PSL(2, ℝ)) :
    AxesIntersect g₁ g₂⁻¹ ↔ AxesIntersect g₁ g₂ := by
  rw [axesIntersect_comm, axesIntersect_inv_left, axesIntersect_comm]

/-- Canonical oriented intersection angle in `Real.Angle` from the forward axis of `g₁` to the
forward axis of `g₂` at their unique intersection point (or `0` otherwise). -/
def geodesicAxisAngle (g₁ g₂ : PSL(2, ℝ)) : Real.Angle := by
  classical
  exact if h : AxesIntersect g₁ g₂ then
    let z := h.choose_spec.choose_spec.2.choose
    UpperHalfPlane.orientedAngle z (g₁ • z) (g₂ • z)
  else 0

/-- Evaluation of `geodesicAxisAngle g₁ g₂` at any intersection point `z`. -/
theorem geodesicAxisAngle_eq_orientedAngle {g₁ g₂ : PSL(2, ℝ)}
    (hg₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁)
    (hg₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂)
    (hne : Set.range (geodesicLine (hyperbolicAxis hg₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis hg₂)))
    {z : ℍ} (hz₁ : z ∈ Set.range (geodesicLine (hyperbolicAxis hg₁)))
    (hz₂ : z ∈ Set.range (geodesicLine (hyperbolicAxis hg₂))) :
    geodesicAxisAngle g₁ g₂ = UpperHalfPlane.orientedAngle z (g₁ • z) (g₂ • z) := by
  classical
  have h : AxesIntersect g₁ g₂ := ⟨hg₁, hg₂, hne, z, hz₁, hz₂⟩
  rw [geodesicAxisAngle, dite_eq_left h]
  obtain ⟨w, _, hw_uniq⟩ := existsUnique_of_axesIntersect hg₁ hg₂ h
  have heq : h.choose_spec.choose_spec.2.choose = z :=
    (hw_uniq _ h.choose_spec.choose_spec.2.choose_spec).trans (hw_uniq _ ⟨hz₁, hz₂⟩).symm
  rw [heq]

/-- `geodesicAxisAngle` vanishes when `¬ AxesIntersect g₁ g₂`. -/
theorem geodesicAxisAngle_eq_zero_of_not_axesIntersect {g₁ g₂ : PSL(2, ℝ)}
    (h : ¬ AxesIntersect g₁ g₂) : geodesicAxisAngle g₁ g₂ = 0 := by
  classical
  rw [geodesicAxisAngle, dite_eq_right h]

private lemma smul_ne_self_of_isHyperbolic {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) (z : ℍ) : g • z ≠ z := fun heq ↦ by
  have hle := TauCeti.UpperHalfPlane.translationLength_le_dist_smul hg z
  rw [heq, dist_self] at hle
  exact (TauCeti.UpperHalfPlane.translationLength_pos hg).not_ge hle

/-- `geodesicAxisAngle` is invariant under simultaneous conjugation in `PSL(2, ℝ)`. -/
@[simp, grind =]
theorem geodesicAxisAngle_conj (h g₁ g₂ : PSL(2, ℝ)) :
    geodesicAxisAngle (h * g₁ * h⁻¹) (h * g₂ * h⁻¹) = geodesicAxisAngle g₁ g₂ := by
  by_cases hinter : AxesIntersect g₁ g₂
  · obtain ⟨hg₁, hg₂, hne, z, hz₁, hz₂⟩ := hinter
    have h₁' := isHyperbolic_conj h hg₁; have h₂' := isHyperbolic_conj h hg₂
    have hne' : Set.range (geodesicLine (hyperbolicAxis h₁')) ≠
        Set.range (geodesicLine (hyperbolicAxis h₂')) := by
      rw [range_geodesicLine_hyperbolicAxis_conj h hg₁,
        range_geodesicLine_hyperbolicAxis_conj h hg₂]
      exact fun heq ↦ hne (by simpa [smul_smul] using congrArg (h⁻¹ • ·) heq)
    have hz₁' : h • z ∈ Set.range (geodesicLine (hyperbolicAxis h₁')) := by
      rw [range_geodesicLine_hyperbolicAxis_conj h hg₁]; exact Set.smul_mem_smul_set hz₁
    have hz₂' : h • z ∈ Set.range (geodesicLine (hyperbolicAxis h₂')) := by
      rw [range_geodesicLine_hyperbolicAxis_conj h hg₂]; exact Set.smul_mem_smul_set hz₂
    rw [geodesicAxisAngle_eq_orientedAngle h₁' h₂' hne' hz₁' hz₂',
      geodesicAxisAngle_eq_orientedAngle hg₁ hg₂ hne hz₁ hz₂,
      show (h * g₁ * h⁻¹) • (h • z) = h • (g₁ • z) by simp [mul_smul],
      show (h * g₂ * h⁻¹) • (h • z) = h • (g₂ • z) by simp [mul_smul]]
    exact TauCeti.UpperHalfPlane.orientedAngle_smul h
      (smul_ne_self_of_isHyperbolic hg₁ z).symm (smul_ne_self_of_isHyperbolic hg₂ z).symm
  · have hinter' : ¬ AxesIntersect (h * g₁ * h⁻¹) (h * g₂ * h⁻¹) := by rwa [axesIntersect_conj]
    rw [geodesicAxisAngle_eq_zero_of_not_axesIntersect hinter',
      geodesicAxisAngle_eq_zero_of_not_axesIntersect hinter]

/-- Swapping the two elements negates `geodesicAxisAngle`. -/
theorem geodesicAxisAngle_swap (g₁ g₂ : PSL(2, ℝ)) :
    geodesicAxisAngle g₂ g₁ = -geodesicAxisAngle g₁ g₂ := by
  by_cases hinter : AxesIntersect g₁ g₂
  · obtain ⟨hg₁, hg₂, hne, z, hz₁, hz₂⟩ := hinter
    rw [geodesicAxisAngle_eq_orientedAngle hg₂ hg₁ hne.symm hz₂ hz₁,
      geodesicAxisAngle_eq_orientedAngle hg₁ hg₂ hne hz₁ hz₂, UpperHalfPlane.orientedAngle_rev]
  · have hinter' : ¬ AxesIntersect g₂ g₁ := by rwa [axesIntersect_comm]
    rw [geodesicAxisAngle_eq_zero_of_not_axesIntersect hinter',
      geodesicAxisAngle_eq_zero_of_not_axesIntersect hinter, neg_zero]

private lemma range_geodesicLine_rotation_ne_one {φ : ℝ} (hsin : Real.sin (2 * φ) = 0) :
    Set.range (geodesicLine (↑(rotation φ) : PSL(2, ℝ))) =
      Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
  rw [Real.sin_two_mul] at hsin
  rcases (mul_eq_zero.mp hsin) with h2s | hc
  · have hs : Real.sin φ = 0 := (mul_eq_zero.mp h2s).resolve_left two_ne_zero
    have hcos : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
      have hsq := Real.sin_sq_add_cos_sq φ
      rw [hs, zero_pow two_ne_zero, zero_add] at hsq
      exact sq_eq_one_iff.mp hsq
    rcases hcos with hc1 | hc1
    · rw [show rotation φ = 1 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_rotation, hs, hc1], QuotientGroup.mk_one]
    · rw [show rotation φ = -1 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_rotation, hs, hc1],
        Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
  · have hsin1 : Real.sin φ = 1 ∨ Real.sin φ = -1 := by
      have hsq := Real.sin_sq_add_cos_sq φ
      rw [hc, zero_pow two_ne_zero, add_zero] at hsq
      exact sq_eq_one_iff.mp hsq
    have hmk : (↑(rotation φ) : PSL(2, ℝ)) = TauCeti.pslS := by
      rcases hsin1 with hs1 | hs1
      · rw [show rotation φ = rotation (π / 2) by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.SpecialLinearGroup.coe_rotation, hc, hs1],
          Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two]
      · rw [show rotation φ = -rotation (π / 2) by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.SpecialLinearGroup.coe_rotation, hc, hs1],
          Matrix.ProjectiveSpecialLinearGroup.mk_neg,
          Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two]
    rw [hmk]; simpa [one_mul] using range_geodesicLine_mul_pslS (1 : PSL(2, ℝ))

private lemma exists_conj_dilation_rotation_of_axesIntersect {g₁ g₂ : PSL(2, ℝ)}
    (hg₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁)
    (hg₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂) (h : AxesIntersect g₁ g₂) :
    ∃ (σ : PSL(2, ℝ)) (φ : ℝ),
      σ⁻¹ * g₁ * σ = ((dilation (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) :
        PSL(2, ℝ)) ∧
      σ⁻¹ * g₂ * σ = (↑(rotation φ) : PSL(2, ℝ)) *
        ((dilation (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
        (↑(rotation φ) : PSL(2, ℝ))⁻¹ ∧
      geodesicAxisAngle g₁ g₂ = ((2 * φ : ℝ) : Real.Angle) ∧ Real.sin (2 * φ) ≠ 0 := by
  obtain ⟨hne, z, hz₁, hz₂⟩ := (axesIntersect_iff hg₁ hg₂).mp h
  obtain ⟨t₁, ht₁⟩ := hz₁; obtain ⟨t₂, ht₂⟩ := hz₂
  let σ : PSL(2, ℝ) := hyperbolicAxis hg₁ * ((dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ))
  have hσI : σ • UpperHalfPlane.I = z := by
    rw [← geodesicLine_zero σ, show σ = hyperbolicAxis hg₁ * ↑(dilation t₁) from rfl,
      geodesicLine_mul_dilation, add_zero, ht₁]
  have hσ1 : σ⁻¹ * g₁ * σ =
      ((dilation (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hconj1 : (hyperbolicAxis hg₁)⁻¹ * g₁ * hyperbolicAxis hg₁ =
        ((dilation (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have h1 := congrArg (fun x ↦ (hyperbolicAxis hg₁)⁻¹ * x * hyperbolicAxis hg₁)
        (eq_conj_dilation_translationLength hg₁)
      simpa [mul_assoc] using h1
    have hcomm : ((dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ *
        ((dilation (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((dilation (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        Matrix.SpecialLinearGroup.dilation_inv, ← Matrix.SpecialLinearGroup.dilation_add,
        ← Matrix.SpecialLinearGroup.dilation_add]; congr 2; ring
    calc σ⁻¹ * g₁ * σ = ((dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ *
          ((hyperbolicAxis hg₁)⁻¹ * g₁ * hyperbolicAxis hg₁) *
          ((dilation t₁ : SL(2, ℝ)) : PSL(2, ℝ)) := by dsimp [σ]; group
      _ = ((dilation (TauCeti.UpperHalfPlane.translationLength hg₁) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [hconj1]; exact hcomm
  let k₂ : PSL(2, ℝ) := σ⁻¹ * hyperbolicAxis hg₂ * ((dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ))
  have hk₂I : k₂ • UpperHalfPlane.I = UpperHalfPlane.I := by
    dsimp [k₂]
    rw [← geodesicLine_zero (σ⁻¹ * hyperbolicAxis hg₂ * ↑(dilation t₂)),
      geodesicLine_mul_dilation, add_zero, ← smul_geodesicLine, ht₂, ← hσI, inv_smul_smul]
  obtain ⟨φ, hφ⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hk₂I
  have hσ2 : σ⁻¹ * g₂ * σ = (↑(rotation φ) : PSL(2, ℝ)) *
      ((dilation (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (↑(rotation φ) : PSL(2, ℝ))⁻¹ := by
    have hconj2 : (hyperbolicAxis hg₂)⁻¹ * g₂ * hyperbolicAxis hg₂ =
        ((dilation (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      have h2 := congrArg (fun x ↦ (hyperbolicAxis hg₂)⁻¹ * x * hyperbolicAxis hg₂)
        (eq_conj_dilation_translationLength hg₂)
      simpa [mul_assoc] using h2
    have hinv : (((dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    have hk₂' : σ⁻¹ * hyperbolicAxis hg₂ = k₂ * ((dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      dsimp [k₂]; rw [← hinv]; group
    have hcomm : ((dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((dilation (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
        ((dilation (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv, neg_neg,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add, ← Matrix.SpecialLinearGroup.dilation_add]
      congr 2; ring
    calc σ⁻¹ * g₂ * σ = (σ⁻¹ * hyperbolicAxis hg₂) *
          ((hyperbolicAxis hg₂)⁻¹ * g₂ * hyperbolicAxis hg₂) *
          (σ⁻¹ * hyperbolicAxis hg₂)⁻¹ := by group
      _ = k₂ * (((dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((dilation (TauCeti.UpperHalfPlane.translationLength hg₂) : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹) * k₂⁻¹ := by rw [hconj2, hk₂']; group
      _ = _ := by rw [hcomm, hφ]
  have hang : geodesicAxisAngle g₁ g₂ = ((2 * φ : ℝ) : Real.Angle) := by
    rw [geodesicAxisAngle_eq_orientedAngle hg₁ hg₂ hne ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩]
    have h1 : σ⁻¹ • (g₁ • z) = geodesicLine 1 (TauCeti.UpperHalfPlane.translationLength hg₁) := by
      rw [← hσI, ← mul_smul, ← mul_smul, show σ⁻¹ * g₁ * σ = _ from hσ1,
        geodesicLine_one_eq_dilation_smul_I, UpperHalfPlane.pslMk_smul]
    have h2 : σ⁻¹ • (g₂ • z) =
        geodesicLine (↑(rotation φ)) (TauCeti.UpperHalfPlane.translationLength hg₂) := by
      rw [← hσI, ← mul_smul, ← mul_smul, hσ2, mul_smul, mul_smul,
        show ((↑(rotation φ) : PSL(2, ℝ))⁻¹) • UpperHalfPlane.I = UpperHalfPlane.I by
          rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv,
            UpperHalfPlane.pslMk_smul, rotation_smul_I],
        UpperHalfPlane.pslMk_smul (dilation _), ← geodesicLine_one_eq_dilation_smul_I,
        smul_geodesicLine, mul_one]
    rw [← TauCeti.UpperHalfPlane.orientedAngle_smul σ⁻¹
        (smul_ne_self_of_isHyperbolic hg₁ z).symm (smul_ne_self_of_isHyperbolic hg₂ z).symm,
      show σ⁻¹ • z = UpperHalfPlane.I by rw [← hσI, inv_smul_smul], h1, h2]
    exact TauCeti.UpperHalfPlane.orientedAngle_I_geodesicLine_one_rotation
      (TauCeti.UpperHalfPlane.translationLength_pos hg₁)
      (TauCeti.UpperHalfPlane.translationLength_pos hg₂) φ
  have hsin : Real.sin (2 * φ) ≠ 0 := fun h0 ↦ by
    have hr1 : Set.range (geodesicLine (hyperbolicAxis hg₁)) = Set.range (geodesicLine σ) := by
      dsimp [σ]; rw [range_geodesicLine_mul_dilation]
    have hr2 : Set.range (geodesicLine (hyperbolicAxis hg₂)) =
        Set.range (geodesicLine (σ * (↑(rotation φ) : PSL(2, ℝ)))) := by
      have ha : hyperbolicAxis hg₂ =
          σ * (↑(rotation φ) : PSL(2, ℝ)) * ((dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [← hφ]; dsimp [k₂]
        have hd : ((dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
          rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add, add_neg_cancel,
            Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
        calc hyperbolicAxis hg₂ = σ * (σ⁻¹ * hyperbolicAxis hg₂) * 1 := by group
          _ = σ * (σ⁻¹ * hyperbolicAxis hg₂) * (((dilation t₂ : SL(2, ℝ)) : PSL(2, ℝ)) *
              ((dilation (-t₂) : SL(2, ℝ)) : PSL(2, ℝ))) := by rw [hd]
          _ = _ := by group
      rw [ha, range_geodesicLine_mul_dilation]
    have hreq : Set.range (geodesicLine (σ * (↑(rotation φ) : PSL(2, ℝ)))) =
        Set.range (geodesicLine σ) := by
      nth_rw 2 [← mul_one σ]
      rw [← smul_range_geodesicLine, ← smul_range_geodesicLine,
        range_geodesicLine_rotation_ne_one h0]
    exact hne (hr1.trans (hreq.symm.trans hr2.symm))
  exact ⟨σ, φ, hσ1, hσ2, hang, hsin⟩

/-- When `AxesIntersect g₁ g₂` holds, `geodesicAxisAngle g₁ g₂ ≠ 0`. -/
theorem geodesicAxisAngle_ne_zero_of_axesIntersect {g₁ g₂ : PSL(2, ℝ)}
    (h : AxesIntersect g₁ g₂) : geodesicAxisAngle g₁ g₂ ≠ 0 := by
  have ⟨hg₁, hg₂, _, _⟩ := h
  obtain ⟨_, φ, _, _, hang, hsin⟩ := exists_conj_dilation_rotation_of_axesIntersect hg₁ hg₂ h
  intro hz; rw [hang] at hz
  exact hsin (by simpa [Real.Angle.sin_coe] using congrArg Real.Angle.sin hz)

/-- When `AxesIntersect g₁ g₂` holds, `geodesicAxisAngle g₁ g₂ ≠ π`. -/
theorem geodesicAxisAngle_ne_pi_of_axesIntersect {g₁ g₂ : PSL(2, ℝ)}
    (h : AxesIntersect g₁ g₂) : geodesicAxisAngle g₁ g₂ ≠ (π : Real.Angle) := by
  have ⟨hg₁, hg₂, _, _⟩ := h
  obtain ⟨_, φ, _, _, hang, hsin⟩ := exists_conj_dilation_rotation_of_axesIntersect hg₁ hg₂ h
  intro hpi; rw [hang] at hpi
  exact hsin (by simpa [Real.Angle.sin_coe] using congrArg Real.Angle.sin hpi)

/-- Canonical oriented intersection angle in `(0, 2π)` (or `0` when axes do not intersect). -/
def geodesicAxisIntersectionAngle (g₁ g₂ : PSL(2, ℝ)) : ℝ := by
  classical
  exact if AxesIntersect g₁ g₂ then
    if 0 ≤ (geodesicAxisAngle g₁ g₂).toReal then (geodesicAxisAngle g₁ g₂).toReal
    else (geodesicAxisAngle g₁ g₂).toReal + 2 * π
  else 0

/-- Definitional unfolding of `geodesicAxisIntersectionAngle`. -/
theorem geodesicAxisIntersectionAngle_def (g₁ g₂ : PSL(2, ℝ)) :
    geodesicAxisIntersectionAngle g₁ g₂ = by
      classical
      exact if AxesIntersect g₁ g₂ then
        if 0 ≤ (geodesicAxisAngle g₁ g₂).toReal then (geodesicAxisAngle g₁ g₂).toReal
        else (geodesicAxisAngle g₁ g₂).toReal + 2 * π
      else 0 := by rfl

/-- `geodesicAxisIntersectionAngle` vanishes when `¬ AxesIntersect g₁ g₂`. -/
theorem geodesicAxisIntersectionAngle_eq_zero_of_not {g₁ g₂ : PSL(2, ℝ)}
    (h : ¬ AxesIntersect g₁ g₂) : geodesicAxisIntersectionAngle g₁ g₂ = 0 := by
  classical
  rw [geodesicAxisIntersectionAngle_def, ite_eq_right h]

/-- Casting `geodesicAxisIntersectionAngle g₁ g₂` back to `Real.Angle` recovers
`geodesicAxisAngle g₁ g₂`. -/
theorem coe_geodesicAxisIntersectionAngle (g₁ g₂ : PSL(2, ℝ)) :
    ((geodesicAxisIntersectionAngle g₁ g₂ : ℝ) : Real.Angle) = geodesicAxisAngle g₁ g₂ := by
  classical
  rw [geodesicAxisIntersectionAngle_def]
  by_cases h : AxesIntersect g₁ g₂
  · rw [ite_eq_left h]
    by_cases h0 : 0 ≤ (geodesicAxisAngle g₁ g₂).toReal
    · rw [ite_eq_left h0, Real.Angle.coe_toReal]
    · rw [ite_eq_right h0, Real.Angle.coe_add, Real.Angle.coe_toReal,
        Real.Angle.coe_two_pi, add_zero]
  · rw [ite_eq_right h, geodesicAxisAngle_eq_zero_of_not_axesIntersect h, Real.Angle.coe_zero]

/-- When `AxesIntersect g₁ g₂`, `geodesicAxisIntersectionAngle g₁ g₂ ∈ Set.Ioo 0 (2 * π)`. -/
theorem geodesicAxisIntersectionAngle_mem_Ioo {g₁ g₂ : PSL(2, ℝ)}
    (h : AxesIntersect g₁ g₂) : geodesicAxisIntersectionAngle g₁ g₂ ∈ Set.Ioo 0 (2 * π) := by
  classical
  rw [geodesicAxisIntersectionAngle_def, ite_eq_left h]
  have hne0 : (geodesicAxisAngle g₁ g₂).toReal ≠ 0 := fun h0 ↦
    geodesicAxisAngle_ne_zero_of_axesIntersect h
      (by simpa [h0] using (Real.Angle.coe_toReal (geodesicAxisAngle g₁ g₂)).symm)
  have hnep : (geodesicAxisAngle g₁ g₂).toReal ≠ π := fun hp ↦
    geodesicAxisAngle_ne_pi_of_axesIntersect h
      (by simpa [hp] using (Real.Angle.coe_toReal (geodesicAxisAngle g₁ g₂)).symm)
  have hgt := Real.Angle.neg_pi_lt_toReal (geodesicAxisAngle g₁ g₂)
  have hle := Real.Angle.toReal_le_pi (geodesicAxisAngle g₁ g₂)
  by_cases h0 : 0 ≤ (geodesicAxisAngle g₁ g₂).toReal
  · rw [ite_eq_left h0]
    exact ⟨lt_of_le_of_ne h0 hne0.symm, by linarith [Real.pi_pos]⟩
  · rw [ite_eq_right h0]
    exact ⟨by linarith, by linarith⟩

/-- Conjugation invariance of `geodesicAxisIntersectionAngle`. -/
@[simp, grind =]
theorem geodesicAxisIntersectionAngle_conj (h g₁ g₂ : PSL(2, ℝ)) :
    geodesicAxisIntersectionAngle (h * g₁ * h⁻¹) (h * g₂ * h⁻¹) =
      geodesicAxisIntersectionAngle g₁ g₂ := by
  classical
  rw [geodesicAxisIntersectionAngle_def, geodesicAxisIntersectionAngle_def,
    axesIntersect_conj, geodesicAxisAngle_conj]

/-- Swapping the two elements maps `θ ∈ (0, 2π)` to `2π - θ`. -/
theorem geodesicAxisIntersectionAngle_swap {g₁ g₂ : PSL(2, ℝ)} (h : AxesIntersect g₁ g₂) :
    geodesicAxisIntersectionAngle g₂ g₁ = 2 * π - geodesicAxisIntersectionAngle g₁ g₂ := by
  classical
  have hne_pi := geodesicAxisAngle_ne_pi_of_axesIntersect h
  have hne_zero : (geodesicAxisAngle g₁ g₂).toReal ≠ 0 := fun h0 ↦
    geodesicAxisAngle_ne_zero_of_axesIntersect h
      (by simpa [h0] using (Real.Angle.coe_toReal (geodesicAxisAngle g₁ g₂)).symm)
  have htoReal : (geodesicAxisAngle g₂ g₁).toReal = -(geodesicAxisAngle g₁ g₂).toReal := by
    rw [geodesicAxisAngle_swap, Real.Angle.toReal_neg_eq_neg_toReal_iff.mpr hne_pi]
  rw [geodesicAxisIntersectionAngle_def, ite_eq_left h.symm,
    geodesicAxisIntersectionAngle_def, ite_eq_left h, htoReal]
  by_cases h0 : 0 ≤ (geodesicAxisAngle g₁ g₂).toReal
  · have hlt : 0 < (geodesicAxisAngle g₁ g₂).toReal := lt_of_le_of_ne h0 hne_zero.symm
    have hnot : ¬ 0 ≤ -(geodesicAxisAngle g₁ g₂).toReal := by linarith
    rw [ite_eq_left h0, ite_eq_right hnot]
    ring
  · have hneg : 0 ≤ -(geodesicAxisAngle g₁ g₂).toReal := by linarith
    rw [ite_eq_right h0, ite_eq_left hneg]
    ring

/-- Canonical unoriented intersection angle in `(0, π)` (or `0` if axes do not intersect). -/
def geodesicAxisUnorientedAngle (g₁ g₂ : PSL(2, ℝ)) : ℝ :=
  |(geodesicAxisAngle g₁ g₂).toReal|

/-- Definitional unfolding of `geodesicAxisUnorientedAngle`. -/
theorem geodesicAxisUnorientedAngle_def (g₁ g₂ : PSL(2, ℝ)) :
    geodesicAxisUnorientedAngle g₁ g₂ = |(geodesicAxisAngle g₁ g₂).toReal| := by rfl

/-- `geodesicAxisUnorientedAngle` vanishes when `¬ AxesIntersect g₁ g₂`. -/
theorem geodesicAxisUnorientedAngle_eq_zero_of_not {g₁ g₂ : PSL(2, ℝ)}
    (h : ¬ AxesIntersect g₁ g₂) : geodesicAxisUnorientedAngle g₁ g₂ = 0 := by
  rw [geodesicAxisUnorientedAngle_def, geodesicAxisAngle_eq_zero_of_not_axesIntersect h]; simp

/-- At any intersection point `z`, `geodesicAxisUnorientedAngle g₁ g₂` equals
`UpperHalfPlane.interiorAngle z (g₁ • z) (g₂ • z)`. -/
theorem geodesicAxisUnorientedAngle_eq_interiorAngle {g₁ g₂ : PSL(2, ℝ)}
    (hg₁ : TauCeti.UpperHalfPlane.IsHyperbolic g₁)
    (hg₂ : TauCeti.UpperHalfPlane.IsHyperbolic g₂)
    (hne : Set.range (geodesicLine (hyperbolicAxis hg₁)) ≠
      Set.range (geodesicLine (hyperbolicAxis hg₂)))
    {z : ℍ} (hz₁ : z ∈ Set.range (geodesicLine (hyperbolicAxis hg₁)))
    (hz₂ : z ∈ Set.range (geodesicLine (hyperbolicAxis hg₂))) :
    geodesicAxisUnorientedAngle g₁ g₂ = UpperHalfPlane.interiorAngle z (g₁ • z) (g₂ • z) := by
  rw [geodesicAxisUnorientedAngle_def, geodesicAxisAngle_eq_orientedAngle hg₁ hg₂ hne hz₁ hz₂,
    UpperHalfPlane.interiorAngle_eq_abs_toReal_orientedAngle]

/-- When `AxesIntersect g₁ g₂`, `geodesicAxisUnorientedAngle g₁ g₂ ∈ Set.Ioo 0 π`. -/
theorem geodesicAxisUnorientedAngle_mem_Ioo {g₁ g₂ : PSL(2, ℝ)} (h : AxesIntersect g₁ g₂) :
    geodesicAxisUnorientedAngle g₁ g₂ ∈ Set.Ioo 0 π := by
  rw [geodesicAxisUnorientedAngle_def]
  have hne0 : (geodesicAxisAngle g₁ g₂).toReal ≠ 0 := fun h0 ↦
    geodesicAxisAngle_ne_zero_of_axesIntersect h
      (by simpa [h0] using (Real.Angle.coe_toReal (geodesicAxisAngle g₁ g₂)).symm)
  have hnep : (geodesicAxisAngle g₁ g₂).toReal ≠ π := fun hp ↦
    geodesicAxisAngle_ne_pi_of_axesIntersect h
      (by simpa [hp] using (Real.Angle.coe_toReal (geodesicAxisAngle g₁ g₂)).symm)
  exact ⟨abs_pos.mpr hne0, abs_lt.mpr
    ⟨Real.Angle.neg_pi_lt_toReal _, lt_of_le_of_ne (Real.Angle.toReal_le_pi _) hnep⟩⟩

/-- `geodesicAxisUnorientedAngle` is symmetric. -/
theorem geodesicAxisUnorientedAngle_comm (g₁ g₂ : PSL(2, ℝ)) :
    geodesicAxisUnorientedAngle g₁ g₂ = geodesicAxisUnorientedAngle g₂ g₁ := by
  by_cases h : AxesIntersect g₁ g₂
  · rw [geodesicAxisUnorientedAngle_def, geodesicAxisUnorientedAngle_def,
      geodesicAxisAngle_swap g₁ g₂,
      Real.Angle.toReal_neg_eq_neg_toReal_iff.mpr (geodesicAxisAngle_ne_pi_of_axesIntersect h),
      abs_neg]
  · have h' : ¬ AxesIntersect g₂ g₁ := by rwa [axesIntersect_comm]
    rw [geodesicAxisUnorientedAngle_eq_zero_of_not h,
      geodesicAxisUnorientedAngle_eq_zero_of_not h']

/-- Conjugation invariance of `geodesicAxisUnorientedAngle`. -/
@[simp, grind =]
theorem geodesicAxisUnorientedAngle_conj (h g₁ g₂ : PSL(2, ℝ)) :
    geodesicAxisUnorientedAngle (h * g₁ * h⁻¹) (h * g₂ * h⁻¹) =
      geodesicAxisUnorientedAngle g₁ g₂ := by
  rw [geodesicAxisUnorientedAngle_def, geodesicAxisUnorientedAngle_def, geodesicAxisAngle_conj]

private lemma trace_dilation_mul_conj_rotation (ℓ₁ ℓ₂ φ : ℝ) :
    Matrix.trace (↑(dilation ℓ₁ * (rotation φ * dilation ℓ₂ * rotation (-φ))) :
        Matrix (Fin 2) (Fin 2) ℝ) =
      2 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) +
        2 * Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) * Real.cos (2 * φ) := by
  have he₁ : Real.exp (ℓ₁ / 2) = Real.cosh (ℓ₁ / 2) + Real.sinh (ℓ₁ / 2) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have he₁' : Real.exp (-(ℓ₁ / 2)) = Real.cosh (ℓ₁ / 2) - Real.sinh (ℓ₁ / 2) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have he₂ : Real.exp (ℓ₂ / 2) = Real.cosh (ℓ₂ / 2) + Real.sinh (ℓ₂ / 2) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have he₂' : Real.exp (-(ℓ₂ / 2)) = Real.cosh (ℓ₂ / 2) - Real.sinh (ℓ₂ / 2) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_dilation,
    Matrix.SpecialLinearGroup.coe_rotation, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, Real.cos_neg, Real.sin_neg]
  rw [he₁, he₁', he₂, he₂', Real.cos_two_mul]
  ring_nf
  rw [show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
  ring

private lemma trace_commutator_dilation_conj_rotation (ℓ₁ ℓ₂ φ : ℝ) :
    Matrix.trace (↑⁅dilation ℓ₁, rotation φ * dilation ℓ₂ * rotation (-φ)⁆ :
        Matrix (Fin 2) (Fin 2) ℝ) =
      2 - 4 * Real.sinh (ℓ₁ / 2) ^ 2 * Real.sinh (ℓ₂ / 2) ^ 2 * Real.sin (2 * φ) ^ 2 := by
  rw [Matrix.SpecialLinearGroup.trace_commutatorElement_dilation]
  have h01 : (rotation φ * dilation ℓ₂ * rotation (-φ) : SL(2, ℝ)) 0 1 =
      -(Real.sin (2 * φ) * Real.sinh (ℓ₂ / 2)) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_dilation,
      Matrix.SpecialLinearGroup.coe_rotation, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Real.cos_neg, Real.sin_neg]
    rw [Real.sin_two_mul, Real.sinh_eq]; ring
  have h10 : (rotation φ * dilation ℓ₂ * rotation (-φ) : SL(2, ℝ)) 1 0 =
      -(Real.sin (2 * φ) * Real.sinh (ℓ₂ / 2)) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_dilation,
      Matrix.SpecialLinearGroup.coe_rotation, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Real.cos_neg, Real.sin_neg]
    rw [Real.sin_two_mul, Real.sinh_eq]; ring
  rw [show Real.exp (ℓ₁ / 2) - Real.exp (-(ℓ₁ / 2)) = 2 * Real.sinh (ℓ₁ / 2) by
    rw [Real.sinh_eq]; ring, h01, h10]
  ring

/-- **Sine-squared commutator trace formula** for intersecting hyperbolic axes. -/
theorem sin_sq_geodesicAxisAngle_eq_commutator_trace {g₁ g₂ : PSL(2, ℝ)}
    (h : AxesIntersect g₁ g₂) :
    Real.Angle.sin (geodesicAxisAngle g₁ g₂) ^ 2 =
      4 * (2 - pslCommutatorTrace g₁ g₂) / ((pslTraceSq g₁ - 4) * (pslTraceSq g₂ - 4)) := by
  have ⟨hg₁, hg₂, _, _⟩ := h
  obtain ⟨σ, φ, hσ1, hσ2, hang, _⟩ := exists_conj_dilation_rotation_of_axesIntersect hg₁ hg₂ h
  have hs₁ : 0 < Real.sinh (TauCeti.UpperHalfPlane.translationLength hg₁ / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (TauCeti.UpperHalfPlane.translationLength_pos hg₁))
  have hs₂ : 0 < Real.sinh (TauCeti.UpperHalfPlane.translationLength hg₂ / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (TauCeti.UpperHalfPlane.translationLength_pos hg₂))
  have htr : pslCommutatorTrace g₁ g₂ = 2 - 4 *
      Real.sinh (TauCeti.UpperHalfPlane.translationLength hg₁ / 2) ^ 2 *
      Real.sinh (TauCeti.UpperHalfPlane.translationLength hg₂ / 2) ^ 2 * Real.sin (2 * φ) ^ 2 := by
    rw [← pslCommutatorTrace_conj σ⁻¹ g₁ g₂, inv_inv, hσ1, hσ2,
      show ((↑(rotation φ) : PSL(2, ℝ)))⁻¹ = ↑(rotation (-φ)) by
        rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv],
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, pslCommutatorTrace_mk,
      trace_commutator_dilation_conj_rotation]
  rw [hang, Real.Angle.sin_coe, htr,
    pslTraceSq_sub_four_eq_four_mul_sinh_sq_half_translationLength hg₁,
    pslTraceSq_sub_four_eq_four_mul_sinh_sq_half_translationLength hg₂]
  have hden : (4 * Real.sinh (TauCeti.UpperHalfPlane.translationLength hg₁ / 2) ^ 2) *
      (4 * Real.sinh (TauCeti.UpperHalfPlane.translationLength hg₂ / 2) ^ 2) ≠ 0 := by positivity
  field_simp; ring

/-- **Trace-cosine formula** for intersecting hyperbolic axes. -/
theorem cos_geodesicAxisAngle_eq_traceSq_diff {g₁ g₂ : PSL(2, ℝ)} (h : AxesIntersect g₁ g₂) :
    Real.Angle.cos (geodesicAxisAngle g₁ g₂) =
      (pslTraceSq (g₁ * g₂) - pslTraceSq (g₁ * g₂⁻¹)) /
        Real.sqrt (pslTraceSq g₁ * pslTraceSq g₂ * (pslTraceSq g₁ - 4) * (pslTraceSq g₂ - 4)) := by
  have ⟨hg₁, hg₂, _, _⟩ := h
  obtain ⟨σ, φ, hσ1, hσ2, hang, _⟩ := exists_conj_dilation_rotation_of_axesIntersect hg₁ hg₂ h
  set ℓ₁ := TauCeti.UpperHalfPlane.translationLength hg₁
  set ℓ₂ := TauCeti.UpperHalfPlane.translationLength hg₂
  have hinv_rot : ((↑(rotation φ) : PSL(2, ℝ)))⁻¹ = ↑(rotation (-φ)) := by
    rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv]
  have hσ2i : σ⁻¹ * g₂⁻¹ * σ = (↑(rotation φ) : PSL(2, ℝ)) *
      ((dilation (-ℓ₂) : SL(2, ℝ)) : PSL(2, ℝ)) * (↑(rotation (-φ)) : PSL(2, ℝ)) := by
    have heq : σ⁻¹ * g₂⁻¹ * σ = (σ⁻¹ * g₂ * σ)⁻¹ := by group
    rw [heq, hσ2, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, hinv_rot,
      ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv, mul_assoc]
  have hmul : pslTraceSq (g₁ * g₂) = (2 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) +
      2 * Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) * Real.cos (2 * φ)) ^ 2 := by
    rw [← pslTraceSq_conj σ⁻¹ (g₁ * g₂),
      show σ⁻¹ * (g₁ * g₂) * σ⁻¹⁻¹ = (σ⁻¹ * g₁ * σ) * (σ⁻¹ * g₂ * σ) by group,
      hσ1, hσ2, hinv_rot, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      pslTraceSq_mk, trace_dilation_mul_conj_rotation]
  have hmuli : pslTraceSq (g₁ * g₂⁻¹) = (2 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) -
      2 * Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) * Real.cos (2 * φ)) ^ 2 := by
    rw [← pslTraceSq_conj σ⁻¹ (g₁ * g₂⁻¹),
      show σ⁻¹ * (g₁ * g₂⁻¹) * σ⁻¹⁻¹ = (σ⁻¹ * g₁ * σ) * (σ⁻¹ * g₂⁻¹ * σ) by group,
      hσ1, hσ2i, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      pslTraceSq_mk, trace_dilation_mul_conj_rotation,
      show (-ℓ₂ : ℝ) / 2 = -(ℓ₂ / 2) by ring, Real.cosh_neg, Real.sinh_neg]
    ring
  have hc₁ : 0 < Real.cosh (ℓ₁ / 2) := Real.cosh_pos _
  have hc₂ : 0 < Real.cosh (ℓ₂ / 2) := Real.cosh_pos _
  have hs₁ : 0 < Real.sinh (ℓ₁ / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (TauCeti.UpperHalfPlane.translationLength_pos hg₁))
  have hs₂ : 0 < Real.sinh (ℓ₂ / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (TauCeti.UpperHalfPlane.translationLength_pos hg₂))
  have hsqrt : Real.sqrt (pslTraceSq g₁ * pslTraceSq g₂ *
      (pslTraceSq g₁ - 4) * (pslTraceSq g₂ - 4)) =
      16 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) * Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) := by
    rw [pslTraceSq_sub_four_eq_four_mul_sinh_sq_half_translationLength hg₁,
      pslTraceSq_sub_four_eq_four_mul_sinh_sq_half_translationLength hg₂,
      pslTraceSq_eq_four_mul_cosh_sq_half_translationLength hg₁,
      pslTraceSq_eq_four_mul_cosh_sq_half_translationLength hg₂,
      show (4 * Real.cosh (ℓ₁ / 2) ^ 2) * (4 * Real.cosh (ℓ₂ / 2) ^ 2) *
        (4 * Real.sinh (ℓ₁ / 2) ^ 2) * (4 * Real.sinh (ℓ₂ / 2) ^ 2) =
        (16 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) * Real.sinh (ℓ₁ / 2) *
          Real.sinh (ℓ₂ / 2)) ^ 2 by dsimp [ℓ₁, ℓ₂]; ring, Real.sqrt_sq (by positivity)]
  rw [hang, Real.Angle.cos_coe, hmul, hmuli, hsqrt]
  have hpos : 16 * Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) *
      Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2) ≠ 0 := by positivity
  field_simp; ring

/-- `Real.sin (geodesicAxisIntersectionAngle g₁ g₂) ^ 2` in terms of commutator trace. -/
theorem sin_sq_geodesicAxisIntersectionAngle_eq_commutator_trace {g₁ g₂ : PSL(2, ℝ)}
    (h : AxesIntersect g₁ g₂) :
    Real.sin (geodesicAxisIntersectionAngle g₁ g₂) ^ 2 =
      4 * (2 - pslCommutatorTrace g₁ g₂) / ((pslTraceSq g₁ - 4) * (pslTraceSq g₂ - 4)) := by
  rw [← Real.Angle.sin_coe, coe_geodesicAxisIntersectionAngle]
  exact sin_sq_geodesicAxisAngle_eq_commutator_trace h

/-- `Real.cos (geodesicAxisIntersectionAngle g₁ g₂)` in terms of trace squares. -/
theorem cos_geodesicAxisIntersectionAngle_eq_traceSq_diff {g₁ g₂ : PSL(2, ℝ)}
    (h : AxesIntersect g₁ g₂) :
    Real.cos (geodesicAxisIntersectionAngle g₁ g₂) =
      (pslTraceSq (g₁ * g₂) - pslTraceSq (g₁ * g₂⁻¹)) /
        Real.sqrt (pslTraceSq g₁ * pslTraceSq g₂ * (pslTraceSq g₁ - 4) * (pslTraceSq g₂ - 4)) := by
  rw [← Real.Angle.cos_coe, coe_geodesicAxisIntersectionAngle]
  exact cos_geodesicAxisAngle_eq_traceSq_diff h

/-- `Real.sin (geodesicAxisUnorientedAngle g₁ g₂) ^ 2` in terms of commutator trace. -/
theorem sin_sq_geodesicAxisUnorientedAngle_eq_commutator_trace {g₁ g₂ : PSL(2, ℝ)}
    (h : AxesIntersect g₁ g₂) :
    Real.sin (geodesicAxisUnorientedAngle g₁ g₂) ^ 2 =
      4 * (2 - pslCommutatorTrace g₁ g₂) / ((pslTraceSq g₁ - 4) * (pslTraceSq g₂ - 4)) := by
  rw [geodesicAxisUnorientedAngle_def]
  rcases abs_cases (geodesicAxisAngle g₁ g₂).toReal with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1, Real.Angle.sin_toReal]; exact sin_sq_geodesicAxisAngle_eq_commutator_trace h
  · rw [h1, Real.sin_neg, neg_sq, Real.Angle.sin_toReal]
    exact sin_sq_geodesicAxisAngle_eq_commutator_trace h

/-- `Real.cos (geodesicAxisUnorientedAngle g₁ g₂)` in terms of trace squares. -/
theorem cos_geodesicAxisUnorientedAngle_eq_traceSq_diff {g₁ g₂ : PSL(2, ℝ)}
    (h : AxesIntersect g₁ g₂) :
    Real.cos (geodesicAxisUnorientedAngle g₁ g₂) =
      (pslTraceSq (g₁ * g₂) - pslTraceSq (g₁ * g₂⁻¹)) /
        Real.sqrt (pslTraceSq g₁ * pslTraceSq g₂ * (pslTraceSq g₁ - 4) * (pslTraceSq g₂ - 4)) := by
  rw [geodesicAxisUnorientedAngle_def, Real.cos_abs, Real.Angle.cos_toReal]
  exact cos_geodesicAxisAngle_eq_traceSq_diff h

end AxisAngles

/-! ### 3. Marked Fuchsian Surface Representations and Teichmüller Space -/

section Representations

/-- A homomorphism `ρ : Orientable g 0 →* PSL(2, ℝ)` is a **marked cocompact Fuchsian surface
representation** if its image is discrete and cocompact, `ρ` is injective, and it is induced by an
equivariant homeomorphism of `ℍ` together with an orientation-preserving equivariant boundary
homeomorphism of `OnePoint ℝ`. -/
def IsFuchsianSurfaceRep {g : ℕ} (hg : 2 ≤ g)
    (ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ)) : Prop :=
  DiscreteTopology ρ.range ∧
  Function.Injective ρ ∧
  CompactSpace (MulAction.orbitRel.Quotient ρ.range ℍ) ∧
  (∃ f : ℍ ≃ₜ ℍ, ∀ (a : TauCeti.SurfaceGroup.Orientable g 0) (z : ℍ),
    f (((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) • z) = ρ a • f z) ∧
  (∃ F : OnePoint ℝ ≃ₜ OnePoint ℝ, IsOrientationPreservingBoundary F ∧
    ∀ (a : TauCeti.SurfaceGroup.Orientable g 0) (ξ : OnePoint ℝ),
      F (((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) • ξ) = ρ a • F ξ)

/-- Definitional unfolding of `IsFuchsianSurfaceRep`. -/
theorem isFuchsianSurfaceRep_def {g : ℕ} (hg : 2 ≤ g)
    (ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ)) :
    IsFuchsianSurfaceRep hg ρ ↔
      DiscreteTopology ρ.range ∧ Function.Injective ρ ∧
      CompactSpace (MulAction.orbitRel.Quotient ρ.range ℍ) ∧
      (∃ f : ℍ ≃ₜ ℍ, ∀ (a : TauCeti.SurfaceGroup.Orientable g 0) (z : ℍ),
        f (((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) • z) = ρ a • f z) ∧
      (∃ F : OnePoint ℝ ≃ₜ OnePoint ℝ, IsOrientationPreservingBoundary F ∧
        ∀ (a : TauCeti.SurfaceGroup.Orientable g 0) (ξ : OnePoint ℝ),
          F (((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) • ξ) = ρ a • F ξ) := by
  rfl

/-- The image of a marked Fuchsian surface representation acts freely on `ℍ`. -/
theorem IsFuchsianSurfaceRep.isCancelSMul {g : ℕ} {hg : 2 ≤ g}
    {ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ)}
    (hρ : IsFuchsianSurfaceRep hg ρ) : IsCancelSMul ρ.range ℍ := by
  refine ⟨fun {x y z} h ↦ ?_⟩
  obtain ⟨a₁, ha₁⟩ := x.property; obtain ⟨a₂, ha₂⟩ := y.property
  obtain ⟨_, _, _, ⟨f, hf⟩, _⟩ := hρ
  have hsmul : f (((hyperbolicSurfaceGroupMulEquiv hg).symm a₁ : PSL(2, ℝ)) • f.symm z) =
      f (((hyperbolicSurfaceGroupMulEquiv hg).symm a₂ : PSL(2, ℝ)) • f.symm z) := by
    rw [hf, hf, Homeomorph.apply_symm_apply, ha₁, ha₂]; exact h
  have hsub : ((hyperbolicSurfaceGroupMulEquiv hg).symm a₁ : hyperbolicSurfaceGroup hg) •
      f.symm z =
      ((hyperbolicSurfaceGroupMulEquiv hg).symm a₂ : hyperbolicSurfaceGroup hg) • f.symm z :=
    f.injective hsmul
  have heq : a₁ = a₂ := (hyperbolicSurfaceGroupMulEquiv hg).symm.injective
    (IsCancelSMul.right_cancel _ _ (f.symm z) hsub)
  exact Subtype.ext (ha₁.symm.trans (congrArg ρ heq |>.trans ha₂))

/-- Every nontrivial element `a : Orientable g 0` maps to a hyperbolic element under a marked
Fuchsian surface representation. -/
theorem IsFuchsianSurfaceRep.isHyperbolic_of_ne_one {g : ℕ} {hg : 2 ≤ g}
    {ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ)}
    (hρ : IsFuchsianSurfaceRep hg ρ) {a : TauCeti.SurfaceGroup.Orientable g 0} (ha : a ≠ 1) :
    TauCeti.UpperHalfPlane.IsHyperbolic (ρ a) := by
  have : DiscreteTopology ρ.range := hρ.1
  have : IsCancelSMul ρ.range ℍ := hρ.isCancelSMul
  have : CompactSpace (MulAction.orbitRel.Quotient ρ.range ℍ) := hρ.2.2.1
  have hne : (⟨ρ a, ⟨a, rfl⟩⟩ : ρ.range) ≠ 1 := fun h ↦
    ha (hρ.2.1 (by simpa using congrArg Subtype.val h))
  exact TauCeti.UpperHalfPlane.isHyperbolic_of_cocompact_free ρ.range hne

/-- Conjugating a marked Fuchsian surface representation by `h ∈ PSL(2, ℝ)` preserves
`IsFuchsianSurfaceRep`. -/
theorem IsFuchsianSurfaceRep.conj {g : ℕ} {hg : 2 ≤ g}
    {ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ)}
    (hρ : IsFuchsianSurfaceRep hg ρ) (h : PSL(2, ℝ)) :
    IsFuchsianSurfaceRep hg ((MulAut.conj h).toMonoidHom.comp ρ) := by
  set ρ' := (MulAut.conj h).toMonoidHom.comp ρ
  have hdisc : DiscreteTopology ρ'.range := by
    have : DiscreteTopology ρ.range := hρ.1
    let e : ρ.range ≃ₜ ρ'.range :=
      { toFun := fun x ↦ ⟨h * x.val * h⁻¹, by
          obtain ⟨a, ha⟩ := x.property; exact ⟨a, by simp [ρ', ha]⟩⟩
        invFun := fun y ↦ ⟨h⁻¹ * y.val * h, by
          obtain ⟨a, ha⟩ := y.property
          refine ⟨a, ?_⟩
          rw [← ha]; simp [ρ', mul_assoc]⟩
        left_inv := fun x ↦ Subtype.ext (by group)
        right_inv := fun y ↦ Subtype.ext (by group)
        continuous_toFun :=
          ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk
            fun x ↦ by obtain ⟨a, ha⟩ := x.property; exact ⟨a, by simp [ρ', ha]⟩
        continuous_invFun :=
          ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk
            fun y ↦ by
              obtain ⟨a, ha⟩ := y.property
              refine ⟨a, ?_⟩
              change ρ a = h⁻¹ * (y : PSL(2, ℝ)) * h
              rw [← ha]; simp [ρ', mul_assoc] }
    exact e.symm.isEmbedding.discreteTopology
  have hinj : Function.Injective ρ' := (MulAut.conj h).injective.comp hρ.2.1
  have hcomp : CompactSpace (MulAction.orbitRel.Quotient ρ'.range ℍ) := by
    have : CompactSpace (MulAction.orbitRel.Quotient ρ.range ℍ) := hρ.2.2.1
    let q : MulAction.orbitRel.Quotient ρ.range ℍ → MulAction.orbitRel.Quotient ρ'.range ℍ :=
      Quotient.lift (fun z ↦ Quotient.mk (MulAction.orbitRel ρ'.range ℍ) (h • z))
        fun z₁ z₂ hz ↦ Quotient.sound (by
          change (MulAction.orbitRel ρ.range ℍ) z₁ z₂ at hz
          change (MulAction.orbitRel ρ'.range ℍ) (h • z₁) (h • z₂)
          rw [MulAction.orbitRel_apply] at hz ⊢
          obtain ⟨⟨_, a, rfl⟩, ha⟩ := hz
          exact ⟨⟨ρ' a, ⟨a, rfl⟩⟩, by
            change (h * ρ a * h⁻¹) • (h • z₂) = h • z₁
            rw [← mul_smul, show (h * ρ a * h⁻¹) * h = h * ρ a by group, mul_smul]
            exact congrArg (h • ·) ha⟩)
    have hq_cont : Continuous q :=
      Continuous.quotient_lift
        (continuous_quotient_mk'.comp (isometry_smul ℍ h).continuous) _
    have hq_surj : Function.Surjective q := fun w ↦ Quotient.inductionOn w fun z ↦
      ⟨Quotient.mk (MulAction.orbitRel ρ.range ℍ) (h⁻¹ • z),
        congrArg (Quotient.mk (MulAction.orbitRel ρ'.range ℍ)) (smul_inv_smul h z)⟩
    refine ⟨by rw [← hq_surj.range_eq, ← Set.image_univ]; exact isCompact_univ.image hq_cont⟩
  obtain ⟨_, _, _, ⟨f, hf⟩, ⟨F, hForient, hFeq⟩⟩ := hρ
  let fh : ℍ ≃ₜ ℍ :=
    { toFun := fun z ↦ h • z
      invFun := fun z ↦ h⁻¹ • z
      left_inv := inv_smul_smul h
      right_inv := smul_inv_smul h
      continuous_toFun := (isometry_smul ℍ h).continuous
      continuous_invFun := (isometry_smul ℍ h⁻¹).continuous }
  refine ⟨hdisc, hinj, hcomp, ⟨f.trans fh, fun a z ↦ ?_⟩,
    ⟨F.trans (pslOnePointHomeomorph h),
      isOrientationPreservingBoundary_trans hForient (isOrientationPreservingBoundary_psl h),
      fun a ξ ↦ ?_⟩⟩
  · change h • f (((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) • z) =
      (h * ρ a * h⁻¹) • (h • f z)
    rw [hf, ← mul_smul, ← mul_smul, show (h * ρ a * h⁻¹) * h = h * ρ a by group]
  · change pslOnePointHomeomorph h
        (F (((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) • ξ)) =
      (h * ρ a * h⁻¹) • pslOnePointHomeomorph h (F ξ)
    rw [pslOnePointHomeomorph_apply, pslOnePointHomeomorph_apply, hFeq, ← mul_smul, ← mul_smul,
      show (h * ρ a * h⁻¹) * h = h * ρ a by group]

/-- An equivariant boundary homeomorphism `F` maps the attracting fixed point of
`(hyperbolicSurfaceGroupMulEquiv hg).symm a` to the attracting fixed point of `ρ a`. -/
theorem IsFuchsianSurfaceRep.boundaryMap_attractingFixedPoint {g : ℕ} {hg : 2 ≤ g}
    {ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ)}
    {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hFeq : ∀ (a : TauCeti.SurfaceGroup.Orientable g 0) (ξ : OnePoint ℝ),
      F (((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) • ξ) = ρ a • F ξ)
    {a : TauCeti.SurfaceGroup.Orientable g 0}
    (hγ : TauCeti.UpperHalfPlane.IsHyperbolic
      ((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)))
    (hρa : TauCeti.UpperHalfPlane.IsHyperbolic (ρ a)) :
    F (attractingFixedPoint hγ) = attractingFixedPoint hρa := by
  have hex : ∃ ξ : OnePoint ℝ, ξ ≠ repellingFixedPoint hγ ∧ F ξ ≠ repellingFixedPoint hρa := by
    have hinf : ({repellingFixedPoint hγ} ∪ F ⁻¹' {repellingFixedPoint hρa} :
        Set (OnePoint ℝ)).Finite :=
      (Set.finite_singleton _).union ((Set.finite_singleton _).preimage F.injective.injOn)
    have hne : ({repellingFixedPoint hγ} ∪ F ⁻¹' {repellingFixedPoint hρa} :
        Set (OnePoint ℝ)) ≠ Set.univ := fun h ↦ Set.infinite_univ (h ▸ hinf)
    obtain ⟨ξ, hξ⟩ := Set.nonempty_compl.mpr hne
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_preimage,
      not_or] at hξ
    exact ⟨ξ, hξ.1, hξ.2⟩
  obtain ⟨ξ, hξ1, hξ2⟩ := hex
  have hlim1 := F.continuous.continuousAt.tendsto.comp
    (tendsto_pow_smul_attractingFixedPoint hγ hξ1)
  have hpow : ∀ n : ℕ,
      F ((((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) ^ n) • ξ) =
        (ρ a ^ n) • F ξ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hFeq, ih, pow_succ', mul_smul]
  have hlim2 : Tendsto
      (fun n : ℕ ↦ F ((((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) ^ n) • ξ))
      atTop (𝓝 (attractingFixedPoint hρa)) :=
    (tendsto_pow_smul_attractingFixedPoint hρa hξ2).congr fun n ↦ (hpow n).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- An equivariant boundary homeomorphism `F` maps the repelling fixed point of
`(hyperbolicSurfaceGroupMulEquiv hg).symm a` to the repelling fixed point of `ρ a`. -/
theorem IsFuchsianSurfaceRep.boundaryMap_repellingFixedPoint {g : ℕ} {hg : 2 ≤ g}
    {ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ)}
    {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hFeq : ∀ (a : TauCeti.SurfaceGroup.Orientable g 0) (ξ : OnePoint ℝ),
      F (((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) • ξ) = ρ a • F ξ)
    {a : TauCeti.SurfaceGroup.Orientable g 0}
    (hγ : TauCeti.UpperHalfPlane.IsHyperbolic
      ((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)))
    (hρa : TauCeti.UpperHalfPlane.IsHyperbolic (ρ a)) :
    F (repellingFixedPoint hγ) = repellingFixedPoint hρa := by
  have hγi : TauCeti.UpperHalfPlane.IsHyperbolic
      ((hyperbolicSurfaceGroupMulEquiv hg).symm a⁻¹ : PSL(2, ℝ)) := by
    simpa [map_inv] using isHyperbolic_inv_iff.mpr hγ
  have hρai : TauCeti.UpperHalfPlane.IsHyperbolic (ρ a⁻¹) := by
    simpa [map_inv] using isHyperbolic_inv_iff.mpr hρa
  have h := IsFuchsianSurfaceRep.boundaryMap_attractingFixedPoint hFeq hγi hρai
  have h1 : attractingFixedPoint hγi = repellingFixedPoint hγ := by
    rw [← attractingFixedPoint_inv hγ]; congr 1; simp [map_inv]
  have h2 : attractingFixedPoint hρai = repellingFixedPoint hρa := by
    rw [← attractingFixedPoint_inv hρa]; congr 1; simp [map_inv]
  rwa [h1, h2] at h

/-- The canonical basepoint surface representation
`Orientable g 0 →* hyperbolicSurfaceGroup hg →* PSL(2, ℝ)`. -/
def basepointRep {g : ℕ} (hg : 2 ≤ g) :
    TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ) :=
  (hyperbolicSurfaceGroup hg).subtype.comp (hyperbolicSurfaceGroupMulEquiv hg).symm.toMonoidHom

/-- Evaluation of `basepointRep`. -/
@[simp, grind =]
theorem basepointRep_apply {g : ℕ} (hg : 2 ≤ g) (a : TauCeti.SurfaceGroup.Orientable g 0) :
    basepointRep hg a = ((hyperbolicSurfaceGroupMulEquiv hg).symm a : PSL(2, ℝ)) := by rfl

/-- The range of `basepointRep hg` equals `hyperbolicSurfaceGroup hg`. -/
theorem basepointRep_range {g : ℕ} (hg : 2 ≤ g) :
    (basepointRep hg).range = hyperbolicSurfaceGroup hg := by
  ext x
  simp only [MonoidHom.mem_range, basepointRep_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ ((hyperbolicSurfaceGroupMulEquiv hg).symm a).property,
    fun hx ↦ ⟨hyperbolicSurfaceGroupMulEquiv hg ⟨x, hx⟩, by simp⟩⟩

/-- The canonical basepoint representation `basepointRep hg` is a marked Fuchsian surface
representation. -/
theorem isFuchsianSurfaceRep_basepoint {g : ℕ} (hg : 2 ≤ g) :
    IsFuchsianSurfaceRep hg (basepointRep hg) := by
  let eSub : (basepointRep hg).range ≃ₜ hyperbolicSurfaceGroup hg :=
    { toFun := fun x ↦ ⟨x.val, (basepointRep_range hg) ▸ x.property⟩
      invFun := fun x ↦ ⟨x.val, (basepointRep_range hg).symm ▸ x.property⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  have hdisc : DiscreteTopology (basepointRep hg).range :=
    eSub.isEmbedding.discreteTopology
  have hcomp : CompactSpace (MulAction.orbitRel.Quotient (basepointRep hg).range ℍ) := by
    let q : MulAction.orbitRel.Quotient (hyperbolicSurfaceGroup hg) ℍ →
        MulAction.orbitRel.Quotient (basepointRep hg).range ℍ :=
      Quotient.lift (fun z ↦ Quotient.mk (MulAction.orbitRel (basepointRep hg).range ℍ) z)
        fun z₁ z₂ hz ↦ Quotient.sound (by
          change (MulAction.orbitRel (hyperbolicSurfaceGroup hg) ℍ) z₁ z₂ at hz
          change (MulAction.orbitRel (basepointRep hg).range ℍ) z₁ z₂
          rw [MulAction.orbitRel_apply] at hz ⊢
          obtain ⟨γ, hγ⟩ := hz
          exact ⟨⟨γ.val, (basepointRep_range hg).symm ▸ γ.property⟩, hγ⟩)
    have hq_cont : Continuous q := Continuous.quotient_lift continuous_quotient_mk' _
    have hq_surj : Function.Surjective q := fun w ↦ Quotient.inductionOn w fun z ↦
      ⟨Quotient.mk (MulAction.orbitRel (hyperbolicSurfaceGroup hg) ℍ) z, rfl⟩
    refine ⟨by rw [← hq_surj.range_eq, ← Set.image_univ]; exact isCompact_univ.image hq_cont⟩
  exact ⟨hdisc, Subtype.coe_injective.comp (hyperbolicSurfaceGroupMulEquiv hg).symm.injective,
    hcomp, ⟨Homeomorph.refl ℍ, fun _ _ ↦ rfl⟩,
    ⟨Homeomorph.refl (OnePoint ℝ), isOrientationPreservingBoundary_refl, fun _ _ ↦ rfl⟩⟩

/-- Orientation-reversal witness: conjugating `basepointRep hg` by `pslConjJ` (the reflection
`z ↦ -z̄`) is **not** a marked Fuchsian surface representation. -/
theorem not_isFuchsianSurfaceRep_pslConjJ_basepoint {g : ℕ} (hg : 2 ≤ g) :
    ¬ IsFuchsianSurfaceRep hg (pslConjJ.toMonoidHom.comp (basepointRep hg)) := by
  intro hρ
  obtain ⟨F, hForient, hFeq⟩ := hρ.2.2.2.2
  let G : OnePoint ℝ ≃ₜ OnePoint ℝ := F.trans jOnePointHomeomorph
  have hGeq : ∀ (γ : hyperbolicSurfaceGroup hg) (ξ : OnePoint ℝ),
      G ((γ : PSL(2, ℝ)) • ξ) = (γ : PSL(2, ℝ)) • G ξ := fun γ ξ ↦ by
    have hF := hFeq (hyperbolicSurfaceGroupMulEquiv hg γ) ξ
    simp only [MulEquiv.symm_apply_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      basepointRep_apply] at hF
    change jOnePointHomeomorph (F ((γ : PSL(2, ℝ)) • ξ)) =
      (γ : PSL(2, ℝ)) • jOnePointHomeomorph (F ξ)
    rw [hF, jOnePointHomeomorph_apply, jOnePointHomeomorph_apply,
      TauCeti.UpperHalfPlane.J_smul_smul_onePoint,
      TauCeti.UpperHalfPlane.pslConjJ_pslConjJ]
  have hGuniv : (G : OnePoint ℝ → OnePoint ℝ) =
      boundaryHomeomorph (hyperbolicSurfaceGroup hg) 1 :=
    boundaryHomeomorph_unique (hyperbolicSurfaceGroup hg) 1 G.continuous G.injective
      fun γ ξ ↦ by simpa using hGeq γ ξ
  rw [boundaryHomeomorph_one] at hGuniv
  have hFJ : F = jOnePointHomeomorph := by
    ext ξ
    have hGξ := congrArg (fun f : OnePoint ℝ → OnePoint ℝ ↦ f ξ) hGuniv
    change jOnePointHomeomorph (F ξ) = ξ at hGξ
    rw [jOnePointHomeomorph_apply] at hGξ
    have hJ := congrArg (UpperHalfPlane.J • ·) hGξ
    rw [TauCeti.UpperHalfPlane.J_smul_J_smul_onePoint] at hJ
    simpa [jOnePointHomeomorph_apply] using hJ
  have horient : Homeomorph.circleOrientationHom (boundaryToCircle jOnePointHomeomorph) = 1 := by
    rw [← hFJ, ← TauCeti.UpperHalfPlane.isOrientationPreservingBoundary_def]; exact hForient
  rw [circleOrientationHom_boundaryToCircle_jOnePoint] at horient
  exact absurd horient (by decide)

/-- `PSL(2, ℝ)`-conjugacy equivalence relation on marked Fuchsian surface representations. -/
def teichmullerSetoid {g : ℕ} (hg : 2 ≤ g) :
    Setoid { ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ) //
      IsFuchsianSurfaceRep hg ρ } where
  r ρ₁ ρ₂ := ∃ h : PSL(2, ℝ), ∀ a, ρ₂.val a = h * ρ₁.val a * h⁻¹
  iseqv :=
    ⟨fun _ ↦ ⟨1, fun _ ↦ by simp⟩,
     fun ⟨h, hh⟩ ↦ ⟨h⁻¹, fun a ↦ by rw [hh a]; group⟩,
     fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, fun a ↦ by rw [hh₂ a, hh₁ a]; group⟩⟩

/-- **Teichmüller space** of a closed orientable surface of genus `g ≥ 2`, realized as the
`PSL(2, ℝ)`-conjugacy quotient of marked cocompact Fuchsian surface representations
`Orientable g 0 →* PSL(2, ℝ)`. -/
def TeichmullerSpace {g : ℕ} (hg : 2 ≤ g) : Type :=
  Quotient (teichmullerSetoid hg)

namespace TeichmullerSpace

/-- Quotient projection into `TeichmullerSpace hg`. -/
def mk {g : ℕ} {hg : 2 ≤ g}
    (ρ : { ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) :
    TeichmullerSpace hg :=
  Quotient.mk (teichmullerSetoid hg) ρ

/-- Surjectivity of `TeichmullerSpace.mk`. -/
theorem mk_surjective {g : ℕ} (hg : 2 ≤ g) : Function.Surjective (mk (hg := hg)) :=
  Quotient.mk_surjective

/-- Induction principle on `TeichmullerSpace hg`. -/
@[elab_as_elim]
theorem ind {g : ℕ} {hg : 2 ≤ g} {motive : TeichmullerSpace hg → Prop}
    (h : ∀ ρ, motive (mk ρ)) (q : TeichmullerSpace hg) : motive q :=
  Quotient.ind h q

/-- Existence of a representative representation for every point of `TeichmullerSpace hg`. -/
theorem exists_rep {g : ℕ} {hg : 2 ≤ g} (q : TeichmullerSpace hg) :
    ∃ ρ : { ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
      mk ρ = q :=
  mk_surjective hg q

/-- Descent of a `PSL(2, ℝ)`-conjugacy invariant map out of `TeichmullerSpace hg`. -/
def lift {g : ℕ} {hg : 2 ≤ g} {Y : Type*}
    (F : { ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ } → Y)
    (hF : ∀ ρ₁ ρ₂, (∃ h : PSL(2, ℝ), ∀ a, ρ₂.val a = h * ρ₁.val a * h⁻¹) → F ρ₁ = F ρ₂)
    (q : TeichmullerSpace hg) : Y :=
  Quotient.lift F hF q

/-- Evaluation of `TeichmullerSpace.lift` on `TeichmullerSpace.mk`. -/
@[simp, grind =]
theorem lift_mk {g : ℕ} {hg : 2 ≤ g} {Y : Type*}
    (F : { ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ } → Y)
    (hF : ∀ ρ₁ ρ₂, (∃ h : PSL(2, ℝ), ∀ a, ρ₂.val a = h * ρ₁.val a * h⁻¹) → F ρ₁ = F ρ₂)
    (ρ : { ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) :
    lift F hF (mk ρ) = F ρ := by
  rfl

/-- Equality criterion in `TeichmullerSpace hg`: conjugacy by `PSL(2, ℝ)`. -/
theorem mk_eq_mk_iff {g : ℕ} {hg : 2 ≤ g}
    {ρ₁ ρ₂ : { ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ) //
      IsFuchsianSurfaceRep hg ρ }} :
    mk ρ₁ = mk ρ₂ ↔ ∃ h : PSL(2, ℝ), ∀ a, ρ₂.val a = h * ρ₁.val a * h⁻¹ :=
  Quotient.eq (r := teichmullerSetoid hg)

/-- The canonical basepoint of `TeichmullerSpace hg`. -/
def basepoint {g : ℕ} (hg : 2 ≤ g) : TeichmullerSpace hg :=
  mk ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩

instance instNonempty {g : ℕ} (hg : 2 ≤ g) : Nonempty (TeichmullerSpace hg) :=
  ⟨basepoint hg⟩

/-- Pointwise convergence subspace topology on marked Fuchsian surface representations. -/
local instance instTopologicalSpaceFuchsianRepSub {g : ℕ} (hg : 2 ≤ g) :
    TopologicalSpace { ρ : TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ) //
      IsFuchsianSurfaceRep hg ρ } :=
  TopologicalSpace.induced (fun ρ a ↦ ρ.val a) Pi.topologicalSpace

/-- Quotient topology on `TeichmullerSpace hg` induced by the pointwise convergence topology on
representations `Orientable g 0 →* PSL(2, ℝ)`. -/
instance instTopologicalSpace {g : ℕ} (hg : 2 ≤ g) : TopologicalSpace (TeichmullerSpace hg) :=
  TopologicalSpace.coinduced (mk (hg := hg)) inferInstance

/-- `TeichmullerSpace.mk` is continuous. -/
theorem continuous_mk {g : ℕ} {hg : 2 ≤ g} :
    Continuous (mk (hg := hg)) :=
  continuous_coinduced_rng

/-- `TeichmullerSpace.mk` is a quotient map. -/
theorem isQuotientMap_mk {g : ℕ} {hg : 2 ≤ g} :
    IsQuotientMap (mk (hg := hg)) :=
  ⟨⟨rfl⟩, mk_surjective hg⟩

/-- Continuity criterion for maps out of `TeichmullerSpace hg`. -/
theorem continuous_lift {g : ℕ} {hg : 2 ≤ g} {Y : Type*} [TopologicalSpace Y]
    {F : (TauCeti.SurfaceGroup.Orientable g 0 →* PSL(2, ℝ)) → Y}
    (hF_conj : ∀ ρ₁ ρ₂, IsFuchsianSurfaceRep hg ρ₁ → IsFuchsianSurfaceRep hg ρ₂ →
      (∃ h : PSL(2, ℝ), ∀ a, ρ₂ a = h * ρ₁ a * h⁻¹) → F ρ₁ = F ρ₂)
    (hF_cont : ∃ Φ : (TauCeti.SurfaceGroup.Orientable g 0 → PSL(2, ℝ)) → Y,
      Continuous Φ ∧ ∀ ρ, F ρ = Φ ρ) :
    Continuous (lift (hg :=
        hg) (fun r ↦ F r.val) fun r₁ r₂ h ↦ hF_conj r₁.val r₂.val r₁.property r₂.property h) := by
  obtain ⟨Φ, hΦ_cont, hΦ_eq⟩ := hF_cont
  refine isQuotientMap_mk.continuous_iff.mpr ?_
  have heq : (lift (hg := hg) (fun r ↦ F r.val)
      (fun r₁ r₂ h ↦ hF_conj r₁.val r₂.val r₁.property r₂.property h) ∘ mk) =
          fun r ↦ Φ (fun a ↦ r.val a) :=
    funext fun r ↦ hΦ_eq r.val
  rw [heq]
  exact hΦ_cont.comp continuous_induced_dom

end TeichmullerSpace

end Representations

end Fuchsian
