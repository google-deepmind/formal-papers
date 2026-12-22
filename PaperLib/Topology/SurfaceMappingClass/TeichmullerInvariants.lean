module

public import PaperLib.Geometry.Hyperbolic.CollarInequality
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxis
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicPants
public import PaperLib.Topology.SurfaceMappingClass.TeichmullerSpace
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import PaperLib.Topology.JordanCurve.ArcCrossing
import PaperLib.Topology.SurfaceMappingClass.BlockSpanCurves
import PaperLib.Topology.SurfaceMappingClass.BlockSpanInjective
import PaperLib.Topology.SurfaceMappingClass.DiskChordGeometry
import PaperLib.Topology.SurfaceMappingClass.EquivariantNonLinking
import PaperLib.Topology.SurfaceMappingClass.IdealBoundaryMap
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Conjugacy Invariants, Intersection Angles, Simple Curves, and Collar Bounds on Teichmüller Space

This module develops global geometric invariants on `Fuchsian.TeichmullerSpace` for closed
orientable hyperbolic surfaces of genus `g ≥ 2`:

1. **Conjugacy-invariant functions on `TeichmullerSpace hg`**:
   `traceSq`, `absTrace`, `lengthFn`, and `commutatorTraceFn`, together with continuity,
   hyperbolic trace-length identities, and the projective Fricke relation.
2. **Boundary topological invariance of axis intersections and intersection angles**:
   `axesIntersect`, `axesIntersect_mk_iff_basepoint`, `axesIntersect_iff_basepoint`,
   oriented angle `angleFn ∈ (0, 2π)`, unoriented angle `unorientedAngleFn ∈ (0, π)`,
   sine-squared and trace-cosine formulas, continuity of `unorientedAngleFn`, and exact relations
   between `angleFn` and `unorientedAngleFn`.
3. **Simple closed geodesic elements, Buser's collar inequality, and thin parts**:
   `IsSimpleElt`, `isSimpleElt_iff_simpleAxis_rep`, simplicity of standard cuffs
   (`isSimpleElt_standardCuff`) and handle duals (`isSimpleElt_handleDual`), Buser's collar
   inequality `buserCollar_lengthFn`, `thinPart`, `buserCollar_of_mem_thinPart`, and explicit
   basepoint intersection witnesses `nonempty_angle_spectrum_basepoint`.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric MulAction OnePoint Real Set Subgroup TauCeti TauCeti.SurfaceGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Fuchsian

namespace TeichmullerSpace

/-! ### 1. Conjugacy-Invariant Functions on `TeichmullerSpace hg` -/

section ConjugacyInvariants

/-- Squared trace `tr(ρ(a))^2` on `TeichmullerSpace hg`. -/
def traceSq {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) : ℝ :=
  lift (fun r ↦ pslTraceSq (r.val a)) (fun _ _ ⟨_, hh⟩ ↦ by rw [hh a, pslTraceSq_conj]) X

/-- Definitional unfolding of `traceSq`. -/
theorem traceSq_def {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) :
    traceSq X a = lift (fun r ↦ pslTraceSq (r.val a))
      (fun _ _ ⟨_, hh⟩ ↦ by rw [hh a, pslTraceSq_conj]) X := by rfl

/-- Evaluation of `traceSq` on a marked Fuchsian surface representation. -/
@[simp, grind =] theorem traceSq_mk {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) : traceSq (mk r) a = pslTraceSq (r.val a) := by rw [traceSq_def, lift_mk]

/-- `traceSq X 1 = 4`. -/
@[simp, grind =] theorem traceSq_one {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) :
    traceSq X 1 = 4 := ind (fun _ ↦ by rw [traceSq_mk, map_one, pslTraceSq_one]) X

/-- `traceSq` is invariant under inversion in `Orientable g 0`. -/
@[simp, grind =] theorem traceSq_inv {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a : Orientable g 0) : traceSq X a⁻¹ = traceSq X a :=
  ind (fun _ ↦ by rw [traceSq_mk, traceSq_mk, map_inv, pslTraceSq_inv]) X

/-- `traceSq` is invariant under conjugation in `Orientable g 0`. -/
theorem traceSq_conj {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (c a : Orientable g 0) :
    traceSq X (c * a * c⁻¹) = traceSq X a :=
  ind (fun _ ↦ by rw [traceSq_mk, traceSq_mk, map_mul, map_mul, map_inv, pslTraceSq_conj]) X

/-- `traceSq X (a₁ * a₂) = traceSq X (a₂ * a₁)`. -/
theorem traceSq_mul_comm {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a₁ a₂ : Orientable g 0) :
    traceSq X (a₁ * a₂) = traceSq X (a₂ * a₁) :=
  ind (fun _ ↦ by rw [traceSq_mk, traceSq_mk, map_mul, map_mul, pslTraceSq_mul_comm]) X

/-- For every nontrivial `a`, `4 < traceSq X a`. -/
theorem four_lt_traceSq {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    {a : Orientable g 0} (ha : a ≠ 1) : 4 < traceSq X a := ind (fun r ↦ by
  rw [traceSq_mk, four_lt_pslTraceSq_iff_isHyperbolic]; exact r.property.isHyperbolic_of_ne_one
      ha) X

/-- For every `a`, `4 ≤ traceSq X a`. -/
theorem four_le_traceSq {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) :
    4 ≤ traceSq X a :=
  by classical exact if ha : a = 1 then ha ▸ (traceSq_one X).ge else (four_lt_traceSq X ha).le

/-- Continuity of `traceSq · a` on `TeichmullerSpace hg`. -/
theorem continuous_traceSq {g : ℕ} (hg : 2 ≤ g) (a : Orientable g 0) :
    Continuous (fun X : TeichmullerSpace hg ↦ traceSq X a) :=
  continuous_lift (hg := hg) (F := fun ρ : Orientable g 0 →* PSL(2, ℝ) ↦ pslTraceSq (ρ a))
    (fun _ _ _ _ ⟨_, hh⟩ ↦ by rw [hh a, pslTraceSq_conj])
    ⟨_, continuous_pslTraceSq.comp (continuous_apply a), fun _ ↦ rfl⟩

/-- Absolute trace `|tr(ρ(a))|` on `TeichmullerSpace hg`. -/
def absTrace {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) : ℝ :=
  Real.sqrt (traceSq X a)

/-- Definitional unfolding of `absTrace`. -/
theorem absTrace_def {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) :
    absTrace X a = Real.sqrt (traceSq X a) := by rfl

/-- Evaluation of `absTrace` on a marked Fuchsian surface representation. -/
@[simp, grind =] theorem absTrace_mk {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) (a : Orientable g 0) :
    absTrace (mk r) a = pslAbsTrace (r.val a) := by rw [absTrace_def, traceSq_mk, pslAbsTrace_def]

/-- `absTrace X 1 = 2`. -/
@[simp, grind =] theorem absTrace_one {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) :
    absTrace X 1 = 2 := by
  rw [absTrace_def, traceSq_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `absTrace` is invariant under inversion in `Orientable g 0`. -/
@[simp, grind =] theorem absTrace_inv {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a : Orientable g 0) : absTrace X a⁻¹ = absTrace X a := by
  rw [absTrace_def, traceSq_inv, ← absTrace_def]

/-- `absTrace X a ^ 2 = traceSq X a`. -/
@[simp, grind =] theorem absTrace_sq {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a : Orientable g 0) : absTrace X a ^ 2 = traceSq X a := by
  rw [absTrace_def, Real.sq_sqrt (by linarith [four_le_traceSq X a])]

/-- `absTrace` is invariant under conjugation in `Orientable g 0`. -/
theorem absTrace_conj {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (c a : Orientable g 0) :
    absTrace X (c * a * c⁻¹) = absTrace X a := by rw [absTrace_def, traceSq_conj, ← absTrace_def]

/-- `absTrace X a` is nonnegative. -/
theorem absTrace_nonneg {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) :
    0 ≤ absTrace X a := by rw [absTrace_def]; exact Real.sqrt_nonneg _

/-- For every nontrivial `a`, `2 < absTrace X a`. -/
theorem two_lt_absTrace {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    {a : Orientable g 0} (ha : a ≠ 1) : 2 < absTrace X a := by
  nlinarith [absTrace_sq X a ▸ four_lt_traceSq X ha, absTrace_nonneg X a]

/-- For every `a`, `2 ≤ absTrace X a`. -/
theorem two_le_absTrace {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) :
    2 ≤ absTrace X a :=
  by classical exact if ha : a = 1 then ha ▸ (absTrace_one X).ge else (two_lt_absTrace X ha).le

/-- Continuity of `absTrace · a` on `TeichmullerSpace hg`. -/
theorem continuous_absTrace {g : ℕ} (hg : 2 ≤ g) (a : Orientable g 0) :
    Continuous (fun X : TeichmullerSpace hg ↦ absTrace X a) :=
  (continuous_traceSq hg a).sqrt

/-- Hyperbolic translation-length function `2 * arcosh (absTrace X a / 2)` on
`TeichmullerSpace hg`. -/
def lengthFn {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) : ℝ :=
  2 * Real.arcosh (absTrace X a / 2)

/-- Definitional unfolding of `lengthFn`. -/
theorem lengthFn_def {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) :
    lengthFn X a = 2 * Real.arcosh (absTrace X a / 2) := by rfl

/-- `lengthFn X 1 = 0`. -/
@[simp, grind =] theorem lengthFn_one {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) :
    lengthFn X 1 = 0 := by
  rw [lengthFn_def, absTrace_one, div_self two_ne_zero, Real.arcosh_zero, mul_zero]

/-- `lengthFn` is invariant under inversion in `Orientable g 0`. -/
@[simp, grind =] theorem lengthFn_inv {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a : Orientable g 0) : lengthFn X a⁻¹ = lengthFn X a := by
  rw [lengthFn_def, absTrace_inv, ← lengthFn_def]

/-- `lengthFn` is invariant under conjugation in `Orientable g 0`. -/
theorem lengthFn_conj {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (c a : Orientable g 0) :
    lengthFn X (c * a * c⁻¹) = lengthFn X a := by rw [lengthFn_def, absTrace_conj, ← lengthFn_def]

/-- For every nontrivial `a`, `0 < lengthFn X a`. -/
theorem lengthFn_pos {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    {a : Orientable g 0} (ha : a ≠ 1) : 0 < lengthFn X a := by
  rw [lengthFn_def]; exact mul_pos two_pos (Real.arcosh_pos (by linarith [two_lt_absTrace X ha]))

/-- `lengthFn X a` is nonnegative. -/
theorem lengthFn_nonneg {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) :
    0 ≤ lengthFn X a :=
  by classical exact if ha : a = 1 then ha ▸ (lengthFn_one X).ge else (lengthFn_pos X ha).le

/-- Evaluation of `lengthFn` on a marked representation for nontrivial `a ≠ 1`. -/
theorem lengthFn_mk {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : a ≠ 1) :
    lengthFn (mk r) a = translationLength (r.property.isHyperbolic_of_ne_one ha) := by
  rw [lengthFn_def, absTrace_mk,
    pslAbsTrace_eq_two_mul_cosh_half_translationLength (r.property.isHyperbolic_of_ne_one ha),
    mul_div_cancel_left₀ _ two_ne_zero,
    Real.arcosh_cosh (div_nonneg (translationLength_pos _).le two_pos.le)]; ring

/-- `lengthFn (mk r) a` agrees with
`Matrix.ProjectiveSpecialLinearGroup.translationLength (r.1 a)` for every `a : Orientable g 0`. -/
theorem lengthFn_mk_eq_pslTranslationLength {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) (a : Orientable g 0) :
    lengthFn (mk r) a = Matrix.ProjectiveSpecialLinearGroup.translationLength (r.val a) := by
  by_cases ha : a = 1
  · subst ha
    rw [lengthFn_one, map_one, Matrix.ProjectiveSpecialLinearGroup.translationLength_one]
  · rw [lengthFn_mk r ha,
      pslTranslationLength_eq_translationLength (r.property.isHyperbolic_of_ne_one ha)]

/-- `absTrace X a = 2 * Real.cosh (lengthFn X a / 2)`. -/
theorem absTrace_eq_two_mul_cosh_half_lengthFn {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a : Orientable g 0) : absTrace X a = 2 * Real.cosh (lengthFn X a / 2) := by
  rw [lengthFn_def, mul_div_cancel_left₀ _ two_ne_zero,
    Real.cosh_arcosh (by linarith [two_le_absTrace X a])]; ring

/-- `traceSq X a = 4 * Real.cosh (lengthFn X a / 2) ^ 2`. -/
theorem traceSq_eq_four_mul_cosh_sq_half_lengthFn {g : ℕ} {hg : 2 ≤ g}
    (X : TeichmullerSpace hg) (a : Orientable g 0) :
    traceSq X a = 4 * Real.cosh (lengthFn X a / 2) ^ 2 := by
  rw [← absTrace_sq, absTrace_eq_two_mul_cosh_half_lengthFn]; ring

/-- `traceSq X a - 4 = 4 * Real.sinh (lengthFn X a / 2) ^ 2`. -/
theorem traceSq_sub_four_eq_four_mul_sinh_sq_half_lengthFn {g : ℕ} {hg : 2 ≤ g}
    (X : TeichmullerSpace hg) (a : Orientable g 0) :
    traceSq X a - 4 = 4 * Real.sinh (lengthFn X a / 2) ^ 2 := by
  rw [traceSq_eq_four_mul_cosh_sq_half_lengthFn]
  linear_combination 4 * Real.cosh_sq_sub_sinh_sq (lengthFn X a / 2)

/-- Continuity of `lengthFn · a` on `TeichmullerSpace hg`. -/
theorem continuous_lengthFn {g : ℕ} (hg : 2 ≤ g) (a : Orientable g 0) :
    Continuous (fun X : TeichmullerSpace hg ↦ lengthFn X a) :=
  continuous_const.mul (Real.continuousOn_arcosh.comp_continuous
    ((continuous_absTrace hg a).div_const 2) fun X ↦ by
      change 1 ≤ absTrace X a / 2; linarith [two_le_absTrace X a])

/-- Commutator trace `tr([ρ(a₁), ρ(a₂)])` on `TeichmullerSpace hg`. -/
def commutatorTraceFn {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : ℝ :=
  lift (fun r ↦ pslCommutatorTrace (r.val a₁) (r.val a₂))
    (fun _ _ ⟨_, hh⟩ ↦ by rw [hh a₁, hh a₂, pslCommutatorTrace_conj]) X

/-- Definitional unfolding of `commutatorTraceFn`. -/
theorem commutatorTraceFn_def {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) :
    commutatorTraceFn X a₁ a₂ = lift (fun r ↦ pslCommutatorTrace (r.val a₁) (r.val a₂))
      (fun _ _ ⟨_, hh⟩ ↦ by rw [hh a₁, hh a₂, pslCommutatorTrace_conj]) X := by rfl

/-- Evaluation of `commutatorTraceFn` on a marked representation. -/
@[simp, grind =] theorem commutatorTraceFn_mk {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a₁ a₂ : Orientable g 0) :
    commutatorTraceFn (mk r) a₁ a₂ = pslCommutatorTrace (r.val a₁) (r.val a₂) := by
  rw [commutatorTraceFn_def, lift_mk]

/-- Symmetry of `commutatorTraceFn`. -/
theorem commutatorTraceFn_swap {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : commutatorTraceFn X a₂ a₁ = commutatorTraceFn X a₁ a₂ :=
  ind (fun _ ↦ by rw [commutatorTraceFn_mk, commutatorTraceFn_mk, pslCommutatorTrace_swap]) X

/-- `commutatorTraceFn X a₁⁻¹ a₂ = commutatorTraceFn X a₁ a₂`. -/
@[simp, grind =] theorem commutatorTraceFn_inv_left {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : commutatorTraceFn X a₁⁻¹ a₂ = commutatorTraceFn X a₁ a₂ :=
  ind (fun _ ↦ by rw [commutatorTraceFn_mk, commutatorTraceFn_mk, map_inv,
    pslCommutatorTrace_inv_left]) X

/-- `commutatorTraceFn X a₁ a₂⁻¹ = commutatorTraceFn X a₁ a₂`. -/
@[simp, grind =] theorem commutatorTraceFn_inv_right {g : ℕ} {hg : 2 ≤ g}
    (X : TeichmullerSpace hg) (a₁ a₂ : Orientable g 0) :
    commutatorTraceFn X a₁ a₂⁻¹ = commutatorTraceFn X a₁ a₂ :=
  ind (fun _ ↦ by rw [commutatorTraceFn_mk, commutatorTraceFn_mk, map_inv,
    pslCommutatorTrace_inv_right]) X

/-- Projective Fricke commutator trace identity on `TeichmullerSpace hg`. -/
theorem two_mul_commutatorTraceFn_eq {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) :
    2 * commutatorTraceFn X a₁ a₂ = 2 * traceSq X a₁ + 2 * traceSq X a₂ +
      traceSq X (a₁ * a₂) + traceSq X (a₁ * a₂⁻¹) - traceSq X a₁ * traceSq X a₂ - 4 :=
  ind (fun r ↦ by
    simp only [commutatorTraceFn_mk, traceSq_mk, map_mul, map_inv]
    exact two_mul_pslCommutatorTrace_eq (r.val a₁) (r.val a₂)) X

/-- Continuity of `commutatorTraceFn · a₁ a₂` on `TeichmullerSpace hg`. -/
theorem continuous_commutatorTraceFn {g : ℕ} (hg : 2 ≤ g) (a₁ a₂ : Orientable g 0) :
    Continuous (fun X : TeichmullerSpace hg ↦ commutatorTraceFn X a₁ a₂) :=
  continuous_lift (hg := hg)
    (F := fun ρ : Orientable g 0 →* PSL(2, ℝ) ↦ pslCommutatorTrace (ρ a₁) (ρ a₂))
    (fun _ _ _ _ ⟨_, hh⟩ ↦ by rw [hh a₁, hh a₂, pslCommutatorTrace_conj])
    ⟨fun Φ : Orientable g 0 → PSL(2, ℝ) ↦ pslCommutatorTrace (Φ a₁) (Φ a₂),
      continuous_pslCommutatorTrace.comp
        ((continuous_apply (ι := Orientable g 0) (A := fun _ ↦ PSL(2, ℝ)) a₁).prodMk
          (continuous_apply (ι := Orientable g 0) (A := fun _ ↦ PSL(2, ℝ)) a₂)),
      fun _ ↦ rfl⟩

end ConjugacyInvariants

/-! ### 2. Boundary Topological Invariance of Axis Intersections & Angles -/

section AxisIntersectionsAngles

/-- Two elements `a₁, a₂ : Orientable g 0` have uniquely intersecting hyperbolic axes at
`X : TeichmullerSpace hg`. -/
def axesIntersect {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : Prop :=
  lift (fun r ↦ AxesIntersect (r.val a₁) (r.val a₂))
    (fun _ _ ⟨_, hh⟩ ↦ propext (by rw [hh a₁, hh a₂, axesIntersect_conj])) X

/-- Definitional unfolding of `axesIntersect`. -/
theorem axesIntersect_def {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) :
    axesIntersect X a₁ a₂ ↔ lift (fun r ↦ AxesIntersect (r.val a₁) (r.val a₂))
      (fun _ _ ⟨_, hh⟩ ↦ propext (by rw [hh a₁, hh a₂, axesIntersect_conj])) X := Iff.rfl

/-- Evaluation of `axesIntersect` on a marked representation. -/
@[simp, grind =] theorem axesIntersect_mk {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a₁ a₂ : Orientable g 0) :
    axesIntersect (mk r) a₁ a₂ ↔ AxesIntersect (r.val a₁) (r.val a₂) := by
  rw [axesIntersect_def, lift_mk]

/-- Symmetry of `axesIntersect`. -/
theorem axesIntersect_symm {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) : axesIntersect X a₂ a₁ := by
  induction X using ind with | _ r => rw [axesIntersect_mk] at h ⊢; exact h.symm

/-- `axesIntersect X a₁ a₂` is symmetric in `a₁, a₂`. -/
theorem axesIntersect_comm {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : axesIntersect X a₁ a₂ ↔ axesIntersect X a₂ a₁ :=
  ⟨axesIntersect_symm, axesIntersect_symm⟩

/-- `axesIntersect X a₁⁻¹ a₂ ↔ axesIntersect X a₁ a₂`. -/
@[simp, grind =] theorem axesIntersect_inv_left {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : axesIntersect X a₁⁻¹ a₂ ↔ axesIntersect X a₁ a₂ :=
  ind (fun _ ↦ by rw [axesIntersect_mk, axesIntersect_mk, map_inv,
    Fuchsian.axesIntersect_inv_left]) X

/-- `axesIntersect X a₁ a₂⁻¹ ↔ axesIntersect X a₁ a₂`. -/
@[simp, grind =] theorem axesIntersect_inv_right {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : axesIntersect X a₁ a₂⁻¹ ↔ axesIntersect X a₁ a₂ :=
  ind (fun _ ↦ by rw [axesIntersect_mk, axesIntersect_mk, map_inv,
    Fuchsian.axesIntersect_inv_right]) X

private lemma not_isHyperbolic_one : ¬ IsHyperbolic (1 : PSL(2, ℝ)) := fun h ↦ by
  have h4 := (four_lt_pslTraceSq_iff_isHyperbolic 1).mpr h
  rw [pslTraceSq_one] at h4; exact lt_irrefl 4 h4

/-- If `axesIntersect X a₁ a₂`, then `a₁ ≠ 1`. -/
theorem axesIntersect_ne_one_left {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) : a₁ ≠ 1 := by
  rintro rfl; induction X using ind with | _ r =>
    rw [axesIntersect_mk, map_one, Fuchsian.axesIntersect_def] at h
    exact not_isHyperbolic_one h.choose

/-- If `axesIntersect X a₁ a₂`, then `a₂ ≠ 1`. -/
theorem axesIntersect_ne_one_right {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) : a₂ ≠ 1 :=
  axesIntersect_ne_one_left (axesIntersect_symm h)

private lemma range_geodesicLine_eq_iff_endpoints_eq {g₁ g₂ : PSL(2, ℝ)} :
    Set.range (geodesicLine g₁) = Set.range (geodesicLine g₂) ↔
      ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • ∞} : Set (OnePoint ℝ)) =
        {g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • ∞} := by
  refine ⟨fun heq ↦ ?_, fun hpair ↦ ?_⟩
  · rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq heq with
      ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty]
    · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty, pslS_smul_zero,
        pslS_smul_infty, Set.pair_comm]
  · have hne : g₁ • ((0 : ℝ) : OnePoint ℝ) ≠ g₁ • (∞ : OnePoint ℝ) :=
      fun h ↦ OnePoint.coe_ne_infty 0 (MulAction.injective g₁ h)
    rcases mem_insert_iff.1 (hpair ▸ mem_insert _ _) with h0 | h0 <;>
      rcases mem_insert_iff.1 (hpair ▸ mem_insert_of_mem _ (mem_singleton _)) with hi | hi
    · exact absurd (h0.trans hi.symm) hne
    · obtain ⟨s, rfl⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq h0.symm hi.symm
      rw [range_geodesicLine_mul_dilation]
    · obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
        (show (g₂ * pslS) • ((0 : ℝ) : OnePoint ℝ) = g₁ • ((0 : ℝ) : OnePoint ℝ) by
          rw [mul_smul, pslS_smul_zero, h0])
        (show (g₂ * pslS) • (∞ : OnePoint ℝ) = g₁ • (∞ : OnePoint ℝ) by
          rw [mul_smul, pslS_smul_infty, hi])
      rw [hs, range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]
    · exact absurd (h0.trans hi.symm) hne

/-- **Topological invariance of axis intersections**: for any marked Fuchsian surface
representation `r`, two elements have intersecting axes under `r.1` if and only if they have
intersecting axes at the canonical basepoint representation `basepointRep hg`. -/
theorem axesIntersect_mk_iff_basepoint {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a₁ a₂ : Orientable g 0) :
    AxesIntersect (r.val a₁) (r.val a₂) ↔
      AxesIntersect (basepointRep hg a₁) (basepointRep hg a₂) := by
  by_cases ha₁ : a₁ = 1
  · subst ha₁; simp [Fuchsian.axesIntersect_def, not_isHyperbolic_one]
  by_cases ha₂ : a₂ = 1
  · subst ha₂; simp [Fuchsian.axesIntersect_def, not_isHyperbolic_one]
  have hρ₁ := r.property.isHyperbolic_of_ne_one ha₁; have hρ₂ :=
      r.property.isHyperbolic_of_ne_one ha₂
  have hγ₁ := (isFuchsianSurfaceRep_basepoint hg).isHyperbolic_of_ne_one ha₁
  have hγ₂ := (isFuchsianSurfaceRep_basepoint hg).isHyperbolic_of_ne_one ha₂
  obtain ⟨F, _, hFeq⟩ := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.2.2.2
  have hrep : ∀ {x : Orientable g 0} (hxγ : IsHyperbolic (basepointRep hg x))
      (hxρ : IsHyperbolic (r.val x)), F (repellingFixedPoint hxγ) = repellingFixedPoint hxρ ∧
        F (attractingFixedPoint hxγ) = attractingFixedPoint hxρ := fun {x} hxγ hxρ ↦ by
    have hxγ' : IsHyperbolic ((hyperbolicSurfaceGroupMulEquiv hg).symm x : PSL(2, ℝ)) := by
      simpa [basepointRep_apply] using hxγ
    exact ⟨by simpa [basepointRep_apply] using
        IsFuchsianSurfaceRep.boundaryMap_repellingFixedPoint hFeq hxγ' hxρ,
      by simpa [basepointRep_apply] using
        IsFuchsianSurfaceRep.boundaryMap_attractingFixedPoint hFeq hxγ' hxρ⟩
  obtain ⟨hrep₁, hatt₁⟩ := hrep hγ₁ hρ₁; obtain ⟨hrep₂, hatt₂⟩ := hrep hγ₂ hρ₂
  have hax_eq :
      (Set.range (geodesicLine (hyperbolicAxis hρ₁)) =
        Set.range (geodesicLine (hyperbolicAxis hρ₂))) ↔
      (Set.range (geodesicLine (hyperbolicAxis hγ₁)) =
        Set.range (geodesicLine (hyperbolicAxis hγ₂))) := by
    simp only [range_geodesicLine_eq_iff_endpoints_eq, hyperbolicAxis_smul_zero,
      hyperbolicAxis_smul_infty, ← hrep₁, ← hatt₁, ← hrep₂, ← hatt₂,
      ← Set.image_pair (F : OnePoint ℝ → OnePoint ℝ), Set.image_eq_image F.injective]
  rw [Fuchsian.axesIntersect_iff hρ₁ hρ₂, Fuchsian.axesIntersect_iff hγ₁ hγ₂]
  by_cases hsame :
      Set.range (geodesicLine (hyperbolicAxis hγ₁)) =
        Set.range (geodesicLine (hyperbolicAxis hγ₂))
  · exact ⟨fun ⟨hne, _⟩ ↦ absurd (hax_eq.mpr hsame) hne, fun ⟨hne, _⟩ ↦ absurd hsame hne⟩
  · have hneρ := mt hax_eq.mp hsame
    have hintρ := TopologicalSpace.geodesicLine_inter_nonempty_iff_endpointsLink hneρ
    have hintγ := TopologicalSpace.geodesicLine_inter_nonempty_iff_endpointsLink hsame
    rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty,
      hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty] at hintρ hintγ
    have hlink := TopologicalSpace.endpointsLink_homeomorph
      (TopologicalSpace.onePointCayleyEquiv.symm.trans
        (F.trans TopologicalSpace.onePointCayleyEquiv))
      (a₁ := TopologicalSpace.onePointCayleyEquiv (repellingFixedPoint hγ₁))
      (a₂ := TopologicalSpace.onePointCayleyEquiv (attractingFixedPoint hγ₁))
      (b₁ := TopologicalSpace.onePointCayleyEquiv (repellingFixedPoint hγ₂))
      (b₂ := TopologicalSpace.onePointCayleyEquiv (attractingFixedPoint hγ₂))
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      hrep₁, hatt₁, hrep₂, hatt₂] at hlink
    simp only [hneρ, hsame, ne_eq, not_false_eq_true, true_and]
    exact hintρ.trans (hlink.trans hintγ.symm)

/-- Axis intersection on `TeichmullerSpace hg` is independent of `X` and agrees with the
basepoint representation `basepointRep hg`. -/
theorem axesIntersect_iff_basepoint {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) :
    axesIntersect X a₁ a₂ ↔ AxesIntersect (basepointRep hg a₁) (basepointRep hg a₂) :=
  ind (fun r ↦ by rw [axesIntersect_mk]; exact axesIntersect_mk_iff_basepoint r a₁ a₂) X

/-- `axesIntersect X a₁ a₂` is independent of the point `X ∈ TeichmullerSpace hg`. -/
theorem axesIntersect_iff_const {g : ℕ} {hg : 2 ≤ g} (X Y : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : axesIntersect X a₁ a₂ ↔ axesIntersect Y a₁ a₂ :=
  (axesIntersect_iff_basepoint X a₁ a₂).trans (axesIntersect_iff_basepoint Y a₁ a₂).symm

/-- Canonical oriented intersection angle in `(0, 2π)` between the hyperbolic axes of `a₁` and
`a₂` at `X : TeichmullerSpace hg` (or `0` when the axes do not intersect). -/
def angleFn {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a₁ a₂ : Orientable g 0) : ℝ :=
  lift (fun r ↦ geodesicAxisIntersectionAngle (r.val a₁) (r.val a₂))
    (fun _ _ ⟨_, hh⟩ ↦ by rw [hh a₁, hh a₂, geodesicAxisIntersectionAngle_conj]) X

/-- Definitional unfolding of `angleFn`. -/
theorem angleFn_def {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a₁ a₂ : Orientable g 0) :
    angleFn X a₁ a₂ = lift (fun r ↦ geodesicAxisIntersectionAngle (r.val a₁) (r.val a₂))
      (fun _ _ ⟨_, hh⟩ ↦ by rw [hh a₁, hh a₂, geodesicAxisIntersectionAngle_conj]) X := by rfl

/-- Evaluation of `angleFn` on a marked representation. -/
@[simp, grind =] theorem angleFn_mk {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a₁ a₂ : Orientable g 0) : angleFn (mk r) a₁ a₂ =
      geodesicAxisIntersectionAngle (r.val a₁) (r.val a₂) := by rw [angleFn_def, lift_mk]

/-- `angleFn X a₁ a₂` vanishes when `¬ axesIntersect X a₁ a₂`. -/
theorem angleFn_eq_zero_of_not {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : ¬ axesIntersect X a₁ a₂) : angleFn X a₁ a₂ = 0 := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; rw [angleFn_mk, geodesicAxisIntersectionAngle_eq_zero_of_not h]

/-- When `axesIntersect X a₁ a₂`, `angleFn X a₁ a₂ ∈ Set.Ioo 0 (2 * π)`. -/
theorem angleFn_mem_Ioo {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    angleFn X a₁ a₂ ∈ Set.Ioo 0 (2 * π) := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; rw [angleFn_mk]; exact geodesicAxisIntersectionAngle_mem_Ioo h

/-- Swapping `a₁` and `a₂` sends `angleFn X a₁ a₂` to `2 * π - angleFn X a₁ a₂`. -/
theorem angleFn_swap {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    angleFn X a₂ a₁ = 2 * π - angleFn X a₁ a₂ := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; rw [angleFn_mk, angleFn_mk, geodesicAxisIntersectionAngle_swap h]

/-- Canonical unoriented intersection angle in `(0, π)` between the hyperbolic axes of `a₁` and
`a₂` at `X : TeichmullerSpace hg` (or `0` when the axes do not intersect). -/
def unorientedAngleFn {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : ℝ :=
  lift (fun r ↦ geodesicAxisUnorientedAngle (r.val a₁) (r.val a₂))
    (fun _ _ ⟨_, hh⟩ ↦ by rw [hh a₁, hh a₂, geodesicAxisUnorientedAngle_conj]) X

/-- Definitional unfolding of `unorientedAngleFn`. -/
theorem unorientedAngleFn_def {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) :
    unorientedAngleFn X a₁ a₂ = lift (fun r ↦ geodesicAxisUnorientedAngle (r.val a₁) (r.val a₂))
      (fun _ _ ⟨_, hh⟩ ↦ by rw [hh a₁, hh a₂, geodesicAxisUnorientedAngle_conj]) X := by rfl

/-- Evaluation of `unorientedAngleFn` on a marked representation. -/
@[simp, grind =] theorem unorientedAngleFn_mk {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a₁ a₂ : Orientable g 0) : unorientedAngleFn (mk r) a₁ a₂ =
      geodesicAxisUnorientedAngle (r.val a₁) (r.val a₂) := by rw [unorientedAngleFn_def, lift_mk]

/-- `unorientedAngleFn X a₁ a₂` vanishes when `¬ axesIntersect X a₁ a₂`. -/
theorem unorientedAngleFn_eq_zero_of_not {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : ¬ axesIntersect X a₁ a₂) : unorientedAngleFn X a₁ a₂ = 0 := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h
    rw [unorientedAngleFn_mk, geodesicAxisUnorientedAngle_eq_zero_of_not h]

/-- When `axesIntersect X a₁ a₂`, `unorientedAngleFn X a₁ a₂ ∈ Set.Ioo 0 π`. -/
theorem unorientedAngleFn_mem_Ioo {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    unorientedAngleFn X a₁ a₂ ∈ Set.Ioo 0 π := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; rw [unorientedAngleFn_mk]
    exact geodesicAxisUnorientedAngle_mem_Ioo h

/-- Symmetry of `unorientedAngleFn`. -/
theorem unorientedAngleFn_comm {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) : unorientedAngleFn X a₁ a₂ = unorientedAngleFn X a₂ a₁ :=
  ind (fun _ ↦ by rw [unorientedAngleFn_mk, unorientedAngleFn_mk,
    geodesicAxisUnorientedAngle_comm]) X

/-- Sine-squared commutator trace formula for `angleFn`. -/
theorem sin_sq_angleFn_eq_commutatorTraceFn {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    Real.sin (angleFn X a₁ a₂) ^ 2 =
      4 * (2 - commutatorTraceFn X a₁ a₂) / ((traceSq X a₁ - 4) * (traceSq X a₂ - 4)) := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; simp only [angleFn_mk, commutatorTraceFn_mk, traceSq_mk]
    exact sin_sq_geodesicAxisIntersectionAngle_eq_commutator_trace h

/-- Trace-cosine formula for `angleFn`. -/
theorem cos_angleFn_eq_traceSq_diff {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    Real.cos (angleFn X a₁ a₂) =
      (traceSq X (a₁ * a₂) - traceSq X (a₁ * a₂⁻¹)) /
        Real.sqrt (traceSq X a₁ * traceSq X a₂ * (traceSq X a₁ - 4) * (traceSq X a₂ - 4)) := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; simp only [angleFn_mk, traceSq_mk, map_mul, map_inv]
    exact cos_geodesicAxisIntersectionAngle_eq_traceSq_diff h

/-- Sine-squared commutator trace formula for `unorientedAngleFn`. -/
theorem sin_sq_unorientedAngleFn_eq_commutatorTraceFn {g : ℕ} {hg : 2 ≤ g}
    {X : TeichmullerSpace hg} {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    Real.sin (unorientedAngleFn X a₁ a₂) ^ 2 =
      4 * (2 - commutatorTraceFn X a₁ a₂) / ((traceSq X a₁ - 4) * (traceSq X a₂ - 4)) := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; simp only [unorientedAngleFn_mk, commutatorTraceFn_mk, traceSq_mk]
    exact sin_sq_geodesicAxisUnorientedAngle_eq_commutator_trace h

/-- Trace-cosine formula for `unorientedAngleFn`. -/
theorem cos_unorientedAngleFn_eq_traceSq_diff {g : ℕ} {hg : 2 ≤ g}
    {X : TeichmullerSpace hg} {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    Real.cos (unorientedAngleFn X a₁ a₂) =
      (traceSq X (a₁ * a₂) - traceSq X (a₁ * a₂⁻¹)) /
        Real.sqrt (traceSq X a₁ * traceSq X a₂ * (traceSq X a₁ - 4) * (traceSq X a₂ - 4)) := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; simp only [unorientedAngleFn_mk, traceSq_mk, map_mul, map_inv]
    exact cos_geodesicAxisUnorientedAngle_eq_traceSq_diff h

/-- Continuity of `unorientedAngleFn · a₁ a₂` on `TeichmullerSpace hg`. -/
theorem continuous_unorientedAngleFn {g : ℕ} (hg : 2 ≤ g) (a₁ a₂ : Orientable g 0) :
    Continuous (fun X : TeichmullerSpace hg ↦ unorientedAngleFn X a₁ a₂) := by
  by_cases hbase : AxesIntersect (basepointRep hg a₁) (basepointRep hg a₂)
  · have hrew : (fun X : TeichmullerSpace hg ↦ unorientedAngleFn X a₁ a₂) = fun X ↦
        Real.arccos ((traceSq X (a₁ * a₂) - traceSq X (a₁ * a₂⁻¹)) /
          Real.sqrt (traceSq X a₁ * traceSq X a₂ * (traceSq X a₁ - 4) * (traceSq X a₂ - 4))) := by
      funext X; have hX := (axesIntersect_iff_basepoint X a₁ a₂).mpr hbase
      have hmem := unorientedAngleFn_mem_Ioo hX
      rw [← cos_unorientedAngleFn_eq_traceSq_diff hX, Real.arccos_cos hmem.1.le hmem.2.le]
    rw [hrew]; refine Continuous.arccos (((continuous_traceSq hg (a₁ * a₂)).sub
      (continuous_traceSq hg (a₁ * a₂⁻¹))).div
        (((((continuous_traceSq hg a₁).mul (continuous_traceSq hg a₂)).mul
          ((continuous_traceSq hg a₁).sub continuous_const)).mul
          ((continuous_traceSq hg a₂).sub continuous_const)).sqrt) fun X ↦ ?_)
    have hX := (axesIntersect_iff_basepoint X a₁ a₂).mpr hbase
    have := four_lt_traceSq X (axesIntersect_ne_one_left hX)
    have := four_lt_traceSq X (axesIntersect_ne_one_right hX)
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  · rw [show (fun X : TeichmullerSpace hg ↦ unorientedAngleFn X a₁ a₂) = fun _ ↦ 0 from funext
      fun X ↦ unorientedAngleFn_eq_zero_of_not
        ((axesIntersect_iff_basepoint X a₁ a₂).not.mpr hbase)]
    exact continuous_const

/-- When `axesIntersect X a₁ a₂`, `angleFn X a₁ a₂ ≠ π`. -/
theorem angleFn_ne_pi {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) : angleFn X a₁ a₂ ≠ π := by
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; rw [angleFn_mk]; intro hpi
    have hcoe := congrArg (fun x : ℝ ↦ (x : Real.Angle)) hpi
    rw [coe_geodesicAxisIntersectionAngle] at hcoe
    exact geodesicAxisAngle_ne_pi_of_axesIntersect h hcoe

/-- Either `unorientedAngleFn X a₁ a₂ = angleFn X a₁ a₂` or
`unorientedAngleFn X a₁ a₂ = 2 * π - angleFn X a₁ a₂`. -/
theorem unorientedAngleFn_eq_angleFn_or_two_pi_sub {g : ℕ} {hg : 2 ≤ g}
    {X : TeichmullerSpace hg} {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    unorientedAngleFn X a₁ a₂ = angleFn X a₁ a₂ ∨
      unorientedAngleFn X a₁ a₂ = 2 * π - angleFn X a₁ a₂ := by
  classical
  induction X using ind with | _ r =>
    rw [axesIntersect_mk] at h; rw [unorientedAngleFn_mk, angleFn_mk,
      geodesicAxisUnorientedAngle_def, geodesicAxisIntersectionAngle_def]
    simp only [h, ↓reduceIte]; split_ifs with h0
    · exact Or.inl (abs_of_nonneg h0)
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h0)]; ring)

/-- When `axesIntersect X a₁ a₂`, `angleFn X a₁ a₂ < π` if and only if
`unorientedAngleFn X a₁ a₂ = angleFn X a₁ a₂`. -/
theorem angleFn_lt_pi_iff {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    angleFn X a₁ a₂ < π ↔ unorientedAngleFn X a₁ a₂ = angleFn X a₁ a₂ := by
  have hu := unorientedAngleFn_mem_Ioo h
  rcases unorientedAngleFn_eq_angleFn_or_two_pi_sub h with heq | heq
  · exact ⟨fun _ ↦ heq, fun _ ↦ heq ▸ hu.2⟩
  · exact ⟨fun _ ↦ absurd (by linarith [hu.2] : False) id,
      fun _ ↦ absurd (by linarith : angleFn X a₁ a₂ = π) (angleFn_ne_pi h)⟩

end AxisIntersectionsAngles

/-! ### 3. Simple Closed Geodesic Elements, Buser Collar Inequality & Thin Part -/

section SimpleElementsCollar

private lemma symm_ne_one {g : ℕ} (hg : 2 ≤ g) {a : Orientable g 0} (ha : a ≠ 1) :
    (hyperbolicSurfaceGroupMulEquiv hg).symm a ≠ 1 :=
  (map_ne_one_iff _ (hyperbolicSurfaceGroupMulEquiv hg).symm.injective).mpr ha

/-- An element `a : Orientable g 0` is **simple** if `a ≠ 1` and its axis under `basepointRep hg`
is a simple closed geodesic axis in `hyperbolicSurfaceGroup hg`. -/
def IsSimpleElt {g : ℕ} (hg : 2 ≤ g) (a : Orientable g 0) : Prop :=
  ∃ ha : a ≠ 1, UpperHalfPlane.IsSimpleAxis (hyperbolicSurfaceGroup hg)
    (isHyperbolic_hyperbolicSurfaceGroup hg
      ((map_ne_one_iff _ (hyperbolicSurfaceGroupMulEquiv hg).symm.injective).mpr ha))

/-- Definitional unfolding of `IsSimpleElt`. -/
theorem isSimpleElt_def {g : ℕ} (hg : 2 ≤ g) (a : Orientable g 0) :
    IsSimpleElt hg a ↔ ∃ ha : a ≠ 1, UpperHalfPlane.IsSimpleAxis (hyperbolicSurfaceGroup hg)
      (isHyperbolic_hyperbolicSurfaceGroup hg
        ((map_ne_one_iff _ (hyperbolicSurfaceGroupMulEquiv hg).symm.injective).mpr ha)) := Iff.rfl

/-- Every simple element is nontrivial. -/
theorem IsSimpleElt.ne_one {g : ℕ} {hg : 2 ≤ g} {a : Orientable g 0}
    (h : IsSimpleElt hg a) : a ≠ 1 := h.1

private lemma zpow_smul_eq_of_smul_eq {G M : Type*} [Group G] [MulAction G M]
    {g : G} {x : M} (h : g • x = x) (n : ℤ) : (g ^ n) • x = x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih => rw [add_comm (m : ℤ) 1, _root_.zpow_add, zpow_one, mul_smul, ih, h]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm, _root_.zpow_add, zpow_neg_one, mul_smul,
      show (g ^ (-(m : ℤ))) • x = x by simpa using ih, inv_smul_eq_iff]; exact h.symm

private lemma isSimpleAxis_inv_iff (Γ : Subgroup PSL(2, ℝ)) {u : PSL(2, ℝ)}
    (hu : IsHyperbolic u) :
    UpperHalfPlane.IsSimpleAxis Γ (isHyperbolic_inv_iff.mpr hu) ↔
      UpperHalfPlane.IsSimpleAxis Γ hu := by
  simp only [isSimpleAxis_iff, range_geodesicLine_hyperbolicAxis_inv hu]

private lemma isSimpleAxis_conj_of_mem {Γ : Subgroup PSL(2, ℝ)} {c u : PSL(2, ℝ)} (hc : c ∈ Γ)
    (hu : IsHyperbolic u) (H : UpperHalfPlane.IsSimpleAxis Γ hu) :
    UpperHalfPlane.IsSimpleAxis Γ (isHyperbolic_conj c hu) := by
  rw [isSimpleAxis_iff] at H ⊢; rw [range_geodesicLine_hyperbolicAxis_conj c hu]; intro δ hδ
  rcases H (c⁻¹ * δ * c) (Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hc) hδ) hc) with heq | hdisj
  · left; simpa only [← mul_smul, mul_inv_cancel, one_smul,
      show c * (c⁻¹ * δ * c) = δ * c by group] using congrArg (c • ·) heq
  · right; rw [Set.disjoint_left] at hdisj ⊢; rintro z ⟨_, ⟨w, hw, rfl⟩, hzw⟩ ⟨w', hw', hzw'⟩
    exact hdisj (a := w') ⟨w, hw, by simp only [mul_smul, hzw, ← hzw', inv_smul_smul]⟩ hw'

/-- `IsSimpleElt` is invariant under inversion in `Orientable g 0`. -/
@[simp, grind =] theorem isSimpleElt_inv {g : ℕ} (hg : 2 ≤ g) (a : Orientable g 0) :
    IsSimpleElt hg a⁻¹ ↔ IsSimpleElt hg a := by
  have hfwd : ∀ x : Orientable g 0, IsSimpleElt hg x → IsSimpleElt hg x⁻¹ := fun x ⟨hx, hs⟩ ↦
    ⟨inv_ne_one.mpr hx, by
      convert (isSimpleAxis_inv_iff (hyperbolicSurfaceGroup hg)
        (isHyperbolic_hyperbolicSurfaceGroup hg (symm_ne_one hg hx))).mpr hs using 2; simp⟩
  exact ⟨fun h ↦ inv_inv a ▸ hfwd a⁻¹ h, hfwd a⟩

/-- `IsSimpleElt` is invariant under conjugation in `Orientable g 0`. -/
theorem isSimpleElt_conj {g : ℕ} (hg : 2 ≤ g) (c a : Orientable g 0) :
    IsSimpleElt hg (c * a * c⁻¹) ↔ IsSimpleElt hg a := by
  have hfwd : ∀ d x : Orientable g 0, IsSimpleElt hg x → IsSimpleElt hg (d * x * d⁻¹) :=
    fun d x ⟨hx, hs⟩ ↦
      ⟨fun h ↦ hx (by simpa [mul_assoc] using congrArg (fun y ↦ d⁻¹ * y * d) h), by
        convert isSimpleAxis_conj_of_mem ((hyperbolicSurfaceGroupMulEquiv hg).symm d).property
          (isHyperbolic_hyperbolicSurfaceGroup hg (symm_ne_one hg hx)) hs using 2
        simp [map_mul, map_inv]⟩
  exact ⟨fun h ↦ by simpa [mul_assoc] using hfwd c⁻¹ (c * a * c⁻¹) h, hfwd c a⟩

/-- **Representation invariance of `IsSimpleElt`**: `a` satisfies `IsSimpleElt hg a` if and only
if `r.1 a` has a simple geodesic axis in `r.1.range` for ANY marked Fuchsian surface
representation `r`. -/
theorem isSimpleElt_iff_simpleAxis_rep {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) :
    IsSimpleElt hg a ↔
      ∃ ha : a ≠ 1, UpperHalfPlane.IsSimpleAxis r.val.range
          (r.property.isHyperbolic_of_ne_one ha) := by
  have hrel : ∀ (ha : a ≠ 1) (c : Orientable g 0),
      let hγa := (isFuchsianSurfaceRep_basepoint hg).isHyperbolic_of_ne_one ha
      let hρa := r.property.isHyperbolic_of_ne_one ha
      (((basepointRep hg c) • Set.range (geodesicLine (hyperbolicAxis hγa)) =
          Set.range (geodesicLine (hyperbolicAxis hγa)) ∨
        Disjoint ((basepointRep hg c) • Set.range (geodesicLine (hyperbolicAxis hγa)))
          (Set.range (geodesicLine (hyperbolicAxis hγa)))) ↔
       ((r.val c) • Set.range (geodesicLine (hyperbolicAxis hρa)) =
          Set.range (geodesicLine (hyperbolicAxis hρa)) ∨
        Disjoint ((r.val c) • Set.range (geodesicLine (hyperbolicAxis hρa)))
          (Set.range (geodesicLine (hyperbolicAxis hρa))))) := by
    intro ha c hγa hρa
    have hcac : c * a * c⁻¹ ≠ 1 :=
      fun h ↦ ha (by simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
    have hγc := (isFuchsianSurfaceRep_basepoint hg).isHyperbolic_of_ne_one hcac
    have hρc := r.property.isHyperbolic_of_ne_one hcac
    have hconjγ : (basepointRep hg c) • Set.range (geodesicLine (hyperbolicAxis hγa)) =
        Set.range (geodesicLine (hyperbolicAxis hγc)) :=
      (range_geodesicLine_hyperbolicAxis_conj (basepointRep hg c) hγa).symm.trans
        (by congr 3; simp [map_mul, map_inv])
    have hconjρ : (r.val c) • Set.range (geodesicLine (hyperbolicAxis hρa)) =
        Set.range (geodesicLine (hyperbolicAxis hρc)) :=
      (range_geodesicLine_hyperbolicAxis_conj (r.val c) hρa).symm.trans
        (by congr 3; simp [map_mul, map_inv])
    have hint := (axesIntersect_mk_iff_basepoint r (c * a * c⁻¹) a).symm
    rw [Fuchsian.axesIntersect_iff hγc hγa, Fuchsian.axesIntersect_iff hρc hρa] at hint
    have hne : ∀ (A B : Set ℍ), (A = B ∨ Disjoint A B) ↔ ¬ (A ≠ B ∧ (A ∩ B).Nonempty) :=
      fun A B ↦ by rw [← Set.not_disjoint_iff_nonempty_inter]; tauto
    rw [hconjγ, hconjρ, hne _ _, hne _ _, hint]
  have hax : ∀ ha : a ≠ 1, Set.range (geodesicLine (hyperbolicAxis
      (isHyperbolic_hyperbolicSurfaceGroup hg (symm_ne_one hg ha)))) =
      Set.range (geodesicLine (hyperbolicAxis
        ((isFuchsianSurfaceRep_basepoint hg).isHyperbolic_of_ne_one ha))) :=
    fun ha ↦ by congr 3; exact (basepointRep_apply hg a).symm
  refine ⟨fun ⟨ha, hs⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, hs⟩ ↦ ⟨ha, ?_⟩⟩ <;> rw [isSimpleAxis_iff] at hs ⊢
  · rintro δ ⟨c, rfl⟩
    have hsc := hs (basepointRep hg c)
      ((basepointRep_apply hg c).symm ▸ ((hyperbolicSurfaceGroupMulEquiv hg).symm c).property)
    rw [hax ha] at hsc; exact (hrel ha c).mp hsc
  · intro δ hδ; let c := hyperbolicSurfaceGroupMulEquiv hg ⟨δ, hδ⟩
    rw [show δ = basepointRep hg c by simp [c, basepointRep_apply], hax ha]
    exact (hrel ha c).mpr (hs (r.val c) ⟨c, rfl⟩)

/-- Every one of the `3g - 3` canonical cuff curves `standardCuff hg k` represents a simple
element in `Orientable g 0`. -/
theorem isSimpleElt_standardCuff {g : ℕ} (hg : 2 ≤ g) (k : Fin (3 * g - 3)) :
    IsSimpleElt hg (hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg k)) := by
  have hne : hyperbolicSurfaceGroupMulEquiv hg (standardCuff hg k) ≠ 1 := fun h ↦
    standardCuff_ne_one hg k ((hyperbolicSurfaceGroupMulEquiv hg).injective (by simpa using h))
  refine ⟨hne, ?_⟩; rw [isSimpleAxis_iff]; intro δ hδ
  let δ' : hyperbolicSurfaceGroup hg := ⟨δ, hδ⟩
  rw [show Set.range (geodesicLine (hyperbolicAxis
      (isHyperbolic_hyperbolicSurfaceGroup hg (symm_ne_one hg hne)))) =
      Set.range (geodesicLine (hyperbolicAxis (standardCuff_isHyperbolic hg k))) by congr 3; simp]
  by_cases hinter : (Set.range (geodesicLine ((δ' : PSL(2, ℝ)) *
      hyperbolicAxis (standardCuff_isHyperbolic hg k))) ∩
      Set.range (geodesicLine (((1 : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) *
        hyperbolicAxis (standardCuff_isHyperbolic hg k)))).Nonempty
  · left; obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (inv_inv δ' ▸
      (Subgroup.zpowers (standardCuff hg k)).inv_mem
        (mul_one δ'⁻¹ ▸ ((standardCuff_axis_inter_iff hg k k δ' 1).mp hinter).2))
    rw [show δ = (standardCuff hg k : PSL(2, ℝ)) ^ n by
      simpa [δ', Subgroup.coe_zpow] using (congrArg Subtype.val hn).symm]
    exact zpow_smul_eq_of_smul_eq
      (smul_range_geodesicLine_hyperbolicAxis (standardCuff_isHyperbolic hg k)) n
  · right; rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    simpa only [smul_range_geodesicLine, Subgroup.coe_one, one_mul] using hinter

/-- Every handle cuff `handleCuff hg j` represents a simple element in `Orientable g 0`. -/
theorem isSimpleElt_handleCuff {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    IsSimpleElt hg (hyperbolicSurfaceGroupMulEquiv hg (handleCuff hg j)) := by
  have hk := isSimpleElt_standardCuff hg ⟨j.val, by omega⟩
  rwa [show standardCuff hg ⟨j.val, by omega⟩ = handleCuff hg j by
    simp [standardCuff_def, j.isLt]] at hk

private lemma handleDual_ne_one {g : ℕ} (hg : 2 ≤ g) (j : Fin g) : handleDual hg j ≠ 1 :=
  fun h1 ↦ not_commute_handleCuff_handleDual hg j (h1 ▸ Commute.one_right _)

private lemma sideChord_lt_bound {g : ℕ} (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    (k.val : ℝ) + 5 / 2 < (4 * g : ℕ) := by
  have : (k.val : ℝ) + 3 ≤ (4 * g : ℕ) := by exact_mod_cast (by omega : k.val + 3 ≤ 4 * g)
  linarith

private lemma commutatorPair_of_mod_four_le_one (g : ℕ) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    (commutatorPair g k).val = k.val + 2 := by simp only [commutatorPair_def]; omega

private def sideChordPath {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    Path (diskToH hg (diskBoundaryPt (4 * g) ((k.val : ℝ) + 1 / 2)))
      ((surfaceSideGen hg k : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) ((k.val : ℝ) + 1 / 2))) :=
  (diskChordPath hg ((k.val : ℝ) + 1 / 2) ((k.val : ℝ) + 5 / 2)).cast rfl <| by
    have h := surfaceSideGen_smul_diskToH hg k ⟨1 / 2, by norm_num, by norm_num⟩
    have hpair : ((commutatorPair g k : Fin (4 * g)) : ℝ) = (k.val : ℝ) + 2 := by
      exact_mod_cast commutatorPair_of_mod_four_le_one g k hk
    rw [h, hpair]; congr 2; change (k.val : ℝ) + 2 + (1 - 1 / 2) = _; ring

private def sideChordCurve {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) : ℝ → ℍ :=
  extendEquivariantPath (surfaceSideGen hg k : PSL(2, ℝ)) (sideChordPath hg k hk)

private lemma continuous_sideChordCurve {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    (hk : k.val % 4 ≤ 1) : Continuous (sideChordCurve hg k hk) :=
  continuous_extendEquivariantPath (sideChordPath hg k hk).continuous <|
    ((sideChordPath hg k hk).target).trans (congrArg _ (sideChordPath hg k hk).source.symm)

private lemma sideChordCurve_add_one {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1)
    (t : ℝ) : sideChordCurve hg k hk (t + 1) =
      (surfaceSideGen hg k : PSL(2, ℝ)) • sideChordCurve hg k hk t :=
  extendEquivariantPath_add_one _ _ t

private lemma sideChordCurve_zero {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    sideChordCurve hg k hk 0 = diskToH hg (diskBoundaryPt (4 * g) ((k.val : ℝ) + 1 / 2)) :=
  (extendEquivariantPath_of_mem_Ico _ _ (u := ⟨0, le_rfl, zero_le_one⟩) (by norm_num)).trans
    (sideChordPath hg k hk).source

private lemma sideChordCurve_one {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    sideChordCurve hg k hk 1 = diskToH hg (diskBoundaryPt (4 * g) ((k.val : ℝ) + 5 / 2)) := by
  have h := sideChordCurve_add_one hg k hk 0; rw [zero_add, sideChordCurve_zero] at h
  refine h.trans ((sideChordPath hg k hk).target.symm.trans ?_)
  dsimp only [sideChordPath]; rw [Path.cast_coe]
  exact (diskChordPath hg ((k.val : ℝ) + 1 / 2) ((k.val : ℝ) + 5 / 2)).target

private def sideChordFootprint (g : ℕ) (k : Fin (4 * g)) : Set (closedBall (0 : ℂ) 1) :=
  Set.range (diskChord (4 * g) ((k.val : ℝ) + 1 / 2) ((k.val : ℝ) + 5 / 2))

private lemma sideChordCurve_eq_smul_diskChord {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    (hk : k.val % 4 ≤ 1) (t : ℝ) : sideChordCurve hg k hk t =
      ((surfaceSideGen hg k ^ ⌊t⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
        diskToH hg (diskChord (4 * g) ((k.val : ℝ) + 1 / 2) ((k.val : ℝ) + 5 / 2)
          ⟨t - (⌊t⌋ : ℝ), sub_nonneg.mpr (Int.floor_le t),
            by linarith [Int.lt_floor_add_one t]⟩) := by
  change extendEquivariantPath _ (sideChordPath hg k hk) t = _
  rw [extendEquivariantPath_eq _ (sideChordPath hg k hk) (n := ⌊t⌋) rfl (u := ⟨t - (⌊t⌋ : ℝ),
    sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩) rfl,
    Subgroup.coe_zpow]
  simp [sideChordPath]

private lemma diskBoundaryPt_not_mem_ball (N : ℕ) (x : ℝ) :
    (diskBoundaryPt N x : ℂ) ∉ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, diskBoundaryPt_eq_exp, Complex.norm_exp_ofReal_mul_I]; exact lt_irrefl 1

private lemma polygonArc_not_mem_ball (N : ℕ) (k : Fin N) (t : Icc (0 : ℝ) 1) :
    (Homeomorph.MappingClassGroup.polygonArc N k t : ℂ) ∉ ball (0 : ℂ) 1 :=
  (diskBoundaryPt_eq_polygonArc N k t) ▸ diskBoundaryPt_not_mem_ball N ((k : ℝ) + (t : ℝ))

private lemma sideChord_endpoints_ne {g : ℕ} (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    diskBoundaryPt (4 * g) ((k.val : ℝ) + 1 / 2) ≠
      diskBoundaryPt (4 * g) ((k.val : ℝ) + 5 / 2) := fun h ↦ by
  linarith [diskBoundaryPt_injective_on (N := 4 * g) (by omega) (by positivity)
    (by linarith [sideChord_lt_bound k hk]) (by positivity) (sideChord_lt_bound k hk) h]

private lemma not_mem_diskChord_of_boundary_ne {N : ℕ} (hN : 0 < N)
    {a b x : ℝ} (ha0 : 0 ≤ a) (haN : a < N) (hb0 : 0 ≤ b) (hbN : b < N)
    (hx0 : 0 ≤ x) (hxN : x < N) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    diskBoundaryPt N x ∉ Set.range (diskChord N a b) := by
  rintro ⟨u, hu⟩; by_cases hu0 : (u : ℝ) = 0
  · rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hu0, diskChord_zero] at hu
    exact hxa (diskBoundaryPt_injective_on hN ha0 haN hx0 hxN hu).symm
  · by_cases hu1 : (u : ℝ) = 1
    · rw [show u = ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext hu1, diskChord_one] at hu
      exact hxb (diskBoundaryPt_injective_on hN hb0 hbN hx0 hxN hu).symm
    · exact diskBoundaryPt_not_mem_ball N x (hu ▸ diskChord_mem_ball
        (fun h ↦ hab (diskBoundaryPt_injective_on hN ha0 haN hb0 hbN h))
        (lt_of_le_of_ne u.property.1 (Ne.symm hu0)) (lt_of_le_of_ne u.property.2 hu1))

private lemma sideChordFootprint_nonVertex {g : ℕ} (k : Fin (4 * g)) (hk : k.val % 4 ≤ 1) :
    ∀ x ∈ sideChordFootprint g k, ∀ m : Fin (4 * g),
      x ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) m ⟨0, le_rfl, zero_le_one⟩ := by
  rintro _ ⟨u, rfl⟩ m heq
  rw [← diskBoundaryPt_eq_polygonArc,
    show ((⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) : ℝ) = 0 from rfl, add_zero] at heq
  have hk' : (k.val : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (k.isLt : k.val + 1 ≤ 4 * g)
  have hpar (c : ℕ) : (m.val : ℝ) ≠ (k.val : ℝ) + (2 * (c : ℝ) + 1) / 2 := fun h ↦ by
    have : 2 * m.val = 2 * k.val + (2 * c + 1) := by
      exact_mod_cast (by push_cast; linarith :
        ((2 * m.val : ℕ) : ℝ) = ((2 * k.val + (2 * c + 1) : ℕ) : ℝ))
    omega
  exact not_mem_diskChord_of_boundary_ne (by omega) (by positivity) (by linarith) (by positivity)
    (sideChord_lt_bound k hk) (by positivity) (Nat.cast_lt.mpr m.isLt) (by linarith)
    (by have := hpar 0; norm_num at this; exact this)
    (by have := hpar 2; norm_num at this; exact this) ⟨u, heq⟩

private lemma sideChord_smul_eq_classification {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    (hk : k.val % 4 ≤ 1) {t : ℝ} {z : closedBall (0 : ℂ) 1} {γ₂ : hyperbolicSurfaceGroup hg}
    (heq : sideChordCurve hg k hk t = (γ₂ : PSL(2, ℝ)) • diskToH hg z) :
    (γ₂ = surfaceSideGen hg k ^ ⌊t⌋ ∧ z ∈ sideChordFootprint g k ∧
        (t = (⌊t⌋ : ℝ) → z = diskBoundaryPt (4 * g) ((k.val : ℝ) + 1 / 2))) ∨
      (t = (⌊t⌋ : ℝ) ∧ γ₂ = surfaceSideGen hg k ^ (⌊t⌋ - 1) ∧
        z = diskBoundaryPt (4 * g) ((k.val : ℝ) + 5 / 2)) := by
  let u : Icc (0 : ℝ) 1 := ⟨t - (⌊t⌋ : ℝ), sub_nonneg.mpr (Int.floor_le t),
    by linarith [Int.lt_floor_add_one t]⟩
  let x := diskChord (4 * g) ((k.val : ℝ) + 1 / 2) ((k.val : ℝ) + 5 / 2) u
  have heq' : ((surfaceSideGen hg k ^ ⌊t⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
      diskToH hg x = (γ₂ : PSL(2, ℝ)) • diskToH hg z :=
    (sideChordCurve_eq_smul_diskChord hg k hk t).symm.trans heq
  have hkN := sideChord_lt_bound k hk
  rcases eq_or_eq_sideGen_of_smul_eq hg (sideChordFootprint_nonVertex k hk x
      (mem_range_self u)) heq' with ⟨rfl, hge⟩ | ⟨m, r, hr0, hr1, hx_arc, hz_pair, hgen⟩
  · refine Or.inl ⟨hge.symm, mem_range_self u, fun htn ↦ ?_⟩; dsimp only [x]
    rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext (by
      change t - (⌊t⌋ : ℝ) = 0; rw [htn, Int.floor_intCast, sub_self]), diskChord_zero]
  · have hu0 : (u : ℝ) = 0 := by
      by_contra hpos
      have hu1 : (u : ℝ) < 1 := by change t - _ < 1; linarith [Int.lt_floor_add_one t]
      exact polygonArc_not_mem_ball (4 * g) m r (hx_arc ▸ diskChord_mem_ball
        (sideChord_endpoints_ne k hk) (lt_of_le_of_ne u.property.1 (Ne.symm hpos)) hu1)
    have hx_pt : x = diskBoundaryPt (4 * g) ((k.val : ℝ) + 1 / 2) := by
      dsimp only [x]; rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hu0, diskChord_zero]
    have hmN : (m.val : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (m.isLt : m.val + 1 ≤ 4 * g)
    have hmk : m = k := by
      rw [hx_pt, ← diskBoundaryPt_eq_polygonArc] at hx_arc
      have hkt := diskBoundaryPt_injective_on (N := 4 * g) (by omega) (by positivity)
        (by linarith) (add_nonneg (Nat.cast_nonneg m.val) hr0.le) (by linarith) hx_arc
      have : k.val < m.val + 1 := by exact_mod_cast (by linarith : (k.val : ℝ) < m.val + 1)
      have : m.val < k.val + 1 := by exact_mod_cast (by linarith : (m.val : ℝ) < k.val + 1)
      exact Fin.ext (by omega)
    rw [hmk] at hgen; refine Or.inr ⟨by change (u : ℝ) = 0 at hu0; linarith, ?_, ?_⟩
    · simpa [mul_assoc, _root_.zpow_sub, zpow_one] using (congrArg (· * (surfaceSideGen hg k)⁻¹)
        (show surfaceSideGen hg k ^ ⌊t⌋ = γ₂ * surfaceSideGen hg k by
          simpa [mul_assoc] using congrArg (γ₂ * ·) hgen)).symm
    · rw [hz_pair, hx_pt, show diskBoundaryPt (4 * g) ((k.val : ℝ) + 1 / 2) =
          Homeomorph.MappingClassGroup.polygonArc (4 * g) k ⟨1 / 2, by norm_num, by norm_num⟩ by
          rw [← diskBoundaryPt_eq_polygonArc],
        diskBoundaryPair_polygonArc hg k (by norm_num) (by norm_num),
        ← diskBoundaryPt_eq_polygonArc, Homeomorph.MappingClassGroup.flipUnit_val,
        commutatorPair_of_mod_four_le_one g k hk]
      congr 1; push_cast; ring

private lemma disjoint_smul_sideChordCurve {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    (hk : k.val % 4 ≤ 1) {γ : hyperbolicSurfaceGroup hg}
    (hγ : ∀ n : ℤ, γ ≠ surfaceSideGen hg k ^ n) :
    Disjoint ((γ : PSL(2, ℝ)) • Set.range (sideChordCurve hg k hk))
      (Set.range (sideChordCurve hg k hk)) := by
  rw [Set.disjoint_left]; rintro _ ⟨_, ⟨t₂, rfl⟩, rfl⟩ ⟨t₁, h12⟩; dsimp only at h12
  have heq : sideChordCurve hg k hk t₁ =
      ((γ * surfaceSideGen hg k ^ ⌊t₂⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
        diskToH hg (diskChord (4 * g) ((k.val : ℝ) + 1 / 2) ((k.val : ℝ) + 5 / 2)
          ⟨t₂ - (⌊t₂⌋ : ℝ), sub_nonneg.mpr (Int.floor_le t₂),
            by linarith [Int.lt_floor_add_one t₂]⟩) := by
    rw [Subgroup.coe_mul, mul_smul, ← sideChordCurve_eq_smul_diskChord hg k hk t₂]; exact h12
  have hsub : ∀ {m : ℤ}, γ * surfaceSideGen hg k ^ ⌊t₂⌋ = surfaceSideGen hg k ^ m → False :=
    fun {m} hge ↦ hγ (m - ⌊t₂⌋) (by
      rw [sub_eq_add_neg, _root_.zpow_add, zpow_neg, ← hge, mul_assoc, mul_inv_cancel, mul_one])
  rcases sideChord_smul_eq_classification hg k hk heq with ⟨hge, _⟩ | ⟨_, hge, _⟩ <;>
    exact hsub hge

private lemma isSimpleAxis_of_disjoint_smul_equivariantCurve {g : ℕ} (hg : 2 ≤ g)
    {γ : hyperbolicSurfaceGroup hg} (hγ : γ ≠ 1) {c : ℝ → ℍ} (hc_cont : Continuous c)
    (hc_eq : ∀ t : ℝ, c (t + 1) = (γ : PSL(2, ℝ)) • c t)
    (hdisj : ∀ δ : hyperbolicSurfaceGroup hg, (∀ n : ℤ, δ ≠ γ ^ n) →
      Disjoint ((δ : PSL(2, ℝ)) • Set.range c) (Set.range c)) :
    UpperHalfPlane.IsSimpleAxis (hyperbolicSurfaceGroup hg)
      (isHyperbolic_hyperbolicSurfaceGroup hg hγ) := by
  have hh := isHyperbolic_hyperbolicSurfaceGroup hg hγ
  rw [isSimpleAxis_iff]; intro δ hδ; let δ' : hyperbolicSurfaceGroup hg := ⟨δ, hδ⟩
  by_cases hpow : ∃ n : ℤ, δ' = γ ^ n
  · obtain ⟨n, hn⟩ := hpow; left
    rw [show δ = (γ : PSL(2, ℝ)) ^ n by
      simpa [δ', Subgroup.coe_zpow] using congrArg Subtype.val hn]
    exact zpow_smul_eq_of_smul_eq (smul_range_geodesicLine_hyperbolicAxis hh) n
  · push Not at hpow
    by_cases hsame : δ • Set.range (geodesicLine (hyperbolicAxis hh)) =
        Set.range (geodesicLine (hyperbolicAxis hh))
    · exact Or.inl hsame
    · right; let γc : hyperbolicSurfaceGroup hg := δ' * γ * δ'⁻¹
      have hγc : γc ≠ 1 := fun h ↦
        hγ (by simpa [γc, mul_assoc] using congrArg (fun x ↦ δ'⁻¹ * x * δ') h)
      have hhc := isHyperbolic_hyperbolicSurfaceGroup hg hγc
      have hconj : Set.range (geodesicLine (hyperbolicAxis hhc)) =
          δ • Set.range (geodesicLine (hyperbolicAxis hh)) :=
        Eq.trans (by congr 3) (range_geodesicLine_hyperbolicAxis_conj δ hh)
      have hfp : Disjoint ({repellingFixedPoint hh, attractingFixedPoint hh} : Set (OnePoint ℝ))
          {repellingFixedPoint hhc, attractingFixedPoint hhc} := by
        rw [Set.disjoint_left]; intro ξ hξ1 hξ2
        have hpair := (commute_and_eq_fixedPoints_of_shared_fixedPoint (hyperbolicSurfaceGroup hg)
          hγ hγc ((smul_eq_self_iff_of_isHyperbolic hh ξ).mpr hξ1)
          ((smul_eq_self_iff_of_isHyperbolic hhc ξ).mpr hξ2)).2.1
        exact hsame (hconj.symm.trans (range_geodesicLine_eq_iff_endpoints_eq.mpr (by
          rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty,
            hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty]; convert hpair)).symm)
      have hd_ax := ((areUltraparallel_iff_disjoint _ _).mp
        (areUltraparallel_of_disjoint_equivariant_curves hh hhc hfp hc_cont hc_eq
          (c₂ := fun t ↦ δ • c t) (hc_cont.const_smul δ)
          (fun t ↦ by rw [hc_eq, ← mul_smul, ← mul_smul]; congr 1; simp [γc, δ', mul_assoc])
          (by simpa only [Set.smul_set_range] using (hdisj δ' hpow).symm))).1
      rw [hconj] at hd_ax; exact hd_ax.symm

/-- Every handle dual `handleDual hg j` represents a simple element in `Orientable g 0`. -/
theorem isSimpleElt_handleDual {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    IsSimpleElt hg (hyperbolicSurfaceGroupMulEquiv hg (handleDual hg j)) := by
  have hne : hyperbolicSurfaceGroupMulEquiv hg (handleDual hg j) ≠ 1 := fun h ↦
    handleDual_ne_one hg j ((hyperbolicSurfaceGroupMulEquiv hg).injective (by simpa using h))
  refine ⟨hne, ?_⟩; let k₁ : Fin (4 * g) := ⟨4 * j.val + 1, by omega⟩
  have hk₁ : k₁.val % 4 ≤ 1 := by dsimp [k₁]; omega
  have hgen : surfaceSideGen hg k₁ = handleDual hg j := (handleDual_def hg j).symm
  have hs := isSimpleAxis_of_disjoint_smul_equivariantCurve hg (handleDual_ne_one hg j)
    (continuous_sideChordCurve hg k₁ hk₁)
    (fun t ↦ by simpa [hgen] using sideChordCurve_add_one hg k₁ hk₁ t)
    (fun δ hδ ↦ disjoint_smul_sideChordCurve hg k₁ hk₁ (fun n h ↦ hδ n (by rwa [← hgen])))
  convert hs using 2; simp

/-- **Buser's collar inequality on Teichmüller space**: if `a₁` is simple (`IsSimpleElt hg a₁`)
and `axesIntersect X a₁ a₂`, then
`1 ≤ Real.sinh (lengthFn X a₁ / 2) * Real.sinh (lengthFn X a₂ / 2)`. -/
theorem buserCollar_lengthFn {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (hsimple : IsSimpleElt hg a₁) (hinter : axesIntersect X a₁ a₂) :
    1 ≤ Real.sinh (lengthFn X a₁ / 2) * Real.sinh (lengthFn X a₂ / 2) := by
  induction X using ind with | _ r =>
    obtain ⟨ha₁, hsimpr⟩ := (isSimpleElt_iff_simpleAxis_rep r a₁).mp hsimple
    rw [axesIntersect_mk, Fuchsian.axesIntersect_def] at hinter
    obtain ⟨h₁, h₂, hne, z, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hinter
    have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
    have htf : ∀ u ∈ r.val.range, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1 := by
      rintro u ⟨a, rfl⟩ n hn hpow; by_cases ha : a = 1
      · subst ha; simp
      · exact absurd (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
          (TauCeti.UpperHalfPlane.not_isOfFinOrder_of_isHyperbolic
            (r.property.isHyperbolic_of_ne_one ha))
    have hbus := UpperHalfPlane.buserCollar_sinh_mul_sinh_ge_one r.val.range htf
      ⟨a₁, rfl⟩ ⟨a₂, rfl⟩ h₁ h₂ hsimpr (ht₁.trans ht₂.symm) hne
    rwa [← lengthFn_mk_eq_pslTranslationLength r a₁,
      ← lengthFn_mk_eq_pslTranslationLength r a₂] at hbus

/-- Explicit collar width lower bound on intersecting curves. -/
theorem two_mul_arsinh_le_lengthFn_of_axesIntersect {g : ℕ} {hg : 2 ≤ g}
    {X : TeichmullerSpace hg} {a₁ a₂ : Orientable g 0}
    (hsimple : IsSimpleElt hg a₁) (hinter : axesIntersect X a₁ a₂) :
    2 * Real.arsinh (1 / Real.sinh (lengthFn X a₁ / 2)) ≤ lengthFn X a₂ := by
  have hpos₁ : 0 < Real.sinh (lengthFn X a₁ / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (lengthFn_pos X hsimple.ne_one))
  linarith [show Real.arsinh (1 / Real.sinh (lengthFn X a₁ / 2)) ≤ lengthFn X a₂ / 2 by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact (div_le_iff₀' hpos₁).mpr (buserCollar_lengthFn hsimple hinter)]

/-- The `ε`-thin part of `TeichmullerSpace hg`: marked surfaces admitting a simple closed
geodesic of length strictly less than `ε`. -/
def thinPart {g : ℕ} (hg : 2 ≤ g) (ε : ℝ) : Set (TeichmullerSpace hg) :=
  {X | ∃ a, IsSimpleElt hg a ∧ lengthFn X a < ε}

/-- Definitional unfolding of `thinPart`. -/
theorem thinPart_def {g : ℕ} (hg : 2 ≤ g) (ε : ℝ) :
    thinPart hg ε = {X | ∃ a, IsSimpleElt hg a ∧ lengthFn X a < ε} := by rfl

/-- Membership characterization for `thinPart`. -/
@[simp, grind =] theorem mem_thinPart_iff {g : ℕ} {hg : 2 ≤ g} {ε : ℝ} {X : TeichmullerSpace hg} :
    X ∈ thinPart hg ε ↔ ∃ a, IsSimpleElt hg a ∧ lengthFn X a < ε := Iff.rfl

/-- Monotonicity of `thinPart hg ε` in `ε`. -/
theorem thinPart_mono {g : ℕ} (hg : 2 ≤ g) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    thinPart hg ε₁ ⊆ thinPart hg ε₂ := fun _ ⟨a, hs, hlt⟩ ↦ ⟨a, hs, lt_of_lt_of_le hlt h⟩

/-- For `ε ≤ 0`, `thinPart hg ε` is empty. -/
theorem thinPart_nonpos_eq_empty {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : ε ≤ 0) :
    thinPart hg ε = ∅ := by
  ext X; simp only [mem_thinPart_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun a hs ↦ not_lt.mpr (le_trans hε (lengthFn_pos X hs.ne_one).le)

/-- **Collar inequality on the thin part**: if `a₁` is simple with `lengthFn X a₁ < ε`, then
any `a₂` intersecting `a₁` satisfies `1 ≤ Real.sinh (ε / 2) * Real.sinh (lengthFn X a₂ / 2)`. -/
theorem buserCollar_of_mem_thinPart {g : ℕ} {hg : 2 ≤ g} {ε : ℝ}
    {X : TeichmullerSpace hg} {a₁ a₂ : Orientable g 0}
    (hsimple : IsSimpleElt hg a₁) (hlt : lengthFn X a₁ < ε) (hinter : axesIntersect X a₁ a₂) :
    1 ≤ Real.sinh (ε / 2) * Real.sinh (lengthFn X a₂ / 2) :=
  (buserCollar_lengthFn hsimple hinter).trans (mul_le_mul_of_nonneg_right
    (Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right hlt.le two_pos.le))
    (Real.sinh_pos_iff.mpr (half_pos (lengthFn_pos X (axesIntersect_ne_one_right hinter)))).le)

/-- Existential collar bound for every `X ∈ thinPart hg ε`. -/
theorem exists_buserCollar_of_mem_thinPart {g : ℕ} {hg : 2 ≤ g} {ε : ℝ}
    {X : TeichmullerSpace hg} (hX : X ∈ thinPart hg ε) :
    ∃ a₁, IsSimpleElt hg a₁ ∧ lengthFn X a₁ < ε ∧
      ∀ a₂, axesIntersect X a₁ a₂ → 1 ≤ Real.sinh (ε / 2) * Real.sinh (lengthFn X a₂ / 2) :=
  let ⟨a₁, hs, hlt⟩ := hX; ⟨a₁, hs, hlt, fun _ hinter ↦ buserCollar_of_mem_thinPart hs hlt hinter⟩

private def forwardRayPath {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) (t₀ : ℝ) :
    Path (discCoordinate UpperHalfPlane.I (c t₀))
      (cayleyBoundary (attractingFixedPoint hg) : ℂ) where
  toFun u := if u = 1 then (cayleyBoundary (attractingFixedPoint hg) : ℂ)
    else discCoordinate UpperHalfPlane.I (c (t₀ + (u : ℝ) / (1 - (u : ℝ))))
  source' := by simp
  target' := by simp
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro u; by_cases hu1 : u = 1
    · subst hu1
      have hden : Tendsto (fun v : unitInterval ↦ 1 - (v : ℝ))
          (𝓝[≠] (1 : unitInterval)) (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.2 ⟨by
        simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((continuous_subtypeVal.tendsto (1 : unitInterval)).mono_left nhdsWithin_le_nhds),
        by filter_upwards [self_mem_nhdsWithin] with v hv1
           exact sub_pos.2 (lt_of_le_of_ne v.property.2 fun h ↦ hv1 (Subtype.ext h))⟩
      have htop : Tendsto (fun v : unitInterval ↦ t₀ + (v : ℝ) / (1 - (v : ℝ)))
          (𝓝[≠] (1 : unitInterval)) atTop := tendsto_const_nhds.add_atTop
        ((((continuous_subtypeVal.tendsto (1 : unitInterval)).mono_left
          nhdsWithin_le_nhds).pos_mul_atTop zero_lt_one
            (tendsto_inv_nhdsGT_zero.comp hden)).congr fun _ ↦ (div_eq_mul_inv _ _).symm)
      rw [continuousAt_iff_punctured_nhds]; simp only [↓reduceIte]
      exact ((tendsto_discCoordinate_I_equivariant_atTop hg hc_cont hc_eq).comp htop).congr'
        (by filter_upwards [self_mem_nhdsWithin] with v hv1; simp [mem_compl_singleton_iff.1 hv1])
    · exact ((continuous_discCoordinate UpperHalfPlane.I).continuousAt.comp
        (hc_cont.continuousAt.comp ((continuousAt_const (y := t₀)).add
          (continuous_subtypeVal.continuousAt.div
            ((continuousAt_const (y := (1 : ℝ))).sub continuous_subtypeVal.continuousAt)
            (sub_ne_zero.2 fun h ↦ hu1 (Subtype.ext h.symm)))))).congr
        (by filter_upwards [isOpen_ne.mem_nhds hu1] with v hv1; simp [hv1])

private lemma range_symm_mem {α : Type*} [TopologicalSpace α] {a b : α} {P : Path a b} {z : α}
    (hz : z ∈ Set.range P.symm) : z ∈ Set.range P :=
  let ⟨u, hu⟩ := hz; ⟨unitInterval.symm u, by simpa [Path.symm_apply] using hu⟩

private lemma forwardRayPath_range_subset {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc : Continuous c) (hce : ∀ t, c (t + 1) = g • c t) (t₀ : ℝ) (z : ℂ)
    (hz : z ∈ Set.range (forwardRayPath hg hc hce t₀)) :
    z = (cayleyBoundary (attractingFixedPoint hg) : ℂ) ∨
      z ∈ discCoordinate UpperHalfPlane.I '' (c '' Ici t₀) := by
  obtain ⟨v, rfl⟩ := hz; by_cases hv : v = 1
  · left; rw [hv]; exact (forwardRayPath hg hc hce t₀).target
  · right; simp only [forwardRayPath, Path.coe_mk_mk, hv, ↓reduceIte]
    have hdiv : 0 ≤ (v : ℝ) / (1 - (v : ℝ)) := div_nonneg v.property.1
      (sub_pos.2 (lt_of_le_of_ne v.property.2 fun h ↦ hv (Subtype.ext h))).le
    exact ⟨c (t₀ + (v : ℝ) / (1 - (v : ℝ))), ⟨_, by change t₀ ≤ _; linarith, rfl⟩, rfl⟩

private def backwardRayPath {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) (t₀ : ℝ) :
    Path (cayleyBoundary (repellingFixedPoint hg) : ℂ) (discCoordinate UpperHalfPlane.I (c t₀)) :=
  (forwardRayPath (isHyperbolic_inv_iff.2 hg) (c := fun t ↦ c (-t)) (hc_cont.comp continuous_neg)
    (fun t ↦ by have h := hc_eq (-t - 1); rw [show -t - 1 + 1 = -t by ring] at h
                rw [show -(t + 1) = -t - 1 by ring, h, inv_smul_smul]) (-t₀)).symm.cast
    (by rw [attractingFixedPoint_inv]) (by rw [neg_neg])

private lemma backwardRayPath_range_subset {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc : Continuous c) (hce : ∀ t, c (t + 1) = g • c t) (t₀ : ℝ) (z : ℂ)
    (hz : z ∈ Set.range (backwardRayPath hg hc hce t₀)) :
    z = (cayleyBoundary (repellingFixedPoint hg) : ℂ) ∨
      z ∈ discCoordinate UpperHalfPlane.I '' (c '' Iic t₀) := by
  dsimp only [backwardRayPath] at hz; rw [Path.cast_coe] at hz
  rcases forwardRayPath_range_subset _ _ _ (-t₀) _ (range_symm_mem hz) with
    h | ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  · left; rwa [attractingFixedPoint_inv] at h
  · right; exact ⟨c (-s), ⟨-s, neg_le.1 hs, rfl⟩, rfl⟩

private lemma commute_of_zpow_eq_zpow {g : ℕ} (hg : 2 ≤ g) {γ₀ γ₁ : hyperbolicSurfaceGroup hg}
    (hγ₀ : γ₀ ≠ 1) (hγ₁ : γ₁ ≠ 1) {n m : ℤ} (hn : n ≠ 0) (heq : γ₀ ^ n = γ₁ ^ m) :
    γ₀ * γ₁ = γ₁ * γ₀ := by
  have h₀ := isHyperbolic_hyperbolicSurfaceGroup hg hγ₀
  have h₁ := isHyperbolic_hyperbolicSurfaceGroup hg hγ₁
  have hpow₀ : γ₀ ^ n ≠ 1 := fun h ↦ hn ((zpow_eq_one_iff_of_isHyperbolic h₀ n).mp
    (by simpa [Subgroup.coe_zpow] using congrArg Subtype.val h))
  have h0fix : (γ₀ ^ n : PSL(2, ℝ)) • attractingFixedPoint h₀ = attractingFixedPoint h₀ := by
    simpa [Subgroup.coe_zpow] using zpow_smul_eq_of_smul_eq (smul_attractingFixedPoint h₀) n
  have h1fix : (γ₀ ^ n : PSL(2, ℝ)) • attractingFixedPoint h₁ = attractingFixedPoint h₁ := by
    rw [← Subgroup.coe_zpow, heq, Subgroup.coe_zpow]
    exact zpow_smul_eq_of_smul_eq (smul_attractingFixedPoint h₁) m
  have hpair₀ := (commute_and_eq_fixedPoints_of_shared_fixedPoint (hyperbolicSurfaceGroup hg)
    hγ₀ hpow₀ (smul_attractingFixedPoint h₀) h0fix).2.1
  have hγ₀_fix_att₁ : (γ₀ : PSL(2, ℝ)) • attractingFixedPoint h₁ = attractingFixedPoint h₁ := by
    rw [smul_eq_self_iff_of_isHyperbolic h₀]
    have hmem : attractingFixedPoint h₁ ∈
        ({repellingFixedPoint (isHyperbolic_of_cocompact_free (hyperbolicSurfaceGroup hg) hpow₀),
          attractingFixedPoint (isHyperbolic_of_cocompact_free (hyperbolicSurfaceGroup hg)
            hpow₀)} : Set (OnePoint ℝ)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← smul_eq_self_iff_of_isHyperbolic]
      simpa using h1fix
    rw [← hpair₀] at hmem; simpa using hmem
  exact (commute_and_eq_fixedPoints_of_shared_fixedPoint (hyperbolicSurfaceGroup hg)
    hγ₀ hγ₁ hγ₀_fix_att₁ (smul_attractingFixedPoint h₁)).1

private lemma sideGen_zpow_inj {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    (hγ : surfaceSideGen hg k ≠ 1) {a b : ℤ}
    (h : surfaceSideGen hg k ^ a = surfaceSideGen hg k ^ b) : a = b := by
  have h1 : surfaceSideGen hg k ^ (a - b) = 1 := by
    rw [sub_eq_add_neg, _root_.zpow_add, h, zpow_neg, mul_inv_cancel]
  have hz := (zpow_eq_one_iff_of_isHyperbolic (isHyperbolic_hyperbolicSurfaceGroup hg hγ)
    (a - b)).mp (by simpa [Subgroup.coe_zpow] using congrArg Subtype.val h1)
  omega

private lemma sideChord_iic_disjoint_ici {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    (hk : k.val % 4 ≤ 1) (hγ : surfaceSideGen hg k ≠ 1) :
    Disjoint (sideChordCurve hg k hk '' Iic 0) (sideChordCurve hg k hk '' Ici 1) := by
  rw [Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h12⟩
  have : 1 ≤ ⌊t₂⌋ := Int.le_floor.mpr (by simpa using ht₂)
  have : ⌊t₁⌋ ≤ 0 := Int.floor_le_iff.mpr (by
    have ht1' : t₁ ≤ 0 := ht₁; simpa using ht1'.trans_lt zero_lt_one)
  rcases sideChord_smul_eq_classification hg k hk
      (h12.symm.trans (sideChordCurve_eq_smul_diskChord hg k hk t₂)) with
    ⟨hge, _⟩ | ⟨_, hge, _⟩ <;> have := sideGen_zpow_inj hg k hγ hge <;> omega

private lemma sideChord_ray_disjoint_chord {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    (hk : k.val % 4 ≤ 1) (hγ : surfaceSideGen hg k ≠ 1) (isIic : Bool) {p₀ p₂ a b : ℝ}
    (hp₀ : (k.val : ℝ) + 1 / 2 = p₀) (hp₂ : (k.val : ℝ) + 5 / 2 = p₂) (ha0 : 0 ≤ a)
    (haN : a < (4 * g : ℕ)) (hb0 : 0 ≤ b) (hbN : b < (4 * g : ℕ)) (hab : a ≠ b)
    (hxa : cond isIic p₀ p₂ ≠ a) (hxb : cond isIic p₀ p₂ ≠ b) :
    Disjoint (sideChordCurve hg k hk '' cond isIic (Iic 0) (Ici 1))
      (Set.range (diskChordPath hg a b)) := by
  rw [← hp₀, ← hp₂] at hxa hxb; rw [Set.disjoint_left]
  rintro _ ⟨t₁, ht₁, rfl⟩ h2; rw [range_diskChordPath] at h2; obtain ⟨y, hy, h12⟩ := h2
  have heq : sideChordCurve hg k hk t₁ = ((1 : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
      diskToH hg y := by rw [OneMemClass.coe_one, one_smul]; exact h12.symm
  cases isIic <;> simp only [Bool.cond_false, Bool.cond_true] at ht₁ hxa hxb ⊢
  · have : 1 ≤ ⌊t₁⌋ := Int.le_floor.mpr (by simpa using ht₁)
    rcases sideChord_smul_eq_classification hg k hk heq with ⟨hge, _⟩ | ⟨_, _, hy_eq⟩
    · have := sideGen_zpow_inj hg k hγ (a := ⌊t₁⌋) (b := 0) (by simpa using hge.symm); omega
    · rw [hy_eq] at hy; exact not_mem_diskChord_of_boundary_ne (by omega) ha0 haN hb0 hbN
        (by positivity) (sideChord_lt_bound k hk) hab hxa hxb hy
  · have : ⌊t₁⌋ ≤ 0 := Int.floor_le_iff.mpr (by
      have ht1' : t₁ ≤ 0 := ht₁; simpa using ht1'.trans_lt zero_lt_one)
    rcases sideChord_smul_eq_classification hg k hk heq with ⟨hge, _, hpt⟩ | ⟨_, hge, _⟩
    · have hfl0 := sideGen_zpow_inj hg k hγ (a := ⌊t₁⌋) (b := 0) (by simpa using hge.symm)
      rw [hpt (by rw [le_antisymm ht₁ (by simpa [hfl0] using Int.floor_le t₁),
        Int.floor_zero, Int.cast_zero])] at hy
      have hk' : (k.val : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (k.isLt : k.val + 1 ≤ 4 * g)
      exact not_mem_diskChord_of_boundary_ne (by omega) ha0 haN hb0 hbN (by positivity)
        (by linarith) hab hxa hxb hy
    · have := sideGen_zpow_inj hg k hγ (a := ⌊t₁⌋ - 1) (b := 0) (by simpa using hge.symm); omega

private lemma sideChord_half_disjoint_other {g : ℕ} (hg : 2 ≤ g) (k₀ k₁ : Fin (4 * g))
    (hk₀ : k₀.val % 4 ≤ 1) (hk₁ : k₁.val % 4 ≤ 1) (hγ₀ : surfaceSideGen hg k₀ ≠ 1)
    (hγ₁ : surfaceSideGen hg k₁ ≠ 1)
    (hnc : ¬ Commute (surfaceSideGen hg k₀) (surfaceSideGen hg k₁))
    (h1ne0 : (k₀.val : ℝ) + 1 / 2 ≠ (k₁.val : ℝ) + 1 / 2)
    (h1ne1 : (k₀.val : ℝ) + 1 / 2 ≠ (k₁.val : ℝ) + 5 / 2)
    (h5ne0 : (k₀.val : ℝ) + 5 / 2 ≠ (k₁.val : ℝ) + 1 / 2)
    (h5ne1 : (k₀.val : ℝ) + 5 / 2 ≠ (k₁.val : ℝ) + 5 / 2)
    {S₀ S₁ : Set ℝ} (hS₀ : S₀ ⊆ Iic 0 ∪ Ici 1) :
    Disjoint (sideChordCurve hg k₀ hk₀ '' S₀) (sideChordCurve hg k₁ hk₁ '' S₁) := by
  rw [Set.disjoint_left]; rintro _ ⟨t₀, ht₀, rfl⟩ ⟨t₁, _, h01⟩
  let u₁ : Icc (0 : ℝ) 1 := ⟨t₁ - (⌊t₁⌋ : ℝ), sub_nonneg.mpr (Int.floor_le t₁),
    by linarith [Int.lt_floor_add_one t₁]⟩
  have hy_mem₁ : diskChord (4 * g) ((k₁.val : ℝ) + 1 / 2) ((k₁.val : ℝ) + 5 / 2) u₁ ∈
      sideChordFootprint g k₁ := mem_range_self u₁
  have hk₁N := sideChord_lt_bound k₁ hk₁
  have hk₀' : (k₀.val : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (k₀.isLt : k₀.val + 1 ≤ 4 * g)
  rcases sideChord_smul_eq_classification hg k₀ hk₀
      (h01.symm.trans (sideChordCurve_eq_smul_diskChord hg k₁ hk₁ t₁)) with
    ⟨hge, _, hpt⟩ | ⟨_, _, hy_eq⟩
  · by_cases hn0 : ⌊t₀⌋ = 0
    · have ht0 : t₀ = 0 := by
        rcases hS₀ ht₀ with h | h
        · exact le_antisymm h (by simpa [hn0] using Int.floor_le t₀)
        · have : 1 ≤ ⌊t₀⌋ := Int.le_floor.mpr (by simpa using h); omega
      exact not_mem_diskChord_of_boundary_ne (by omega) (by positivity) (by linarith)
        (by positivity) hk₁N (by positivity) (by linarith) (by linarith) h1ne0 h1ne1
        (hpt (by rw [ht0, Int.floor_zero, Int.cast_zero]) ▸ hy_mem₁)
    · exact hnc (Commute.eq (commute_of_zpow_eq_zpow hg hγ₀ hγ₁ hn0 hge.symm))
  · exact not_mem_diskChord_of_boundary_ne (by omega) (by positivity) (by linarith)
      (by positivity) hk₁N (by positivity) (sideChord_lt_bound k₀ hk₀) (by linarith) h5ne0 h5ne1
      (hy_eq ▸ hy_mem₁)

private lemma rayJoin_range_subset {x₀ x₁ : ℍ} {e₀ e₁ : ℂ}
    (P₀ : Path e₀ (discCoordinate UpperHalfPlane.I x₀)) (E : Path x₀ x₁)
    (P₁ : Path (discCoordinate UpperHalfPlane.I x₁) e₁) {S₀ S₁ : Set ℍ}
    (hP₀ : ∀ z ∈ Set.range P₀, z = e₀ ∨ z ∈ discCoordinate UpperHalfPlane.I '' S₀)
    (hP₁ : ∀ z ∈ Set.range P₁, z = e₁ ∨ z ∈ discCoordinate UpperHalfPlane.I '' S₁) :
    ∀ z ∈ Set.range (P₀.trans ((E.map (continuous_discCoordinate UpperHalfPlane.I)).trans P₁)),
      z = e₀ ∨ z = e₁ ∨ z ∈ discCoordinate UpperHalfPlane.I '' (S₀ ∪ Set.range E ∪ S₁) := by
  rintro z ⟨u, rfl⟩; rw [Path.trans_apply]; split_ifs
  · exact (hP₀ _ (mem_range_self _)).elim Or.inl
      fun ⟨w, hw, h⟩ ↦ Or.inr (Or.inr ⟨w, Or.inl (Or.inl hw), h⟩)
  · rw [Path.trans_apply]; split_ifs
    · exact Or.inr (Or.inr ⟨E _, Or.inl (Or.inr (mem_range_self _)), rfl⟩)
    · exact (hP₁ _ (mem_range_self _)).elim (Or.inr ∘ Or.inl)
        fun ⟨w, hw, h⟩ ↦ Or.inr (Or.inr ⟨w, Or.inr hw, h⟩)

private lemma not_curveSeparates_rayJoin {x₀ x₁ x₀' x₁' y₀ y₁ y₀' y₁' : ℍ} {e₀ e₁ f₀ f₁ : ℂ}
    (he₀ : e₀ ∈ sphere (0 : ℂ) 1) (he₁ : e₁ ∈ sphere (0 : ℂ) 1) (hf₀ : f₀ ∈ sphere (0 : ℂ) 1)
    (hf₁ : f₁ ∈ sphere (0 : ℂ) 1) (h13 : e₀ ≠ f₀) (h14 : e₀ ≠ f₁) (h23 : e₁ ≠ f₀) (h24 : e₁ ≠ f₁)
    (P₀ : Path e₀ (discCoordinate UpperHalfPlane.I x₀)) (E₁ : Path x₀' x₁') (hx₀ : x₀ = x₀')
    (hx₁ : x₁ = x₁') (P₁ : Path (discCoordinate UpperHalfPlane.I x₁) e₁)
    (Q₀ : Path f₀ (discCoordinate UpperHalfPlane.I y₀)) (E₂ : Path y₀' y₁') (hy₀ : y₀ = y₀')
    (hy₁ : y₁ = y₁') (Q₁ : Path (discCoordinate UpperHalfPlane.I y₁) f₁) {S₀ S₁ T₀ T₁ : Set ℍ}
    (hP₀ : ∀ z ∈ Set.range P₀, z = e₀ ∨ z ∈ discCoordinate UpperHalfPlane.I '' S₀)
    (hP₁ : ∀ z ∈ Set.range P₁, z = e₁ ∨ z ∈ discCoordinate UpperHalfPlane.I '' S₁)
    (hQ₀ : ∀ z ∈ Set.range Q₀, z = f₀ ∨ z ∈ discCoordinate UpperHalfPlane.I '' T₀)
    (hQ₁ : ∀ z ∈ Set.range Q₁, z = f₁ ∨ z ∈ discCoordinate UpperHalfPlane.I '' T₁)
    (h11 : Disjoint S₀ T₀) (h12 : Disjoint S₀ (Set.range E₂)) (h13' : Disjoint S₀ T₁)
    (h21 : Disjoint (Set.range E₁) T₀) (h22 : Disjoint (Set.range E₁) (Set.range E₂))
    (h23' : Disjoint (Set.range E₁) T₁) (h31 : Disjoint S₁ T₀)
    (h32 : Disjoint S₁ (Set.range E₂)) (h33 : Disjoint S₁ T₁) :
    ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1) e₀ e₁ f₀ f₁ := by
  subst hx₀ hx₁ hy₀ hy₁; intro hsep
  have hP := rayJoin_range_subset P₀ E₁ P₁ hP₀ hP₁
  have hQ := rayJoin_range_subset Q₀ E₂ Q₁ hQ₀ hQ₁
  have hsub : ∀ {a b : ℂ} {S : Set ℍ} (R : Path a b), a ∈ sphere (0 : ℂ) 1 →
      b ∈ sphere (0 : ℂ) 1 →
      (∀ z ∈ Set.range R, z = a ∨ z = b ∨ z ∈ discCoordinate UpperHalfPlane.I '' S) →
      Set.range R ⊆ TauCeti.filledHull (sphere (0 : ℂ) 1) := fun R ha hb hR z hz ↦ by
    rw [TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
    rcases hR z hz with rfl | rfl | ⟨w, -, rfl⟩
    · exact sphere_subset_closedBall ha
    · exact sphere_subset_closedBall hb
    · exact mem_closedBall_zero_iff.2 (norm_discCoordinate_lt_one UpperHalfPlane.I w).le
  obtain ⟨z, hzP, hzQ⟩ := (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos)
    |>.range_inter_nonempty_of_curveSeparates_filledHull hsep
    (hsub _ he₀ he₁ hP) (hsub _ hf₀ hf₁ hQ)
  have hdisj : Disjoint (S₀ ∪ Set.range E₁ ∪ S₁) (T₀ ∪ Set.range E₂ ∪ T₁) := by
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]; tauto
  have hnorm : ∀ {w : ℍ} {c : ℂ}, c ∈ sphere (0 : ℂ) 1 →
      discCoordinate UpperHalfPlane.I w = c → False := fun {w _} hc hwc ↦
    (norm_discCoordinate_lt_one UpperHalfPlane.I w).ne (hwc ▸ mem_sphere_zero_iff_norm.1 hc)
  rcases hP z hzP with rfl | rfl | ⟨w₁, hw₁, hA⟩ <;>
    rcases hQ z hzQ with rfl | rfl | ⟨w₂, hw₂, hB⟩ <;>
    first
    | exact h13 rfl | exact h14 rfl | exact h23 rfl | exact h24 rfl
    | exact hnorm he₀ hB | exact hnorm he₁ hB | exact hnorm hf₀ hA | exact hnorm hf₁ hA
    | exact Set.disjoint_left.1 hdisj hw₁
        ((discCoordinate_injective UpperHalfPlane.I (hA.trans hB.symm)) ▸ hw₂)

private lemma axesIntersect_handleCuff_handleDual {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    AxesIntersect (handleCuff hg j : PSL(2, ℝ)) (handleDual hg j : PSL(2, ℝ)) := by
  let k₀ : Fin (4 * g) := ⟨4 * j.val, by omega⟩; let k₁ : Fin (4 * g) := ⟨4 * j.val + 1, by omega⟩
  have hk₀ : k₀.val % 4 ≤ 1 := by dsimp [k₀]; omega
  have hk₁ : k₁.val % 4 ≤ 1 := by dsimp [k₁]; omega
  have hgen₀ : surfaceSideGen hg k₀ = handleCuff hg j := (handleCuff_def hg j).symm
  have hgen₁ : surfaceSideGen hg k₁ = handleDual hg j := (handleDual_def hg j).symm
  have hγ₀ := handleCuff_ne_one hg j; have hγ₁ := handleDual_ne_one hg j
  have h₀ := isHyperbolic_hyperbolicSurfaceGroup hg hγ₀
  have h₁ := isHyperbolic_hyperbolicSurfaceGroup hg hγ₁
  have hfp := disjoint_fixedPoints_of_not_commute_surfaceGroup hg hγ₀ hγ₁
    (fun h ↦ not_commute_handleCuff_handleDual hg j (Commute.eq h))
  let r₀ := (cayleyBoundary (repellingFixedPoint h₀) : ℂ)
  let a₀ := (cayleyBoundary (attractingFixedPoint h₀) : ℂ)
  let r₁ := (cayleyBoundary (repellingFixedPoint h₁) : ℂ)
  let a₁ := (cayleyBoundary (attractingFixedPoint h₁) : ℂ)
  have hne_coe : ∀ {ξ₁ ξ₂ : OnePoint ℝ}, ξ₁ ≠ ξ₂ →
      (cayleyBoundary ξ₁ : ℂ) ≠ (cayleyBoundary ξ₂ : ℂ) :=
    fun h heq ↦ h (cayleyBoundary.injective (Subtype.ext heq))
  have hne_fp : ∀ {ξ₁ ξ₂ : OnePoint ℝ},
      ξ₁ = repellingFixedPoint h₀ ∨ ξ₁ = attractingFixedPoint h₀ →
      ξ₂ = repellingFixedPoint h₁ ∨ ξ₂ = attractingFixedPoint h₁ →
      (cayleyBoundary ξ₁ : ℂ) ≠ (cayleyBoundary ξ₂ : ℂ) := fun h1 h2 heq ↦
    Set.disjoint_left.1 hfp h1 (cayleyBoundary.injective (Subtype.ext heq) ▸ h2)
  have hr₀a₀ := hne_coe (attractingFixedPoint_ne_repellingFixedPoint h₀).symm
  have hr₁a₁ := hne_coe (attractingFixedPoint_ne_repellingFixedPoint h₁).symm
  have hsph (w : Circle) : (w : ℂ) ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)
  let c₀ := sideChordCurve hg k₀ hk₀; let c₁ := sideChordCurve hg k₁ hk₁
  have hc₀_cont := continuous_sideChordCurve hg k₀ hk₀
  have hc₁_cont := continuous_sideChordCurve hg k₁ hk₁
  have hc₀_eq : ∀ t, c₀ (t + 1) = (handleCuff hg j : PSL(2, ℝ)) • c₀ t := fun t ↦ by
    simpa [c₀, hgen₀] using sideChordCurve_add_one hg k₀ hk₀ t
  have hc₁_eq : ∀ t, c₁ (t + 1) = (handleDual hg j : PSL(2, ℝ)) • c₁ t := fun t ↦ by
    simpa [c₁, hgen₁] using sideChordCurve_add_one hg k₁ hk₁ t
  let p : Fin 4 → ℝ := fun i ↦ 4 * (j.val : ℝ) + (2 * (i.val : ℝ) + 1) / 2
  have hp0 (i) : 0 ≤ p i := by dsimp [p]; positivity
  have hpN (i) : p i < (4 * g : ℕ) := by
    have : (j.val : ℝ) + 1 ≤ g := by exact_mod_cast (j.isLt : j.val + 1 ≤ g)
    have : (i.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    dsimp [p]; push_cast; linarith
  have hp_lt {a b : Fin 4} (hab : a < b) : p a < p b := by
    have : (a.val : ℝ) < b.val := by exact_mod_cast hab
    dsimp [p]; linarith
  have hp_ne {a b : Fin 4} (hab : a ≠ b) : p a ≠ p b :=
    hab.lt_or_gt.elim (fun h ↦ (hp_lt h).ne) (fun h ↦ (hp_lt h).ne')
  have hk₀_p0 : (k₀.val : ℝ) + 1 / 2 = p 0 := by dsimp [k₀, p]; push_cast; ring
  have hk₀_p2 : (k₀.val : ℝ) + 5 / 2 = p 2 := by dsimp [k₀, p]; push_cast; ring
  have hk₁_p1 : (k₁.val : ℝ) + 1 / 2 = p 1 := by dsimp [k₁, p]; push_cast; ring
  have hk₁_p3 : (k₁.val : ℝ) + 5 / 2 = p 3 := by dsimp [k₁, p]; push_cast; ring
  have hk₀_0 : c₀ 0 = diskToH hg (diskBoundaryPt (4 * g) (p 0)) := by
    dsimp only [c₀]; rw [sideChordCurve_zero, hk₀_p0]
  have hk₀_1 : c₀ 1 = diskToH hg (diskBoundaryPt (4 * g) (p 2)) := by
    dsimp only [c₀]; rw [sideChordCurve_one, hk₀_p2]
  have hk₁_0 : c₁ 0 = diskToH hg (diskBoundaryPt (4 * g) (p 1)) := by
    dsimp only [c₁]; rw [sideChordCurve_zero, hk₁_p1]
  have hk₁_1 : c₁ 1 = diskToH hg (diskBoundaryPt (4 * g) (p 3)) := by
    dsimp only [c₁]; rw [sideChordCurve_one, hk₁_p3]
  have hc₀₁ : ∀ {S₀ S₁ : Set ℝ}, S₀ ⊆ Iic 0 ∪ Ici 1 → Disjoint (c₀ '' S₀) (c₁ '' S₁) := fun hS₀ ↦
    sideChord_half_disjoint_other hg k₀ k₁ hk₀ hk₁ (hgen₀ ▸ hγ₀) (hgen₁ ▸ hγ₁)
      (by rw [hgen₀, hgen₁]; exact not_commute_handleCuff_handleDual hg j)
      (by rw [hk₀_p0, hk₁_p1]; exact hp_ne (by decide))
      (by rw [hk₀_p0, hk₁_p3]; exact hp_ne (by decide))
      (by rw [hk₀_p2, hk₁_p1]; exact hp_ne (by decide))
      (by rw [hk₀_p2, hk₁_p3]; exact hp_ne (by decide)) hS₀
  have hray₀ (b : Bool) {i l : Fin 4} (h : i ≠ l ∧ cond b 0 2 ≠ i ∧ cond b 0 2 ≠ l) :
      Disjoint (c₀ '' cond b (Iic 0) (Ici 1)) (Set.range (diskChordPath hg (p i) (p l))) :=
    sideChord_ray_disjoint_chord hg k₀ hk₀ (hgen₀ ▸ hγ₀) b hk₀_p0 hk₀_p2 (hp0 i) (hpN i)
      (hp0 l) (hpN l) (hp_ne h.1) (by cases b <;> exact hp_ne h.2.1)
      (by cases b <;> exact hp_ne h.2.2)
  have hray₁ (b : Bool) {i l : Fin 4} (h : i ≠ l ∧ cond b 1 3 ≠ i ∧ cond b 1 3 ≠ l) :
      Disjoint (c₁ '' cond b (Iic 0) (Ici 1)) (Set.range (diskChordPath hg (p i) (p l))) :=
    sideChord_ray_disjoint_chord hg k₁ hk₁ (hgen₁ ▸ hγ₁) b hk₁_p1 hk₁_p3 (hp0 i) (hpN i)
      (hp0 l) (hpN l) (hp_ne h.1) (by cases b <;> exact hp_ne h.2.1)
      (by cases b <;> exact hp_ne h.2.2)
  have hdisj_img : ∀ {S T : Set (closedBall (0 : ℂ) 1)},
      Disjoint S T → Disjoint (diskToH hg '' S) (diskToH hg '' T) := fun hST ↦
    Set.disjoint_left.mpr fun _ ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ ↦
      Set.disjoint_left.mp hST ha ((diskToH_injective hg (h1.trans h2.symm)) ▸ hb)
  have hEdisj1 : Disjoint (Set.range (diskChordPath hg (p 0) (p 1)))
      (Set.range (diskChordPath hg (p 2) (p 3))) := by
    rw [range_diskChordPath, range_diskChordPath]
    exact hdisj_img (disjoint_diskChord_of_nonInterleaving (by omega) (hp0 0) (hp_lt (by decide))
      (hpN 1) (hp0 2) (hp_lt (by decide)) (hpN 3) (Or.inl (hp_lt (by decide))))
  have hEdisj2 : Disjoint (Set.range (diskChordPath hg (p 0) (p 3)))
      (Set.range (diskChordPath hg (p 2) (p 1))) := by
    rw [range_diskChordPath, range_diskChordPath, show Set.range (diskChord (4 * g) (p 2) (p 1)) =
        Set.range (diskChord (4 * g) (p 1) (p 2)) from Set.ext fun _ ↦
      ⟨fun ⟨u, hu⟩ ↦ ⟨Homeomorph.MappingClassGroup.flipUnit u, hu ▸ diskChord_flipUnit _ _ _ _⟩,
       fun ⟨u, hu⟩ ↦ ⟨Homeomorph.MappingClassGroup.flipUnit u, hu ▸ diskChord_flipUnit _ _ _ _⟩⟩]
    exact hdisj_img (disjoint_diskChord_of_nonInterleaving (by omega) (hp0 0) (hp_lt (by decide))
      (hpN 3) (hp0 1) (hp_lt (by decide)) (hpN 2)
      (Or.inr (Or.inr (Or.inl ⟨hp_lt (by decide), hp_lt (by decide)⟩))))
  have hb₀ := backwardRayPath_range_subset h₀ hc₀_cont hc₀_eq 0
  have hf₁ := forwardRayPath_range_subset h₁ hc₁_cont hc₁_eq 1
  have hb₁ : ∀ z ∈ Set.range (backwardRayPath h₁ hc₁_cont hc₁_eq 0).symm,
      z = r₁ ∨ z ∈ discCoordinate UpperHalfPlane.I '' (c₁ '' Iic 0) :=
    fun _ hz ↦ backwardRayPath_range_subset h₁ hc₁_cont hc₁_eq 0 _ (range_symm_mem hz)
  have hf₀ : ∀ z ∈ Set.range (forwardRayPath h₀ hc₀_cont hc₀_eq 1).symm,
      z = a₀ ∨ z ∈ discCoordinate UpperHalfPlane.I '' (c₀ '' Ici 1) :=
    fun _ hz ↦ forwardRayPath_range_subset h₀ hc₀_cont hc₀_eq 1 _ (range_symm_mem hz)
  have hd₀ := sideChord_iic_disjoint_ici hg k₀ hk₀ (hgen₀ ▸ hγ₀)
  have hd₁ := sideChord_iic_disjoint_ici hg k₁ hk₁ (hgen₁ ▸ hγ₁)
  have hsep1 : ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1) r₀ r₁ a₀ a₁ :=
    not_curveSeparates_rayJoin (hsph _) (hsph _) (hsph _) (hsph _) hr₀a₀
      (hne_fp (Or.inl rfl) (Or.inr rfl)) (hne_fp (Or.inr rfl) (Or.inl rfl)).symm hr₁a₁
      (backwardRayPath h₀ hc₀_cont hc₀_eq 0) (diskChordPath hg (p 0) (p 1)) hk₀_0 hk₁_0
      (backwardRayPath h₁ hc₁_cont hc₁_eq 0).symm (forwardRayPath h₀ hc₀_cont hc₀_eq 1).symm
      (diskChordPath hg (p 2) (p 3)) hk₀_1 hk₁_1 (forwardRayPath h₁ hc₁_cont hc₁_eq 1)
      hb₀ hb₁ hf₀ hf₁ hd₀ (hray₀ true (by decide)) (hc₀₁ Set.subset_union_left)
      (hray₀ false (by decide)).symm hEdisj1 (hray₁ false (by decide)).symm
      (hc₀₁ Set.subset_union_right).symm (hray₁ true (by decide)) hd₁
  have hsep2 : ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1) r₀ a₁ a₀ r₁ :=
    not_curveSeparates_rayJoin (hsph _) (hsph _) (hsph _) (hsph _) hr₀a₀
      (hne_fp (Or.inl rfl) (Or.inl rfl)) (hne_fp (Or.inr rfl) (Or.inr rfl)).symm hr₁a₁.symm
      (backwardRayPath h₀ hc₀_cont hc₀_eq 0) (diskChordPath hg (p 0) (p 3)) hk₀_0 hk₁_1
      (forwardRayPath h₁ hc₁_cont hc₁_eq 1) (forwardRayPath h₀ hc₀_cont hc₀_eq 1).symm
      (diskChordPath hg (p 2) (p 1)) hk₀_1 hk₁_0 (backwardRayPath h₁ hc₁_cont hc₁_eq 0).symm
      hb₀ hf₁ hf₀ hb₁ hd₀ (hray₀ true (by decide)) (hc₀₁ Set.subset_union_left)
      (hray₀ false (by decide)).symm hEdisj2 (hray₁ true (by decide)).symm
      (hc₀₁ Set.subset_union_right).symm (hray₁ false (by decide)) hd₁.symm
  have hsep : TauCeti.CurveSeparates (sphere (0 : ℂ) 1) r₀ a₀ r₁ a₁ := by
    rcases (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos).curveSeparates_trichotomy
        (hsph _) (hsph _) (hsph _) (hsph _) hr₀a₀ (hne_fp (Or.inl rfl) (Or.inl rfl))
        (hne_fp (Or.inl rfl) (Or.inr rfl)) (hne_fp (Or.inr rfl) (Or.inl rfl))
        (hne_fp (Or.inr rfl) (Or.inr rfl)) hr₁a₁ with h | h | h <;>
      first | exact h | exact absurd h hsep1 | exact absurd h hsep2
  have hfp' : Disjoint ({hyperbolicAxis h₀ • ((0 : ℝ) : OnePoint ℝ),
        hyperbolicAxis h₀ • ∞} : Set (OnePoint ℝ))
      {hyperbolicAxis h₁ • ((0 : ℝ) : OnePoint ℝ), hyperbolicAxis h₁ • ∞} := by
    simpa only [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty] using hfp
  have hnot_up : ¬ AreUltraparallel (hyperbolicAxis h₀) (hyperbolicAxis h₁) := by
    rw [areUltraparallel_iff_not_curveSeparates _ _ hfp']; push Not
    simpa only [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty] using hsep
  refine (Fuchsian.axesIntersect_iff h₀ h₁).mpr ⟨fun heq ↦ Set.disjoint_left.1 hfp'
    (mem_insert _ _) ((range_geodesicLine_eq_iff_endpoints_eq.mp heq) ▸ mem_insert _ _), ?_⟩
  rw [← Set.not_disjoint_iff_nonempty_inter]
  exact fun hd ↦ hnot_up ((areUltraparallel_iff_disjoint _ _).mpr ⟨hd, hfp'⟩)

/-- At the basepoint `basepoint hg` (and hence across all of `TeichmullerSpace hg`), every handle
cuff and its dual loop yield two simple elements with intersecting axes. -/
theorem axesIntersect_basepoint_handleCuff_handleDual {g : ℕ} (hg : 2 ≤ g) (j : Fin g) :
    axesIntersect (basepoint hg)
      (hyperbolicSurfaceGroupMulEquiv hg (handleCuff hg j))
      (hyperbolicSurfaceGroupMulEquiv hg (handleDual hg j)) := by
  rw [axesIntersect_iff_basepoint, basepointRep_apply, basepointRep_apply,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  exact axesIntersect_handleCuff_handleDual hg j

/-- **Nonempty angle spectrum at the basepoint**: for every `g ≥ 2`, there exist explicit simple
elements `a₁, a₂ : Orientable g 0` whose axes intersect at `basepoint hg` with nontrivial
oriented angle in `(0, 2π)` and unoriented angle in `(0, π)`. -/
theorem nonempty_angle_spectrum_basepoint {g : ℕ} (hg : 2 ≤ g) :
    ∃ a₁ a₂ : Orientable g 0,
      IsSimpleElt hg a₁ ∧ IsSimpleElt hg a₂ ∧ axesIntersect (basepoint hg) a₁ a₂ ∧
      angleFn (basepoint hg) a₁ a₂ ∈ Set.Ioo 0 (2 * π) ∧
      unorientedAngleFn (basepoint hg) a₁ a₂ ∈ Set.Ioo 0 π :=
  let j₀ : Fin g := ⟨0, by omega⟩
  ⟨hyperbolicSurfaceGroupMulEquiv hg (handleCuff hg j₀),
    hyperbolicSurfaceGroupMulEquiv hg (handleDual hg j₀),
    isSimpleElt_handleCuff hg j₀, isSimpleElt_handleDual hg j₀,
    axesIntersect_basepoint_handleCuff_handleDual hg j₀,
    angleFn_mem_Ioo (axesIntersect_basepoint_handleCuff_handleDual hg j₀),
    unorientedAngleFn_mem_Ioo (axesIntersect_basepoint_handleCuff_handleDual hg j₀)⟩

end SimpleElementsCollar

end TeichmullerSpace

end Fuchsian
