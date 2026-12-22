module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Analysis.Complex.Circle.BigOperators
public import TauCeti.Analysis.Complex.Circle.CharacterExtension
public import TauCeti.Analysis.Complex.Circle.Conj
public import TauCeti.Analysis.Complex.Circle.HalfAngle
public import TauCeti.Analysis.Complex.Circle.Path
public import TauCeti.Analysis.Complex.Circle.PolarCurve
public import TauCeti.Analysis.Complex.Circle.PowerRecurrence
public import TauCeti.Analysis.Complex.Circle.Rotation
public import TauCeti.Analysis.Complex.Circle.Torsion
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Parametrization
public import TauCeti.MeasureTheory.Group.Circle

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion

/-!
# Boundary Extension, Circle Action, Herglotz Identities, and Classification of Disc Automorphisms

Develops the canonical rational Möbius extension, boundary `Circle` group action, derivative and
Herglotz–Poisson transformation identities, and the elliptic–hyperbolic–parabolic classification
for `TauCeti.unitDiscAut`,

## Main declarations

- **Boundary extension, `Circle` action, and Herglotz–Poisson identities**:
  `TauCeti.unitDiscAut.unitDiscAutFormula`, `TauCeti.unitDiscAut.unitDiscAutBoundaryPerm`,
  `TauCeti.unitDiscAut.unitDiscAutBoundaryHom`,
  `TauCeti.unitDiscAut.continuous_unitDiscAutBoundaryPerm`,
  `TauCeti.unitDiscAut.measurable_unitDiscAutBoundaryPerm`,
  `TauCeti.unitDiscAut.hasDerivAt_unitDiscAutFormula`,
  `TauCeti.unitDiscAut.deriv_unitDiscAutFormula`,
  `TauCeti.unitDiscAut.norm_deriv_unitDiscAutFormula_eq`,
  `TauCeti.unitDiscAut.norm_deriv_unitDiscAutFormula_pos`,
  `TauCeti.unitDiscAut.deriv_unitDiscAutFormula_inv`,
  `TauCeti.unitDiscAut.norm_deriv_unitDiscAutFormula_inv`,
  `TauCeti.unitDiscAut.poisson_unitDiscAutFormula_inv_zero`,
  `TauCeti.unitDiscAut.poisson_unitDiscAutFormula_zero`,
  `TauCeti.unitDiscAut.re_herglotz_unitDiscAutFormula`,
  `TauCeti.unitDiscAut.herglotz_unitDiscAutFormula`.
- **Elliptic / hyperbolic / parabolic classification**:
  `TauCeti.unitDiscAut.IsEllipticUnitDiscAut`,
  `TauCeti.unitDiscAut.IsRationalEllipticUnitDiscAut`,
  `TauCeti.unitDiscAut.IsHyperbolicUnitDiscAut`,
  `TauCeti.unitDiscAut.IsParabolicUnitDiscAut`,
  `TauCeti.unitDiscAut.isEllipticUnitDiscAut_iff_isEllipticAut`,
  `TauCeti.unitDiscAut.trichotomy_of_ne_one`,
  `TauCeti.unitDiscAut.not_hyperbolic_of_elliptic`,
  `TauCeti.unitDiscAut.not_parabolic_of_elliptic`,
  `TauCeti.unitDiscAut.not_parabolic_of_hyperbolic`.

## References

* V. A. Anjali, P. Muthukumar, P. Shankar, *Singular inner eigenfunctions of composition
  operators*, arXiv:2608.29722 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TauCeti Topology
open scoped ComplexConjugate

namespace TauCeti.unitDiscAut

/-! ### Section 1: Boundary Extension, Circle Action, Derivatives, and Herglotz–Poisson Kernel -/

section BoundaryExtensionAndDerivatives

/-- The canonical rational Möbius extension `ℂ → ℂ` of a holomorphic unit-disc automorphism
`e : unitDiscAut`, given by `z ↦ u * ((z - a) / (1 - conj a * z))` where
`(u, a) = unitDiscAutEquivProd e`. -/
noncomputable def unitDiscAutFormula (e : unitDiscAut) (z : ℂ) : ℂ :=
  ((unitDiscAutEquivProd e).1 : ℂ) *
    ((z - ((unitDiscAutEquivProd e).2 : ℂ)) /
      (1 - starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) * z))

/-- Defining formula for `TauCeti.unitDiscAutFormula`. -/
theorem unitDiscAutFormula_def (e : unitDiscAut) :
    unitDiscAutFormula e = fun z : ℂ ↦
      ((unitDiscAutEquivProd e).1 : ℂ) *
        ((z - ((unitDiscAutEquivProd e).2 : ℂ)) /
          (1 - starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) * z)) := by
  delta unitDiscAutFormula; rfl

/-- Pointwise evaluation formula for `TauCeti.unitDiscAutFormula`. -/
theorem unitDiscAutFormula_apply (e : unitDiscAut) (z : ℂ) :
    unitDiscAutFormula e z =
      ((unitDiscAutEquivProd e).1 : ℂ) *
        ((z - ((unitDiscAutEquivProd e).2 : ℂ)) /
          (1 - starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) * z)) := by
  delta unitDiscAutFormula; rfl

@[simp, grind =]
theorem unitDiscAutFormula_symm_apply (p : Circle × Complex.UnitDisc) (z : ℂ) :
    unitDiscAutFormula (unitDiscAutEquivProd.symm p) z =
      (p.1 : ℂ) * ((z - (p.2 : ℂ)) / (1 - starRingEnd ℂ (p.2 : ℂ) * z)) := by
  simp [unitDiscAutFormula_apply]

private theorem unitDiscAutFormula_eq_blaschkeProduct (e : unitDiscAut) (z : ℂ) :
    unitDiscAutFormula e z =
      Complex.blaschkeProduct (unitDiscAutEquivProd e).1
        {((unitDiscAutEquivProd e).2 : ℂ)} z := by
  rw [Complex.blaschkeProduct_singleton, Complex.blaschkeFactor_def, unitDiscAutFormula_apply]

private theorem isUnitDiscBlaschkeZeros_snd (e : unitDiscAut) :
    Complex.IsUnitDiscBlaschkeZeros {((unitDiscAutEquivProd e).2 : ℂ)} :=
  Complex.isUnitDiscBlaschkeZeros_singleton.mpr (unitDiscAutEquivProd e).2.norm_lt_one

/-- On `Complex.UnitDisc`, `unitDiscAutFormula e` agrees with the underlying permutation of `e`. -/
theorem unitDiscAutFormula_eqOn_unitDisc (e : unitDiscAut) (z : Complex.UnitDisc) :
    unitDiscAutFormula e (z : ℂ) = ((e : Equiv.Perm Complex.UnitDisc) z : ℂ) := by
  conv_rhs => rw [← unitDiscAutEquivProd.symm_apply_apply e]
  rw [coe_unitDiscAutEquivProd_symm_apply, coe_unitDiscStandardAutomorphismEquiv_apply,
    unitDiscAutFormula_apply]

@[simp]
theorem coe_apply_eq_unitDiscAutFormula (e : unitDiscAut) (z : Complex.UnitDisc) :
    ((e : Equiv.Perm Complex.UnitDisc) z : ℂ) = unitDiscAutFormula e (z : ℂ) :=
  (unitDiscAutFormula_eqOn_unitDisc e z).symm

@[simp]
theorem coe_smul_eq_unitDiscAutFormula (e : unitDiscAut) (z : Complex.UnitDisc) :
    ((e • z : Complex.UnitDisc) : ℂ) = unitDiscAutFormula e (z : ℂ) :=
  (unitDiscAutFormula_eqOn_unitDisc e z).symm

@[simp]
theorem unitDiscAutEquivProd_one : unitDiscAutEquivProd 1 = (1, 0) :=
  unitDiscAutEquivProd_eq_iff.mpr (unitDiscStandardAutomorphismEquiv_eq_one_iff.mpr ⟨rfl, rfl⟩).symm

/-- The canonical Möbius extension of `1 : unitDiscAut` is the identity on `ℂ`. -/
@[simp, grind =]
theorem unitDiscAutFormula_one (z : ℂ) : unitDiscAutFormula 1 z = z := by
  simp [unitDiscAutFormula_apply]

/-- Standard parameters of the inverse automorphism `e⁻¹` in `unitDiscAutEquivProd`. -/
theorem unitDiscAutEquivProd_inv (e : unitDiscAut) :
    unitDiscAutEquivProd e⁻¹ =
      ((unitDiscAutEquivProd e).1⁻¹, (unitDiscAutEquivProd e).1 • -(unitDiscAutEquivProd e).2) := by
  rw [unitDiscAutEquivProd_eq_iff]
  change (e : Equiv.Perm Complex.UnitDisc)⁻¹ = _
  rw [Equiv.Perm.inv_def]
  conv_lhs => rw [← unitDiscAutEquivProd.symm_apply_apply e]
  rw [coe_unitDiscAutEquivProd_symm_apply, unitDiscStandardAutomorphismEquiv_symm_eq]

/-- Evaluating `unitDiscAutFormula e⁻¹` at `0` recovers `((unitDiscAutEquivProd e).2 : ℂ)`. -/
@[simp]
theorem unitDiscAutFormula_inv_zero (e : unitDiscAut) :
    unitDiscAutFormula e⁻¹ 0 = ((unitDiscAutEquivProd e).2 : ℂ) := by
  change unitDiscAutFormula e⁻¹ ((0 : Complex.UnitDisc) : ℂ) = _
  rw [unitDiscAutFormula_eqOn_unitDisc, unitDiscAutEquivProd_apply_snd]; rfl

/-- `unitDiscAutFormula e` is complex analytic on neighborhoods of `closedBall (0 : ℂ) 1`. -/
theorem analyticOnNhd_unitDiscAutFormula_closedBall (e : unitDiscAut) :
    AnalyticOnNhd ℂ (unitDiscAutFormula e) (closedBall (0 : ℂ) 1) := by
  rw [funext (unitDiscAutFormula_eq_blaschkeProduct e)]
  exact Complex.analyticOnNhd_blaschkeProduct_closedBall _ (isUnitDiscBlaschkeZeros_snd e)

/-- `unitDiscAutFormula e` is complex differentiable on `closedBall (0 : ℂ) 1`. -/
theorem differentiableOn_unitDiscAutFormula_closedBall (e : unitDiscAut) :
    DifferentiableOn ℂ (unitDiscAutFormula e) (closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_unitDiscAutFormula_closedBall e).differentiableOn

/-- `unitDiscAutFormula e` is holomorphic on `ball (0 : ℂ) 1`. -/
theorem differentiableOn_unitDiscAutFormula_ball (e : unitDiscAut) :
    DifferentiableOn ℂ (unitDiscAutFormula e) (ball (0 : ℂ) 1) :=
  (differentiableOn_unitDiscAutFormula_closedBall e).mono ball_subset_closedBall

/-- `unitDiscAutFormula e` is continuous on `closedBall (0 : ℂ) 1`. -/
theorem continuousOn_unitDiscAutFormula_closedBall (e : unitDiscAut) :
    ContinuousOn (unitDiscAutFormula e) (closedBall (0 : ℂ) 1) :=
  (differentiableOn_unitDiscAutFormula_closedBall e).continuousOn

/-- `unitDiscAutFormula e` maps `ball (0 : ℂ) 1` into `ball (0 : ℂ) 1`. -/
theorem mapsTo_unitDiscAutFormula_ball (e : unitDiscAut) :
    MapsTo (unitDiscAutFormula e) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  mapsTo_ball_of_forall_unitDisc_coe_eq (coe_apply_eq_unitDiscAutFormula e)

/-- `unitDiscAutFormula e` maps `ball (0 : ℂ) 1` bijectively onto `ball (0 : ℂ) 1`. -/
theorem bijOn_unitDiscAutFormula_ball (e : unitDiscAut) :
    BijOn (unitDiscAutFormula e) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  bijOn_ball_of_unitDiscEquiv (e : Equiv.Perm Complex.UnitDisc) (coe_apply_eq_unitDiscAutFormula e)

/-- `unitDiscAutFormula e` maps `sphere (0 : ℂ) 1` into itself. -/
theorem mapsTo_unitDiscAutFormula_sphere (e : unitDiscAut) :
    MapsTo (unitDiscAutFormula e) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := fun z hz ↦ by
  rw [unitDiscAutFormula_eq_blaschkeProduct]
  exact Complex.mapsTo_blaschkeProduct_sphere _ (isUnitDiscBlaschkeZeros_snd e) hz

/-- `unitDiscAutFormula e` maps `closedBall (0 : ℂ) 1` into itself. -/
theorem mapsTo_unitDiscAutFormula_closedBall (e : unitDiscAut) :
    MapsTo (unitDiscAutFormula e) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun z hz ↦ by
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hlt | heq
  · exact ball_subset_closedBall (mapsTo_unitDiscAutFormula_ball e (mem_ball_zero_iff.mpr hlt))
  · exact sphere_subset_closedBall
      (mapsTo_unitDiscAutFormula_sphere e (mem_sphere_zero_iff_norm.mpr heq))

/-- On `closedBall (0 : ℂ) 1`, `unitDiscAutFormula` converts multiplication in `unitDiscAut` into
function composition. -/
theorem unitDiscAutFormula_mul (e₁ e₂ : unitDiscAut) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscAutFormula (e₁ * e₂) z = unitDiscAutFormula e₁ (unitDiscAutFormula e₂ z) := by
  have heq_ball : EqOn (unitDiscAutFormula (e₁ * e₂))
      (unitDiscAutFormula e₁ ∘ unitDiscAutFormula e₂) (ball (0 : ℂ) 1) := fun w hw ↦ by
    let w' : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
    change unitDiscAutFormula (e₁ * e₂) (w' : ℂ) =
      unitDiscAutFormula e₁ (unitDiscAutFormula e₂ (w' : ℂ))
    rw [← coe_apply_eq_unitDiscAutFormula, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      coe_apply_eq_unitDiscAutFormula, coe_apply_eq_unitDiscAutFormula]
  exact heq_ball.of_subset_closure (continuousOn_unitDiscAutFormula_closedBall (e₁ * e₂))
    ((continuousOn_unitDiscAutFormula_closedBall e₁).comp
      (continuousOn_unitDiscAutFormula_closedBall e₂) (mapsTo_unitDiscAutFormula_closedBall e₂))
    ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero]) hz

/-- On `closedBall (0 : ℂ) 1`, `unitDiscAutFormula e⁻¹` is a left inverse to
`unitDiscAutFormula e`. -/
theorem unitDiscAutFormula_inv (e : unitDiscAut) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscAutFormula e⁻¹ (unitDiscAutFormula e z) = z := by
  rw [← unitDiscAutFormula_mul e⁻¹ e hz, inv_mul_cancel, unitDiscAutFormula_one]

/-- On `closedBall (0 : ℂ) 1`, `unitDiscAutFormula e⁻¹` is a right inverse to
`unitDiscAutFormula e`. -/
theorem unitDiscAutFormula_apply_inv (e : unitDiscAut) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscAutFormula e (unitDiscAutFormula e⁻¹ z) = z := by
  simpa using unitDiscAutFormula_inv e⁻¹ hz

/-- `unitDiscAutFormula e` maps `closedBall (0 : ℂ) 1` bijectively onto itself. -/
theorem bijOn_unitDiscAutFormula_closedBall (e : unitDiscAut) :
    BijOn (unitDiscAutFormula e) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
  ⟨mapsTo_unitDiscAutFormula_closedBall e,
    fun _ h₁ _ h₂ h ↦ by rw [← unitDiscAutFormula_inv e h₁, h, unitDiscAutFormula_inv e h₂],
    fun w hw ↦ ⟨unitDiscAutFormula e⁻¹ w, mapsTo_unitDiscAutFormula_closedBall e⁻¹ hw,
      unitDiscAutFormula_apply_inv e hw⟩⟩

/-- `unitDiscAutFormula e` maps `sphere (0 : ℂ) 1` bijectively onto itself. -/
theorem bijOn_unitDiscAutFormula_sphere (e : unitDiscAut) :
    BijOn (unitDiscAutFormula e) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
  ⟨mapsTo_unitDiscAutFormula_sphere e,
    (bijOn_unitDiscAutFormula_closedBall e).injOn.mono sphere_subset_closedBall,
    fun w hw ↦ ⟨unitDiscAutFormula e⁻¹ w, mapsTo_unitDiscAutFormula_sphere e⁻¹ hw,
      unitDiscAutFormula_apply_inv e (sphere_subset_closedBall hw)⟩⟩

/-- Natural-number powers in `unitDiscAut` correspond to iteration of `unitDiscAutFormula` on
`closedBall (0 : ℂ) 1`. -/
theorem unitDiscAutFormula_pow (e : unitDiscAut) :
    ∀ (n : ℕ) {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      unitDiscAutFormula (e ^ n) z = (unitDiscAutFormula e)^[n] z
  | 0, _, _ => by simp
  | n + 1, z, hz => by
      rw [pow_succ', Function.iterate_succ_apply',
        unitDiscAutFormula_mul e (e ^ n) hz, unitDiscAutFormula_pow e n hz]

/-- Boundary permutation of `Circle` induced by restricting `unitDiscAutFormula e`. -/
noncomputable def unitDiscAutBoundaryPerm (e : unitDiscAut) : Equiv.Perm Circle where
  toFun w := ⟨unitDiscAutFormula e (w : ℂ), mapsTo_unitDiscAutFormula_sphere e w.property⟩
  invFun w := ⟨unitDiscAutFormula e⁻¹ (w : ℂ), mapsTo_unitDiscAutFormula_sphere e⁻¹ w.property⟩
  left_inv w := Subtype.ext (unitDiscAutFormula_inv e (sphere_subset_closedBall w.property))
  right_inv w := Subtype.ext (unitDiscAutFormula_apply_inv e (sphere_subset_closedBall w.property))

/-- Defining relation for `TauCeti.unitDiscAutBoundaryPerm`. -/
theorem unitDiscAutBoundaryPerm_def (e : unitDiscAut) (w : Circle) :
    unitDiscAutBoundaryPerm e w =
      ⟨unitDiscAutFormula e (w : ℂ), mapsTo_unitDiscAutFormula_sphere e w.property⟩ := by
  delta unitDiscAutBoundaryPerm; rfl

@[simp, norm_cast, grind =]
theorem coe_unitDiscAutBoundaryPerm_apply (e : unitDiscAut) (w : Circle) :
    (unitDiscAutBoundaryPerm e w : ℂ) = unitDiscAutFormula e (w : ℂ) := by
  delta unitDiscAutBoundaryPerm; rfl

@[simp]
theorem unitDiscAutBoundaryPerm_symm (e : unitDiscAut) :
    (unitDiscAutBoundaryPerm e).symm = unitDiscAutBoundaryPerm e⁻¹ := by
  delta unitDiscAutBoundaryPerm; rfl

@[simp]
theorem unitDiscAutBoundaryPerm_one : unitDiscAutBoundaryPerm 1 = 1 := by ext w; simp

/-- Multiplication law for `TauCeti.unitDiscAutBoundaryPerm`. -/
theorem unitDiscAutBoundaryPerm_mul (e₁ e₂ : unitDiscAut) :
    unitDiscAutBoundaryPerm (e₁ * e₂) =
      unitDiscAutBoundaryPerm e₁ * unitDiscAutBoundaryPerm e₂ := by
  ext w; exact unitDiscAutFormula_mul e₁ e₂ (sphere_subset_closedBall w.property)

@[simp]
theorem unitDiscAutBoundaryPerm_inv (e : unitDiscAut) :
    unitDiscAutBoundaryPerm e⁻¹ = (unitDiscAutBoundaryPerm e)⁻¹ := by
  delta unitDiscAutBoundaryPerm; rfl

/-- Group homomorphism `unitDiscAut →* Equiv.Perm Circle` giving the boundary action on `Circle`. -/
noncomputable def unitDiscAutBoundaryHom : unitDiscAut →* Equiv.Perm Circle where
  toFun := unitDiscAutBoundaryPerm
  map_one' := unitDiscAutBoundaryPerm_one
  map_mul' := unitDiscAutBoundaryPerm_mul

@[simp, grind =]
theorem unitDiscAutBoundaryHom_apply (e : unitDiscAut) :
    unitDiscAutBoundaryHom e = unitDiscAutBoundaryPerm e := by
  delta unitDiscAutBoundaryHom; rfl

/-- Natural-power law for `TauCeti.unitDiscAutBoundaryPerm`. -/
theorem unitDiscAutBoundaryPerm_pow (e : unitDiscAut) (n : ℕ) :
    unitDiscAutBoundaryPerm (e ^ n) = (unitDiscAutBoundaryPerm e) ^ n :=
  map_pow unitDiscAutBoundaryHom e n

/-- Integer-power law for `TauCeti.unitDiscAutBoundaryPerm`. -/
theorem unitDiscAutBoundaryPerm_zpow (e : unitDiscAut) (k : ℤ) :
    unitDiscAutBoundaryPerm (e ^ k) = (unitDiscAutBoundaryPerm e) ^ k :=
  map_zpow unitDiscAutBoundaryHom e k

/-- Every boundary permutation `unitDiscAutBoundaryPerm e` is continuous on `Circle`. -/
theorem continuous_unitDiscAutBoundaryPerm (e : unitDiscAut) :
    Continuous (unitDiscAutBoundaryPerm e) :=
  Continuous.subtype_mk
    ((continuousOn_unitDiscAutFormula_closedBall e).comp_continuous continuous_subtypeVal
      fun w ↦ sphere_subset_closedBall w.property)
    _

/-- Every boundary permutation `unitDiscAutBoundaryPerm e` is Borel measurable on `Circle`. -/
theorem measurable_unitDiscAutBoundaryPerm (e : unitDiscAut) :
    Measurable (unitDiscAutBoundaryPerm e) :=
  (continuous_unitDiscAutBoundaryPerm e).measurable

/-- Complex derivative `HasDerivAt` of `unitDiscAutFormula e` at any `z : ℂ` with `‖z‖ ≤ 1`. -/
theorem hasDerivAt_unitDiscAutFormula (e : unitDiscAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (unitDiscAutFormula e)
      (((unitDiscAutEquivProd e).1 : ℂ) *
        ((1 - starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) *
            ((unitDiscAutEquivProd e).2 : ℂ)) /
          (1 - starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) * z) ^ 2)) z :=
  (hasDerivAt_unitDiscMoebiusFormula _ z
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz
      (unitDiscAutEquivProd e).2.norm_lt_one)).const_mul _

/-- Explicit formula for `deriv (unitDiscAutFormula e) z` on `{z : ℂ | ‖z‖ ≤ 1}`. -/
theorem deriv_unitDiscAutFormula (e : unitDiscAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (unitDiscAutFormula e) z =
      ((unitDiscAutEquivProd e).1 : ℂ) *
        ((1 - starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) *
            ((unitDiscAutEquivProd e).2 : ℂ)) /
          (1 - starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) * z) ^ 2) :=
  (hasDerivAt_unitDiscAutFormula e hz).deriv

/-- Modulus of `deriv (unitDiscAutFormula e) z` for `‖z‖ ≤ 1`. -/
theorem norm_deriv_unitDiscAutFormula_eq (e : unitDiscAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖deriv (unitDiscAutFormula e) z‖ =
      (1 - ‖((unitDiscAutEquivProd e).2 : ℂ)‖ ^ 2) /
        ‖1 - starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) * z‖ ^ 2 := by
  set a : ℂ := ((unitDiscAutEquivProd e).2 : ℂ)
  have hpos : 0 < 1 - ‖a‖ ^ 2 :=
    one_sub_sq_norm_pos_of_norm_lt_one (unitDiscAutEquivProd e).2.norm_lt_one
  rw [deriv_unitDiscAutFormula e hz, norm_mul, Circle.norm_coe, one_mul, norm_div, norm_pow,
    Complex.conj_mul', show (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hpos.le]

/-- `‖deriv (unitDiscAutFormula e) z‖` is strictly positive for every `z : ℂ` with `‖z‖ ≤ 1`. -/
theorem norm_deriv_unitDiscAutFormula_pos (e : unitDiscAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < ‖deriv (unitDiscAutFormula e) z‖ := by
  rw [norm_deriv_unitDiscAutFormula_eq e hz]
  exact div_pos (one_sub_sq_norm_pos_of_norm_lt_one (unitDiscAutEquivProd e).2.norm_lt_one)
    (pow_pos (norm_pos_iff.mpr (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz
      (unitDiscAutEquivProd e).2.norm_lt_one)) 2)

private lemma eq_deriv_of_eqOn_closedBall {f g : ℂ → ℂ} {df dg w : ℂ} (hw : ‖w‖ ≤ 1)
    (hf : HasDerivAt f df w) (hg : HasDerivAt g dg w)
    (heq : EqOn f g (closedBall (0 : ℂ) 1)) : df = dg := by
  rcases hw.lt_or_eq with hlt | hnorm
  · exact hf.unique (hg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))
        fun z hz ↦ heq (ball_subset_closedBall hz)))
  · have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne zero_ne_one.symm)
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * w
    have hγ : HasDerivAt γ w 1 := by
      simpa [γ, one_mul] using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const w
    have h1 : HasDerivWithinAt (f ∘ γ) (df * w) (Iio 1) 1 := by
      have hf' : HasDerivAt f df (γ 1) := by simpa [γ] using hf
      have hc : HasDerivAt (f ∘ γ) (df * w) 1 := by
        simpa [smul_eq_mul, mul_comm] using hf'.scomp (1 : ℝ) hγ
      exact hc.hasDerivWithinAt
    have h2 : HasDerivWithinAt (f ∘ γ) (dg * w) (Iio 1) 1 := by
      have hg' : HasDerivAt g dg (γ 1) := by simpa [γ] using hg
      have hc : HasDerivAt (g ∘ γ) (dg * w) 1 := by
        simpa [smul_eq_mul, mul_comm] using hg'.scomp (1 : ℝ) hγ
      exact hc.hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ by
          simp only [Function.comp_apply, γ]
          refine heq (mem_closedBall_zero_iff.mpr ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hnorm, mul_one]
          exact ht.2.le)
        (by simp [γ, heq (mem_closedBall_zero_iff.mpr hw)])
    exact mul_right_cancel₀ hw0 ((uniqueDiffWithinAt_Iio (1 : ℝ)).eq_deriv (Iio 1) h1 h2)

/-- Chain rule for `deriv (unitDiscAutFormula (e₁ * e₂))` on `{w : ℂ | ‖w‖ ≤ 1}`. -/
theorem deriv_unitDiscAutFormula_mul (e₁ e₂ : unitDiscAut) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    deriv (unitDiscAutFormula (e₁ * e₂)) w =
      deriv (unitDiscAutFormula e₁) (unitDiscAutFormula e₂ w) *
        deriv (unitDiscAutFormula e₂) w := by
  have hw2 : ‖unitDiscAutFormula e₂ w‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp
      (mapsTo_unitDiscAutFormula_closedBall e₂ (mem_closedBall_zero_iff.mpr hw))
  exact eq_deriv_of_eqOn_closedBall hw
    ((hasDerivAt_unitDiscAutFormula (e₁ * e₂) hw).deriv ▸
      hasDerivAt_unitDiscAutFormula (e₁ * e₂) hw)
    (((hasDerivAt_unitDiscAutFormula e₁ hw2).deriv ▸ hasDerivAt_unitDiscAutFormula e₁ hw2).comp w
      ((hasDerivAt_unitDiscAutFormula e₂ hw).deriv ▸ hasDerivAt_unitDiscAutFormula e₂ hw))
    fun z hz ↦ unitDiscAutFormula_mul e₁ e₂ hz

@[simp]
theorem deriv_unitDiscAutFormula_one (w : ℂ) : deriv (unitDiscAutFormula 1) w = 1 := by
  rw [show unitDiscAutFormula 1 = id from funext unitDiscAutFormula_one, deriv_id]

/-- Chain rule `deriv (unitDiscAutFormula e⁻¹) (unitDiscAutFormula e w) =
(deriv (unitDiscAutFormula e) w)⁻¹` for `‖w‖ ≤ 1`. -/
theorem deriv_unitDiscAutFormula_inv (e : unitDiscAut) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    deriv (unitDiscAutFormula e⁻¹) (unitDiscAutFormula e w) =
      (deriv (unitDiscAutFormula e) w)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← deriv_unitDiscAutFormula_mul e⁻¹ e hw, inv_mul_cancel, deriv_unitDiscAutFormula_one]

/-- Norm chain rule `‖deriv (unitDiscAutFormula e⁻¹) (unitDiscAutFormula e w)‖ =
‖deriv (unitDiscAutFormula e) w‖⁻¹` for `‖w‖ ≤ 1`. -/
theorem norm_deriv_unitDiscAutFormula_inv (e : unitDiscAut) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖deriv (unitDiscAutFormula e⁻¹) (unitDiscAutFormula e w)‖ =
      ‖deriv (unitDiscAutFormula e) w‖⁻¹ := by
  rw [deriv_unitDiscAutFormula_inv e hw, norm_inv]

/-- Poisson kernel identity at `unitDiscAutFormula e⁻¹ 0`: for every `t : Circle`,
`(1 - ‖unitDiscAutFormula e⁻¹ 0‖ ^ 2) / ‖(t : ℂ) - unitDiscAutFormula e⁻¹ 0‖ ^ 2 =
‖deriv (unitDiscAutFormula e) (t : ℂ)‖`. -/
theorem poisson_unitDiscAutFormula_inv_zero (e : unitDiscAut) (t : Circle) :
    (1 - ‖unitDiscAutFormula e⁻¹ 0‖ ^ 2) / ‖(t : ℂ) - unitDiscAutFormula e⁻¹ 0‖ ^ 2 =
      ‖deriv (unitDiscAutFormula e) (t : ℂ)‖ := by
  rw [unitDiscAutFormula_inv_zero, norm_deriv_unitDiscAutFormula_eq e t.norm_coe.le]
  set a : ℂ := ((unitDiscAutEquivProd e).2 : ℂ)
  have ht : (t : ℂ) * starRingEnd ℂ (t : ℂ) = 1 := by
    rw [mul_comm, Complex.conj_mul', Circle.norm_coe]; norm_num
  have hrew : (1 : ℂ) - starRingEnd ℂ a * (t : ℂ) = (t : ℂ) * starRingEnd ℂ ((t : ℂ) - a) := by
    rw [map_sub]; linear_combination -ht
  rw [hrew, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]

/-- Dual Poisson kernel identity at `unitDiscAutFormula e 0`: for every `t : Circle`,
`(1 - ‖unitDiscAutFormula e 0‖ ^ 2) / ‖(t : ℂ) - unitDiscAutFormula e 0‖ ^ 2 =
‖deriv (unitDiscAutFormula e⁻¹) (t : ℂ)‖`. -/
theorem poisson_unitDiscAutFormula_zero (e : unitDiscAut) (t : Circle) :
    (1 - ‖unitDiscAutFormula e 0‖ ^ 2) / ‖(t : ℂ) - unitDiscAutFormula e 0‖ ^ 2 =
      ‖deriv (unitDiscAutFormula e⁻¹) (t : ℂ)‖ := by
  simpa using poisson_unitDiscAutFormula_inv_zero e⁻¹ t

private lemma re_add_div_sub_of_norm_eq_one {u z : ℂ} (hu : ‖u‖ = 1) :
    ((u + z) / (u - z)).re = (1 - ‖z‖ ^ 2) / ‖u - z‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]; congr 1
  have hu2 := Complex.normSq_apply u; rw [Complex.normSq_eq_norm_sq, hu] at hu2
  have hz2 := Complex.normSq_apply z; rw [Complex.normSq_eq_norm_sq] at hz2
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; nlinarith

private lemma sub_ne_zero_of_norm_eq_one_of_mem_ball {u z : ℂ} (hu : ‖u‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) : u - z ≠ 0 :=
  fun h ↦ (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h, hu])

/-- Real-part Herglotz / Poisson Möbius transformation identity: for `w : Circle` and
`z ∈ ball (0 : ℂ) 1`, with `φ = unitDiscAutFormula e`,
`((φ w + φ z) / (φ w - φ z)).re = ‖deriv φ w‖⁻¹ * ((w + z) / (w - z)).re`. -/
theorem re_herglotz_unitDiscAutFormula (e : unitDiscAut) (w : Circle) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ((unitDiscAutFormula e (w : ℂ) + unitDiscAutFormula e z) /
        (unitDiscAutFormula e (w : ℂ) - unitDiscAutFormula e z)).re =
      ‖deriv (unitDiscAutFormula e) (w : ℂ)‖⁻¹ * (((w : ℂ) + z) / ((w : ℂ) - z)).re := by
  set a : ℂ := ((unitDiscAutEquivProd e).2 : ℂ)
  have ha : ‖a‖ < 1 := (unitDiscAutEquivProd e).2.norm_lt_one
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hφw_norm : ‖unitDiscAutFormula e (w : ℂ)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (mapsTo_unitDiscAutFormula_sphere e w.property)
  rw [re_add_div_sub_of_norm_eq_one hφw_norm, re_add_div_sub_of_norm_eq_one w.norm_coe,
    norm_deriv_unitDiscAutFormula_eq e w.norm_coe.le, inv_div]
  have hden_w : 1 - starRingEnd ℂ a * (w : ℂ) ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one w.norm_coe.le ha
  have hden_z : 1 - starRingEnd ℂ a * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz_lt.le ha
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one ha
  have h1_φz : 1 - ‖unitDiscAutFormula e z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    rw [unitDiscAutFormula_apply, norm_mul, Circle.norm_coe, one_mul, norm_div, div_pow,
      one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_z)),
      norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a, mul_comm (1 - ‖z‖ ^ 2)]
  have hdiff : ‖unitDiscAutFormula e (w : ℂ) - unitDiscAutFormula e z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) ^ 2 * ‖(w : ℂ) - z‖ ^ 2 /
        (‖1 - starRingEnd ℂ a * (w : ℂ)‖ ^ 2 * ‖1 - starRingEnd ℂ a * z‖ ^ 2) := by
    rw [unitDiscAutFormula_apply, unitDiscAutFormula_apply, ← mul_sub,
      unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula a hden_w hden_z, norm_mul,
      Circle.norm_coe, one_mul, norm_div, norm_mul, norm_mul, Complex.conj_mul',
      show (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_pow, mul_pow, mul_pow]
  have hne_wz : ‖(w : ℂ) - z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero_of_norm_eq_one_of_mem_ball w.norm_coe hz)
  rw [h1_φz, hdiff]
  dsimp only [a]
  field_simp [ha_pos.ne', hne_wz, norm_ne_zero_iff.mpr hden_w, norm_ne_zero_iff.mpr hden_z]
  rw [mul_right_comm (1 - ‖z‖ ^ 2)]
  exact mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hden_z)

/-- Holomorphic Herglotz Möbius kernel identity on `ball (0 : ℂ) 1`. -/
theorem herglotz_unitDiscAutFormula (e : unitDiscAut) (w : Circle) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (unitDiscAutFormula e (w : ℂ) + unitDiscAutFormula e z) /
        (unitDiscAutFormula e (w : ℂ) - unitDiscAutFormula e z) =
      (‖deriv (unitDiscAutFormula e) (w : ℂ)‖⁻¹ : ℂ) * (((w : ℂ) + z) / ((w : ℂ) - z)) +
        (((unitDiscAutFormula e (w : ℂ) + unitDiscAutFormula e 0) /
          (unitDiscAutFormula e (w : ℂ) - unitDiscAutFormula e 0)).im : ℂ) * Complex.I := by
  let φ := unitDiscAutFormula e
  have hφw : ‖φ (w : ℂ)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (mapsTo_unitDiscAutFormula_sphere e w.property)
  let G : ℂ → ℂ := fun ζ ↦
    (φ (w : ℂ) + φ ζ) / (φ (w : ℂ) - φ ζ) -
      (‖deriv φ (w : ℂ)‖⁻¹ : ℂ) * (((w : ℂ) + ζ) / ((w : ℂ) - ζ))
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    (((differentiableOn_const _).add (differentiableOn_unitDiscAutFormula_ball e)).div
      ((differentiableOn_const _).sub (differentiableOn_unitDiscAutFormula_ball e)) fun ζ hζ ↦
        sub_ne_zero_of_norm_eq_one_of_mem_ball hφw (mapsTo_unitDiscAutFormula_ball e hζ)).sub
      ((differentiableOn_const _).mul
        (((differentiableOn_const _).add differentiableOn_id).div
          ((differentiableOn_const _).sub differentiableOn_id) fun ζ hζ ↦
            sub_ne_zero_of_norm_eq_one_of_mem_ball w.norm_coe hζ))
  have hG_re : ∀ ζ ∈ ball (0 : ℂ) 1, (G ζ).re = 0 := fun ζ hζ ↦ by
    dsimp only [G]
    rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_herglotz_unitDiscAutFormula e w hζ, sub_self]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c, hc⟩ := (hG_diff.analyticOnNhd isOpen_ball).eq_const_of_re_eq_const (c₀ := 0) hG_re
    isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, h0⟩)
  have hGz_eq_G0 : G z = G 0 := (hc z hz).trans (hc 0 h0).symm
  have hG0 : G 0 = (((φ (w : ℂ) + φ 0) / (φ (w : ℂ) - φ 0)).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa using hG_re 0 h0
    · dsimp only [G]; rw [add_zero, sub_zero, div_self w.coe_ne_zero, mul_one]; simp
  rw [hG0] at hGz_eq_G0; dsimp only [G] at hGz_eq_G0
  linear_combination hGz_eq_G0

end BoundaryExtensionAndDerivatives

/-! ### Section 2: Elliptic, Hyperbolic, and Parabolic Classification -/

section Classification

/-- A unit-disc automorphism `e : unitDiscAut` is **elliptic** if it fixes at least one point of
`Complex.UnitDisc`. -/
def IsEllipticUnitDiscAut (e : unitDiscAut) : Prop :=
  ∃ z : Complex.UnitDisc, (e : Equiv.Perm Complex.UnitDisc) z = z

/-- Defining formula for `TauCeti.IsEllipticUnitDiscAut`. -/
theorem isEllipticUnitDiscAut_def (e : unitDiscAut) :
    IsEllipticUnitDiscAut e ↔
      ∃ z : Complex.UnitDisc, (e : Equiv.Perm Complex.UnitDisc) z = z :=
  Iff.rfl

@[simp, grind =]
theorem isEllipticUnitDiscAut_iff {e : unitDiscAut} :
    IsEllipticUnitDiscAut e ↔
      ∃ z : Complex.UnitDisc, (e : Equiv.Perm Complex.UnitDisc) z = z :=
  Iff.rfl

/-- A unit-disc automorphism `e : unitDiscAut` is **rational elliptic of order `n`** if it is
elliptic and has positive multiplicative order `orderOf e = n`. -/
def IsRationalEllipticUnitDiscAut (e : unitDiscAut) (n : ℕ) : Prop :=
  IsEllipticUnitDiscAut e ∧ 0 < n ∧ orderOf e = n

/-- Defining formula for `TauCeti.IsRationalEllipticUnitDiscAut`. -/
theorem isRationalEllipticUnitDiscAut_def (e : unitDiscAut) (n : ℕ) :
    IsRationalEllipticUnitDiscAut e n ↔ IsEllipticUnitDiscAut e ∧ 0 < n ∧ orderOf e = n :=
  Iff.rfl

@[simp, grind =]
theorem isRationalEllipticUnitDiscAut_iff {e : unitDiscAut} {n : ℕ} :
    IsRationalEllipticUnitDiscAut e n ↔ IsEllipticUnitDiscAut e ∧ 0 < n ∧ orderOf e = n :=
  Iff.rfl

/-- A unit-disc automorphism `e : unitDiscAut` is **hyperbolic** if it has no fixed point in
`Complex.UnitDisc` and fixes two distinct points on `Circle`. -/
def IsHyperbolicUnitDiscAut (e : unitDiscAut) : Prop :=
  ¬ IsEllipticUnitDiscAut e ∧
    ∃ p q : Circle, p ≠ q ∧ unitDiscAutBoundaryPerm e p = p ∧ unitDiscAutBoundaryPerm e q = q

/-- Defining formula for `TauCeti.IsHyperbolicUnitDiscAut`. -/
theorem isHyperbolicUnitDiscAut_def (e : unitDiscAut) :
    IsHyperbolicUnitDiscAut e ↔
      ¬ IsEllipticUnitDiscAut e ∧
        ∃ p q : Circle, p ≠ q ∧ unitDiscAutBoundaryPerm e p = p ∧
          unitDiscAutBoundaryPerm e q = q :=
  Iff.rfl

@[simp, grind =]
theorem isHyperbolicUnitDiscAut_iff {e : unitDiscAut} :
    IsHyperbolicUnitDiscAut e ↔
      ¬ IsEllipticUnitDiscAut e ∧
        ∃ p q : Circle, p ≠ q ∧ unitDiscAutBoundaryPerm e p = p ∧
          unitDiscAutBoundaryPerm e q = q :=
  Iff.rfl

/-- A unit-disc automorphism `e : unitDiscAut` is **parabolic** if it has no fixed point in
`Complex.UnitDisc` and fixes a unique point on `Circle`. -/
def IsParabolicUnitDiscAut (e : unitDiscAut) : Prop :=
  ¬ IsEllipticUnitDiscAut e ∧ ∃! p : Circle, unitDiscAutBoundaryPerm e p = p

/-- Defining formula for `TauCeti.IsParabolicUnitDiscAut`. -/
theorem isParabolicUnitDiscAut_def (e : unitDiscAut) :
    IsParabolicUnitDiscAut e ↔
      ¬ IsEllipticUnitDiscAut e ∧ ∃! p : Circle, unitDiscAutBoundaryPerm e p = p :=
  Iff.rfl

@[simp, grind =]
theorem isParabolicUnitDiscAut_iff {e : unitDiscAut} :
    IsParabolicUnitDiscAut e ↔
      ¬ IsEllipticUnitDiscAut e ∧ ∃! p : Circle, unitDiscAutBoundaryPerm e p = p :=
  Iff.rfl

/-- `1 : unitDiscAut` is elliptic (fixing `0 : Complex.UnitDisc`). -/
theorem isEllipticUnitDiscAut_one : IsEllipticUnitDiscAut 1 := ⟨0, rfl⟩

/-- Any non-elliptic unit-disc automorphism is nontrivial (`e ≠ 1`). -/
theorem ne_one_of_not_elliptic {e : unitDiscAut} (he : ¬ IsEllipticUnitDiscAut e) : e ≠ 1 :=
  fun h ↦ he (h ▸ isEllipticUnitDiscAut_one)

/-- Equivalence between `TauCeti.IsEllipticUnitDiscAut e` and `Complex.IsEllipticAut` of
`unitDiscAutFormula e`. -/
theorem isEllipticUnitDiscAut_iff_isEllipticAut (e : unitDiscAut) :
    IsEllipticUnitDiscAut e ↔ Complex.IsEllipticAut (unitDiscAutFormula e) := by
  rw [isEllipticUnitDiscAut_iff, Complex.isEllipticAut_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨differentiableOn_unitDiscAutFormula_ball e,
      bijOn_unitDiscAutFormula_ball e, (z : ℂ), mem_ball_zero_iff.mpr z.norm_lt_one, by
        rw [unitDiscAutFormula_eqOn_unitDisc, hz]⟩,
    fun ⟨_, _, w, hw, hfw⟩ ↦ ⟨Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw),
      Complex.UnitDisc.coe_injective (by simpa [coe_apply_eq_unitDiscAutFormula] using hfw)⟩⟩

/-- An elliptic automorphism cannot be hyperbolic. -/
theorem not_hyperbolic_of_elliptic {e : unitDiscAut} (h : IsEllipticUnitDiscAut e) :
    ¬ IsHyperbolicUnitDiscAut e := fun hh ↦ hh.1 h

/-- An elliptic automorphism cannot be parabolic. -/
theorem not_parabolic_of_elliptic {e : unitDiscAut} (h : IsEllipticUnitDiscAut e) :
    ¬ IsParabolicUnitDiscAut e := fun hp ↦ hp.1 h

/-- A hyperbolic automorphism cannot be parabolic. -/
theorem not_parabolic_of_hyperbolic {e : unitDiscAut} (h : IsHyperbolicUnitDiscAut e) :
    ¬ IsParabolicUnitDiscAut e := by
  rintro ⟨_, p₀, ⟨_, huniq⟩⟩
  obtain ⟨p, q, hpq, hp, hq⟩ := h.2
  exact hpq ((huniq p hp).trans (huniq q hq).symm)

/-- Any `e : unitDiscAut` fixing three pairwise distinct boundary points on `Circle` is `1`. -/
theorem eq_one_of_three_fixedPts_boundary {e : unitDiscAut} {w₁ w₂ w₃ : Circle}
    (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃) (h₂₃ : w₂ ≠ w₃)
    (h₁ : unitDiscAutBoundaryPerm e w₁ = w₁)
    (h₂ : unitDiscAutBoundaryPerm e w₂ = w₂)
    (h₃ : unitDiscAutBoundaryPerm e w₃ = w₃) : e = 1 := by
  obtain ⟨ha, hu⟩ := eq_zero_and_eq_one_of_unitDiscStandardAutomorphismFormula_eq_self
    (Circle.coe_inj.not.mpr h₁₂) (Circle.coe_inj.not.mpr h₁₃) (Circle.coe_inj.not.mpr h₂₃)
    (congrArg Subtype.val h₁) (congrArg Subtype.val h₂) (congrArg Subtype.val h₃)
  exact unitDiscAutEquivProd.injective
    ((Prod.ext (Circle.ext hu) (Complex.UnitDisc.coe_injective ha)).trans
      unitDiscAutEquivProd_one.symm)

/-- Any `e : unitDiscAut` fixing both `z : Complex.UnitDisc` and `w : Circle` is `1`. -/
theorem eq_one_of_fixedPt_unitDisc_of_fixedPt_boundary {e : unitDiscAut}
    {z : Complex.UnitDisc} {w : Circle}
    (hz : (e : Equiv.Perm Complex.UnitDisc) z = z)
    (hw : unitDiscAutBoundaryPerm e w = w) : e = 1 := by
  let m : unitDiscAut := unitDiscAutEquivProd.symm (1, z)
  let minv : unitDiscAut := m⁻¹
  have hmz : (m : Equiv.Perm Complex.UnitDisc) z = 0 := by simp [m]
  have hm_inv0 : (minv : Equiv.Perm Complex.UnitDisc) 0 = z := by
    have : minv * m = 1 := inv_mul_cancel m
    have h0 := congrArg (fun g : unitDiscAut ↦ (g : Equiv.Perm Complex.UnitDisc) z) this
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hmz, Subgroup.coe_one, Equiv.Perm.one_apply] at h0
    exact h0
  let e' : unitDiscAut := m * e * minv
  have he'0 : (e' : Equiv.Perm Complex.UnitDisc) 0 = 0 := by
    dsimp only [e']
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hm_inv0, hz, hmz]
  have ha' : (unitDiscAutEquivProd e').2 = 0 := by
    rw [unitDiscAutEquivProd_apply_snd]; exact (Equiv.symm_apply_eq _).mpr he'0.symm
  let w' : Circle := unitDiscAutBoundaryPerm m w
  have hw' : unitDiscAutBoundaryPerm e' w' = w' := by
    dsimp only [e', minv, w']
    rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_inv,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, hw]
  have hw'_c : unitDiscAutFormula e' (w' : ℂ) = (w' : ℂ) := congrArg Subtype.val hw'
  rw [unitDiscAutFormula_apply, ha', Complex.UnitDisc.coe_zero] at hw'_c
  simp only [sub_zero, map_zero, zero_mul, div_one] at hw'_c
  have hu' : (unitDiscAutEquivProd e').1 = 1 :=
    Circle.ext (mul_right_cancel₀ w'.coe_ne_zero (hw'_c.trans (one_mul (w' : ℂ)).symm))
  have he'1 : e' = 1 := unitDiscAutEquivProd.injective
    ((Prod.ext hu' ha').trans unitDiscAutEquivProd_one.symm)
  simpa [e', minv, mul_assoc] using congrArg (fun x ↦ m⁻¹ * x * m) he'1

/-- A nontrivial elliptic automorphism fixes a unique point in `Complex.UnitDisc` and no point on
`Circle`. -/
theorem existsUnique_fixedPt_of_isEllipticUnitDiscAut {e : unitDiscAut} (he : e ≠ 1)
    (hell : IsEllipticUnitDiscAut e) :
    (∃! z : Complex.UnitDisc, (e : Equiv.Perm Complex.UnitDisc) z = z) ∧
      ∀ w : Circle, unitDiscAutBoundaryPerm e w ≠ w := by
  obtain ⟨z₀, hz₀⟩ := hell
  refine ⟨⟨z₀, hz₀, fun z hz ↦ ?_⟩,
    fun w hw ↦ he (eq_one_of_fixedPt_unitDisc_of_fixedPt_boundary hz₀ hw)⟩
  by_contra hne
  exact he (Subtype.ext (eq_one_of_mem_unitDiscAut_of_isFixedPt e.property hne hz hz₀))

/-- Conjugation in `unitDiscAut` preserves `IsEllipticUnitDiscAut`. -/
theorem isEllipticUnitDiscAut_conj_iff (g e : unitDiscAut) :
    IsEllipticUnitDiscAut (g * e * g⁻¹) ↔ IsEllipticUnitDiscAut e := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨((g⁻¹ : unitDiscAut) : Equiv.Perm _) z, ?_⟩,
    fun ⟨z, hz⟩ ↦ ⟨(g : Equiv.Perm _) z, ?_⟩⟩
  · simpa [Subgroup.coe_mul] using congrArg ((g⁻¹ : unitDiscAut) : Equiv.Perm _) hz
  · change (g : Equiv.Perm _) ((e : Equiv.Perm _)
        (((g : Equiv.Perm _)⁻¹) ((g : Equiv.Perm _) z))) = _
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply _ z, hz]

/-- Inversion in `unitDiscAut` preserves `IsEllipticUnitDiscAut`. -/
theorem isEllipticUnitDiscAut_inv_iff (e : unitDiscAut) :
    IsEllipticUnitDiscAut e⁻¹ ↔ IsEllipticUnitDiscAut e :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, ((Equiv.symm_apply_eq (e : Equiv.Perm Complex.UnitDisc)).mp hz).symm⟩,
   fun ⟨z, hz⟩ ↦ ⟨z, (Equiv.symm_apply_eq (e : Equiv.Perm Complex.UnitDisc)).mpr hz.symm⟩⟩

/-- Conjugation in `unitDiscAut` preserves `IsHyperbolicUnitDiscAut`. -/
theorem isHyperbolicUnitDiscAut_conj_iff (g e : unitDiscAut) :
    IsHyperbolicUnitDiscAut (g * e * g⁻¹) ↔ IsHyperbolicUnitDiscAut e := by
  have haux : ∀ h k : unitDiscAut,
      IsHyperbolicUnitDiscAut k → IsHyperbolicUnitDiscAut (h * k * h⁻¹) := by
    rintro h k ⟨hne, p, q, hpq, hp, hq⟩
    refine ⟨mt (isEllipticUnitDiscAut_conj_iff h k).mp hne,
      unitDiscAutBoundaryPerm h p, unitDiscAutBoundaryPerm h q,
      (unitDiscAutBoundaryPerm h).injective.ne hpq, ?_, ?_⟩
    · rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_inv,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, hp]
    · rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_inv,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, hq]
  exact ⟨fun h ↦ by simpa [mul_assoc] using haux g⁻¹ (g * e * g⁻¹) h, haux g e⟩

/-- Inversion in `unitDiscAut` preserves `IsHyperbolicUnitDiscAut`. -/
theorem isHyperbolicUnitDiscAut_inv_iff (e : unitDiscAut) :
    IsHyperbolicUnitDiscAut e⁻¹ ↔ IsHyperbolicUnitDiscAut e := by
  have haux : ∀ k : unitDiscAut, IsHyperbolicUnitDiscAut k → IsHyperbolicUnitDiscAut k⁻¹ := by
    rintro k ⟨hne, p, q, hpq, hp, hq⟩
    exact ⟨mt (isEllipticUnitDiscAut_inv_iff k).mp hne, p, q, hpq,
      (Equiv.symm_apply_eq _).mpr hp.symm, (Equiv.symm_apply_eq _).mpr hq.symm⟩
  exact ⟨fun h ↦ by simpa using haux e⁻¹ h, haux e⟩

/-- Conjugation in `unitDiscAut` preserves `IsParabolicUnitDiscAut`. -/
theorem isParabolicUnitDiscAut_conj_iff (g e : unitDiscAut) :
    IsParabolicUnitDiscAut (g * e * g⁻¹) ↔ IsParabolicUnitDiscAut e := by
  have haux : ∀ h k : unitDiscAut,
      IsParabolicUnitDiscAut k → IsParabolicUnitDiscAut (h * k * h⁻¹) := by
    rintro h k ⟨hne, p, hp, huniq⟩
    refine ⟨mt (isEllipticUnitDiscAut_conj_iff h k).mp hne,
      unitDiscAutBoundaryPerm h p, ?_, fun w hw ↦ ?_⟩
    · dsimp only
      rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul,
        unitDiscAutBoundaryPerm_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply, hp]
    · have hw' : unitDiscAutBoundaryPerm k (unitDiscAutBoundaryPerm h⁻¹ w) =
          unitDiscAutBoundaryPerm h⁻¹ w := by
        have hc := congrArg (unitDiscAutBoundaryPerm h⁻¹) hw
        rw [unitDiscAutBoundaryPerm_mul, unitDiscAutBoundaryPerm_mul,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          ← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, inv_mul_cancel,
          unitDiscAutBoundaryPerm_one, Equiv.Perm.one_apply] at hc
        exact hc
      have hq := congrArg (unitDiscAutBoundaryPerm h) (huniq _ hw')
      rw [← Equiv.Perm.mul_apply, ← unitDiscAutBoundaryPerm_mul, mul_inv_cancel,
        unitDiscAutBoundaryPerm_one, Equiv.Perm.one_apply] at hq
      exact hq
  exact ⟨fun h ↦ by simpa [mul_assoc] using haux g⁻¹ (g * e * g⁻¹) h, haux g e⟩

/-- Inversion in `unitDiscAut` preserves `IsParabolicUnitDiscAut`. -/
theorem isParabolicUnitDiscAut_inv_iff (e : unitDiscAut) :
    IsParabolicUnitDiscAut e⁻¹ ↔ IsParabolicUnitDiscAut e := by
  have haux : ∀ k : unitDiscAut, IsParabolicUnitDiscAut k → IsParabolicUnitDiscAut k⁻¹ := by
    rintro k ⟨hne, p, hp, huniq⟩
    exact ⟨mt (isEllipticUnitDiscAut_inv_iff k).mp hne, p,
      (Equiv.symm_apply_eq _).mpr hp.symm,
      fun w hw ↦ huniq w ((Equiv.symm_apply_eq _).mp hw).symm⟩
  exact ⟨fun h ↦ by simpa using haux e⁻¹ h, haux e⟩

/-- Completing-the-square characterization of fixed points of `unitDiscAutFormula e` on
`closedBall (0 : ℂ) 1` when `(unitDiscAutEquivProd e).2 ≠ 0` and
`s ^ 2 = (unitDiscAutEquivProd e).1`. -/
theorem fixedPt_unitDiscAutFormula_iff_sq_eq {e : unitDiscAut} {s : Circle}
    (hs : s ^ 2 = (unitDiscAutEquivProd e).1)
    (ha0 : (unitDiscAutEquivProd e).2 ≠ 0) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    unitDiscAutFormula e z = z ↔
      (z + Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) /
          starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ)) ^ 2 =
        ((‖((unitDiscAutEquivProd e).2 : ℂ)‖ ^ 2 - (s : ℂ).im ^ 2 : ℝ) : ℂ) *
          ((s : ℂ) / starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ)) ^ 2 := by
  rw [unitDiscAutFormula_apply]
  set u : Circle := (unitDiscAutEquivProd e).1
  set a : ℂ := ((unitDiscAutEquivProd e).2 : ℂ)
  have hca_ne : starRingEnd ℂ a ≠ 0 :=
    star_ne_zero.mpr (Complex.UnitDisc.coe_eq_zero.not.mpr ha0)
  have hca2_ne : (starRingEnd ℂ a) ^ 2 ≠ 0 := pow_ne_zero 2 hca_ne
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.mp hz)
      (unitDiscAutEquivProd e).2.norm_lt_one
  have hs2 : (s : ℂ) ^ 2 = (u : ℂ) := by rw [← Circle.coe_pow, hs]
  have hsc : (s : ℂ) * starRingEnd ℂ (s : ℂ) = 1 := by
    rw [mul_comm, Complex.conj_mul', Circle.norm_coe]; norm_num
  have hu_sub : (u : ℂ) - 1 = 2 * Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) := by
    calc (u : ℂ) - 1 = (s : ℂ) ^ 2 - (s : ℂ) * starRingEnd ℂ (s : ℂ) := by rw [hs2, hsc]
      _ = (s : ℂ) * ((s : ℂ) - starRingEnd ℂ (s : ℂ)) := by ring
      _ = 2 * Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) := by
          rw [Complex.sub_conj]; push_cast; ring
  have haa : starRingEnd ℂ a * a = (‖a‖ : ℂ) ^ 2 := by simpa using Complex.conj_mul' a
  have hiff : (u : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)) = z ↔
      starRingEnd ℂ a * z ^ 2 + ((u : ℂ) - 1) * z - (u : ℂ) * a = 0 := by
    rw [mul_div_assoc', div_eq_iff hden]
    exact ⟨fun h ↦ by rw [← sub_eq_zero] at h; convert h using 1; ring,
      fun h ↦ by rw [← sub_eq_zero]; convert h using 1; ring⟩
  have hsq_iff :
      (z + Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) / starRingEnd ℂ a) ^ 2 =
        ((‖a‖ ^ 2 - (s : ℂ).im ^ 2 : ℝ) : ℂ) * ((s : ℂ) / starRingEnd ℂ a) ^ 2 ↔
      (starRingEnd ℂ a * z + Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ)) ^ 2 =
        ((‖a‖ : ℂ) ^ 2 - ((s : ℂ).im : ℂ) ^ 2) * (s : ℂ) ^ 2 := by
    rw [show z + Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) / starRingEnd ℂ a =
        (starRingEnd ℂ a * z + Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ)) / starRingEnd ℂ a by
      field_simp [hca_ne], div_pow, div_pow, ← mul_div_assoc, div_eq_div_iff hca2_ne hca2_ne]
    simp only [Complex.ofReal_sub, Complex.ofReal_pow]
    exact ⟨fun h ↦ mul_right_cancel₀ hca2_ne
        (by linear_combination h),
      fun h ↦ by linear_combination (starRingEnd ℂ a) ^ 2 * h⟩
  rw [hiff, hsq_iff, hu_sub, ← hs2]
  constructor
  · intro h
    linear_combination starRingEnd ℂ a * h + (s : ℂ) ^ 2 * haa +
      ((s : ℂ).im : ℂ) ^ 2 * (s : ℂ) ^ 2 * Complex.I_sq
  · intro h
    apply mul_left_cancel₀ hca_ne; rw [mul_zero]
    linear_combination h - (s : ℂ) ^ 2 * haa -
      ((s : ℂ).im : ℂ) ^ 2 * (s : ℂ) ^ 2 * Complex.I_sq

private lemma conj_sq_ne_zero_of_ne_zero {e : unitDiscAut}
    (ha0 : (unitDiscAutEquivProd e).2 ≠ 0) :
    0 < ‖((unitDiscAutEquivProd e).2 : ℂ)‖ ∧
      starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) ≠ 0 ∧
      (starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ)) ^ 2 ≠ 0 := by
  have ha_ne : ((unitDiscAutEquivProd e).2 : ℂ) ≠ 0 := Complex.UnitDisc.coe_eq_zero.not.mpr ha0
  have hca_ne : starRingEnd ℂ ((unitDiscAutEquivProd e).2 : ℂ) ≠ 0 := star_ne_zero.mpr ha_ne
  exact ⟨norm_pos_iff.mpr ha_ne, hca_ne, pow_ne_zero 2 hca_ne⟩

/-- Negative normalized discriminant `‖a‖ ^ 2 - (s.im) ^ 2 < 0` implies `IsEllipticUnitDiscAut`. -/
theorem isElliptic_of_disc_lt {e : unitDiscAut} {s : Circle}
    (hs : s ^ 2 = (unitDiscAutEquivProd e).1) (ha0 : (unitDiscAutEquivProd e).2 ≠ 0)
    (hlt : ‖((unitDiscAutEquivProd e).2 : ℂ)‖ ^ 2 - (s : ℂ).im ^ 2 < 0) :
    IsEllipticUnitDiscAut e := by
  set a : ℂ := ((unitDiscAutEquivProd e).2 : ℂ)
  obtain ⟨ha_pos, hca_ne, hca2_ne⟩ := conj_sq_ne_zero_of_ne_zero ha0
  have ha_pos' : 0 < ‖a‖ := ha_pos
  have hca_ne' : starRingEnd ℂ a ≠ 0 := hca_ne
  have hca2_ne' : (starRingEnd ℂ a) ^ 2 ≠ 0 := hca2_ne
  set r : ℝ := Real.sqrt ((s : ℂ).im ^ 2 - ‖a‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = (s : ℂ).im ^ 2 - ‖a‖ ^ 2 := Real.sq_sqrt (by linarith)
  let z₁ : ℂ := -Complex.I * (((s : ℂ).im - r : ℝ) : ℂ) * (s : ℂ) / starRingEnd ℂ a
  let z₂ : ℂ := -Complex.I * (((s : ℂ).im + r : ℝ) : ℂ) * (s : ℂ) / starRingEnd ℂ a
  have hprod : ‖z₁‖ * ‖z₂‖ = 1 := by
    simp only [z₁, z₂, norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Circle.norm_coe, Complex.norm_conj, one_mul, mul_one]
    rw [div_mul_div_comm, ← abs_mul,
      show ((s : ℂ).im - r) * ((s : ℂ).im + r) = ‖a‖ ^ 2 by nlinarith [hr_sq],
      abs_of_pos (sq_pos_of_pos ha_pos'), ← sq, div_self (pow_ne_zero 2 ha_pos'.ne')]
  have hne_norm : ‖z₁‖ ≠ ‖z₂‖ := by
    simp only [z₁, z₂, norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Circle.norm_coe, Complex.norm_conj, one_mul, mul_one]
    intro h
    have hsq := congrArg (fun t : ℝ ↦ (t * ‖a‖) ^ 2) h
    rw [div_mul_cancel₀ _ ha_pos'.ne', div_mul_cancel₀ _ ha_pos'.ne', sq_abs, sq_abs] at hsq
    have hsim_ne : (s : ℂ).im ≠ 0 := fun h0 ↦ by rw [h0] at hlt; nlinarith [sq_pos_of_pos ha_pos']
    rcases mul_eq_zero.mp (show (4 * (s : ℂ).im) * r = 0 by linarith) with h4 | hr0
    · exact hsim_ne (by linarith)
    · exact hr_pos.ne' hr0
  have hr_c : (r : ℂ) ^ 2 = ((s : ℂ).im : ℂ) ^ 2 - (‖a‖ : ℂ) ^ 2 := by exact_mod_cast hr_sq
  have hz₁_sq : (z₁ + Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) / starRingEnd ℂ a) ^ 2 =
      ((‖a‖ ^ 2 - (s : ℂ).im ^ 2 : ℝ) : ℂ) * ((s : ℂ) / starRingEnd ℂ a) ^ 2 := by
    dsimp only [z₁]
    rw [← add_div, div_pow, div_pow, ← mul_div_assoc, div_eq_div_iff hca2_ne' hca2_ne']
    simp only [Complex.ofReal_sub, Complex.ofReal_pow]
    linear_combination (starRingEnd ℂ a) ^ 2 * (-(s : ℂ) ^ 2 * hr_c + (r : ℂ) ^ 2 * Complex.I_sq) +
      ((r : ℂ) ^ 2 * (s : ℂ) ^ 2 * (starRingEnd ℂ a) ^ 2 -
        (r : ℂ) ^ 2 * (starRingEnd ℂ a) ^ 2) * Complex.I_sq
  have hz₂_sq : (z₂ + Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) / starRingEnd ℂ a) ^ 2 =
      ((‖a‖ ^ 2 - (s : ℂ).im ^ 2 : ℝ) : ℂ) * ((s : ℂ) / starRingEnd ℂ a) ^ 2 := by
    dsimp only [z₂]
    rw [← add_div, div_pow, div_pow, ← mul_div_assoc, div_eq_div_iff hca2_ne' hca2_ne']
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
    linear_combination (starRingEnd ℂ a) ^ 2 * (-(s : ℂ) ^ 2 * hr_c + (r : ℂ) ^ 2 * Complex.I_sq) +
      ((r : ℂ) ^ 2 * (s : ℂ) ^ 2 * (starRingEnd ℂ a) ^ 2 -
        (r : ℂ) ^ 2 * (starRingEnd ℂ a) ^ 2) * Complex.I_sq
  rcases lt_or_ge ‖z₁‖ 1 with h1 | h1
  · exact ⟨Complex.UnitDisc.mk z₁ h1, Complex.UnitDisc.coe_injective (by
      rw [coe_apply_eq_unitDiscAutFormula]
      exact (fixedPt_unitDiscAutFormula_iff_sq_eq hs ha0
        (mem_closedBall_zero_iff.mpr h1.le)).mpr hz₁_sq)⟩
  · have h1_gt : 1 < ‖z₁‖ := h1.lt_of_ne' fun h_eq ↦ by
      rw [h_eq, one_mul] at hprod; exact hne_norm (h_eq.trans hprod.symm)
    have h2 : ‖z₂‖ < 1 := by nlinarith [norm_nonneg z₂]
    exact ⟨Complex.UnitDisc.mk z₂ h2, Complex.UnitDisc.coe_injective (by
      rw [coe_apply_eq_unitDiscAutFormula]
      exact (fixedPt_unitDiscAutFormula_iff_sq_eq hs ha0
        (mem_closedBall_zero_iff.mpr h2.le)).mpr hz₂_sq)⟩

private lemma isParabolic_of_disc_eq {e : unitDiscAut} (he : e ≠ 1) {s : Circle}
    (hs : s ^ 2 = (unitDiscAutEquivProd e).1) (ha0 : (unitDiscAutEquivProd e).2 ≠ 0)
    (heq : ‖((unitDiscAutEquivProd e).2 : ℂ)‖ ^ 2 - (s : ℂ).im ^ 2 = 0) :
    IsParabolicUnitDiscAut e := by
  set a : ℂ := ((unitDiscAutEquivProd e).2 : ℂ)
  obtain ⟨ha_pos, _, hca2_ne⟩ := conj_sq_ne_zero_of_ne_zero ha0
  have ha_pos' : 0 < ‖a‖ := ha_pos
  have hca2_ne' : (starRingEnd ℂ a) ^ 2 ≠ 0 := hca2_ne
  let w₀ : ℂ := -Complex.I * ((s : ℂ).im : ℂ) * (s : ℂ) / starRingEnd ℂ a
  have hw₀_norm : ‖w₀‖ = 1 := by
    have h_abs : |(s : ℂ).im| = ‖a‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← show ‖a‖ ^ 2 = (s : ℂ).im ^ 2 by linarith,
        Real.sqrt_sq ha_pos'.le]
    dsimp only [w₀]
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Circle.norm_coe, Complex.norm_conj, one_mul, mul_one, h_abs,
      div_self ha_pos'.ne']
  let p₀ : Circle := ⟨w₀, mem_sphere_zero_iff_norm.mpr hw₀_norm⟩
  have hp₀_fix : unitDiscAutBoundaryPerm e p₀ = p₀ := Subtype.ext (by
    rw [coe_unitDiscAutBoundaryPerm_apply,
      fixedPt_unitDiscAutFormula_iff_sq_eq hs ha0 (sphere_subset_closedBall p₀.property), heq]
    dsimp only [p₀, w₀]
    rw [← add_div, div_pow, div_pow, ← mul_div_assoc, div_eq_div_iff hca2_ne' hca2_ne']
    simp)
  refine ⟨fun ⟨z, hz⟩ ↦ he (eq_one_of_fixedPt_unitDisc_of_fixedPt_boundary hz hp₀_fix),
    p₀, hp₀_fix, fun p hp ↦ Subtype.ext ?_⟩
  have hp_sq := (fixedPt_unitDiscAutFormula_iff_sq_eq hs ha0
    (sphere_subset_closedBall p.property)).mp (congrArg Subtype.val hp)
  rw [heq, Complex.ofReal_zero, zero_mul, sq_eq_zero_iff] at hp_sq
  dsimp only [p₀, w₀]; linear_combination hp_sq

/-- Positive normalized discriminant `0 < ‖a‖ ^ 2 - (s.im) ^ 2` implies
`IsHyperbolicUnitDiscAut`. -/
theorem isHyperbolic_of_disc_gt {e : unitDiscAut} (he : e ≠ 1) {s : Circle}
    (hs : s ^ 2 = (unitDiscAutEquivProd e).1) (ha0 : (unitDiscAutEquivProd e).2 ≠ 0)
    (hgt : 0 < ‖((unitDiscAutEquivProd e).2 : ℂ)‖ ^ 2 - (s : ℂ).im ^ 2) :
    IsHyperbolicUnitDiscAut e := by
  set a : ℂ := ((unitDiscAutEquivProd e).2 : ℂ)
  obtain ⟨ha_pos, hca_ne, hca2_ne⟩ := conj_sq_ne_zero_of_ne_zero ha0
  have ha_pos' : 0 < ‖a‖ := ha_pos
  have hca_ne' : starRingEnd ℂ a ≠ 0 := hca_ne
  have hca2_ne' : (starRingEnd ℂ a) ^ 2 ≠ 0 := hca2_ne
  set q : ℝ := Real.sqrt (‖a‖ ^ 2 - (s : ℂ).im ^ 2)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hgt
  have hq_sq : q ^ 2 = ‖a‖ ^ 2 - (s : ℂ).im ^ 2 := Real.sq_sqrt hgt.le
  have hq_c : (q : ℂ) ^ 2 = ((‖a‖ ^ 2 - (s : ℂ).im ^ 2 : ℝ) : ℂ) := by exact_mod_cast hq_sq
  let w₁ : ℂ := ((q : ℂ) - Complex.I * ((s : ℂ).im : ℂ)) * (s : ℂ) / starRingEnd ℂ a
  let w₂ : ℂ := (-(q : ℂ) - Complex.I * ((s : ℂ).im : ℂ)) * (s : ℂ) / starRingEnd ℂ a
  have hw₁_norm : ‖w₁‖ = 1 := by
    have h1 : ‖(q : ℂ) - Complex.I * ((s : ℂ).im : ℂ)‖ = ‖a‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) ha_pos'.le, Complex.sq_norm, Complex.normSq_apply]
      simp; nlinarith [hq_sq]
    dsimp only [w₁]
    rw [norm_div, norm_mul, Circle.norm_coe, mul_one, Complex.norm_conj, h1, div_self ha_pos'.ne']
  have hw₂_norm : ‖w₂‖ = 1 := by
    have h1 : ‖-(q : ℂ) - Complex.I * ((s : ℂ).im : ℂ)‖ = ‖a‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) ha_pos'.le, Complex.sq_norm, Complex.normSq_apply]
      simp; nlinarith [hq_sq]
    dsimp only [w₂]
    rw [norm_div, norm_mul, Circle.norm_coe, mul_one, Complex.norm_conj, h1, div_self ha_pos'.ne']
  let p₁ : Circle := ⟨w₁, mem_sphere_zero_iff_norm.mpr hw₁_norm⟩
  let p₂ : Circle := ⟨w₂, mem_sphere_zero_iff_norm.mpr hw₂_norm⟩
  have hp₁ : unitDiscAutBoundaryPerm e p₁ = p₁ := Subtype.ext (by
    rw [coe_unitDiscAutBoundaryPerm_apply,
      fixedPt_unitDiscAutFormula_iff_sq_eq hs ha0 (sphere_subset_closedBall p₁.property)]
    dsimp only [p₁, w₁]
    rw [← add_div, div_pow, div_pow, ← mul_div_assoc, div_eq_div_iff hca2_ne' hca2_ne']
    linear_combination (s : ℂ) ^ 2 * (starRingEnd ℂ a) ^ 2 * hq_c)
  have hp₂ : unitDiscAutBoundaryPerm e p₂ = p₂ := Subtype.ext (by
    rw [coe_unitDiscAutBoundaryPerm_apply,
      fixedPt_unitDiscAutFormula_iff_sq_eq hs ha0 (sphere_subset_closedBall p₂.property)]
    dsimp only [p₂, w₂]
    rw [← add_div, div_pow, div_pow, ← mul_div_assoc, div_eq_div_iff hca2_ne' hca2_ne']
    linear_combination (s : ℂ) ^ 2 * (starRingEnd ℂ a) ^ 2 * hq_c)
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
    have hc : w₁ - w₂ = 0 := sub_eq_zero.mpr (congrArg Subtype.val h)
    rw [show w₁ - w₂ = 2 * (q : ℂ) * (s : ℂ) / starRingEnd ℂ a by
      dsimp only [w₁, w₂]; field_simp [hca_ne']; ring, div_eq_zero_iff] at hc
    rcases hc with hm | hca
    · rcases mul_eq_zero.mp hm with h2q | hs0
      · rcases mul_eq_zero.mp h2q with h2 | hq0
        · norm_num at h2
        · exact hq_pos.ne' (Complex.ofReal_eq_zero.mp hq0)
      · exact s.coe_ne_zero hs0
    · exact hca_ne' hca
  exact ⟨fun ⟨z, hz⟩ ↦ he (eq_one_of_fixedPt_unitDisc_of_fixedPt_boundary hz hp₁),
    p₁, p₂, hp₁₂, hp₁, hp₂⟩

/-- **Complete trichotomy of nontrivial unit-disc automorphisms**: every `e : unitDiscAut` with
`e ≠ 1` is either elliptic, hyperbolic, or parabolic. -/
theorem trichotomy_of_ne_one {e : unitDiscAut} (he : e ≠ 1) :
    IsEllipticUnitDiscAut e ∨ IsHyperbolicUnitDiscAut e ∨ IsParabolicUnitDiscAut e := by
  by_cases ha0 : (unitDiscAutEquivProd e).2 = 0
  · refine Or.inl ⟨0, Complex.UnitDisc.coe_injective ?_⟩
    rw [coe_apply_eq_unitDiscAutFormula, unitDiscAutFormula_apply, ha0]; simp
  · obtain ⟨s, hs⟩ := Circle.exists_pow_nat_eq (unitDiscAutEquivProd e).1 two_ne_zero
    rcases lt_trichotomy (‖((unitDiscAutEquivProd e).2 : ℂ)‖ ^ 2 - (s : ℂ).im ^ 2) 0 with
      hlt | heq | hgt
    · exact Or.inl (isElliptic_of_disc_lt hs ha0 hlt)
    · exact Or.inr (Or.inr (isParabolic_of_disc_eq he hs ha0 heq))
    · exact Or.inr (Or.inl (isHyperbolic_of_disc_gt he hs ha0 hgt))

end Classification

end TauCeti.unitDiscAut
