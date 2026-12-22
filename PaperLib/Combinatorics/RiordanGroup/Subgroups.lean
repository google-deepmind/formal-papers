module

public import PaperLib.Combinatorics.RiordanGroup.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Subgroups of the Riordan Group and the Unit Shift `divXUnit`

This module constructs the unit quotient `TauCeti.FormalCoordinate.divXUnit φ` (representing
`φ(X) / X` as a unit of `R⟦X⟧`), defines the six classical subgroups of `RiordanArray R` together
with the double Appell and normalized subgroups, establishes group isomorphisms onto the Appell,
Lagrange, Bell, hitting-time, and derivative subgroups, characterizes the checkerboard subgroup as
the centralizer of `(1, -X)` and by parity of coefficients/entries when `2` is regular, and
constructs concrete nontrivial witnesses over `ℤ` (including `RiordanArray.pascalArray`).

## Main declarations

* `TauCeti.FormalCoordinate.divXUnit`, `TauCeti.FormalCoordinate.X_mul_divXUnit`,
  `TauCeti.FormalCoordinate.constantCoeff_divXUnit`, `TauCeti.FormalCoordinate.divXUnit_one`,
  `TauCeti.FormalCoordinate.divXUnit_mul`: the unit `φ(X) / X ∈ R⟦X⟧ˣ` for a formal coordinate `φ`.
* `RiordanArray.appellSubgroup`, `RiordanArray.appellMulEquiv`: the Appell subgroup `{D | D.h = 1}`
  and isomorphism `R⟦X⟧ˣ ≃* appellSubgroup R`.
* `RiordanArray.lagrangeSubgroup`, `RiordanArray.lagrangeMulEquiv`: the Lagrange (associated)
  subgroup `{D | D.d = 1}` and isomorphism `(TauCeti.FormalCoordinate R)ᵐᵒᵖ ≃* lagrangeSubgroup R`.
* `RiordanArray.bellSubgroup`, `RiordanArray.bellMulEquiv`: the Bell (renewal) subgroup
  `{D | D.h.toPowerSeries = X * D.d}` and isomorphism
  `(TauCeti.FormalCoordinate R)ᵐᵒᵖ ≃* bellSubgroup R`.
* `RiordanArray.hittingTimeSubgroup`, `RiordanArray.hittingTimeMulEquiv`: the hitting-time subgroup
  `{D | D.d * D.h.toPowerSeries = X * d⁄dX D.h.toPowerSeries}` and isomorphism onto it.
* `RiordanArray.derivativeSubgroup`, `RiordanArray.derivativeMulEquiv`: the derivative subgroup
  `{D | D.d = d⁄dX D.h.toPowerSeries}` and isomorphism onto it.
* `RiordanArray.checkerboardSubgroup`, `RiordanArray.checkerboardSubgroup_eq_centralizer_negX`,
  `RiordanArray.mem_checkerboardSubgroup_iff_coeff`,
  `RiordanArray.mem_checkerboardSubgroup_iff_entry`: the checkerboard subgroup, its centralizer
  identity with `(1, -X)`, and its parity characterization when `IsRegular (2 : R)`.
* `RiordanArray.doubleAppellSubgroup`, `RiordanArray.normalizedSubgroup`: the double Appell
  subgroup `{D | D.h = 1 ∨ D.h = homothety (-1)}` and the normalized subgroup
  `{D | constantCoeff D.d = 1}`.
* `RiordanArray.pascalArray`, `RiordanArray.entry_pascalArray`, `RiordanArray.allOnesArray`,
  `RiordanArray.derivativePascalArray`, `RiordanArray.evenCheckerboardArray`: concrete nontrivial
  witnesses over `ℤ` separating the subgroups.

## References

* Tian-Xiao He, Yuanziyi Zhang, *Centralizers of the Riordan Group*, arXiv:2105.07262 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open PowerSeries
open scoped BigOperators

namespace TauCeti.FormalCoordinate

variable {R : Type*} [CommRing R]

/-- The unique unit `φ.divXUnit ∈ R⟦X⟧ˣ` satisfying `X * (φ.divXUnit : R⟦X⟧) = φ.toPowerSeries`,
representing `φ(X) / X`. -/
noncomputable def divXUnit (φ : FormalCoordinate R) : R⟦X⟧ˣ :=
  ((@isUnit_iff_constantCoeff R _ (PowerSeries.mk fun n ↦ coeff (n + 1) φ.toPowerSeries)).mpr <|
    by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add]
      exact φ.isUnit_coeff_one).unit

/-- Unfolding identity for `TauCeti.FormalCoordinate.divXUnit`. -/
theorem divXUnit_def (φ : FormalCoordinate R) :
    (φ.divXUnit : R⟦X⟧) = PowerSeries.mk fun n ↦ coeff (n + 1) φ.toPowerSeries := by
  unfold divXUnit
  exact IsUnit.unit_spec _

/-- Multiplying `φ.divXUnit` by `X` recovers `φ.toPowerSeries`. -/
@[simp]
theorem X_mul_divXUnit (φ : FormalCoordinate R) :
    X * (φ.divXUnit : R⟦X⟧) = φ.toPowerSeries := by
  rw [divXUnit_def]
  have h := eq_X_mul_shift_add_const φ.toPowerSeries
  rw [φ.constantCoeff_toPowerSeries, map_zero, add_zero] at h
  exact h.symm

/-- The `n`-th coefficient of `φ.divXUnit` is the `(n + 1)`-st coefficient of `φ`. -/
theorem coeff_divXUnit (φ : FormalCoordinate R) (n : ℕ) :
    coeff n (φ.divXUnit : R⟦X⟧) = coeff (n + 1) φ.toPowerSeries := by
  rw [divXUnit_def, coeff_mk]

/-- The constant coefficient of `φ.divXUnit` is the linear coefficient of `φ`. -/
@[simp]
theorem constantCoeff_divXUnit (φ : FormalCoordinate R) :
    constantCoeff (φ.divXUnit : R⟦X⟧) = coeff 1 φ.toPowerSeries := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_divXUnit, zero_add]

/-- Any power series `f` with `X * f = φ.toPowerSeries` equals `φ.divXUnit`. -/
theorem eq_divXUnit_of_X_mul_eq {φ : FormalCoordinate R} {f : R⟦X⟧}
    (hf : X * f = φ.toPowerSeries) : f = (φ.divXUnit : R⟦X⟧) :=
  X_mul_cancel (hf.trans (X_mul_divXUnit φ).symm)

/-- The shifted unit of the identity coordinate `X` is `1`. -/
@[simp]
theorem divXUnit_one : (1 : FormalCoordinate R).divXUnit = 1 :=
  Units.ext <| (eq_divXUnit_of_X_mul_eq (φ := (1 : FormalCoordinate R)) (by simp)).symm

/-- Multiplicative composition law for `divXUnit`:
`((φ * ψ).divXUnit : R⟦X⟧) = (ψ.divXUnit : R⟦X⟧) * (φ.divXUnit : R⟦X⟧).subst ψ.toPowerSeries`. -/
@[simp]
theorem divXUnit_mul (φ ψ : FormalCoordinate R) :
    ((φ * ψ).divXUnit : R⟦X⟧) =
      (ψ.divXUnit : R⟦X⟧) * (φ.divXUnit : R⟦X⟧).subst ψ.toPowerSeries := by
  refine (eq_divXUnit_of_X_mul_eq ?_).symm
  calc
    X * ((ψ.divXUnit : R⟦X⟧) * (φ.divXUnit : R⟦X⟧).subst ψ.toPowerSeries)
        = (X * (ψ.divXUnit : R⟦X⟧)) * (φ.divXUnit : R⟦X⟧).subst ψ.toPowerSeries := by ring
    _ = ψ.toPowerSeries * (φ.divXUnit : R⟦X⟧).subst ψ.toPowerSeries := by rw [X_mul_divXUnit]
    _ = (X * (φ.divXUnit : R⟦X⟧)).subst ψ.toPowerSeries := by
          rw [subst_mul ψ.hasSubst, subst_X ψ.hasSubst]
    _ = (φ * ψ).toPowerSeries := by rw [X_mul_divXUnit, toPowerSeries_mul]

/-- The shift units of `φ` and `φ⁻¹` satisfy `(φ⁻¹.divXUnit)(X) * (φ.divXUnit)(φ⁻¹(X)) = 1`. -/
theorem divXUnit_inv_mul_subst_inv (φ : FormalCoordinate R) :
    (φ⁻¹.divXUnit : R⟦X⟧) * (φ.divXUnit : R⟦X⟧).subst φ⁻¹.toPowerSeries = 1 := by
  have h := divXUnit_mul φ φ⁻¹
  rw [mul_inv_cancel, divXUnit_one, Units.val_one] at h
  exact h.symm

end TauCeti.FormalCoordinate

namespace RiordanArray

/-! ### Classical Subgroups of the Riordan Group -/

/-- The **Appell subgroup** of `RiordanArray R`, consisting of arrays `(d, X)` (`D.h = 1`). It is
the kernel of `RiordanArray.hHom`, hence a normal subgroup. -/
noncomputable def appellSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanArray R) :=
  hHom.ker

/-- Unfolding identity for `RiordanArray.appellSubgroup`. -/
theorem appellSubgroup_def (R : Type*) [CommRing R] :
    appellSubgroup R = hHom.ker :=
  rfl

section

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem mem_appellSubgroup_iff {D : RiordanArray R} : D ∈ appellSubgroup R ↔ D.h = 1 := by
  rw [appellSubgroup_def, MonoidHom.mem_ker, hHom_apply, MulOpposite.op_eq_one_iff]

/-- Group isomorphism between `R⟦X⟧ˣ` and the Appell subgroup `{D | D.h = 1}`. -/
noncomputable def appellMulEquiv : R⟦X⟧ˣ ≃* appellSubgroup R where
  toFun u := ⟨⟨(u : R⟦X⟧), isUnit_constantCoeff _ u.isUnit, 1⟩, mem_appellSubgroup_iff.mpr rfl⟩
  invFun D := D.val.dUnit
  left_inv u := Units.ext (val_dUnit _)
  right_inv D := Subtype.ext <| by
    ext1
    · exact val_dUnit D.val
    · exact (mem_appellSubgroup_iff.mp D.property).symm
  map_mul' u₁ u₂ := Subtype.ext <| by
    ext1
    · simp [d_mul]
    · simp [h_mul]

@[simp]
theorem d_coe_appellMulEquiv_apply (u : R⟦X⟧ˣ) :
    ((appellMulEquiv u : appellSubgroup R) : RiordanArray R).d = (u : R⟦X⟧) :=
  rfl

@[simp]
theorem h_coe_appellMulEquiv_apply (u : R⟦X⟧ˣ) :
    ((appellMulEquiv u : appellSubgroup R) : RiordanArray R).h = 1 :=
  rfl

@[simp]
theorem appellMulEquiv_symm_apply (D : appellSubgroup R) :
    appellMulEquiv.symm D = D.val.dUnit :=
  rfl

end

/-- The **Lagrange (associated) subgroup** of `RiordanArray R`, consisting of arrays `(1, h)`
(`D.d = 1`). -/
noncomputable def lagrangeSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanArray R) where
  carrier := {D | D.d = 1}
  one_mem' := d_one
  mul_mem' {D₁ D₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    simp only [d_mul, h₁, h₂, subst_one, mul_one]
  inv_mem' {D} h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    have hu : D.dUnit = 1 := Units.ext (by rw [val_dUnit, h, Units.val_one])
    simp only [d_inv, hu, inv_one, Units.val_one, subst_one]

section

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem mem_lagrangeSubgroup_iff {D : RiordanArray R} : D ∈ lagrangeSubgroup R ↔ D.d = 1 :=
  Iff.rfl

/-- Group isomorphism between `(TauCeti.FormalCoordinate R)ᵐᵒᵖ` and the Lagrange subgroup. -/
noncomputable def lagrangeMulEquiv : (TauCeti.FormalCoordinate R)ᵐᵒᵖ ≃* lagrangeSubgroup R where
  toFun φ := ⟨⟨1, isUnit_one, φ.unop⟩, mem_lagrangeSubgroup_iff.mpr rfl⟩
  invFun D := .op D.val.h
  left_inv _ := rfl
  right_inv D := Subtype.ext <| by
    ext1
    · exact (mem_lagrangeSubgroup_iff.mp D.property).symm
    · rfl
  map_mul' _ _ := Subtype.ext <| by
    ext1
    · simp [d_mul]
    · simp [h_mul]

@[simp]
theorem d_coe_lagrangeMulEquiv_apply (φ : (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    ((lagrangeMulEquiv φ : lagrangeSubgroup R) : RiordanArray R).d = 1 :=
  rfl

@[simp]
theorem h_coe_lagrangeMulEquiv_apply (φ : (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    ((lagrangeMulEquiv φ : lagrangeSubgroup R) : RiordanArray R).h = φ.unop :=
  rfl

@[simp]
theorem lagrangeMulEquiv_symm_apply (D : lagrangeSubgroup R) :
    lagrangeMulEquiv.symm D = .op D.val.h :=
  rfl

/-- The Appell and Lagrange subgroups intersect trivially. -/
theorem appellSubgroup_inf_lagrangeSubgroup :
    appellSubgroup R ⊓ lagrangeSubgroup R = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [Subgroup.mem_bot]
  ext1
  · exact mem_lagrangeSubgroup_iff.mp hD.2
  · exact mem_appellSubgroup_iff.mp hD.1

/-- Every proper Riordan array `(d, h)` factors canonically as `(d, X) * (1, h)`, a product of an
Appell array and a Lagrange array. -/
theorem eq_appell_mul_lagrange (D : RiordanArray R) :
    D = ⟨D.d, D.isUnit_constantCoeff_d, 1⟩ * ⟨1, isUnit_one, D.h⟩ := by
  ext1 <;> simp

end

/-- The **Bell (renewal) subgroup** of `RiordanArray R`, consisting of arrays `(d, X d)`
(`D.h.toPowerSeries = X * D.d`). -/
noncomputable def bellSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanArray R) where
  carrier := {D | D.h.toPowerSeries = X * D.d}
  one_mem' := by simp
  mul_mem' {D₁ D₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [h_mul, d_mul, TauCeti.FormalCoordinate.toPowerSeries_mul, h₂, subst_mul D₁.h.hasSubst,
      subst_X D₁.h.hasSubst, h₁, mul_assoc]
  inv_mem' {D} h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    have hcomp : D.h.toPowerSeries.subst D.h⁻¹.toPowerSeries = X := by
      rw [← TauCeti.FormalCoordinate.toPowerSeries_mul, mul_inv_cancel,
        TauCeti.FormalCoordinate.toPowerSeries_one]
    rw [h, subst_mul D.h⁻¹.hasSubst, subst_X D.h⁻¹.hasSubst] at hcomp
    have hd : D⁻¹.d * D.d.subst D.h⁻¹.toPowerSeries = 1 := by
      rw [d_inv, ← subst_mul D.h⁻¹.hasSubst, ← val_dUnit D, Units.inv_mul]
      simp
    rw [h_inv]
    calc
      D.h⁻¹.toPowerSeries = D.h⁻¹.toPowerSeries * (D.d.subst D.h⁻¹.toPowerSeries * D⁻¹.d) := by
        rw [mul_comm (D.d.subst _), hd, mul_one]
      _ = (D.h⁻¹.toPowerSeries * D.d.subst D.h⁻¹.toPowerSeries) * D⁻¹.d := by ring
      _ = X * D⁻¹.d := by rw [hcomp]

section

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem mem_bellSubgroup_iff {D : RiordanArray R} :
    D ∈ bellSubgroup R ↔ D.h.toPowerSeries = X * D.d :=
  Iff.rfl

/-- Group isomorphism between `(TauCeti.FormalCoordinate R)ᵐᵒᵖ` and the Bell subgroup, sending
`.op h` to `(h / X, h)`. -/
noncomputable def bellMulEquiv : (TauCeti.FormalCoordinate R)ᵐᵒᵖ ≃* bellSubgroup R where
  toFun φ :=
    ⟨⟨(φ.unop.divXUnit : R⟦X⟧), isUnit_constantCoeff _ φ.unop.divXUnit.isUnit, φ.unop⟩,
      mem_bellSubgroup_iff.mpr (TauCeti.FormalCoordinate.X_mul_divXUnit φ.unop).symm⟩
  invFun D := .op D.val.h
  left_inv _ := rfl
  right_inv D := Subtype.ext <| by
    ext1
    · exact (TauCeti.FormalCoordinate.eq_divXUnit_of_X_mul_eq
        (mem_bellSubgroup_iff.mp D.property).symm).symm
    · rfl
  map_mul' _ _ := Subtype.ext <| by
    ext1
    · simp [d_mul]
    · simp [h_mul]

@[simp]
theorem d_coe_bellMulEquiv_apply (φ : (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    ((bellMulEquiv φ : bellSubgroup R) : RiordanArray R).d = (φ.unop.divXUnit : R⟦X⟧) :=
  rfl

@[simp]
theorem h_coe_bellMulEquiv_apply (φ : (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    ((bellMulEquiv φ : bellSubgroup R) : RiordanArray R).h = φ.unop :=
  rfl

@[simp]
theorem bellMulEquiv_symm_apply (D : bellSubgroup R) :
    bellMulEquiv.symm D = .op D.val.h :=
  rfl

end

/-- The **hitting-time subgroup** of `RiordanArray R`, consisting of arrays `(d, h)` satisfying
`d * h = X * h'`. -/
noncomputable def hittingTimeSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanArray R) where
  carrier := {D | D.d * D.h.toPowerSeries = X * d⁄dX D.h.toPowerSeries}
  one_mem' := by simp
  mul_mem' {D₁ D₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [d_mul, h_mul, TauCeti.FormalCoordinate.toPowerSeries_mul, derivative_subst D₁.h.hasSubst]
    calc
      D₁.d * D₂.d.subst D₁.h.toPowerSeries * D₂.h.toPowerSeries.subst D₁.h.toPowerSeries
          = D₁.d * (D₂.d * D₂.h.toPowerSeries).subst D₁.h.toPowerSeries := by
              rw [subst_mul D₁.h.hasSubst, mul_assoc]
      _ = D₁.d * (X * d⁄dX D₂.h.toPowerSeries).subst D₁.h.toPowerSeries := by rw [h₂]
      _ = (D₁.d * D₁.h.toPowerSeries) * (d⁄dX D₂.h.toPowerSeries).subst D₁.h.toPowerSeries := by
            rw [subst_mul D₁.h.hasSubst, subst_X D₁.h.hasSubst, mul_assoc]
      _ = X * ((d⁄dX D₂.h.toPowerSeries).subst D₁.h.toPowerSeries * d⁄dX D₁.h.toPowerSeries) := by
            rw [h₁]; ring
  inv_mem' {D} h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    simp only [d_inv, h_inv]
    have hcomp : D.h.toPowerSeries.subst D.h⁻¹.toPowerSeries = X := by
      rw [← TauCeti.FormalCoordinate.toPowerSeries_mul, mul_inv_cancel,
        TauCeti.FormalCoordinate.toPowerSeries_one]
    have hderiv : (d⁄dX D.h.toPowerSeries).subst D.h⁻¹.toPowerSeries * d⁄dX D.h⁻¹.toPowerSeries =
        1 := by
      rw [← derivative_subst D.h⁻¹.hasSubst, hcomp, derivative_X]
    have hsubst := congrArg (PowerSeries.subst D.h⁻¹.toPowerSeries) h
    rw [subst_mul D.h⁻¹.hasSubst, subst_mul D.h⁻¹.hasSubst, subst_X D.h⁻¹.hasSubst, hcomp] at hsubst
    have hd : (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries *
        D.d.subst D.h⁻¹.toPowerSeries = 1 := by
      rw [← subst_mul D.h⁻¹.hasSubst, ← val_dUnit D, Units.inv_mul]
      simp
    calc
      (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries * D.h⁻¹.toPowerSeries
          = (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries * D.h⁻¹.toPowerSeries *
              ((d⁄dX D.h.toPowerSeries).subst D.h⁻¹.toPowerSeries *
                d⁄dX D.h⁻¹.toPowerSeries) := by
              rw [hderiv, mul_one]
      _ = (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries *
            (D.h⁻¹.toPowerSeries * (d⁄dX D.h.toPowerSeries).subst D.h⁻¹.toPowerSeries) *
              d⁄dX D.h⁻¹.toPowerSeries := by ring
      _ = (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries *
            (D.d.subst D.h⁻¹.toPowerSeries * X) * d⁄dX D.h⁻¹.toPowerSeries := by rw [← hsubst]
      _ = ((((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries *
            D.d.subst D.h⁻¹.toPowerSeries) * (X * d⁄dX D.h⁻¹.toPowerSeries) := by ring
      _ = X * d⁄dX D.h⁻¹.toPowerSeries := by rw [hd, one_mul]

section

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem mem_hittingTimeSubgroup_iff {D : RiordanArray R} :
    D ∈ hittingTimeSubgroup R ↔ D.d * D.h.toPowerSeries = X * d⁄dX D.h.toPowerSeries :=
  Iff.rfl

/-- Group isomorphism between `(TauCeti.FormalCoordinate R)ᵐᵒᵖ` and the hitting-time subgroup,
sending `.op h` to `(X h' / h, h)`. -/
noncomputable def hittingTimeMulEquiv :
    (TauCeti.FormalCoordinate R)ᵐᵒᵖ ≃* hittingTimeSubgroup R :=
  MulEquiv.symm
    { toFun := fun D ↦ .op D.val.h
      invFun := fun φ ↦
        ⟨⟨d⁄dX φ.unop.toPowerSeries * ((φ.unop.divXUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧), by
            have hc : constantCoeff (d⁄dX φ.unop.toPowerSeries) =
                constantCoeff (φ.unop.divXUnit : R⟦X⟧) := by
              rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
              simp
            rw [map_mul, hc, ← map_mul, Units.mul_inv]
            simp, φ.unop⟩, by
          rw [mem_hittingTimeSubgroup_iff]
          dsimp only
          conv_lhs => rhs; rw [← TauCeti.FormalCoordinate.X_mul_divXUnit φ.unop]
          calc
            d⁄dX φ.unop.toPowerSeries * ((φ.unop.divXUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
                (X * (φ.unop.divXUnit : R⟦X⟧))
                = X * d⁄dX φ.unop.toPowerSeries *
                    ((φ.unop.divXUnit : R⟦X⟧) * ((φ.unop.divXUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by ring
            _ = X * d⁄dX φ.unop.toPowerSeries := by
                  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
      left_inv := fun D ↦ Subtype.ext <| by
        have hmem := mem_hittingTimeSubgroup_iff.mp D.property
        conv_lhs at hmem => rhs; rw [← TauCeti.FormalCoordinate.X_mul_divXUnit D.val.h]
        have hcancel : D.val.d * (D.val.h.divXUnit : R⟦X⟧) = d⁄dX D.val.h.toPowerSeries :=
          X_mul_cancel (by linear_combination hmem)
        ext1
        · dsimp only [MulOpposite.unop_op]
          calc
            d⁄dX D.val.h.toPowerSeries * ((D.val.h.divXUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
                = D.val.d * ((D.val.h.divXUnit : R⟦X⟧) * ((D.val.h.divXUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
                  := by
                    rw [← hcancel, mul_assoc]
            _ = D.val.d := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        · rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

@[simp]
theorem d_coe_hittingTimeMulEquiv_apply (φ : (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    ((hittingTimeMulEquiv φ : hittingTimeSubgroup R) : RiordanArray R).d =
      d⁄dX φ.unop.toPowerSeries * ((φ.unop.divXUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  rfl

@[simp]
theorem h_coe_hittingTimeMulEquiv_apply (φ : (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    ((hittingTimeMulEquiv φ : hittingTimeSubgroup R) : RiordanArray R).h = φ.unop :=
  rfl

@[simp]
theorem hittingTimeMulEquiv_symm_apply (D : hittingTimeSubgroup R) :
    hittingTimeMulEquiv.symm D = .op D.val.h :=
  rfl

end

/-- The **derivative subgroup** of `RiordanArray R`, consisting of arrays `(h', h)`
(`D.d = d⁄dX D.h.toPowerSeries`). -/
noncomputable def derivativeSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanArray R) where
  carrier := {D | D.d = d⁄dX D.h.toPowerSeries}
  one_mem' := by simp
  mul_mem' {D₁ D₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [d_mul, h_mul, TauCeti.FormalCoordinate.toPowerSeries_mul, derivative_subst D₁.h.hasSubst,
      h₁, h₂, mul_comm]
  inv_mem' {D} h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    simp only [d_inv]
    have hcomp : D.h.toPowerSeries.subst D.h⁻¹.toPowerSeries = X := by
      rw [← TauCeti.FormalCoordinate.toPowerSeries_mul, mul_inv_cancel,
        TauCeti.FormalCoordinate.toPowerSeries_one]
    have hderiv : D.d.subst D.h⁻¹.toPowerSeries * d⁄dX D.h⁻¹.toPowerSeries = 1 := by
      rw [h, ← derivative_subst D.h⁻¹.hasSubst, hcomp, derivative_X]
    have hd : (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries *
        D.d.subst D.h⁻¹.toPowerSeries = 1 := by
      rw [← subst_mul D.h⁻¹.hasSubst, ← val_dUnit D, Units.inv_mul]
      simp
    rw [h_inv]
    calc
      (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries
          = (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries *
              (D.d.subst D.h⁻¹.toPowerSeries * d⁄dX D.h⁻¹.toPowerSeries) := by rw [hderiv, mul_one]
      _ = ((((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst D.h⁻¹.toPowerSeries *
            D.d.subst D.h⁻¹.toPowerSeries) * d⁄dX D.h⁻¹.toPowerSeries := by ring
      _ = d⁄dX D.h⁻¹.toPowerSeries := by rw [hd, one_mul]

section

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem mem_derivativeSubgroup_iff {D : RiordanArray R} :
    D ∈ derivativeSubgroup R ↔ D.d = d⁄dX D.h.toPowerSeries :=
  Iff.rfl

/-- Group isomorphism between `(TauCeti.FormalCoordinate R)ᵐᵒᵖ` and the derivative subgroup,
sending `.op h` to `(h', h)`. -/
noncomputable def derivativeMulEquiv :
    (TauCeti.FormalCoordinate R)ᵐᵒᵖ ≃* derivativeSubgroup R :=
  MulEquiv.symm
    { toFun := fun D ↦ .op D.val.h
      invFun := fun φ ↦
        ⟨⟨d⁄dX φ.unop.toPowerSeries, by
            rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
            simpa using φ.unop.isUnit_coeff_one, φ.unop⟩,
          mem_derivativeSubgroup_iff.mpr rfl⟩
      left_inv := fun D ↦ Subtype.ext <| by
        ext1
        · exact (mem_derivativeSubgroup_iff.mp D.property).symm
        · rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

@[simp]
theorem d_coe_derivativeMulEquiv_apply (φ : (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    ((derivativeMulEquiv φ : derivativeSubgroup R) : RiordanArray R).d =
      d⁄dX φ.unop.toPowerSeries :=
  rfl

@[simp]
theorem h_coe_derivativeMulEquiv_apply (φ : (TauCeti.FormalCoordinate R)ᵐᵒᵖ) :
    ((derivativeMulEquiv φ : derivativeSubgroup R) : RiordanArray R).h = φ.unop :=
  rfl

@[simp]
theorem derivativeMulEquiv_symm_apply (D : derivativeSubgroup R) :
    derivativeMulEquiv.symm D = .op D.val.h :=
  rfl

end

/-! ### Checkerboard, Double Appell, and Normalized Subgroups -/

/-- The **checkerboard subgroup** of `RiordanArray R`, consisting of arrays `(d, h)` with
`d(-X) = d(X)` and `h(-X) = -h(X)`, realized as the centralizer of `(1, -X)`. -/
noncomputable def checkerboardSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanArray R) :=
  Subgroup.centralizer
    {(⟨1, isUnit_one, TauCeti.FormalCoordinate.homothety (-1)⟩ : RiordanArray R)}

section

variable {R : Type*} [CommRing R]

/-- The checkerboard subgroup is the centralizer of the alternating identity array `(1, -X)`. -/
theorem checkerboardSubgroup_eq_centralizer_negX :
    checkerboardSubgroup R =
      Subgroup.centralizer
        {(⟨1, isUnit_one, TauCeti.FormalCoordinate.homothety (-1)⟩ : RiordanArray R)} :=
  rfl

@[simp, grind =]
theorem mem_checkerboardSubgroup_iff {D : RiordanArray R} :
    D ∈ checkerboardSubgroup R ↔
      D.d.subst (-X) = D.d ∧ D.h.toPowerSeries.subst (-X) = -D.h.toPowerSeries := by
  let E : RiordanArray R := ⟨1, isUnit_one, TauCeti.FormalCoordinate.homothety (-1)⟩
  have hEd : E.d = 1 := rfl
  have hEh : E.h.toPowerSeries = -X := by
    simp [E]
  change D ∈ Subgroup.centralizer {E} ↔ _
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, RiordanArray.ext_iff,
    TauCeti.FormalCoordinate.ext_iff]
  simp only [d_mul, h_mul, TauCeti.FormalCoordinate.toPowerSeries_mul, hEd, hEh,
    subst_one, mul_one, one_mul]
  have hneg : (-X : R⟦X⟧).subst D.h.toPowerSeries = -D.h.toPowerSeries := by
    rw [← coe_substAlgHom D.h.hasSubst, map_neg, coe_substAlgHom, subst_X D.h.hasSubst]
  rw [hneg]
  exact and_congr eq_comm eq_comm

private theorem coeff_subst_neg_X (f : R⟦X⟧) (n : ℕ) :
    coeff n (f.subst (-X)) = (-1 : R) ^ n * coeff n f := by
  have hneg : (-X : R⟦X⟧) = (-1 : R) • X := by simp
  rw [hneg, ← rescale_eq_subst, coeff_rescale]

/-- Under `IsRegular (2 : R)`, an array `(d, h)` belongs to the checkerboard subgroup if and only
if all odd coefficients of `d` and all even coefficients of `h` vanish. -/
theorem mem_checkerboardSubgroup_iff_coeff (h2 : IsRegular (2 : R)) {D : RiordanArray R} :
    D ∈ checkerboardSubgroup R ↔
      (∀ n, Odd n → coeff n D.d = 0) ∧ (∀ n, Even n → coeff n D.h.toPowerSeries = 0) := by
  rw [mem_checkerboardSubgroup_iff, PowerSeries.ext_iff, PowerSeries.ext_iff]
  simp_rw [coeff_subst_neg_X, map_neg]
  refine and_congr ?_ ?_
  · refine ⟨fun hd n hn ↦ ?_, fun hd n ↦ ?_⟩
    · have h := hd n
      rw [hn.neg_one_pow, neg_one_mul] at h
      exact h2.left (by linear_combination -h)
    · rcases Nat.even_or_odd n with hn | hn
      · rw [hn.neg_one_pow, one_mul]
      · rw [hd n hn, mul_zero]
  · refine ⟨fun hh n hn ↦ ?_, fun hh n ↦ ?_⟩
    · have h := hh n
      rw [hn.neg_one_pow, one_mul] at h
      exact h2.left (by linear_combination h)
    · rcases Nat.even_or_odd n with hn | hn
      · rw [hh n hn, mul_zero, neg_zero]
      · rw [hn.neg_one_pow, neg_one_mul]

/-- Under `IsRegular (2 : R)`, an array belongs to the checkerboard subgroup if and only if its
`(n, k)`-entry vanishes whenever `n + k` is odd. -/
theorem mem_checkerboardSubgroup_iff_entry (h2 : IsRegular (2 : R)) {D : RiordanArray R} :
    D ∈ checkerboardSubgroup R ↔ ∀ n k, Odd (n + k) → D.entry n k = 0 := by
  refine ⟨fun hD n k hnk ↦ ?_, fun hD ↦ ?_⟩
  · have ⟨hd, hh⟩ := mem_checkerboardSubgroup_iff.mp hD
    have hs : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
    have heq : (D.d * D.h.toPowerSeries ^ k).subst (-X) =
        (-1 : R) ^ k • (D.d * D.h.toPowerSeries ^ k) := by
      rw [subst_mul hs, subst_pow hs, hd, hh, neg_pow, smul_eq_C_mul]
      simp only [map_pow, map_neg, map_one]
      ring
    have hc := congrArg (coeff n) heq
    rw [coeff_subst_neg_X, coeff_smul, smul_eq_mul, ← entry_def] at hc
    rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd k with hk | hk
    · exact absurd (hn.add hk) (Nat.not_even_iff_odd.mpr hnk)
    · rw [hn.neg_one_pow, hk.neg_one_pow, one_mul, neg_one_mul] at hc
      exact h2.left (by linear_combination hc)
    · rw [hn.neg_one_pow, hk.neg_one_pow, neg_one_mul, one_mul] at hc
      exact h2.left (by linear_combination -hc)
    · exact absurd (hn.add_odd hk) (Nat.not_even_iff_odd.mpr hnk)
  · rw [mem_checkerboardSubgroup_iff_coeff h2]
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · simpa only [entry_zero_col] using hD n 0 (by simpa using hn)
    · have h1 : ∀ m, Even m → coeff m (D.d * D.h.toPowerSeries) = 0 := fun m hm ↦ by
        simpa only [entry_def, pow_one] using hD m 1 (hm.add_one)
      have hdd : D.d.subst (-X) = D.d := by
        ext m
        rw [coeff_subst_neg_X]
        rcases Nat.even_or_odd m with hm | hm
        · rw [hm.neg_one_pow, one_mul]
        · rw [show coeff m D.d = 0 from by
            simpa only [entry_zero_col] using hD m 0 (by simpa using hm), mul_zero]
      have hdh : (D.d * D.h.toPowerSeries).subst (-X) = -(D.d * D.h.toPowerSeries) := by
        ext m
        rw [coeff_subst_neg_X, map_neg]
        rcases Nat.even_or_odd m with hm | hm
        · rw [h1 m hm, mul_zero, neg_zero]
        · rw [hm.neg_one_pow, neg_one_mul]
      have hs : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
      rw [subst_mul hs, hdd] at hdh
      have hh : D.h.toPowerSeries.subst (-X) = -D.h.toPowerSeries := by
        have hmul := congrArg (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ·) hdh
        simpa only [← mul_assoc, ← val_dUnit D, Units.inv_mul, Units.val_one, one_mul,
          mul_neg] using hmul
      have hc := congrArg (coeff n) hh
      rw [coeff_subst_neg_X, hn.neg_one_pow, one_mul, map_neg] at hc
      exact h2.left (by linear_combination hc)

end

/-- The **double Appell subgroup** of `RiordanArray R`, consisting of arrays `(d, ±X)`. -/
noncomputable def doubleAppellSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanArray R) where
  carrier := {D | D.h = 1 ∨ D.h = TauCeti.FormalCoordinate.homothety (-1)}
  one_mem' := Or.inl h_one
  mul_mem' {D₁ D₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, h_mul] at h₁ h₂ ⊢
    rcases h₂ with h₂ | h₂ <;> rcases h₁ with h₁ | h₁
    · exact Or.inl (by rw [h₂, h₁, one_mul])
    · exact Or.inr (by rw [h₂, h₁, one_mul])
    · exact Or.inr (by rw [h₂, h₁, mul_one])
    · exact Or.inl (by simp [h₂, h₁, ← map_mul])
  inv_mem' {D} h := by
    simp only [Set.mem_ofPred_eq, h_inv] at h ⊢
    rcases h with h | h
    · exact Or.inl (by rw [h, inv_one])
    · exact Or.inr (by rw [h, ← map_inv, inv_neg, inv_one])

section

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem mem_doubleAppellSubgroup_iff {D : RiordanArray R} :
    D ∈ doubleAppellSubgroup R ↔
      D.h = 1 ∨ D.h = TauCeti.FormalCoordinate.homothety (-1) :=
  Iff.rfl

/-- The Appell subgroup is contained in the double Appell subgroup. -/
theorem appellSubgroup_le_doubleAppellSubgroup :
    appellSubgroup R ≤ doubleAppellSubgroup R := by
  intro D hD
  exact Or.inl (mem_appellSubgroup_iff.mp hD)

end

/-- The **normalized subgroup** of `RiordanArray R`, consisting of arrays with `d(0) = 1`. It is
the kernel of `RiordanArray.constantCoeffHom`, hence a normal subgroup. -/
noncomputable def normalizedSubgroup (R : Type*) [CommRing R] : Subgroup (RiordanArray R) :=
  constantCoeffHom.ker

/-- Unfolding identity for `RiordanArray.normalizedSubgroup`. -/
theorem normalizedSubgroup_def (R : Type*) [CommRing R] :
    normalizedSubgroup R = constantCoeffHom.ker :=
  rfl

section

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem mem_normalizedSubgroup_iff {D : RiordanArray R} :
    D ∈ normalizedSubgroup R ↔ constantCoeff D.d = 1 := by
  rw [normalizedSubgroup_def, MonoidHom.mem_ker, Units.ext_iff, val_constantCoeffHom,
    Units.val_one]

/-- Every Lagrange array is normalized. -/
theorem lagrangeSubgroup_le_normalizedSubgroup :
    lagrangeSubgroup R ≤ normalizedSubgroup R := by
  intro D hD
  rw [mem_normalizedSubgroup_iff, mem_lagrangeSubgroup_iff.mp hD, constantCoeff_one]

/-- Every hitting-time array is normalized. -/
theorem hittingTimeSubgroup_le_normalizedSubgroup :
    hittingTimeSubgroup R ≤ normalizedSubgroup R := by
  intro D hD
  rw [mem_normalizedSubgroup_iff]
  have h1 := congrArg (coeff 1) (mem_hittingTimeSubgroup_iff.mp hD)
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [coeff_mul, hanti, Finset.sum_insert (by decide), Finset.sum_singleton] at h1
  dsimp only at h1
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    D.h.constantCoeff_toPowerSeries, mul_zero, add_zero, coeff_succ_X_mul, coeff_derivative] at h1
  simp only [Nat.cast_zero, zero_add, mul_one] at h1
  let hu := D.h.isUnit_coeff_one.unit
  have hcoeff : coeff 1 D.h.toPowerSeries = (hu : R) := (IsUnit.unit_spec _).symm
  rw [hcoeff] at h1
  have hmul := congrArg (· * ((hu⁻¹ : Rˣ) : R)) h1
  simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] using hmul

end

/-! ### Concrete Nontrivial Witnesses over `ℤ` -/

/-- The **Pascal Riordan array** `(1 / (1 - X), X / (1 - X))` over `ℤ`, whose `(n, k)`-entry is
the binomial coefficient `n.choose k`. -/
noncomputable def pascalArray : RiordanArray ℤ where
  d := (invOneSubPow ℤ 1 : ℤ⟦X⟧)
  isUnit_constantCoeff_d := by
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one]
    simp
  h :=
    { toPowerSeries := X * (invOneSubPow ℤ 1 : ℤ⟦X⟧)
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by
        rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
          invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one]
        simp }

@[simp]
theorem d_pascalArray : pascalArray.d = (invOneSubPow ℤ 1 : ℤ⟦X⟧) :=
  rfl

@[simp]
theorem toPowerSeries_h_pascalArray :
    pascalArray.h.toPowerSeries = X * (invOneSubPow ℤ 1 : ℤ⟦X⟧) :=
  rfl

/-- The `(n, k)`-entry of `pascalArray` is the binomial coefficient `(n.choose k : ℤ)`. -/
@[simp]
theorem entry_pascalArray (n k : ℕ) : pascalArray.entry n k = (n.choose k : ℤ) := by
  have hd1 : (invOneSubPow ℤ 1 : ℤ⟦X⟧) = PowerSeries.mk 1 := by
    ext m
    simp [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one]
  rw [entry_def, d_pascalArray, toPowerSeries_h_pascalArray, hd1, mul_pow, ← mul_assoc,
    mul_comm _ (X ^ k), mul_assoc, ← pow_succ', mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mk, Nat.add_sub_of_le h]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero]

/-- `pascalArray` belongs to the Bell subgroup. -/
theorem pascalArray_mem_bellSubgroup : pascalArray ∈ bellSubgroup ℤ := by
  rw [mem_bellSubgroup_iff, toPowerSeries_h_pascalArray, d_pascalArray]

/-- `pascalArray` belongs to the hitting-time subgroup. -/
theorem pascalArray_mem_hittingTimeSubgroup : pascalArray ∈ hittingTimeSubgroup ℤ := by
  rw [mem_hittingTimeSubgroup_iff, d_pascalArray, toPowerSeries_h_pascalArray]
  have h1 : (invOneSubPow ℤ 1 : ℤ⟦X⟧) * (1 - X) = 1 := by
    simpa only [invOneSubPow_inv_eq_one_sub_pow, pow_one] using (invOneSubPow ℤ 1).val_inv
  have hd : d⁄dX (X * (invOneSubPow ℤ 1 : ℤ⟦X⟧)) = (invOneSubPow ℤ 1 : ℤ⟦X⟧) ^ 2 := by
    rw [Derivation.leibniz, derivative_X]
    simp only [smul_eq_mul, mul_one]
    have hinv : d⁄dX (invOneSubPow ℤ 1 : ℤ⟦X⟧) = (invOneSubPow ℤ 1 : ℤ⟦X⟧) ^ 2 := by
      have hd1 := congrArg d⁄dX h1
      rw [Derivation.leibniz] at hd1
      simp only [smul_eq_mul, map_sub, derivative_one, derivative_X, zero_sub, mul_neg,
        mul_one] at hd1
      have hd2 := congrArg ((invOneSubPow ℤ 1 : ℤ⟦X⟧) * ·) hd1
      rw [mul_add, ← mul_assoc, h1, one_mul, mul_zero] at hd2
      linear_combination hd2
    rw [hinv]
    have hmul : (invOneSubPow ℤ 1 : ℤ⟦X⟧) + X * (invOneSubPow ℤ 1 : ℤ⟦X⟧) ^ 2 =
        (invOneSubPow ℤ 1 : ℤ⟦X⟧) ^ 2 * ((1 - X) + X) := by
      calc
        (invOneSubPow ℤ 1 : ℤ⟦X⟧) + X * (invOneSubPow ℤ 1 : ℤ⟦X⟧) ^ 2
            = (invOneSubPow ℤ 1 : ℤ⟦X⟧) * ((invOneSubPow ℤ 1 : ℤ⟦X⟧) * (1 - X)) +
                X * (invOneSubPow ℤ 1 : ℤ⟦X⟧) ^ 2 := by rw [h1, mul_one]
        _ = (invOneSubPow ℤ 1 : ℤ⟦X⟧) ^ 2 * ((1 - X) + X) := by ring
    rw [add_comm (X * _), hmul, sub_add_cancel, mul_one]
  rw [hd]
  ring

/-- `pascalArray` belongs to the normalized subgroup. -/
theorem pascalArray_mem_normalizedSubgroup : pascalArray ∈ normalizedSubgroup ℤ :=
  hittingTimeSubgroup_le_normalizedSubgroup pascalArray_mem_hittingTimeSubgroup

/-- `pascalArray` does not belong to the derivative subgroup. -/
theorem pascalArray_not_mem_derivativeSubgroup : pascalArray ∉ derivativeSubgroup ℤ := by
  intro h
  have hc := congrArg (coeff 1) (mem_derivativeSubgroup_iff.mp h)
  have h1 : coeff 1 pascalArray.d = 1 := by
    rw [← entry_zero_col, entry_pascalArray, Nat.choose_zero_right, Nat.cast_one]
  have h2 : coeff 1 (d⁄dX pascalArray.h.toPowerSeries) = 2 := by
    rw [coeff_derivative, Nat.cast_one, one_add_one_eq_two, toPowerSeries_h_pascalArray]
    change coeff (1 + 1) (X * (invOneSubPow ℤ 1 : ℤ⟦X⟧)) * (1 + 1) = 2
    rw [coeff_succ_X_mul, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one,
      coeff_mk]
    norm_num
  rw [h1, h2] at hc
  norm_num at hc

/-- `pascalArray` does not belong to the Appell, Lagrange, or checkerboard subgroups. -/
theorem pascalArray_not_mem_appell_lagrange_checkerboard :
    pascalArray ∉ appellSubgroup ℤ ∧
      pascalArray ∉ lagrangeSubgroup ℤ ∧
      pascalArray ∉ checkerboardSubgroup ℤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun φ ↦ coeff 2 φ.toPowerSeries) (mem_appellSubgroup_iff.mp h)
    have h2 : coeff 2 pascalArray.h.toPowerSeries = 1 := by
      rw [toPowerSeries_h_pascalArray]
      change coeff (1 + 1) (X * (invOneSubPow ℤ 1 : ℤ⟦X⟧)) = 1
      rw [coeff_succ_X_mul, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one,
        coeff_mk]
      simp
    rw [h2, TauCeti.FormalCoordinate.toPowerSeries_one, coeff_X] at hc
    norm_num at hc
  · have hc := congrArg (coeff 1) (mem_lagrangeSubgroup_iff.mp h)
    rw [d_pascalArray, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one,
      coeff_mk, coeff_one] at hc
    norm_num at hc
  · have h2 : IsRegular (2 : ℤ) := isRegular_iff_ne_zero.mpr (by decide)
    have hodd := (mem_checkerboardSubgroup_iff_entry h2).mp h 1 0 (by decide)
    rw [entry_pascalArray, Nat.choose_zero_right] at hodd
    norm_num at hodd

/-- The all-ones lower-triangular Appell array `(1 / (1 - X), X)` over `ℤ`. -/
noncomputable def allOnesArray : RiordanArray ℤ where
  d := (invOneSubPow ℤ 1 : ℤ⟦X⟧)
  isUnit_constantCoeff_d := by
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one]
    simp
  h := 1

/-- `allOnesArray` belongs to the Appell subgroup. -/
theorem allOnesArray_mem_appellSubgroup : allOnesArray ∈ appellSubgroup ℤ :=
  mem_appellSubgroup_iff.mpr rfl

/-- The `(n, k)`-entry of `allOnesArray` is `1` for `k ≤ n` and `0` otherwise. -/
theorem allOnesArray_entry (n k : ℕ) : allOnesArray.entry n k = if k ≤ n then 1 else 0 := by
  rw [entry_def]
  dsimp only [allOnesArray]
  rw [TauCeti.FormalCoordinate.toPowerSeries_one,
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one, coeff_mul_X_pow']
  split_ifs <;> simp

/-- The derivative array `(1 / (1 - X)^2, X / (1 - X))` over `ℤ`, belonging to
`derivativeSubgroup ℤ` and having entries `((n + 1).choose (k + 1) : ℤ)`. -/
noncomputable def derivativePascalArray : RiordanArray ℤ :=
  (derivativeMulEquiv (.op pascalArray.h)).val

/-- `derivativePascalArray` belongs to the derivative subgroup. -/
theorem derivativePascalArray_mem_derivativeSubgroup :
    derivativePascalArray ∈ derivativeSubgroup ℤ :=
  (derivativeMulEquiv (.op pascalArray.h)).property

/-- The `(n, k)`-entry of `derivativePascalArray` is `((n + 1).choose (k + 1) : ℤ)`. -/
theorem derivativePascalArray_entry (n k : ℕ) :
    derivativePascalArray.entry n k = ((n + 1).choose (k + 1) : ℤ) := by
  have hd : derivativePascalArray.d = (invOneSubPow ℤ 2 : ℤ⟦X⟧) := by
    change (derivativeMulEquiv (.op pascalArray.h) : RiordanArray ℤ).d = _
    rw [d_coe_derivativeMulEquiv_apply]
    ext m
    rw [coeff_derivative, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 2 (by decide),
      coeff_mk, MulOpposite.unop_op, toPowerSeries_h_pascalArray, coeff_succ_X_mul,
      invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ 1 zero_lt_one, coeff_mk]
    simp [add_comm]
  have hh : derivativePascalArray.h = pascalArray.h := rfl
  rw [entry_def, hd, hh, toPowerSeries_h_pascalArray, mul_pow, ← mul_assoc, mul_comm _ (X ^ k),
    mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, invOneSubPow_eq_inv_one_sub_pow,
    invOneSubPow_eq_inv_one_sub_pow, pow_one, ← pow_add, ← invOneSubPow_eq_inv_one_sub_pow,
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ (2 + k) (by omega), coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mk, show 2 + k - 1 = k + 1 by omega, show k + 1 + (n - k) = n + 1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- An explicit nontrivial checkerboard-Bell array `(1 / (1 - X²), X / (1 - X²))` over `ℤ`. -/
noncomputable def evenCheckerboardArray : RiordanArray ℤ where
  d := PowerSeries.mk fun n ↦ if n % 2 = 0 then (1 : ℤ) else 0
  isUnit_constantCoeff_d := by simp
  h :=
    { toPowerSeries := X * PowerSeries.mk fun n ↦ if n % 2 = 0 then (1 : ℤ) else 0
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by
        rw [coeff_succ_X_mul, coeff_mk]
        simp }

/-- `evenCheckerboardArray` belongs to the checkerboard subgroup. -/
theorem evenCheckerboardArray_mem_checkerboardSubgroup :
    evenCheckerboardArray ∈ checkerboardSubgroup ℤ := by
  have h2 : IsRegular (2 : ℤ) := isRegular_iff_ne_zero.mpr (by decide)
  rw [mem_checkerboardSubgroup_iff_coeff h2]
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · change coeff n (PowerSeries.mk fun m ↦ if m % 2 = 0 then (1 : ℤ) else 0) = 0
    rw [coeff_mk, ite_eq_right]
    exact fun h ↦ by simp [Nat.odd_iff.mp hn] at h
  · change coeff n (X * PowerSeries.mk fun m ↦ if m % 2 = 0 then (1 : ℤ) else 0) = 0
    rcases n with _ | m
    · simp
    · rw [coeff_succ_X_mul, coeff_mk, ite_eq_right]
      have hm : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hn)
      exact fun h ↦ by simp [Nat.odd_iff.mp hm] at h

/-- `evenCheckerboardArray` belongs to the Bell subgroup. -/
theorem evenCheckerboardArray_mem_bellSubgroup :
    evenCheckerboardArray ∈ bellSubgroup ℤ :=
  mem_bellSubgroup_iff.mpr rfl

/-- The alternating identity array `(1, -X)` lies in the double Appell subgroup but not the Appell
subgroup over `ℤ`. -/
theorem negX_mem_doubleAppell_not_mem_appell :
    (⟨1, isUnit_one, TauCeti.FormalCoordinate.homothety (-1)⟩ : RiordanArray ℤ) ∈
      doubleAppellSubgroup ℤ ∧
    (⟨1, isUnit_one, TauCeti.FormalCoordinate.homothety (-1)⟩ : RiordanArray ℤ) ∉
      appellSubgroup ℤ := by
  refine ⟨Or.inr rfl, fun h ↦ ?_⟩
  have hc := congrArg (fun φ ↦ coeff 1 φ.toPowerSeries) (mem_appellSubgroup_iff.mp h)
  simp only [TauCeti.FormalCoordinate.toPowerSeries_homothety,
    TauCeti.FormalCoordinate.toPowerSeries_one, coeff_smul, coeff_X, smul_eq_mul,
    Units.val_neg, Units.val_one] at hc
  norm_num at hc

end RiordanArray
