/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.VeluPointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.RingTheory.FormalGroup.ZSMul

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.NatCastValuation
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Formal Power Series of Elliptic Curve Morphisms and Integrality under Complex Multiplication

Over a characteristic-zero field `F`, every morphism `f : Hom W₁.toAffine W₂.toAffine` pulls back
`ω_{W₂}` to `homDifferentialScale f • ω_{W₁}` and induces `homFormalSeries f = exp(c_f • log)`.
Over a characteristic-zero nonarchimedean local field `K`, for any integral Weierstrass model
`W : WeierstrassCurve 𝒪[K]` (allowing bad/additive reduction and residue characteristics `2, 3`),
every quadratic CM endomorphism of `W.baseChange K` has integral formal series in `𝒪[K]⟦X⟧`.

## Main declarations

* `WeierstrassCurve.isogenyDifferentialScale`, `WeierstrassCurve.homDifferentialScale`,
  `WeierstrassCurve.differentialScaleRingHom`, `WeierstrassCurve.homFormalSeries`.
* `WeierstrassCurve.subst_formalSeries_log_formalGroup`,
  `WeierstrassCurve.homFormalSeries_eq_subst_exp_log`, `WeierstrassCurve.homFormalSeries_add`,
  `WeierstrassCurve.homFormalSeries_zsmul_id`, `WeierstrassCurve.homFormalSeries_map`.
* `WeierstrassCurve.exists_integral_formalSeries_of_quadratic`.

## References

* Hang Lok Edison Au-Yeung, *Higher rank elliptic sieve via CM endomorphisms*, arXiv:2610.18281
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open TauCeti TauCeti.Isogeny ValuativeRel IsLocalRing HahnSeries
open scoped LaurentSeries PowerSeries

namespace WeierstrassCurve

/-! ### Section 1: Formal series of isogenies and morphisms in characteristic zero -/

section FormalSeriesCharZero

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve F}

/-- The unique scalar `c ∈ F` such that `φ^* ω₂ = c • ω₁` for an isogeny `φ : W₁ → W₂`. -/
def isogenyDifferentialScale [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) : F :=
  (Isogeny.existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ).choose

/-- Pulling back `ω₂` along an isogeny `φ : W₁ → W₂` scales `ω₁` by `isogenyDifferentialScale φ`. -/
theorem pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.pullbackDifferential (Affine.invariantDifferential W₂.toAffine) =
      isogenyDifferentialScale φ • Affine.invariantDifferential W₁.toAffine :=
  (Isogeny.existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ).choose_spec.1

/-- Uniqueness characterization of `isogenyDifferentialScale φ`. -/
theorem isogenyDifferentialScale_eq_of_smul [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)
    {c : F} (hc : φ.pullbackDifferential (Affine.invariantDifferential W₂.toAffine) =
      c • Affine.invariantDifferential W₁.toAffine) : isogenyDifferentialScale φ = c :=
  ((Isogeny.existsUnique_pullbackDifferential_invariantDifferential_eq_smul φ).choose_spec.2
    c hc).symm

/-- The unique scalar `c ∈ F` such that `f^* ω₂ = c • ω₁` for a morphism `f : W₁ → W₂`. -/
def homDifferentialScale [W₁.IsElliptic] [W₂.IsElliptic] (f : Hom W₁.toAffine W₂.toAffine) : F :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).choose

/-- Pulling back `ω₂` along a morphism `f : W₁ → W₂` scales `ω₁` by `homDifferentialScale f`. -/
theorem pullbackDifferential_invariantDifferential_eq_homDifferentialScale
    [W₁.IsElliptic] [W₂.IsElliptic] (f : Hom W₁.toAffine W₂.toAffine) :
    f.pullbackDifferential (Affine.invariantDifferential W₂.toAffine) =
      homDifferentialScale f • Affine.invariantDifferential W₁.toAffine :=
  (Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).choose_spec.1

/-- Uniqueness characterization of `homDifferentialScale f`. -/
theorem homDifferentialScale_eq_of_smul [W₁.IsElliptic] [W₂.IsElliptic]
    (f : Hom W₁.toAffine W₂.toAffine) {c : F}
    (hc : f.pullbackDifferential (Affine.invariantDifferential W₂.toAffine) =
      c • Affine.invariantDifferential W₁.toAffine) : homDifferentialScale f = c :=
  ((Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f).choose_spec.2 c hc).symm

@[simp] theorem homDifferentialScale_zero [W₁.IsElliptic] [W₂.IsElliptic] :
    homDifferentialScale (0 : Hom W₁.toAffine W₂.toAffine) = 0 :=
  homDifferentialScale_eq_of_smul 0 (by simp)

@[simp] theorem homDifferentialScale_ofIsogeny [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    homDifferentialScale (Hom.ofIsogeny φ) = isogenyDifferentialScale φ :=
  homDifferentialScale_eq_of_smul _ (by
    rw [Hom.pullbackDifferential_ofIsogeny]
    exact pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale φ)

@[simp] theorem homDifferentialScale_id [W₁.IsElliptic] :
    homDifferentialScale (Hom.id W₁.toAffine) = 1 :=
  homDifferentialScale_eq_of_smul _ (by simp)

@[simp] theorem homDifferentialScale_add [W₁.IsElliptic] [W₂.IsElliptic]
    (f g : Hom W₁.toAffine W₂.toAffine) :
    homDifferentialScale (f + g) = homDifferentialScale f + homDifferentialScale g :=
  homDifferentialScale_eq_of_smul _ (by
    rw [Hom.pullbackDifferential_add_invariantDifferential,
      pullbackDifferential_invariantDifferential_eq_homDifferentialScale,
      pullbackDifferential_invariantDifferential_eq_homDifferentialScale, add_smul])

@[simp] theorem homDifferentialScale_comp [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (g : Hom W₂.toAffine W₃.toAffine) (f : Hom W₁.toAffine W₂.toAffine) :
    homDifferentialScale (g.comp f) = homDifferentialScale g * homDifferentialScale f :=
  homDifferentialScale_eq_of_smul _ (by
    rw [Hom.pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_invariantDifferential_eq_homDifferentialScale, map_smul,
      pullbackDifferential_invariantDifferential_eq_homDifferentialScale, smul_smul])

@[simp] theorem homDifferentialScale_zsmul [W₁.IsElliptic] [W₂.IsElliptic]
    (n : ℤ) (f : Hom W₁.toAffine W₂.toAffine) :
    homDifferentialScale (n • f) = n * homDifferentialScale f :=
  homDifferentialScale_eq_of_smul _ (by
    rw [Hom.pullbackDifferential_zsmul_invariantDifferential,
      pullbackDifferential_invariantDifferential_eq_homDifferentialScale,
      ← Int.cast_smul_eq_zsmul F, smul_smul])

@[simp] theorem homDifferentialScale_nsmul [W₁.IsElliptic] [W₂.IsElliptic]
    (n : ℕ) (f : Hom W₁.toAffine W₂.toAffine) :
    homDifferentialScale (n • f) = n * homDifferentialScale f := by
  simpa only [natCast_zsmul, Int.cast_natCast] using homDifferentialScale_zsmul (n : ℤ) f

/-- `homDifferentialScale` as a ring homomorphism `End(W) →+* F`. -/
def differentialScaleRingHom (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom W.toAffine W.toAffine →+* F where
  toFun := homDifferentialScale
  map_one' := by rw [Hom.one_def, homDifferentialScale_id]
  map_mul' g f := by rw [Hom.mul_def, homDifferentialScale_comp]
  map_zero' := homDifferentialScale_zero
  map_add' := homDifferentialScale_add

@[simp] theorem differentialScaleRingHom_apply (W : WeierstrassCurve F) [W.IsElliptic]
    (f : Hom W.toAffine W.toAffine) : differentialScaleRingHom W f = homDifferentialScale f := by
  rfl

theorem homDifferentialScale_one [W₁.IsElliptic] :
    homDifferentialScale (1 : Hom W₁.toAffine W₁.toAffine) = 1 :=
  (differentialScaleRingHom W₁).map_one

@[simp] theorem homDifferentialScale_neg [W₁.IsElliptic] [W₂.IsElliptic]
    (f : Hom W₁.toAffine W₂.toAffine) :
    homDifferentialScale (-f) = -homDifferentialScale f :=
  homDifferentialScale_eq_of_smul _ (by
    rw [Hom.pullbackDifferential_neg_invariantDifferential,
      pullbackDifferential_invariantDifferential_eq_homDifferentialScale, neg_smul])

@[simp] theorem homDifferentialScale_sub [W₁.IsElliptic] [W₂.IsElliptic]
    (f g : Hom W₁.toAffine W₂.toAffine) :
    homDifferentialScale (f - g) = homDifferentialScale f - homDifferentialScale g := by
  rw [sub_eq_add_neg, homDifferentialScale_add, homDifferentialScale_neg, sub_eq_add_neg]

theorem homDifferentialScale_mul [W₁.IsElliptic] (g f : Hom W₁.toAffine W₁.toAffine) :
    homDifferentialScale (g * f) = homDifferentialScale g * homDifferentialScale f :=
  (differentialScaleRingHom W₁).map_mul g f

@[simp] theorem homDifferentialScale_pow [W₁.IsElliptic] (f : Hom W₁.toAffine W₁.toAffine)
    (n : ℕ) : homDifferentialScale (f ^ n) = homDifferentialScale f ^ n :=
  (differentialScaleRingHom W₁).map_pow f n

@[simp] theorem homDifferentialScale_intCast [W₁.IsElliptic] (n : ℤ) :
    homDifferentialScale (n : Hom W₁.toAffine W₁.toAffine) = n :=
  map_intCast (differentialScaleRingHom W₁) n

@[simp] theorem homDifferentialScale_natCast [W₁.IsElliptic] (n : ℕ) :
    homDifferentialScale (n : Hom W₁.toAffine W₁.toAffine) = n :=
  map_natCast (differentialScaleRingHom W₁) n

/-- The formal power series of a morphism `f : W₁ → W₂` at infinity. -/
def homFormalSeries (f : Hom W₁.toAffine W₂.toAffine) : F⟦X⟧ := by
  classical exact if hf : f = 0 then 0 else (Hom.toIsogeny hf).formalSeries

theorem homFormalSeries_eq_zero_of_eq_zero {f : Hom W₁.toAffine W₂.toAffine} (hf : f = 0) :
    homFormalSeries f = 0 := by classical simp [homFormalSeries, hf]

@[simp] theorem homFormalSeries_zero : homFormalSeries (0 : Hom W₁.toAffine W₂.toAffine) = 0 :=
  homFormalSeries_eq_zero_of_eq_zero rfl

@[simp] theorem homFormalSeries_ofIsogeny (φ : Isogeny W₁.toAffine W₂.toAffine) :
    homFormalSeries (Hom.ofIsogeny φ) = φ.formalSeries := by classical simp [homFormalSeries]

@[simp] theorem constantCoeff_homFormalSeries (f : Hom W₁.toAffine W₂.toAffine) :
    PowerSeries.constantCoeff (homFormalSeries f) = 0 := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩ <;> simp

@[simp] theorem homFormalSeries_id (W : WeierstrassCurve F) :
    homFormalSeries (Hom.id W.toAffine) = PowerSeries.X := by
  rw [Hom.id_def, homFormalSeries_ofIsogeny, Isogeny.formalSeries_id]

theorem homFormalSeries_one (W : WeierstrassCurve F) :
    homFormalSeries (1 : Hom W.toAffine W.toAffine) = PowerSeries.X := by
  rw [Hom.one_def, homFormalSeries_id]

@[simp] theorem homFormalSeries_comp (g : Hom W₂.toAffine W₃.toAffine)
    (f : Hom W₁.toAffine W₂.toAffine) :
    homFormalSeries (g.comp f) = PowerSeries.subst (homFormalSeries f) (homFormalSeries g) := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩; · simp
  rcases Hom.eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩; · simp
  rw [Hom.ofIsogeny_comp_ofIsogeny, homFormalSeries_ofIsogeny, homFormalSeries_ofIsogeny,
    homFormalSeries_ofIsogeny, Isogeny.formalSeries_comp]

private theorem laurentSeries_derivative_ofPowerSeries (q : F⟦X⟧) :
    LaurentSeries.derivative F (ofPowerSeries ℤ F q) =
      ofPowerSeries ℤ F (PowerSeries.derivative q) := by
  ext n; cases n with
  | ofNat k => simp [LaurentSeries.derivative_apply]
  | negSucc k => cases k <;> simp [LaurentSeries.derivative_apply]

/-- Pulling back the formal logarithm along an isogeny's formal series multiplies it by the
differential scale, in characteristic zero. -/
theorem subst_formalSeries_log_formalGroup [CharZero F] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    PowerSeries.subst φ.formalSeries (formalGroup W₂).log =
      isogenyDifferentialScale φ • (formalGroup W₁).log := by
  have : W₁.IsElliptic := φ.isElliptic
  let ι := W₁.functionFieldLaurentExpansion
  let _ : Algebra W₁.toAffine.FunctionField F⸨X⸩ := ι.toRingHom.toAlgebra
  have hι (a : W₁.toAffine.FunctionField) : algebraMap W₁.toAffine.FunctionField F⸨X⸩ a = ι a := rfl
  have _ : IsScalarTower F W₁.toAffine.FunctionField F⸨X⸩ := ⟨fun c a x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, hι, hι, map_mul, AlgHom.commutes,
      mul_assoc, TauCeti.laurentSeries_algebraMap_mul_eq_smul]⟩
  let D : Derivation F W₁.toAffine.FunctionField F⸨X⸩ :=
    { toFun := fun a ↦ LaurentSeries.derivative F (ι a)
      map_add' := fun a b ↦ by simp only [map_add]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes]
        rw [TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_smul]
      map_one_eq_zero' := by
        change LaurentSeries.derivative F (ι 1) = 0
        rw [map_one, ← TauCeti.laurentSeriesDerivation_apply]
        exact (TauCeti.laurentSeriesDerivation F).map_one_eq_zero
      leibniz' := fun a b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Algebra.smul_def, hι,
          LaurentSeries.derivative_mul]; ring }
  let Λ := D.liftKaehlerDifferential
  have hΛD (a) : Λ (KaehlerDifferential.D F W₁.toAffine.FunctionField a) =
      LaurentSeries.derivative F (ι a) := by
    change D.liftKaehlerDifferential (KaehlerDifferential.D F _ a) = _
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have hΛsmul (a) (η) : Λ (a • η) = ι a * Λ η := by rw [map_smul, Algebra.smul_def, hι]
  have hΛF (c : F) (η) : Λ (c • η) = (PowerSeries.C c : F⸨X⸩) * Λ η := by
    rw [← algebraMap_smul W₁.toAffine.FunctionField c η, hΛsmul, AlgHom.commutes]; rfl
  have hD_eval (W : WeierstrassCurve F) (q : F⟦X⟧) (hq : PowerSeries.constantCoeff q = 0)
      (gx gy : W₁.toAffine.FunctionField) (hgy0 : ι gy ≠ 0) (h1 : ι (-gx / gy) = (q : F⸨X⸩))
      (h2 : ι (-gy⁻¹) = (PowerSeries.subst q W.formalW : F⸨X⸩)) :
      (2 * ι gy + algebraMap F F⸨X⸩ W.a₁ * ι gx + algebraMap F F⸨X⸩ W.a₃)⁻¹ *
        LaurentSeries.derivative F (ι gx) =
        (PowerSeries.subst q W.formalInvariantDifferentialDenom : F⸨X⸩)⁻¹ *
          (PowerSeries.derivative q : F⸨X⸩) := by
    have hq_sub : PowerSeries.HasSubst q := .of_constantCoeff_zero' hq
    rw [map_div₀, map_neg] at h1; rw [map_neg, map_inv₀] at h2
    have hx : ι gx = (q : F⸨X⸩) / (PowerSeries.subst q W.formalW : F⸨X⸩) := by
      rw [← h1, ← h2]; field_simp [hgy0]
    have hy : ι gy = -1 / (PowerSeries.subst q W.formalW : F⸨X⸩) := by
      rw [← h2]; field_simp [hgy0]
    have hw_eq : (PowerSeries.subst q W.formalW : F⸨X⸩) =
        wEquationRHS W (q : F⸨X⸩) (PowerSeries.subst q W.formalW : F⸨X⸩) := by
      have h := congrArg (PowerSeries.substAlgHom hq_sub) W.formalW_wEquation
      rw [wEquationRHS_powerSeries] at h
      simp only [map_add, map_mul, map_pow, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hq_sub,
        PowerSeries.subst_C] at h
      have hC (a : F) : ofPowerSeries ℤ F (MvPowerSeries.C a) = algebraMap F F⸨X⸩ a := by
        rw [LaurentSeries.algebraMap_apply]; exact ofPowerSeries_C a
      simpa only [map_add, map_mul, map_pow, wEquationRHS_def, hC] using
        congrArg (ofPowerSeries ℤ F) h
    have hG_eq : (PowerSeries.subst q W.formalInvariantDifferentialDenom : F⸨X⸩) =
        1 - algebraMap F F⸨X⸩ W.a₁ * (q : F⸨X⸩) - algebraMap F F⸨X⸩ W.a₂ * (q : F⸨X⸩) ^ 2 -
          2 * algebraMap F F⸨X⸩ W.a₃ * (PowerSeries.subst q W.formalW : F⸨X⸩) -
          2 * algebraMap F F⸨X⸩ W.a₄ * ((q : F⸨X⸩) * (PowerSeries.subst q W.formalW : F⸨X⸩)) -
          3 * algebraMap F F⸨X⸩ W.a₆ * (PowerSeries.subst q W.formalW : F⸨X⸩) ^ 2 := by
      rw [W.subst_formalInvariantDifferentialDenom hq_sub]
      simp only [PowerSeries.smul_eq_C_mul, map_sub, map_one, map_mul, map_pow, map_ofNat,
        ofPowerSeries_C, LaurentSeries.algebraMap_apply]
    have hG0 : (PowerSeries.subst q W.formalInvariantDifferentialDenom : F⸨X⸩) ≠ 0 := fun h0 ↦ by
      have hc0 := congrArg MvPowerSeries.constantCoeff
        (ofPowerSeries_injective (Γ := ℤ) (R := F) (h0.trans (map_zero _).symm))
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hq] at hc0; simp at hc0
    have hu0 : -2 + algebraMap F F⸨X⸩ W.a₁ * (q : F⸨X⸩) +
        algebraMap F F⸨X⸩ W.a₃ * (PowerSeries.subst q W.formalW : F⸨X⸩) ≠ 0 := fun h0 ↦ by
      have h0' : (-2 + PowerSeries.C W.a₁ * q +
          PowerSeries.C W.a₃ * PowerSeries.subst q W.formalW : F⟦X⟧) = 0 :=
        ofPowerSeries_injective (Γ := ℤ) (R := F)
          ((by simp only [map_add, map_neg, map_ofNat, map_mul, ofPowerSeries_C,
              LaurentSeries.algebraMap_apply] :
            ofPowerSeries ℤ F (-2 + PowerSeries.C W.a₁ * q +
              PowerSeries.C W.a₃ * PowerSeries.subst q W.formalW) = _).trans
            (h0.trans (map_zero _).symm))
      have hc0 := congrArg PowerSeries.constantCoeff h0'
      have hcw : PowerSeries.constantCoeff (PowerSeries.subst q W.formalW) = 0 := by
        change MvPowerSeries.constantCoeff _ = 0
        rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hq]
        change PowerSeries.constantCoeff W.formalW = 0
        rw [W.formalW_eq_X_pow_mul_formalU]; simp
      simp only [map_add, map_neg, map_ofNat, map_mul, PowerSeries.constantCoeff_C, hq, hcw,
        mul_zero, add_zero, map_zero] at hc0
      exact (neg_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)) hc0
    have hderiv := W.inv_evalEval_polynomialY_smul_derivation_div
      (TauCeti.laurentSeriesDerivation F) hw_eq (hG_eq ▸ hG0) hu0
    have hden : 2 * ι gy + algebraMap F F⸨X⸩ W.a₁ * ι gx + algebraMap F F⸨X⸩ W.a₃ =
        (W⁄F⸨X⸩).toAffine.polynomialY.evalEval (ι gx) (ι gy) := by
      rw [Affine.evalEval_polynomialY]; simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
    rw [← hG_eq] at hderiv; rw [hden, hx, hy]
    simpa only [smul_eq_mul, TauCeti.laurentSeriesDerivation_apply,
      laurentSeries_derivative_ofPowerSeries] using hderiv
  have hω₁ : Λ (Affine.invariantDifferential W₁.toAffine) =
      (W₁.formalInvariantDifferentialDenom : F⸨X⸩)⁻¹ := by
    rw [Affine.invariantDifferential_def, hΛsmul, hΛD, map_inv₀,
      Affine.invariantDifferentialDenom_def]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes]
    simpa only [PowerSeries.X_subst, PowerSeries.derivative_X, map_one, mul_one] using
      hD_eval W₁ PowerSeries.X (by simp) W₁.toAffine.genericX W₁.toAffine.genericY
        ((map_ne_zero_iff ι ι.injective).mpr W₁.toAffine.genericY_ne_zero)
        W₁.functionFieldLaurentExpansion_neg_genericX_div_genericY
        (W₁.functionFieldLaurentExpansion_neg_inv_genericY.trans (by rw [PowerSeries.X_subst]))
  have hω₂ : Λ (φ.pullbackDifferential (Affine.invariantDifferential W₂.toAffine)) =
      (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : F⸨X⸩)⁻¹ *
        (PowerSeries.derivative φ.formalSeries : F⸨X⸩) := by
    rw [Affine.invariantDifferential_def, Isogeny.pullbackDifferential_smul,
      Isogeny.pullbackDifferential_D, hΛsmul, hΛD, map_inv₀, map_inv₀,
      Affine.invariantDifferentialDenom_def]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes]
    exact hD_eval W₂ φ.formalSeries φ.constantCoeff_formalSeries
      (φ.fieldPullback W₂.toAffine.genericX) (φ.fieldPullback W₂.toAffine.genericY)
      ((map_ne_zero_iff ι ι.injective).mpr ((map_ne_zero_iff φ.fieldPullback
        φ.fieldPullback.injective).mpr W₂.toAffine.genericY_ne_zero))
      (by simpa only [map_div₀, map_neg] using φ.coe_formalSeries.symm)
      (by simpa only [map_neg, map_inv₀] using φ.coe_subst_formalW_formalSeries.symm)
  have hcmp := congrArg Λ (pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale φ)
  rw [hω₂, hΛF, hω₁] at hcmp
  have hsub₂ : PowerSeries.subst φ.formalSeries (PowerSeries.derivative (formalGroup W₂).log) *
      PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom = 1 := by
    simpa only [map_mul, map_one, PowerSeries.coe_substAlgHom] using
      congrArg (PowerSeries.substAlgHom (.of_constantCoeff_zero' φ.constantCoeff_formalSeries))
        W₂.derivative_log_formalGroup_mul_formalInvariantDifferentialDenom
  have hderiv_eq : PowerSeries.derivative (PowerSeries.subst φ.formalSeries (formalGroup W₂).log) =
      PowerSeries.derivative (isogenyDifferentialScale φ • (formalGroup W₁).log) := by
    apply ofPowerSeries_injective (R := F) (Γ := ℤ)
    rw [PowerSeries.derivative_subst (.of_constantCoeff_zero' φ.constantCoeff_formalSeries),
      PowerSeries.smul_eq_C_mul, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      smul_eq_mul, map_mul, map_mul, ofPowerSeries_C]
    have hinv₁ : (PowerSeries.derivative (formalGroup W₁).log : F⸨X⸩) =
        (W₁.formalInvariantDifferentialDenom : F⸨X⸩)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        simpa [map_mul] using congrArg (ofPowerSeries ℤ F)
          W₁.derivative_log_formalGroup_mul_formalInvariantDifferentialDenom)
    have hinv₂ : (PowerSeries.subst φ.formalSeries
        (PowerSeries.derivative (formalGroup W₂).log) : F⸨X⸩) =
        (PowerSeries.subst φ.formalSeries W₂.formalInvariantDifferentialDenom : F⸨X⸩)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by simpa [map_mul] using congrArg (ofPowerSeries ℤ F) hsub₂)
    rw [hinv₁, hinv₂]; simpa only [ofPowerSeries_C] using hcmp
  ext n; cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    change MvPowerSeries.constantCoeff (PowerSeries.subst φ.formalSeries (formalGroup W₂).log) = _
    rw [PowerSeries.constantCoeff_subst_eq_zero φ.constantCoeff_formalSeries _ (by simp),
      PowerSeries.constantCoeff_smul, FormalGroup.constantCoeff_log, smul_zero]
  | succ n =>
    have hcn := congrArg (PowerSeries.coeff n) hderiv_eq
    simp only [PowerSeries.coeff_derivative] at hcn
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (by push_cast; simpa only [mul_comm] using hcn)

/-- In characteristic zero, `homFormalSeries f = exp_{W₂}(c_f • log_{W₁})`. -/
theorem homFormalSeries_eq_subst_exp_log [CharZero F] [W₁.IsElliptic] [W₂.IsElliptic]
    (f : Hom W₁.toAffine W₂.toAffine) : homFormalSeries f =
      PowerSeries.subst (homDifferentialScale f • (formalGroup W₁).log) (formalGroup W₂).exp := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩; · simp
  rw [homFormalSeries_ofIsogeny, homDifferentialScale_ofIsogeny,
    ← subst_formalSeries_log_formalGroup φ,
    ← PowerSeries.subst_comp_subst_apply
      (.of_constantCoeff_zero' (formalGroup W₂).constantCoeff_log)
      (.of_constantCoeff_zero' φ.constantCoeff_formalSeries), FormalGroup.subst_log_exp,
    PowerSeries.subst_X (.of_constantCoeff_zero' φ.constantCoeff_formalSeries)]

@[simp] theorem coeff_one_homFormalSeries [CharZero F] [W₁.IsElliptic] [W₂.IsElliptic]
    (f : Hom W₁.toAffine W₂.toAffine) :
    PowerSeries.coeff 1 (homFormalSeries f) = homDifferentialScale f := by
  rw [homFormalSeries_eq_subst_exp_log, PowerSeries.coeff_one_subst (by simp)]; simp

/-- In characteristic zero, `homFormalSeries` sends sums of morphisms to formal-group sums. -/
theorem homFormalSeries_add [CharZero F] [W₁.IsElliptic] [W₂.IsElliptic]
    (f g : Hom W₁.toAffine W₂.toAffine) : homFormalSeries (f + g) =
      MvPowerSeries.subst ![homFormalSeries f, homFormalSeries g]
        (formalGroup W₂).toPowerSeries := by
  have h0 : MvPowerSeries.constantCoeff
      (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) F)
          (formalGroup W₂).log +
        PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) F)
          (formalGroup W₂).log) = 0 := by
    rw [map_add,
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ (by simp),
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ (by simp),
      add_zero]
  have hsub : MvPowerSeries.HasSubst ![homFormalSeries f, homFormalSeries g] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      fin_cases i <;> exact constantCoeff_homFormalSeries _
  rw [FormalGroup.toPowerSeries_eq_subst_exp, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero h0).const hsub,
    homFormalSeries_eq_subst_exp_log (f + g), homDifferentialScale_add, add_smul,
    PowerSeries.subst_def]
  congr 1; funext _
  have hlog (h : Hom W₁.toAffine W₂.toAffine) :
      PowerSeries.subst (homFormalSeries h) (formalGroup W₂).log =
        homDifferentialScale h • (formalGroup W₁).log := by
    rcases Hom.eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩; · simp
    rw [homFormalSeries_ofIsogeny, homDifferentialScale_ofIsogeny]
    exact subst_formalSeries_log_formalGroup φ
  rw [PowerSeries.subst_def, PowerSeries.subst_def, MvPowerSeries.subst_add hsub,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (0 : Fin 2)).const hsub,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (1 : Fin 2)).const hsub]
  have e (i : Fin 2) :
      (fun (_ : Unit) ↦ MvPowerSeries.subst ![homFormalSeries f, homFormalSeries g]
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) F)) =
      fun _ ↦ ![homFormalSeries f, homFormalSeries g] i := by
    funext _; simp [MvPowerSeries.subst_X hsub]
  rw [e 0, e 1, ← PowerSeries.subst_def, ← PowerSeries.subst_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, hlog f, hlog g]

/-- In characteristic zero, the formal series of `[m]` on `W` is `(formalGroup W).zsmulSeries m`. -/
theorem homFormalSeries_zsmul_id [CharZero F] [W₁.IsElliptic] (m : ℤ) :
    homFormalSeries (m • Hom.id W₁.toAffine) = (formalGroup W₁).zsmulSeries m := by
  have hlog : PowerSeries.subst ((formalGroup W₁).zsmulSeries m) (formalGroup W₁).log =
      (m : F) • (formalGroup W₁).log := by
    have h := (formalGroup W₁).logHom.subst_zsmulSeries m
    rw [FormalGroup.logHom_toPowerSeries, FormalGroup.zsmulSeries_𝔾ₐ] at h
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero' (formalGroup W₁).constantCoeff_log
    rw [show ((m : F⟦X⟧) * PowerSeries.X) = (m : F) • PowerSeries.X by
      rw [PowerSeries.smul_eq_C_mul, map_intCast],
      PowerSeries.subst_smul hs, PowerSeries.subst_X hs] at h
    exact h
  rw [homFormalSeries_eq_subst_exp_log, homDifferentialScale_zsmul, homDifferentialScale_id,
    mul_one, ← hlog, ← PowerSeries.subst_comp_subst_apply
      (.of_constantCoeff_zero' (formalGroup W₁).constantCoeff_log)
      ((formalGroup W₁).hasSubst_zsmulSeries m), FormalGroup.subst_log_exp,
    PowerSeries.subst_X ((formalGroup W₁).hasSubst_zsmulSeries m)]

/-- `homDifferentialScale` commutes with base change along a field homomorphism. -/
theorem homDifferentialScale_map {E : Type*} [Field E] [W₁.IsElliptic] [W₂.IsElliptic]
    (σ : F →+* E) (f : Hom W₁.toAffine W₂.toAffine) :
    homDifferentialScale (f.map σ) = σ (homDifferentialScale f) := by
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩; · simp
  rw [Hom.ofIsogeny_map, homDifferentialScale_ofIsogeny, homDifferentialScale_ofIsogeny]
  exact isogenyDifferentialScale_eq_of_smul (φ.map σ)
    (Isogeny.map_pullbackDifferential_invariantDifferential_eq_smul φ σ
      (pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale φ))

/-- In characteristic zero, `homFormalSeries` commutes with base change along a field embedding. -/
theorem homFormalSeries_map {E : Type*} [Field E] [CharZero F] [CharZero E]
    [W₁.IsElliptic] [W₂.IsElliptic] (σ : F →+* E) (f : Hom W₁.toAffine W₂.toAffine) :
    homFormalSeries (f.map σ) = PowerSeries.map σ (homFormalSeries f) := by
  have hsmul : σ (homDifferentialScale f) • PowerSeries.map σ (formalGroup W₁).log =
      PowerSeries.map σ (homDifferentialScale f • (formalGroup W₁).log) := by
    ext n; simp only [PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, map_mul]
  have hc0 : PowerSeries.constantCoeff (homDifferentialScale f • (formalGroup W₁).log) = 0 := by
    rw [PowerSeries.constantCoeff_smul, FormalGroup.constantCoeff_log, smul_zero]
  rw [homFormalSeries_eq_subst_exp_log (f.map σ), homDifferentialScale_map,
    homFormalSeries_eq_subst_exp_log f, W₁.map_formalGroup σ, W₂.map_formalGroup σ,
    ← FormalGroup.map_log, ← FormalGroup.map_exp, hsmul]
  exact (MvPowerSeries.map_subst
    (PowerSeries.HasSubst.const (PowerSeries.HasSubst.of_constantCoeff_zero' hc0))
    (formalGroup W₂).exp).symm

end FormalSeriesCharZero

/-! ### Section 2: Integrality of CM formal series over local fields -/

section IntegralFormalSeries

section ClosureHelpers

variable {R F : Type*} [CommRing R] [Field F] [CharZero F] [Algebra R F] [FaithfulSMul R F]

omit [CharZero F] in
/-- Any `R`-integral lift of `homFormalSeries φ` has zero constant coefficient. -/
theorem constantCoeff_eq_zero_of_map_eq_homFormalSeries {W₁ W₂ : WeierstrassCurve F}
    {φ : Hom W₁.toAffine W₂.toAffine} {f : R⟦X⟧}
    (hf : PowerSeries.map (algebraMap R F) f = homFormalSeries φ) :
    PowerSeries.constantCoeff f = 0 := by
  apply FaithfulSMul.algebraMap_injective R F
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_map, hf,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_homFormalSeries, map_zero]

omit [FaithfulSMul R F] in
/-- The linear coefficient of an `R`-integral lift of `homFormalSeries φ` maps to
`homDifferentialScale φ`. -/
theorem coeff_one_map_eq_homDifferentialScale {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] {φ : Hom W₁.toAffine W₂.toAffine} {f : R⟦X⟧}
    (hf : PowerSeries.map (algebraMap R F) f = homFormalSeries φ) :
    algebraMap R F (PowerSeries.coeff 1 f) = homDifferentialScale φ := by
  rw [← PowerSeries.coeff_map, hf, coeff_one_homFormalSeries]

omit [FaithfulSMul R F] in
/-- Every integer multiplication `m • id` on `W.baseChange F` lifts to
`(formalGroup W).zsmulSeries m` in `R⟦X⟧`. -/
theorem exists_integral_formalSeries_zsmul_id (W : WeierstrassCurve R)
    [(W.baseChange F).IsElliptic] (m : ℤ) :
    ∃ f : R⟦X⟧, PowerSeries.map (algebraMap R F) f =
      homFormalSeries (m • Hom.id (W.baseChange F).toAffine) :=
  ⟨(formalGroup W).zsmulSeries m, by
    rw [homFormalSeries_zsmul_id, show formalGroup (W.baseChange F) =
      (formalGroup W).map (algebraMap R F) from W.map_formalGroup (algebraMap R F),
      ← FormalGroup.map_zsmulSeries]⟩

/-- Sums of morphisms with `R`-integral formal series have `R`-integral formal series. -/
theorem exists_integral_formalSeries_add {W₁ W₂ : WeierstrassCurve R}
    [(W₁.baseChange F).IsElliptic] [(W₂.baseChange F).IsElliptic]
    {φ ψ : Hom (W₁.baseChange F).toAffine (W₂.baseChange F).toAffine}
    (hφ : ∃ f : R⟦X⟧, PowerSeries.map (algebraMap R F) f = homFormalSeries φ)
    (hψ : ∃ g : R⟦X⟧, PowerSeries.map (algebraMap R F) g = homFormalSeries ψ) :
    ∃ h : R⟦X⟧, PowerSeries.map (algebraMap R F) h = homFormalSeries (φ + ψ) := by
  obtain ⟨f, hf⟩ := hφ; obtain ⟨g, hg⟩ := hψ
  have hsub : MvPowerSeries.HasSubst ![f, g] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      fin_cases i <;> [exact constantCoeff_eq_zero_of_map_eq_homFormalSeries hf;
        exact constantCoeff_eq_zero_of_map_eq_homFormalSeries hg]
  refine ⟨MvPowerSeries.subst ![f, g] (formalGroup W₂).toPowerSeries, ?_⟩
  rw [homFormalSeries_add, show formalGroup (W₂.baseChange F) =
    (formalGroup W₂).map (algebraMap R F) from W₂.map_formalGroup (algebraMap R F), ← hf, ← hg]
  change MvPowerSeries.map (algebraMap R F)
    (MvPowerSeries.subst ![f, g] (formalGroup W₂).toPowerSeries) = _
  rw [MvPowerSeries.map_subst hsub]; congr 1; funext i; fin_cases i <;> rfl

end ClosureHelpers

/-- Any root of a monic quadratic polynomial over `ℤ` in a valuative field is integral. -/
theorem valuation_le_one_of_quadratic {K : Type*} [Field K] [ValuativeRel K]
    {b c : ℤ} {x : K} (hx : x ^ 2 - (b : K) * x + (c : K) = 0) : valuation K x ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hcast (n : ℤ) : valuation K (n : K) ≤ 1 := by
    rw [show (n : K) = algebraMap 𝒪[K] K (n : 𝒪[K]) by simp]; exact (n : 𝒪[K]).property
  have hsq : valuation K x ^ 2 > max (valuation K ((b : K) * x)) (valuation K (c : K)) := by
    refine max_lt ?_ ((hcast c).trans_lt (one_lt_pow₀ hgt two_ne_zero))
    rw [map_mul, sq]
    exact (mul_le_mul' (hcast b) le_rfl).trans_lt
      (by rw [one_mul]; exact lt_mul_of_one_lt_left (zero_lt_one.trans hgt) hgt)
  have hsum : valuation K (x ^ 2) = valuation K ((b : K) * x - (c : K)) := by
    congr 1; linear_combination hx
  rw [map_pow] at hsum
  exact (hsq.trans_le (hsum ▸ (valuation K).map_sub_le (le_max_left _ _) (le_max_right _ _))).false

private theorem coeff_subst_smul_eq_eval {F : Type*} [Field F] (g h : F⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 0) (n : ℕ) :
    ∃ P : Polynomial F, ∀ c : F, PowerSeries.coeff n (PowerSeries.subst (c • g) h) = P.eval c := by
  refine ⟨∑ j ∈ Finset.range (n + 1),
    Polynomial.C (PowerSeries.coeff j h * PowerSeries.coeff n (g ^ j)) * Polynomial.X ^ j,
    fun c ↦ ?_⟩
  rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' (by simp [hg])),
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_pow, PowerSeries.coeff_smul, smul_eq_mul]; ring
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj; simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr
      (show PowerSeries.constantCoeff (c • g) = 0 by simp [hg])) j
    exact hj (by simp [hq, PowerSeries.coeff_X_pow_mul', show ¬ j ≤ n by omega])

private theorem valuation_eval_sub_le {K : Type*} [Field K] [ValuativeRel K] (P : Polynomial K) :
    ∃ M : ValueGroupWithZero K, ∀ x y : K, valuation K x ≤ 1 → valuation K y ≤ 1 →
      valuation K (P.eval x - P.eval y) ≤ M * valuation K (x - y) := by
  refine ⟨(Finset.range (P.natDegree + 1)).sup fun j ↦ valuation K (P.coeff j), fun x y hx hy ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine (valuation K).map_sum_le fun j hj ↦ ?_
  rw [← mul_sub, map_mul]
  have hpow : valuation K (x ^ j - y ^ j) ≤ valuation K (x - y) := by
    have hq : valuation K (∑ i ∈ Finset.range j, x ^ i * y ^ (j - 1 - i)) ≤ 1 :=
      (valuation K).map_sum_le fun i _ ↦ by
        rw [map_mul, map_pow, map_pow]; exact mul_le_one (pow_le_one hx _) (pow_le_one hy _)
    rw [show x ^ j - y ^ j = (x - y) * ∑ i ∈ Finset.range j, x ^ i * y ^ (j - 1 - i) by
      simpa [mul_comm] using (geom_sum₂_mul x y j).symm, map_mul]
    exact (mul_le_mul' le_rfl hq).trans_eq (mul_one _)
  exact mul_le_mul' (Finset.le_sup (f := fun i ↦ valuation K (P.coeff i)) hj) hpow

private theorem exists_integral_formalSeries_of_approx_int
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    (φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hc_int : valuation K (homDifferentialScale φ) ≤ 1) {ϖ : K} (hϖ : valuation K ϖ < 1)
    (happrox : ∀ k : ℕ, ∃ m : ℤ, valuation K (homDifferentialScale φ - m) ≤ valuation K ϖ ^ k) :
    ∃ f : 𝒪[K]⟦X⟧, PowerSeries.map (algebraMap 𝒪[K] K) f = homFormalSeries φ := by
  have hcoeff (n : ℕ) : valuation K (PowerSeries.coeff n (homFormalSeries φ)) ≤ 1 := by
    obtain ⟨P, hP⟩ := coeff_subst_smul_eq_eval (formalGroup (W.baseChange K)).log
      (formalGroup (W.baseChange K)).exp (formalGroup (W.baseChange K)).constantCoeff_log n
    obtain ⟨M, hM⟩ := valuation_eval_sub_le P
    have hk : ∃ k : ℕ, M * valuation K ϖ ^ k ≤ 1 := by
      rcases eq_or_ne M 0 with rfl | hM0; · exact ⟨0, by simp⟩
      rcases eq_or_ne (valuation K ϖ) 0 with hϖ0 | hϖne; · exact ⟨1, by simp [hϖ0]⟩
      have heq := TauCeti.isEquiv_valuation_maximalPrime K
      set v := (TauCeti.maximalPrime K).valuation K
      obtain ⟨zM, hzM⟩ := ValuativeRel.valuation_surjective (K := K) M
      obtain ⟨uM, huM⟩ := WithZero.ne_zero_iff_exists.mp
        (v.ne_zero_iff.mpr ((valuation K).ne_zero_iff.mp (hzM.symm ▸ hM0)))
      obtain ⟨uϖ, huϖ⟩ := WithZero.ne_zero_iff_exists.mp
        (v.ne_zero_iff.mpr ((valuation K).ne_zero_iff.mp hϖne))
      set nM : ℤ := Multiplicative.toAdd uM; set nϖ : ℤ := Multiplicative.toAdd uϖ
      have hnM : v zM = WithZero.exp nM := by rw [← huM, WithZero.exp_eq_coe_ofAdd]; simp [nM]
      have hnϖ : v ϖ = WithZero.exp nϖ := by rw [← huϖ, WithZero.exp_eq_coe_ofAdd]; simp [nϖ]
      have hnϖ_neg : nϖ < 0 := by
        have hlt1 : v ϖ < 1 := heq.lt_one_iff_lt_one.mpr hϖ
        rwa [hnϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt1
      refine ⟨(max nM 0).toNat, ?_⟩; rw [← hzM, ← map_pow, ← map_mul]
      refine heq.le_one_iff_le_one.mp ?_
      rw [map_mul, map_pow, hnM, hnϖ, ← WithZero.exp_nsmul, ← WithZero.exp_add,
        ← WithZero.exp_zero, WithZero.exp_le_exp, nsmul_eq_mul]
      nlinarith [Int.self_le_toNat (max nM 0), le_max_left nM 0, le_max_right nM 0]
    obtain ⟨k, hk⟩ := hk; obtain ⟨m, hm⟩ := happrox k
    have hPm : valuation K (P.eval (m : K)) ≤ 1 := by
      rw [show P.eval (m : K) =
          algebraMap 𝒪[K] K (PowerSeries.coeff n ((formalGroup W).zsmulSeries m)) by
        rw [← hP, show (m : K) = homDifferentialScale (m • Hom.id (W.baseChange K).toAffine) by
            rw [homDifferentialScale_zsmul, homDifferentialScale_id, mul_one],
          ← homFormalSeries_eq_subst_exp_log, homFormalSeries_zsmul_id,
          show formalGroup (W.baseChange K) = (formalGroup W).map (algebraMap 𝒪[K] K) from
            W.map_formalGroup (algebraMap 𝒪[K] K), ← FormalGroup.map_zsmulSeries,
          PowerSeries.coeff_map]]
      exact (PowerSeries.coeff n ((formalGroup W).zsmulSeries m)).property
    have hm_int : valuation K (m : K) ≤ 1 := by
      rw [show (m : K) = algebraMap 𝒪[K] K (m : 𝒪[K]) by simp]; exact (m : 𝒪[K]).property
    rw [show PowerSeries.coeff n (homFormalSeries φ) =
        (P.eval (homDifferentialScale φ) - P.eval (m : K)) + P.eval (m : K) by
      rw [← hP, ← homFormalSeries_eq_subst_exp_log]; ring]
    exact (valuation K).map_add_le
      ((hM _ _ hc_int hm_int).trans ((mul_le_mul' le_rfl hm).trans hk)) hPm
  refine ⟨PowerSeries.mk fun n ↦ ⟨PowerSeries.coeff n (homFormalSeries φ), hcoeff n⟩, ?_⟩
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]; rfl

private theorem exists_int_sub_dvd_two_pow
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {b c : ℤ} (h2 : (2 : 𝓀[K]) = 0) (hc2 : (2 : ℤ) ∣ c) (hb2 : ¬ (2 : ℤ) ∣ b)
    {x : 𝒪[K]} (hx : x ^ 2 - (b : 𝒪[K]) * x + (c : 𝒪[K]) = 0) (k : ℕ) :
    ∃ m : ℤ, (2 : 𝒪[K]) ^ k ∣ (x - (m : 𝒪[K])) := by
  have h2_mem : (2 : 𝒪[K]) ∈ maximalIdeal 𝒪[K] :=
    (residue_eq_zero_iff (2 : 𝒪[K])).mp (by rw [map_ofNat]; exact h2)
  have hodd_unit (t : ℤ) (ht : ¬ (2 : ℤ) ∣ t) : IsUnit (t : 𝒪[K]) := notMem_maximalIdeal.mp
    fun hmem ↦ one_ne_zero (by
      have hres : (t : 𝓀[K]) = 0 := by simpa using (residue_eq_zero_iff _).mpr hmem
      have := congrArg (Int.cast (R := 𝓀[K])) (show t = 2 * (t / 2) + 1 by omega)
      push_cast at this; rw [hres, h2] at this; linear_combination -this)
  have hdvd_int : ∀ (j : ℕ) (n : ℤ), (2 : 𝒪[K]) ^ j ∣ (n : 𝒪[K]) → (2 : ℤ) ^ j ∣ n := by
    intro j; induction j with
    | zero => intro _ _; simp
    | succ j ih =>
      intro n h
      obtain ⟨q, rfl⟩ : (2 : ℤ) ∣ n := by
        by_contra hodd
        exact notMem_maximalIdeal.mpr (isUnit_of_dvd_unit
          (dvd_trans (dvd_pow_self (2 : 𝒪[K]) (Nat.succ_ne_zero j)) h) (hodd_unit n hodd)) h2_mem
      rw [pow_succ', Int.cast_mul, Int.cast_ofNat] at h; obtain ⟨u, hu⟩ := h
      obtain ⟨r, hr⟩ := ih q ⟨u, mul_left_cancel₀ (two_ne_zero : (2 : 𝒪[K]) ≠ 0)
        (by linear_combination hu)⟩
      exact ⟨r, by rw [pow_succ', hr]; ring⟩
  have hcancel {a d : 𝒪[K]} (ha : IsUnit a) (h : (2 : 𝒪[K]) ∣ a * d) : (2 : 𝒪[K]) ∣ d := by
    obtain ⟨u, rfl⟩ := ha; obtain ⟨w, hw⟩ := h
    exact ⟨w * (u⁻¹ : 𝒪[K]ˣ), by
      calc d = (u⁻¹ : 𝒪[K]ˣ) * ((u : 𝒪[K]) * d) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 2 * (w * (u⁻¹ : 𝒪[K]ˣ)) := by rw [hw]; ring⟩
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨c', rfl⟩ := hc2
      have h2c : (2 : 𝒪[K]) ∣ x * (x - (b : 𝒪[K])) :=
        ⟨-(c' : 𝒪[K]), by push_cast at hx ⊢; linear_combination hx⟩
      by_cases hx_mem : x ∈ maximalIdeal 𝒪[K]
      · have hxb : IsUnit (x - (b : 𝒪[K])) := notMem_maximalIdeal.mp fun hmem ↦
          notMem_maximalIdeal.mpr (hodd_unit b hb2) (by simpa using Ideal.sub_mem _ hx_mem hmem)
        exact ⟨0, by simpa using hcancel hxb (by simpa [mul_comm] using h2c)⟩
      · exact ⟨b, by simpa using hcancel (notMem_maximalIdeal.mp hx_mem) h2c⟩
    | succ k =>
      obtain ⟨m, y, hy⟩ := ih; set p2 : 𝒪[K] := (2 : 𝒪[K]) ^ (k + 1)
      have hfm : ((m ^ 2 - b * m + c : ℤ) : 𝒪[K]) =
          -p2 * y * (2 * (m : 𝒪[K]) - (b : 𝒪[K]) + p2 * y) := by
        rw [eq_add_of_sub_eq' hy] at hx; push_cast; linear_combination hx
      obtain ⟨q, hq⟩ := hdvd_int (k + 1) _ ⟨-y * (2 * (m : 𝒪[K]) - (b : 𝒪[K]) + p2 * y),
        by rw [hfm]; ring⟩
      have hq_eq : (q : 𝒪[K]) + (2 * (m : 𝒪[K]) - (b : 𝒪[K])) * y + p2 * y ^ 2 = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero (k + 1) (two_ne_zero : (2 : 𝒪[K]) ≠ 0))
        have h := hfm.symm.trans (show ((m ^ 2 - b * m + c : ℤ) : 𝒪[K]) = p2 * (q : 𝒪[K]) by
          rw [hq]; push_cast; rfl)
        change p2 * _ = _; linear_combination -h
      let r : ℤ := q % 2
      obtain ⟨s, hs⟩ : (2 : ℤ) ∣ (q + (2 * m - b) * r) := by
        rcases Int.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t, by simp [r, show (t + t) % 2 = 0 by omega]; ring⟩
        · obtain ⟨u, rfl⟩ : ∃ u, b = 2 * u + 1 := ⟨b / 2, by omega⟩
          exact ⟨t + m - u, by simp [r, show (2 * t + 1) % 2 = 1 by omega]; ring⟩
      have h2_prod : (2 : 𝒪[K]) ∣ ((2 * m - b : ℤ) : 𝒪[K]) * (y - (r : 𝒪[K])) := by
        refine ⟨-(s : 𝒪[K]) - (2 : 𝒪[K]) ^ k * y ^ 2, ?_⟩
        have hs' := congrArg (Int.cast (R := 𝒪[K])) hs; push_cast at hs'
        rw [show p2 = 2 * (2 : 𝒪[K]) ^ k from pow_succ' (2 : 𝒪[K]) k] at hq_eq
        push_cast; linear_combination hq_eq - hs'
      obtain ⟨z, hz⟩ := hcancel (hodd_unit (2 * m - b) (by omega)) h2_prod
      refine ⟨m + 2 ^ (k + 1) * r, z, ?_⟩
      rw [show x - ((m + 2 ^ (k + 1) * r : ℤ) : 𝒪[K]) = p2 * (y - (r : 𝒪[K])) by
        push_cast; linear_combination hy, hz, pow_succ]; ring

private theorem translation_laurentExpansion_integral {R F : Type*} [CommRing R] [Field F]
    [DecidableEq F] [Algebra R F] (W : WeierstrassCurve R) [(W.baseChange F).IsElliptic]
    (x₀ y₀ : R) (hns : ((W.baseChange F)⁄F).toAffine.Nonsingular
      (algebraMap R F x₀) (algebraMap R F y₀)) :
    ∃ (X_Q Y_Q : R⟦X⟧),
      (W.baseChange F).functionFieldLaurentExpansion
        (Affine.translation (W.baseChange F).toAffine (.some _ _ hns)
          (W.baseChange F).toAffine.genericX) =
        ofPowerSeries ℤ F (PowerSeries.map (algebraMap R F) X_Q) ∧
      (W.baseChange F).functionFieldLaurentExpansion
        (Affine.translation (W.baseChange F).toAffine (.some _ _ hns)
          (W.baseChange F).toAffine.genericY) =
        ofPowerSeries ℤ F (PowerSeries.map (algebraMap R F) Y_Q) := by
  set u := W.formalU; set z : R⟦X⟧ := PowerSeries.X; set w := W.formalW
  have hw_eq : w = z ^ 3 * u := W.formalW_eq_X_pow_mul_formalU
  let denom : R⟦X⟧ := 1 - PowerSeries.C x₀ * z ^ 2 * u
  let invD : R⟦X⟧ := PowerSeries.invOfUnit denom 1
  have hDinv : denom * invD = 1 := PowerSeries.mul_invOfUnit denom 1 (by simp [denom, z])
  let T : R⟦X⟧ := (PowerSeries.C x₀ * u + PowerSeries.C y₀ * z * u) * invD
  let S : R⟦X⟧ := 1 + z ^ 2 * T
  let X_Q : R⟦X⟧ := T * (S + 1 - PowerSeries.C W.a₁ * z) + PowerSeries.C W.a₃ * z * u +
    PowerSeries.C W.a₄ * z ^ 2 * u + PowerSeries.C W.a₆ * z ^ 4 * u ^ 2 - PowerSeries.C x₀
  have hXQ0 : PowerSeries.constantCoeff X_Q = x₀ := by
    have hT0 : PowerSeries.constantCoeff T = x₀ := by
      simp [T, invD, z, u, W.constantCoeff_formalU, PowerSeries.constantCoeff_invOfUnit]
    simp only [X_Q, S, map_sub, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, hT0, map_one, z]; ring
  obtain ⟨A_Q, hAQ⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (X_Q - PowerSeries.C x₀) = 0 by simp [hXQ0])
  let Y_Q : R⟦X⟧ := S * A_Q - PowerSeries.C y₀ - PowerSeries.C W.a₁ * X_Q - PowerSeries.C W.a₃
  let ι := (W.baseChange F).functionFieldLaurentExpansion
  set f := (ofPowerSeries ℤ F).comp (PowerSeries.map (algebraMap R F))
  have hfC (r : R) : f (PowerSeries.C r) = algebraMap F F⸨X⸩ (algebraMap R F r) := by
    simp [f, ofPowerSeries_C, LaurentSeries.algebraMap_apply]
  have hfX : f z = ofPowerSeries ℤ F (PowerSeries.X : F⟦X⟧) := by simp [f, z]
  have hWF_w : (W.baseChange F).formalW = PowerSeries.map (algebraMap R F) w :=
    WeierstrassCurve.map_formalW W (algebraMap R F)
  have hy_ne : ι (W.baseChange F).toAffine.genericY ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr (W.baseChange F).toAffine.genericY_ne_zero
  have hfw0 : f w ≠ 0 := by
    change ofPowerSeries ℤ F (PowerSeries.map (algebraMap R F) w) ≠ 0
    rw [← hWF_w, ← (W.baseChange F).functionFieldLaurentExpansion_neg_inv_genericY]
    exact (map_ne_zero_iff ι ι.injective).mpr
      (neg_ne_zero.mpr (inv_ne_zero (W.baseChange F).toAffine.genericY_ne_zero))
  have hfz0 : f z ≠ 0 := fun h ↦ PowerSeries.X_ne_zero (R := F)
    (ofPowerSeries_injective (by rw [← hfX, h, map_zero]))
  have hD_ne : f denom ≠ 0 := fun h0 ↦ (zero_ne_one : (0 : F⸨X⸩) ≠ 1)
    (by simpa [map_mul, h0] using congrArg f hDinv)
  have h1 : -ι (W.baseChange F).toAffine.genericX / ι (W.baseChange F).toAffine.genericY = f z := by
    rw [hfX]; simpa only [map_div₀, map_neg] using
      (W.baseChange F).functionFieldLaurentExpansion_neg_genericX_div_genericY
  have h2 : -(ι (W.baseChange F).toAffine.genericY)⁻¹ = f w := by
    simpa only [map_neg, map_inv₀, hWF_w, f, RingHom.comp_apply] using
      (W.baseChange F).functionFieldLaurentExpansion_neg_inv_genericY
  have hx_eq : ι (W.baseChange F).toAffine.genericX = f z / f w := by
    rw [← h1, ← h2]; field_simp [hy_ne]
  have hy_eq : ι (W.baseChange F).toAffine.genericY = -1 / f w := by rw [← h2]; field_simp [hy_ne]
  have hfw : f w = f z ^ 3 * f u := by simpa [map_mul, map_pow] using congrArg f hw_eq
  have hS_eq : f S = (1 + f (PowerSeries.C y₀) * f w) / f denom := by
    have hmul : S * denom = 1 + PowerSeries.C y₀ * w := by
      calc S * denom = denom + z ^ 2 * (PowerSeries.C x₀ * u + PowerSeries.C y₀ * z * u) *
              (denom * invD) := by simp only [S, T]; ring
        _ = 1 + PowerSeries.C y₀ * w := by rw [hDinv, mul_one, hw_eq]; simp only [denom]; ring
    rw [eq_div_iff hD_ne, ← map_mul, hmul, map_add, map_one, map_mul]
  have hif0 : Affine.genericX (W.baseChange F).toAffine ≠
      algebraMap F (W.baseChange F).toAffine.FunctionField (algebraMap R F x₀) :=
    Affine.genericX_ne_algebraMap (W.baseChange F).toAffine _
  have hsub0 : f z / f w - f (PowerSeries.C x₀) ≠ 0 := sub_ne_zero.mpr fun h ↦
    hif0 (ι.injective (by change ι _ = ι _; rw [AlgHom.commutes, ← hfC, hx_eq]; exact h))
  have hzw0 : f z - f w * f (PowerSeries.C x₀) ≠ 0 := sub_ne_zero.mpr fun h ↦
    hsub0 (sub_eq_zero.mpr (by rw [h, mul_div_cancel_left₀ _ hfw0]))
  have hslope_eq : (ι (W.baseChange F).toAffine.genericY - algebraMap F F⸨X⸩ (algebraMap R F y₀)) /
      (ι (W.baseChange F).toAffine.genericX - algebraMap F F⸨X⸩ (algebraMap R F x₀)) =
      -f S / f z := by
    have hfd : f denom = 1 - f (PowerSeries.C x₀) * f z ^ 2 * f u := by simp [denom]
    have hnum : (-1 / f w - f (PowerSeries.C y₀)) * f z =
        -f S * (f z / f w - f (PowerSeries.C x₀)) := by
      apply mul_right_cancel₀ hD_ne
      have h1' : -f S * (f z / f w - f (PowerSeries.C x₀)) * f denom =
          -(1 + f (PowerSeries.C y₀) * f w) * (f z / f w - f (PowerSeries.C x₀)) := by
        rw [hS_eq]; field_simp [hD_ne]
      rw [h1', hfd]
      apply mul_right_cancel₀ hfw0
      field_simp [hfw0]; rw [hfw]; ring
    rw [hx_eq, hy_eq, ← hfC, ← hfC, div_eq_div_iff hsub0 hfz0]; exact hnum
  have hw_rel : u * (1 - PowerSeries.C W.a₁ * z - PowerSeries.C W.a₂ * z ^ 2 -
      PowerSeries.C W.a₃ * w - PowerSeries.C W.a₄ * z * w - PowerSeries.C W.a₆ * w ^ 2) = 1 := by
    have hweq := W.formalW_wEquation
    rw [wEquationRHS_powerSeries, show W.formalW = w from rfl] at hweq
    have hmul : z ^ 3 * (u * (1 - PowerSeries.C W.a₁ * z - PowerSeries.C W.a₂ * z ^ 2 -
        PowerSeries.C W.a₃ * w - PowerSeries.C W.a₄ * z * w - PowerSeries.C W.a₆ * w ^ 2)) =
        z ^ 3 * 1 := by
      calc z ^ 3 * (u * (1 - PowerSeries.C W.a₁ * z - PowerSeries.C W.a₂ * z ^ 2 -
              PowerSeries.C W.a₃ * w - PowerSeries.C W.a₄ * z * w -
              PowerSeries.C W.a₆ * w ^ 2))
          = w * (1 - PowerSeries.C W.a₁ * z - PowerSeries.C W.a₂ * z ^ 2 -
              PowerSeries.C W.a₃ * w - PowerSeries.C W.a₄ * z * w -
              PowerSeries.C W.a₆ * w ^ 2) := by
            rw [← mul_assoc, ← hw_eq]
        _ = z ^ 3 * 1 := by linear_combination hweq
    ext n
    simpa only [z, PowerSeries.coeff_X_pow_mul', show 3 ≤ n + 3 by omega, ↓reduceIte,
      Nat.add_sub_cancel] using congrArg (PowerSeries.coeff (n + 3)) hmul
  have haddX_eq : (-f S / f z) ^ 2 + f (PowerSeries.C W.a₁) * (-f S / f z) -
      f (PowerSeries.C W.a₂) - f z / f w - f (PowerSeries.C x₀) = f X_Q := by
    have hrel := congrArg f hw_rel
    simp only [map_mul, map_sub, map_one, map_pow, hfw] at hrel
    have hSdef : f S = 1 + f z ^ 2 * f T := by simp [S]
    simp only [X_Q, map_sub, map_add, map_mul, map_pow, map_one]
    field_simp [hfz0, hfw0]; rw [hfw, hSdef]; linear_combination f z ^ 3 * hrel
  let WF := (W.baseChange F).toAffine
  have hcomm (a : F) : ι (algebraMap F WF.FunctionField a) = algebraMap F F⸨X⸩ a :=
    AlgHom.commutes ι a
  have hsl0 : (WF⁄WF.FunctionField).toAffine.slope WF.genericX
      (algebraMap F WF.FunctionField (algebraMap R F x₀)) WF.genericY
      (algebraMap F WF.FunctionField (algebraMap R F y₀)) =
      (WF.genericY - algebraMap F WF.FunctionField (algebraMap R F y₀)) /
        (WF.genericX - algebraMap F WF.FunctionField (algebraMap R F x₀)) :=
    Affine.slope_of_X_ne hif0
  have ha₁_eq : (WF⁄WF.FunctionField).toAffine.a₁ =
      algebraMap F WF.FunctionField (algebraMap R F W.a₁) := rfl
  have ha₂_eq : (WF⁄WF.FunctionField).toAffine.a₂ =
      algebraMap F WF.FunctionField (algebraMap R F W.a₂) := rfl
  have ha₃_eq : (WF⁄WF.FunctionField).toAffine.a₃ =
      algebraMap F WF.FunctionField (algebraMap R F W.a₃) := rfl
  refine ⟨X_Q, Y_Q, ?_, ?_⟩
  · rw [Affine.translation_apply_genericX_some WF hns, Affine.addX, hsl0, ha₁_eq, ha₂_eq]
    change ι _ = f X_Q
    simp only [map_sub, map_add, map_mul, map_pow, map_div₀, hcomm]
    rw [hslope_eq, ← hfC, ← hfC, ← hfC, hx_eq]; exact haddX_eq
  · rw [Affine.translation_apply_genericY_some WF hns, Affine.addY, Affine.negY, Affine.negAddY,
      Affine.addX, hsl0, ha₁_eq, ha₂_eq, ha₃_eq]
    change ι _ = f Y_Q
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_div₀, hcomm]
    rw [hslope_eq, ← hfC, ← hfC, ← hfC, ← hfC, hx_eq, haddX_eq]
    have hL : (-f S / f z) * (f X_Q - f z / f w) + ι WF.genericY =
        (-f S / f z) * (f X_Q - f (PowerSeries.C x₀)) + f (PowerSeries.C y₀) := by
      rw [← hslope_eq, hx_eq, ← hfC, ← hfC]; field_simp [hfw0, hzw0]; ring
    have hAQ_f : f X_Q - f (PowerSeries.C x₀) = f z * f A_Q := by
      simpa only [map_sub, map_mul] using congrArg f hAQ
    rw [congrArg Neg.neg hL, hAQ_f]; simp only [Y_Q, map_sub, map_mul]; field_simp [hfz0]; ring

/-- Core Vélu integrality on any integral model `W / 𝒪[K]` for a finite subgroup `Φ` whose
nonzero points have integral coordinates. -/
private theorem veluIsogeny_formalSeries_and_curve_integral
    {K : Type*} [Field K] [ValuativeRel K] [DecidableEq K]
    (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    (Φ : AddSubgroup ((W.baseChange K)⁄K).toAffine.Point) [Finite Φ]
    (hΦ : ∀ Q ∈ Φ, Q ≠ 0 →
      valuation K (Affine.Point.xCoord Q) ≤ 1 ∧ valuation K (Affine.Point.yCoord Q) ≤ 1) :
    (∃ f : 𝒪[K]⟦X⟧, PowerSeries.coeff 1 f = 1 ∧
        PowerSeries.map (algebraMap 𝒪[K] K) f =
          (Affine.veluIsogeny (W.baseChange K).toAffine Φ).formalSeries) ∧
    WeierstrassCurve.IsIntegral 𝒪[K] (Affine.veluCurve (W.baseChange K).toAffine Φ) := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  let ι := (W.baseChange K).functionFieldLaurentExpansion
  have hQ_ser (Q : Φ) (hQ : Q ≠ 0) :
      ∃ (XQ YQ : 𝒪[K]⟦X⟧),
        ι (Affine.translation (W.baseChange K).toAffine Q.val (W.baseChange K).toAffine.genericX) =
          ofPowerSeries ℤ K (PowerSeries.map (algebraMap 𝒪[K] K) XQ) ∧
        ι (Affine.translation (W.baseChange K).toAffine Q.val (W.baseChange K).toAffine.genericY) =
          ofPowerSeries ℤ K (PowerSeries.map (algebraMap 𝒪[K] K) YQ) := by
    have hQ1 : Q.val ≠ 0 := fun h ↦ hQ (Subtype.ext h)
    obtain ⟨x, y, hns, hQeq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ1
    have hxy := hΦ Q.val Q.property hQ1
    rw [hQeq, Affine.Point.xCoord_some, Affine.Point.yCoord_some] at hxy
    obtain ⟨XQ, YQ, hX, hY⟩ := translation_laurentExpansion_integral W ⟨x, hxy.1⟩ ⟨y, hxy.2⟩ hns
    exact ⟨XQ, YQ, by rw [hQeq]; exact hX, by rw [hQeq]; exact hY⟩
  let uinv : 𝒪[K]⟦X⟧ := PowerSeries.invOfUnit W.formalU 1
  have huinv : W.formalU * uinv = 1 := PowerSeries.mul_invOfUnit W.formalU 1 W.constantCoeff_formalU
  let Xsum : 𝒪[K]⟦X⟧ := ∑ Q ∈ Finset.univ.erase (0 : Φ),
    if hQ : Q = 0 then 0 else (hQ_ser Q hQ).choose -
      PowerSeries.C ⟨Affine.Point.xCoord Q.val, (hΦ Q.val Q.property (fun h ↦ hQ
          (Subtype.ext h))).1⟩
  let Ysum : 𝒪[K]⟦X⟧ := ∑ Q ∈ Finset.univ.erase (0 : Φ),
    if hQ : Q = 0 then 0 else (hQ_ser Q hQ).choose_spec.choose -
      PowerSeries.C ⟨Affine.Point.yCoord Q.val, (hΦ Q.val Q.property (fun h ↦ hQ
          (Subtype.ext h))).2⟩
  let PX : 𝒪[K]⟦X⟧ := uinv + PowerSeries.X ^ 2 * Xsum
  let PY : 𝒪[K]⟦X⟧ := -uinv + PowerSeries.X ^ 3 * Ysum
  have hPX0 : PowerSeries.constantCoeff PX = 1 := by
    simp [PX, uinv, PowerSeries.constantCoeff_invOfUnit]
  have hPY0 : PowerSeries.constantCoeff PY = -1 := by
    simp [PY, uinv, PowerSeries.constantCoeff_invOfUnit]
  set f := (ofPowerSeries ℤ K).comp (PowerSeries.map (algebraMap 𝒪[K] K))
  have hfX : f PowerSeries.X = ofPowerSeries ℤ K (PowerSeries.X : K⟦X⟧) := by simp [f]
  have hfX_ne : f PowerSeries.X ≠ 0 := fun h ↦ PowerSeries.X_ne_zero (R := K)
    (ofPowerSeries_injective (by rw [← hfX, h, map_zero]))
  have hfw : f W.formalW = f PowerSeries.X ^ 3 * f W.formalU := by
    simpa [map_mul, map_pow] using congrArg f W.formalW_eq_X_pow_mul_formalU
  have hfuinv : f W.formalU * f uinv = 1 := by simpa [map_mul] using congrArg f huinv
  have hfu0 : f W.formalU ≠ 0 := fun h ↦ by simp [h] at hfuinv
  have hy_ne : ι (W.baseChange K).toAffine.genericY ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr (W.baseChange K).toAffine.genericY_ne_zero
  have hWK_w : (W.baseChange K).formalW = PowerSeries.map (algebraMap 𝒪[K] K) W.formalW :=
    WeierstrassCurve.map_formalW W (algebraMap 𝒪[K] K)
  have h1 : -ι (W.baseChange K).toAffine.genericX / ι (W.baseChange K).toAffine.genericY =
      f PowerSeries.X := by
    rw [hfX]; simpa only [map_div₀, map_neg] using
      (W.baseChange K).functionFieldLaurentExpansion_neg_genericX_div_genericY
  have h2 : -(ι (W.baseChange K).toAffine.genericY)⁻¹ = f W.formalW := by
    simpa only [map_neg, map_inv₀, hWK_w, f, RingHom.comp_apply] using
      (W.baseChange K).functionFieldLaurentExpansion_neg_inv_genericY
  have hgy : ι (W.baseChange K).toAffine.genericY = -1 / f W.formalW := by
    rw [← h2]; field_simp [hy_ne]
  have hgx : ι (W.baseChange K).toAffine.genericX = f PowerSeries.X / f W.formalW := by
    rw [← h1, ← h2]; field_simp [hy_ne]
  have hsum_eq {inst : Fintype Φ} (g : Φ → K⸨X⸩) :
      @Finset.sum Φ K⸨X⸩ _ (@Finset.univ Φ inst) g =
        g 0 + ∑ Q ∈ Finset.univ.erase (0 : Φ), g Q := by
    rw [Subsingleton.elim inst ‹Fintype Φ›, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have hPX_eq : f PowerSeries.X ^ 2 * ι (Affine.veluX (W.baseChange K).toAffine Φ) = f PX := by
    rw [Affine.veluX_def, map_sub, map_sum, AlgHom.commutes, map_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum, hsum_eq]
    have h0 : f PowerSeries.X ^ 2 * (ι (Affine.translation (W.baseChange K).toAffine (0 : Φ).val
        (W.baseChange K).toAffine.genericX) - algebraMap K K⸨X⸩ (Affine.Point.xCoord (0 : Φ).val)) =
        f uinv := by
      simp only [AddSubgroup.coe_zero, Affine.translation_zero, AlgEquiv.one_apply,
        Affine.Point.xCoord_zero, map_zero, sub_zero, hgx, hfw]
      field_simp [hfX_ne, hfu0]; exact hfuinv.symm
    rw [h0]; simp only [PX, map_add, map_mul, map_pow]; congr 1
    rw [← Finset.mul_sum]; congr 1; simp only [Xsum, map_sum]
    refine Finset.sum_congr (by convert rfl) fun Q hQ ↦ ?_
    have hQ0 : Q ≠ 0 := (Finset.mem_erase.mp hQ).1
    rw [dite_eq_right hQ0, map_sub]
    refine congrArg₂ (· - ·) (hQ_ser Q hQ0).choose_spec.choose_spec.1 ?_
    simp [f, ofPowerSeries_C, LaurentSeries.algebraMap_apply]; rfl
  have hPY_eq : f PowerSeries.X ^ 3 * ι (Affine.veluY (W.baseChange K).toAffine Φ) = f PY := by
    rw [Affine.veluY_def, map_sub, map_sum, AlgHom.commutes, map_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum, hsum_eq]
    have h0 : f PowerSeries.X ^ 3 * (ι (Affine.translation (W.baseChange K).toAffine (0 : Φ).val
        (W.baseChange K).toAffine.genericY) - algebraMap K K⸨X⸩ (Affine.Point.yCoord (0 : Φ).val)) =
        -f uinv := by
      simp only [AddSubgroup.coe_zero, Affine.translation_zero, AlgEquiv.one_apply,
        Affine.Point.yCoord_zero, map_zero, sub_zero, hgy, hfw]
      field_simp [hfX_ne, hfu0]; linear_combination -hfuinv.symm
    rw [h0]; simp only [PY, map_add, map_neg, map_mul, map_pow]; congr 1
    rw [← Finset.mul_sum]; congr 1; simp only [Ysum, map_sum]
    refine Finset.sum_congr (by convert rfl) fun Q hQ ↦ ?_
    have hQ0 : Q ≠ 0 := (Finset.mem_erase.mp hQ).1
    rw [dite_eq_right hQ0, map_sub]
    refine congrArg₂ (· - ·) (hQ_ser Q hQ0).choose_spec.choose_spec.2 ?_
    simp [f, ofPowerSeries_C, LaurentSeries.algebraMap_apply]; rfl
  let invNegPY : 𝒪[K]⟦X⟧ := PowerSeries.invOfUnit (-PY) 1
  have hinvNegPY : (-PY) * invNegPY = 1 := PowerSeries.mul_invOfUnit (-PY) 1 (by simp [hPY0])
  have hser : PowerSeries.map (algebraMap 𝒪[K] K) (PowerSeries.X * PX * invNegPY) =
      (Affine.veluIsogeny (W.baseChange K).toAffine Φ).formalSeries := by
    symm
    rw [Isogeny.formalSeries_eq_iff, map_div₀, map_neg, Affine.fieldPullback_veluIsogeny_genericX,
      Affine.fieldPullback_veluIsogeny_genericY, map_div₀, map_neg]
    have hvY_ne := (map_ne_zero_iff ι ι.injective).mpr (Affine.veluY_ne_zero _ Φ)
    change f (PowerSeries.X * PX * invNegPY) = _; rw [map_mul, map_mul, eq_div_iff hvY_ne]
    have hmul : f PY * f invNegPY = -1 := by
      have := congrArg f hinvNegPY; simp only [map_mul, map_neg, map_one] at this
      linear_combination -this
    apply mul_left_cancel₀ (pow_ne_zero 3 hfX_ne)
    calc f PowerSeries.X ^ 3 * (f PowerSeries.X * f PX * f invNegPY *
            ι (Affine.veluY (W.baseChange K).toAffine Φ))
        = f PowerSeries.X * f PX * f invNegPY *
            (f PowerSeries.X ^ 3 * ι (Affine.veluY (W.baseChange K).toAffine Φ)) := by ring
      _ = -(f PowerSeries.X * f PX) := by
            rw [hPY_eq]; linear_combination f PowerSeries.X * f PX * hmul
      _ = f PowerSeries.X ^ 3 * -ι (Affine.veluX (W.baseChange K).toAffine Φ) := by
            rw [← hPX_eq]; ring
  have hcoeff1 : PowerSeries.coeff 1 (PowerSeries.X * PX * invNegPY) = 1 := by
    simp [invNegPY, mul_assoc, PowerSeries.coeff_succ_X_mul, hPX0,
      PowerSeries.constantCoeff_invOfUnit]
  let V := Affine.veluCurve (W.baseChange K).toAffine Φ
  let PXK := PowerSeries.map (algebraMap 𝒪[K] K) PX
  let PYK := PowerSeries.map (algebraMap 𝒪[K] K) PY
  have hps_eq : PYK ^ 2 + PowerSeries.C V.a₁ * PowerSeries.X * PXK * PYK +
      PowerSeries.C V.a₃ * PowerSeries.X ^ 3 * PYK =
      PXK ^ 3 + PowerSeries.C V.a₂ * PowerSeries.X ^ 2 * PXK ^ 2 +
      PowerSeries.C V.a₄ * PowerSeries.X ^ 4 * PXK + PowerSeries.C V.a₆ * PowerSeries.X ^ 6 := by
    have heqV := congrArg ι ((Affine.equation_iff _ _).mp
      (Affine.equation_veluX_veluY (W.baseChange K).toAffine Φ))
    have ha₁V : (V.baseChange (W.baseChange K).toAffine.FunctionField).toAffine.a₁ =
        algebraMap K _ V.a₁ := rfl
    have ha₂V : (V.baseChange (W.baseChange K).toAffine.FunctionField).toAffine.a₂ =
        algebraMap K _ V.a₂ := rfl
    have ha₃V : (V.baseChange (W.baseChange K).toAffine.FunctionField).toAffine.a₃ =
        algebraMap K _ V.a₃ := rfl
    have ha₄V : (V.baseChange (W.baseChange K).toAffine.FunctionField).toAffine.a₄ =
        algebraMap K _ V.a₄ := rfl
    have ha₆V : (V.baseChange (W.baseChange K).toAffine.FunctionField).toAffine.a₆ =
        algebraMap K _ V.a₆ := rfl
    rw [ha₁V, ha₂V, ha₃V, ha₄V, ha₆V] at heqV
    simp only [map_add, map_mul, map_pow, AlgHom.commutes] at heqV
    apply ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_add, map_mul, map_pow, ofPowerSeries_C, ← hfX, ← LaurentSeries.algebraMap_apply]
    have hfPX : ofPowerSeries ℤ K PXK = f PX := rfl
    have hfPY : ofPowerSeries ℤ K PYK = f PY := rfl
    rw [hfPX, hfPY, ← hPX_eq, ← hPY_eq]; linear_combination f PowerSeries.X ^ 6 * heqV
  let S : Subring K⟦X⟧ := (PowerSeries.map (algebraMap 𝒪[K] K)).range
  have hPX_S : PXK ∈ S := ⟨PX, rfl⟩; have hPY_S : PYK ∈ S := ⟨PY, rfl⟩
  have hX_S : (PowerSeries.X : K⟦X⟧) ∈ S := ⟨PowerSeries.X, by simp⟩
  have hC_S {a : K} (ha : valuation K a ≤ 1) : PowerSeries.C a ∈ S :=
    ⟨PowerSeries.C ⟨a, ha⟩, PowerSeries.map_C _ _⟩
  have hPXK0 : PowerSeries.constantCoeff PXK = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hPX0, map_one]
  have hPYK0 : PowerSeries.constantCoeff PYK = -1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hPY0, map_neg, map_one]
  have hstep (d : ℕ) (c : K) (U Rest : K⟦X⟧)
      (hmemS : PowerSeries.C c * PowerSeries.X ^ d * U + PowerSeries.X ^ (d + 1) * Rest ∈ S)
      (hU : PowerSeries.constantCoeff U = 1 ∨ PowerSeries.constantCoeff U = -1) :
      valuation K c ≤ 1 := by
    obtain ⟨g, hg⟩ := hmemS
    have hc_eq : PowerSeries.coeff d (PowerSeries.map (algebraMap 𝒪[K] K) g) =
        c * PowerSeries.constantCoeff U := by
      rw [hg, map_add, mul_assoc (PowerSeries.C c), PowerSeries.coeff_C_mul]
      simp only [PowerSeries.coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff, show ¬ (d + 1 ≤ d) by omega, add_zero]
    have hv : valuation K (c * PowerSeries.constantCoeff U) ≤ 1 := by
      rw [← hc_eq, PowerSeries.coeff_map]; exact (PowerSeries.coeff d g).property
    rcases hU with h1 | hm1 <;> [simpa [h1] using hv; simpa [hm1] using hv]
  let R₁ := PowerSeries.C V.a₃ * PowerSeries.X * PYK - PowerSeries.C V.a₂ * PXK ^ 2 -
    PowerSeries.C V.a₄ * PowerSeries.X ^ 2 * PXK - PowerSeries.C V.a₆ * PowerSeries.X ^ 4
  have ha₁ : valuation K V.a₁ ≤ 1 := hstep 1 V.a₁ (PXK * PYK) R₁
    (by rw [show PowerSeries.C V.a₁ * PowerSeries.X ^ 1 * (PXK * PYK) + PowerSeries.X ^ 2 * R₁ =
          PXK ^ 3 - PYK ^ 2 by simp only [R₁]; linear_combination hps_eq]
        exact S.sub_mem (S.pow_mem hPX_S 3) (S.pow_mem hPY_S 2)) (.inr (by simp [hPXK0, hPYK0]))
  let R₂ := PowerSeries.C V.a₄ * PowerSeries.X * PXK + PowerSeries.C V.a₆ * PowerSeries.X ^ 3 -
    PowerSeries.C V.a₃ * PYK
  have ha₂ : valuation K V.a₂ ≤ 1 := hstep 2 V.a₂ (PXK ^ 2) R₂
    (by rw [show PowerSeries.C V.a₂ * PowerSeries.X ^ 2 * PXK ^ 2 + PowerSeries.X ^ 3 * R₂ =
          PYK ^ 2 + PowerSeries.C V.a₁ * PowerSeries.X * PXK * PYK - PXK ^ 3 by
          simp only [R₂]; linear_combination -hps_eq]
        exact S.sub_mem (S.add_mem (S.pow_mem hPY_S 2)
          (S.mul_mem (S.mul_mem (S.mul_mem (hC_S ha₁) hX_S) hPX_S) hPY_S)) (S.pow_mem hPX_S 3))
    (.inl (by simp [hPXK0]))
  let R₃ := -(PowerSeries.C V.a₄ * PXK + PowerSeries.C V.a₆ * PowerSeries.X ^ 2)
  have ha₃ : valuation K V.a₃ ≤ 1 := hstep 3 V.a₃ PYK R₃
    (by rw [show PowerSeries.C V.a₃ * PowerSeries.X ^ 3 * PYK + PowerSeries.X ^ 4 * R₃ =
          PXK ^ 3 + PowerSeries.C V.a₂ * PowerSeries.X ^ 2 * PXK ^ 2 - PYK ^ 2 -
            PowerSeries.C V.a₁ * PowerSeries.X * PXK * PYK by
          simp only [R₃]; linear_combination hps_eq]
        exact S.sub_mem (S.sub_mem (S.add_mem (S.pow_mem hPX_S 3)
          (S.mul_mem (S.mul_mem (hC_S ha₂) (S.pow_mem hX_S 2)) (S.pow_mem hPX_S 2)))
          (S.pow_mem hPY_S 2)) (S.mul_mem (S.mul_mem (S.mul_mem (hC_S ha₁) hX_S) hPX_S) hPY_S))
    (.inr hPYK0)
  let L₄ := PYK ^ 2 + PowerSeries.C V.a₁ * PowerSeries.X * PXK * PYK +
    PowerSeries.C V.a₃ * PowerSeries.X ^ 3 * PYK - PXK ^ 3 -
    PowerSeries.C V.a₂ * PowerSeries.X ^ 2 * PXK ^ 2
  have hL₄ : L₄ ∈ S := S.sub_mem (S.sub_mem (S.add_mem (S.add_mem (S.pow_mem hPY_S 2)
    (S.mul_mem (S.mul_mem (S.mul_mem (hC_S ha₁) hX_S) hPX_S) hPY_S))
    (S.mul_mem (S.mul_mem (hC_S ha₃) (S.pow_mem hX_S 3)) hPY_S)) (S.pow_mem hPX_S 3))
    (S.mul_mem (S.mul_mem (hC_S ha₂) (S.pow_mem hX_S 2)) (S.pow_mem hPX_S 2))
  let R₄ := PowerSeries.C V.a₆ * PowerSeries.X
  have ha₄ : valuation K V.a₄ ≤ 1 := hstep 4 V.a₄ PXK R₄
    (by rw [show PowerSeries.C V.a₄ * PowerSeries.X ^ 4 * PXK + PowerSeries.X ^ 5 * R₄ = L₄ by
          simp only [R₄, L₄]; linear_combination -hps_eq]; exact hL₄) (.inl hPXK0)
  have ha₆ : valuation K V.a₆ ≤ 1 := hstep 6 V.a₆ 1 0
    (by rw [show PowerSeries.C V.a₆ * PowerSeries.X ^ 6 * 1 + PowerSeries.X ^ 7 * 0 =
          L₄ - PowerSeries.C V.a₄ * PowerSeries.X ^ 4 * PXK by
          simp only [L₄]; linear_combination -hps_eq]
        exact S.sub_mem hL₄ (S.mul_mem (S.mul_mem (hC_S ha₄) (S.pow_mem hX_S 4)) hPX_S))
    (.inl (map_one _))
  exact ⟨⟨PowerSeries.X * PX * invNegPY, hcoeff1, hser⟩,
    ⟨⟨⟨V.a₁, ha₁⟩, ⟨V.a₂, ha₂⟩, ⟨V.a₃, ha₃⟩, ⟨V.a₄, ha₄⟩, ⟨V.a₆, ha₆⟩⟩, by ext <;> rfl⟩⟩

private theorem variableChangeIsogeny_formalSeries_integral {K : Type*} [Field K] [ValuativeRel K]
    [CharZero K] {W₁ W₂ : WeierstrassCurve 𝒪[K]} {V₁ : WeierstrassCurve K}
    (hV₁ : W₁.baseChange K = V₁) [V₁.IsElliptic] [(W₂.baseChange K).IsElliptic]
    (C : VariableChange 𝒪[K]) {D : VariableChange K} (hDO : C.baseChange K = D)
    (hD : D • V₁.toAffine = (W₂.baseChange K).toAffine) :
    ∃ f : 𝒪[K]⟦X⟧, PowerSeries.map (algebraMap 𝒪[K] K) f =
      (Isogeny.variableChangeIsogeny D hD).formalSeries := by
  subst hV₁; subst hDO
  let ψ : TauCeti.FormalCoordinate 𝒪[K] := (C.formalCoordinate W₁)⁻¹
  refine ⟨ψ.toPowerSeries, ?_⟩
  let φK := (C.baseChange K).formalCoordinate (W₁.baseChange K)
  have hmap_ψ : PowerSeries.map (algebraMap 𝒪[K] K) ψ.toPowerSeries = φK⁻¹.toPowerSeries := by
    rw [← TauCeti.FormalCoordinate.toPowerSeries_map]
    congr 1; simp only [ψ, φK, map_inv, ← WeierstrassCurve.VariableChange.map_formalCoordinate]; rfl
  have hlog_inv : PowerSeries.subst φK.toPowerSeries (formalGroup (W₁.baseChange K)).log =
      ((C.baseChange K).u⁻¹ : K) • (formalGroup (W₂.baseChange K)).log := by
    simpa only [show C.baseChange K • W₁.baseChange K = W₂.baseChange K from hD,
      Units.val_inv_eq_inv_val] using
      WeierstrassCurve.VariableChange.subst_formalCoordinate_log_formalGroup
        (C.baseChange K) (W₁.baseChange K)
  have hlog_ψ : PowerSeries.subst (PowerSeries.map (algebraMap 𝒪[K] K) ψ.toPowerSeries)
      (formalGroup (W₂.baseChange K)).log =
      ((C.baseChange K).u : K) • (formalGroup (W₁.baseChange K)).log := by
    rw [hmap_ψ]
    have h1 := congrArg (PowerSeries.subst φK⁻¹.toPowerSeries) hlog_inv
    rw [TauCeti.FormalCoordinate.subst_subst φK φK⁻¹,
      TauCeti.FormalCoordinate.toPowerSeries_mul_inv,
      PowerSeries.X_subst, PowerSeries.subst_smul φK⁻¹.hasSubst] at h1
    have h2 := congrArg ((((C.baseChange K).u : K) • ·)) h1.symm
    simp only [smul_smul, mul_inv_cancel₀ (C.baseChange K).u.ne_zero, one_smul] at h2; exact h2
  have hscale : isogenyDifferentialScale (Isogeny.variableChangeIsogeny (C.baseChange K) hD) =
      ((C.baseChange K).u : K) :=
    isogenyDifferentialScale_eq_of_smul _
      (Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential
        (C := C.baseChange K) hD)
  have hlog_eq := subst_formalSeries_log_formalGroup
    (Isogeny.variableChangeIsogeny (C.baseChange K) hD)
  rw [hscale, ← hlog_ψ] at hlog_eq
  have h := congrArg (PowerSeries.subst · (formalGroup (W₂.baseChange K)).exp) hlog_eq
  have hψK : PowerSeries.HasSubst (PowerSeries.map (algebraMap 𝒪[K] K) ψ.toPowerSeries) :=
    hmap_ψ ▸ φK⁻¹.hasSubst
  rw [← PowerSeries.subst_comp_subst_apply
        (.of_constantCoeff_zero' (formalGroup _).constantCoeff_log)
        (.of_constantCoeff_zero' (Isogeny.constantCoeff_formalSeries _)),
      ← PowerSeries.subst_comp_subst_apply
        (.of_constantCoeff_zero' (formalGroup _).constantCoeff_log) hψK,
      FormalGroup.subst_log_exp,
      PowerSeries.subst_X (.of_constantCoeff_zero' (Isogeny.constantCoeff_formalSeries _)),
      PowerSeries.subst_X hψK] at h
  exact h.symm

private theorem ker_card_and_torsion_on_divisionField {K : Type*} [Field K] [CharZero K]
    (WK : WeierstrassCurve K) [WK.IsElliptic] {N : ℕ} (hN : 0 < N)
    (M : IntermediateField K (SeparableClosure K)) (hM : WK.divisionField N ≤ M)
    (φM : Hom (WK⁄M).toAffine (WK⁄M).toAffine) (hφM_ne : φM ≠ 0) (hφM_deg : φM.degree = N) :
    (by classical exact (Nat.card (Hom.toIsogeny hφM_ne).ker = (Hom.toIsogeny hφM_ne).degree ∧
        ∀ R : (Hom.toIsogeny hφM_ne).ker, N • R.val = 0)) := by
  classical
  set ψM := Hom.toIsogeny hφM_ne
  have hψM_deg : ψM.degree = N := by rw [← Hom.degree_ofIsogeny, Hom.ofIsogeny_toIsogeny, hφM_deg]
  have _ : (WK⁄M).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have _ : Algebra.IsSeparable ψM.fieldPullback.fieldRange (WK⁄M).toAffine.FunctionField :=
    TauCeti.VeluPointMap.isSeparable_of_degree_ne_zero ψM
      (by rw [hψM_deg]; exact Nat.cast_ne_zero.mpr hN.ne')
  let incM := algebraMap M (SeparableClosure K); let ψs := ψM.map incM
  have hψs_deg : ψs.degree = N := (Isogeny.degree_map _ _).trans hψM_deg
  have _ : Algebra.IsSeparable ψs.fieldPullback.fieldRange
      ((WK⁄M).toAffine.map incM).FunctionField :=
    TauCeti.VeluPointMap.isSeparable_of_degree_ne_zero ψs
      (by rw [hψs_deg]; exact Nat.cast_ne_zero.mpr hN.ne')
  have hψs_tor (P : ψs.ker) : N • P.val = 0 := by
    let Qs := (Affine.Point.equivBaseChangeSelf _).symm P.val
    have hQs_ker : (Hom.ofIsogeny ψs).pointMap Qs = 0 := by
      rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero]; simp [Qs]
    have hdual : (Hom.ofIsogeny ψs).dual.comp (Hom.ofIsogeny ψs) = N • Hom.id _ := by
      rw [Hom.dual_comp_self, Hom.degree_ofIsogeny, hψs_deg]
    have hpt := congrArg (fun f : Hom _ _ ↦ f.pointMap Qs) hdual
    simp only [Hom.comp_pointMap, hQs_ker, Hom.pointMap_zero, Hom.nsmul_pointMap,
      Hom.id_pointMap] at hpt
    have hpt' := congrArg (Affine.Point.equivBaseChangeSelf ((WK⁄M).toAffine.map incM)) hpt.symm
    rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply] at hpt'; exact hpt'
  let fker : ψM.ker → ψs.ker := fun P ↦
    ⟨TauCeti.VeluPointMap.mapAlongSelfHom (WK⁄M).toAffine incM P.val,
      (TauCeti.VeluPointMap.mem_ker_map_iff ψM incM
        ((Affine.Point.equivBaseChangeSelf (WK⁄M).toAffine).symm P.val)).mp (by simp)⟩
  have hinj : Function.Injective fker := fun _ _ h ↦ Subtype.ext <|
    TauCeti.VeluPointMap.mapAlongSelfHom_injective _ _ (congrArg Subtype.val h)
  have hsurj : Function.Surjective fker := by
    intro ⟨P, hP⟩
    let Qs := (Affine.Point.equivBaseChangeSelf _).symm P
    have hNQs : N • Qs = 0 := by
      simpa [Qs] using congrArg (Affine.Point.equivBaseChangeSelf _).symm (hψs_tor ⟨P, hP⟩)
    have hbc : (WK⁄M).map incM = WK⁄(SeparableClosure K) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]; rfl
    let ebc := AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) ↦
      V.toAffine.Point) hbc
    obtain ⟨QL, hQL⟩ := (WK.divisionField_le_iff_forall_exists_map_eq (L := M)).1
      hM (ebc Qs) (by rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, hNQs, map_zero])
    have hQL_map : QL.mapAlong incM incM.injective = Qs := ebc.injective
      (by rw [← hQL, Affine.Point.map_eq_cast_mapAlong M.val QL]; rfl)
    refine ⟨⟨Affine.Point.equivBaseChangeSelf (WK⁄M).toAffine QL, ?_⟩, Subtype.ext ?_⟩
    · rw [TauCeti.VeluPointMap.mem_ker_map_iff ψM incM QL, hQL_map]; simpa [Qs] using hP
    · simp only [fker, TauCeti.VeluPointMap.mapAlongSelfHom_apply, AddEquiv.symm_apply_apply,
        hQL_map]; exact AddEquiv.apply_symm_apply _ P
  refine ⟨?_, fun R ↦ ?_⟩
  · rw [Nat.card_congr (Equiv.ofBijective fker ⟨hinj, hsurj⟩), ψs.card_ker_eq_degree, hψs_deg,
      hψM_deg]
  · apply TauCeti.VeluPointMap.mapAlongSelfHom_injective (WK⁄M).toAffine incM
    rw [map_nsmul, map_zero]; exact hψs_tor (fker R)

private theorem exists_integral_formalSeries_of_ker_card_eq_degree
    {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [CharZero M] [DecidableEq M]
    (WM : WeierstrassCurve 𝒪[M]) {WKM : WeierstrassCurve M} (hWM : WM.baseChange M = WKM)
    [WKM.IsElliptic] {b c : ℤ} (hc_pos : 0 < c) (hNM_k : ((c.natAbs : ℕ) : 𝓀[M]) ≠ 0)
    {φM : Hom WKM.toAffine WKM.toAffine} (hφM : φM ^ 2 - b • φM + c • 1 = 0)
    (ψM : Isogeny WKM.toAffine WKM.toAffine) (hψM_eq : Hom.ofIsogeny ψM = φM)
    (hker_card : Nat.card ψM.ker = ψM.degree) (hker_tor : ∀ R : ψM.ker, c.natAbs • R.val = 0) :
    ∃ fM : 𝒪[M]⟦X⟧, PowerSeries.map (algebraMap 𝒪[M] M) fM = homFormalSeries φM := by
  subst hWM; set N : ℕ := c.natAbs
  have _ : Algebra.IsSeparable ψM.fieldPullback.fieldRange
      (WM.baseChange M).toAffine.FunctionField :=
    TauCeti.VeluPointMap.isSeparable_of_degree_ne_zero ψM (Nat.cast_ne_zero.mpr ψM.degree_ne_zero)
  obtain ⟨D, ⟨hD, hDcomp⟩, -⟩ :=
    Affine.existsUnique_variableChangeIsogeny_comp_veluIsogeny_eq ψM hker_card
  have hΦ : ∀ Q ∈ ψM.ker, Q ≠ 0 →
      valuation M (Affine.Point.xCoord Q) ≤ 1 ∧ valuation M (Affine.Point.yCoord Q) ≤ 1 := by
    intro Q hQ hQ0
    have _ : WeierstrassCurve.IsIntegral ((TauCeti.maximalPrime M).valuation M).valuationSubring
        ((WM.baseChange M)⁄M) := by
      rw [TauCeti.valuationSubring_valuation_maximalPrime]; exact ⟨WM, by ext <;> rfl⟩
    have hle := Affine.Point.valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero
      (TauCeti.maximalPrime M) (TauCeti.natCast_notMem_maximalPrime (L := M) hNM_k) hQ0
      (hker_tor ⟨Q, hQ⟩)
    exact ⟨(TauCeti.isEquiv_valuation_maximalPrime M).le_one_iff_le_one.mp hle.1,
      (TauCeti.isEquiv_valuation_maximalPrime M).le_one_iff_le_one.mp hle.2⟩
  obtain ⟨⟨fV, hfV1, hfV⟩, hV_int⟩ := veluIsogeny_formalSeries_and_curve_integral WM ψM.ker hΦ
  have _ : WeierstrassCurve.IsIntegral 𝒪[M] (WM.baseChange M) := ⟨WM, rfl⟩
  have hDu_eq : (D.u : M) = homDifferentialScale φM := by
    have hcomp_s := congrArg homDifferentialScale (show Hom.ofIsogeny ψM =
      (Hom.ofIsogeny (Isogeny.variableChangeIsogeny D hD)).comp
        (Hom.ofIsogeny (Affine.veluIsogeny (WM.baseChange M).toAffine ψM.ker)) by
      rw [Hom.ofIsogeny_comp_ofIsogeny, hDcomp])
    rw [hψM_eq, homDifferentialScale_comp, homDifferentialScale_ofIsogeny,
      homDifferentialScale_ofIsogeny,
      show isogenyDifferentialScale (Affine.veluIsogeny (WM.baseChange M).toAffine ψM.ker) = 1 by
        rw [← homDifferentialScale_ofIsogeny, ← coeff_one_homFormalSeries,
          homFormalSeries_ofIsogeny, ← hfV, PowerSeries.coeff_map, hfV1, map_one],
      isogenyDifferentialScale_eq_of_smul _
        (Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential (C := D) hD),
      mul_one] at hcomp_s
    exact hcomp_s.symm
  have hc_quad : (homDifferentialScale φM) ^ 2 - (b : M) * homDifferentialScale φM + (c : M) =
      0 := by
    simpa only [homDifferentialScale_add, homDifferentialScale_sub, homDifferentialScale_pow,
      homDifferentialScale_zsmul, homDifferentialScale_one, mul_one,
      homDifferentialScale_zero] using congrArg homDifferentialScale hφM
  have hDu_le : valuation M (D.u : M) ≤ 1 := hDu_eq ▸ valuation_le_one_of_quadratic hc_quad
  have hDu_unit : IsUnit (⟨(D.u : M), hDu_le⟩ : 𝒪[M]) := by
    have hc_eq : (c : M) = (N : M) := by rw [← Int.natAbs_of_nonneg hc_pos.le, Int.cast_natCast]
    have hprod : (⟨(D.u : M), hDu_le⟩ : 𝒪[M]) * ((b : 𝒪[M]) - ⟨(D.u : M), hDu_le⟩) =
        (N : 𝒪[M]) := by
      apply FaithfulSMul.algebraMap_injective 𝒪[M] M
      change (D.u : M) * ((b : M) - (D.u : M)) = (N : M)
      rw [← hc_eq, hDu_eq]; linear_combination -hc_quad
    obtain ⟨uN, huN⟩ : IsUnit (N : 𝒪[M]) := notMem_maximalIdeal.mp fun hm ↦
      hNM_k (by simpa using (residue_eq_zero_iff _).mpr hm)
    exact IsUnit.of_mul_eq_one (((b : 𝒪[M]) - ⟨(D.u : M), hDu_le⟩) * (uN⁻¹ : 𝒪[M]ˣ))
      (by rw [← mul_assoc, hprod, ← huN, Units.mul_inv])
  obtain ⟨uO, huO⟩ := hDu_unit
  obtain ⟨DO, hDO⟩ := WeierstrassCurve.variableChange_integral_of_u_integral (R := 𝒪[M]) (K := M)
    hD (show algebraMap 𝒪[M] M (uO : 𝒪[M]) = (D.u : M) by rw [huO]; rfl)
  obtain ⟨fD, hfD⟩ := variableChangeIsogeny_formalSeries_integral
    (W₁ := WeierstrassCurve.integralModel 𝒪[M] (Affine.veluCurve (WM.baseChange M).toAffine ψM.ker))
    (WeierstrassCurve.baseChange_integralModel_eq 𝒪[M] _) DO hDO hD
  have hfV0 : PowerSeries.constantCoeff fV = 0 :=
    constantCoeff_eq_zero_of_map_eq_homFormalSeries
      (φ := Hom.ofIsogeny (Affine.veluIsogeny _ ψM.ker)) (by rw [homFormalSeries_ofIsogeny, hfV])
  refine ⟨PowerSeries.subst fV fD, (PowerSeries.map_subst (.of_constantCoeff_zero' hfV0) fD).trans
    ?_⟩
  rw [show MvPowerSeries.map (algebraMap 𝒪[M] M) fV = PowerSeries.map (algebraMap 𝒪[M] M) fV
      from rfl, hfV, hfD, ← Isogeny.formalSeries_comp, hDcomp, ← homFormalSeries_ofIsogeny, hψM_eq]

private theorem exists_integral_formalSeries_of_prime_to_p.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) (hNk : (c.natAbs : 𝓀[K]) ≠ 0)
    (φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ f : 𝒪[K]⟦X⟧, PowerSeries.map (algebraMap 𝒪[K] K) f = homFormalSeries φ := by
  classical
  set N : ℕ := c.natAbs
  have ⟨hdeg, hφ_ne⟩ := TauCeti.VeluPointMap.degree_eq_of_quadratic hdisc φ hφ
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hc_pos.ne'
  have _ : NeZero N := ⟨hN_pos.ne'⟩
  let M := (W.baseChange K).divisionField N
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) M
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) M
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) M
  have _ := finiteIntermediateField_valuativeExtension K (SeparableClosure K) M
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  let WM : WeierstrassCurve 𝒪[M] := W.map (algebraMap 𝒪[K] 𝒪[M])
  have hWM_eq : WM.baseChange M = (W.baseChange K)⁄M := WeierstrassCurve.ext rfl rfl rfl rfl rfl
  have _ : ((W.baseChange K)⁄M).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  let φM : Hom ((W.baseChange K)⁄M).toAffine ((W.baseChange K)⁄M).toAffine :=
    φ.map (algebraMap K M)
  have hφM_ne : φM ≠ 0 := fun h ↦ hφ_ne ((Hom.map_eq_zero_iff φ (algebraMap K M)).1 h)
  have hφM_deg : φM.degree = N := (Hom.degree_map _ _).trans hdeg
  obtain ⟨hker_card, hker_tor⟩ :=
    ker_card_and_torsion_on_divisionField (W.baseChange K) hN_pos M le_rfl φM hφM_ne hφM_deg
  have hNM_k : (N : 𝓀[M]) ≠ 0 := fun h0 ↦ by
    have hval1 : valuation M (N : M) = 1 := by
      simpa using TauCeti.valuation_natCast_eq_one_of_residueField_natCast_ne_zero (L := M) hNk
    exact notMem_maximalIdeal.mpr
      ((Valuation.valuationSubring.integers (valuation M)).isUnit_iff_valuation_eq_one.mpr hval1)
      ((residue_eq_zero_iff (N : 𝒪[M])).mp (by rw [map_natCast]; exact h0))
  obtain ⟨fM, hfM⟩ := exists_integral_formalSeries_of_ker_card_eq_degree WM hWM_eq hc_pos hNM_k
    (TauCeti.VeluPointMap.map_quadratic_relation hφ (algebraMap K M)) (Hom.toIsogeny hφM_ne)
    (Hom.ofIsogeny_toIsogeny hφM_ne) hker_card hker_tor
  have hcoeff (n : ℕ) : valuation K (PowerSeries.coeff n (homFormalSeries φ)) ≤ 1 := by
    have h1 := congrArg (PowerSeries.coeff n) (hfM.trans (homFormalSeries_map (algebraMap K M) φ))
    simp only [PowerSeries.coeff_map] at h1
    exact (Valuation.HasExtension.val_map_le_one_iff (vR := valuation K) (vA := valuation M) _).mp
      (h1 ▸ (PowerSeries.coeff n fM).property)
  refine ⟨PowerSeries.mk fun n ↦ ⟨PowerSeries.coeff n (homFormalSeries φ), hcoeff n⟩, ?_⟩
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]; rfl

/-- **Integrality of CM formal series**:
For any integral Weierstrass model `W / 𝒪[K]` over a char-0 nonarchimedean local field `K`,
every quadratic CM endomorphism `φ` (`φ² - b φ + c = 0`, `b² - 4c < 0`) has formal series
`homFormalSeries φ` with all coefficients in `𝒪[K]`. -/
theorem exists_integral_formalSeries_of_quadratic.{u}
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0)
    (φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ f : 𝒪[K]⟦X⟧, PowerSeries.map (algebraMap 𝒪[K] K) f = homFormalSeries φ := by
  have hshift (m : ℤ) (hm : (((m ^ 2 + b * m + c).natAbs : ℕ) : 𝓀[K]) ≠ 0) :
      ∃ f : 𝒪[K]⟦X⟧, PowerSeries.map (algebraMap 𝒪[K] K) f = homFormalSeries φ := by
    let ψ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine := φ + m • 1
    have hψ : ψ ^ 2 - (b + 2 * m) • ψ + (m ^ 2 + b * m + c) • 1 = 0 := by
      have h1 : ψ ^ 2 = φ ^ 2 + (2 * m) • φ + (m ^ 2) • (1 : Hom _ _) := by
        simp only [ψ, sq, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_one,
          one_mul, smul_smul]
        rw [← add_assoc, add_assoc (φ * φ), show m • φ + m • φ = (2 * m) • φ by
          rw [two_mul, add_smul]]
      have h2 : (m ^ 2) • (1 : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine) -
          ((b + 2 * m) * m) • 1 + (m ^ 2 + b * m + c) • 1 = c • 1 := by
        rw [← sub_smul, ← add_smul]; congr 1; ring
      have h3 : (b + 2 * m) • ψ = b • φ + (2 * m) • φ + ((b + 2 * m) * m) • 1 := by
        simp only [ψ, smul_add, add_smul, smul_smul]
      rw [h1, h3]
      calc φ ^ 2 + (2 * m) • φ + (m ^ 2) • 1 - (b • φ + (2 * m) • φ + ((b + 2 * m) * m) • 1) +
            (m ^ 2 + b * m + c) • 1
          = (φ ^ 2 - b • φ) + ((m ^ 2) • 1 - ((b + 2 * m) * m) • 1 + (m ^ 2 + b * m + c) • 1) := by
            abel
        _ = φ ^ 2 - b • φ + c • 1 := by rw [h2]
        _ = 0 := hφ
    rw [show φ = ψ + (-m) • Hom.id (W.baseChange K).toAffine by simp [ψ, Hom.one_def, neg_smul]]
    exact exists_integral_formalSeries_add
      (exists_integral_formalSeries_of_prime_to_p W (by linarith) hm ψ hψ)
      (exists_integral_formalSeries_zsmul_id W (-m))
  have hodd_k (h2 : (2 : 𝓀[K]) = 0) {n : ℤ} (hn : 0 < n) (hodd : ¬ (2 : ℤ) ∣ n) :
      ((n.natAbs : ℕ) : 𝓀[K]) ≠ 0 := fun h0 ↦ by
    have heq : (n.natAbs : ℤ) = 2 * (n / 2) + 1 := by
      have : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn.le; omega
    have hcast := congrArg (Int.cast (R := 𝓀[K])) heq
    rw [Int.cast_natCast, h0] at hcast; push_cast at hcast; rw [h2] at hcast
    exact one_ne_zero (by linear_combination -hcast)
  by_cases h2 : (2 : 𝓀[K]) = 0
  · by_cases hc2 : (2 : ℤ) ∣ c
    · by_cases hb2 : (2 : ℤ) ∣ b
      · exact hshift 1 (hodd_k h2 (by nlinarith [sq_nonneg (b + 2)]) (by omega))
      · have hc_quad : (homDifferentialScale φ) ^ 2 - (b : K) * homDifferentialScale φ + (c : K) =
            0 := by
          simpa only [homDifferentialScale_add, homDifferentialScale_sub, homDifferentialScale_pow,
            homDifferentialScale_zsmul, homDifferentialScale_one, mul_one,
            homDifferentialScale_zero] using congrArg homDifferentialScale hφ
        have hc_int : valuation K (homDifferentialScale φ) ≤ 1 :=
          valuation_le_one_of_quadratic hc_quad
        let cO : 𝒪[K] := ⟨homDifferentialScale φ, hc_int⟩
        have hcO : cO ^ 2 - (b : 𝒪[K]) * cO + (c : 𝒪[K]) = 0 := by
          apply FaithfulSMul.algebraMap_injective 𝒪[K] K; push_cast; exact hc_quad
        have h2lt : valuation K (2 : K) < 1 := lt_of_le_of_ne (2 : 𝒪[K]).property fun h1 ↦
          notMem_maximalIdeal.mpr
            ((Valuation.valuationSubring.integers (valuation K)).isUnit_iff_valuation_eq_one.mpr h1)
            ((residue_eq_zero_iff (2 : 𝒪[K])).mp (by rw [map_ofNat]; exact h2))
        refine exists_integral_formalSeries_of_approx_int W φ hc_int h2lt fun k ↦ ?_
        obtain ⟨m, y, hy⟩ := exists_int_sub_dvd_two_pow h2 hc2 hb2 hcO k
        refine ⟨m, ?_⟩
        have hcoe : homDifferentialScale φ - (m : K) = (2 : K) ^ k * (y : K) := by
          have h := congrArg (algebraMap 𝒪[K] K) hy
          simp only [map_sub, map_intCast, map_mul, map_pow, map_ofNat] at h; exact h
        rw [hcoe, map_mul, map_pow]
        exact (mul_le_mul' le_rfl y.property).trans_eq (mul_one _)
    · exact hshift 0 (by simpa using hodd_k h2 (by nlinarith [sq_nonneg b]) hc2)
  · have hval_ne (m : ℤ) (hm : ((m ^ 2 + b * m + c : ℤ) : 𝓀[K]) ≠ 0) :
        (((m ^ 2 + b * m + c).natAbs : ℕ) : 𝓀[K]) ≠ 0 := fun h0 ↦ hm (by
      have hpos : 0 < m ^ 2 + b * m + c := by nlinarith [sq_nonneg (2 * m + b)]
      rw [← Int.natAbs_of_nonneg hpos.le, Int.cast_natCast]; exact h0)
    by_cases h0 : ((0 ^ 2 + b * 0 + c : ℤ) : 𝓀[K]) ≠ 0; · exact hshift 0 (hval_ne 0 h0)
    by_cases h1 : ((1 ^ 2 + b * 1 + c : ℤ) : 𝓀[K]) ≠ 0; · exact hshift 1 (hval_ne 1 h1)
    apply hshift (-1) (hval_ne (-1) fun hm1 ↦ h2 ?_)
    push Not at h0 h1; push_cast at h0 h1 hm1; linear_combination h1 + hm1 - 2 * h0

end IntegralFormalSeries

end WeierstrassCurve

end
