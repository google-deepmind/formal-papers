/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Smooth Periodic Functions on the Torus

This module develops the Fréchet algebra `SmoothTorusFun d T` (`C^∞((ℝ / Tℤ)^d, ℂ)`) of infinitely
differentiable complex-valued functions on the `d`-dimensional torus of period `T`, together with
its periodic lift to `d → ℝ`, scaling equivalences to the unit torus `TauCeti.UnitAddTorus`,
`C^k` derivative seminorms, completeness, Fréchet space structure, continuity criteria, and
nontrivial Fourier-mode witnesses.

## Main declarations

* `SmoothTorusFun`: bundled smooth functions `(d → AddCircle T) → ℂ` whose lift to `d → ℝ` is
  `C^∞`.
* `SmoothTorusFun.lift`, `SmoothTorusFun.lift_periodic`, `SmoothTorusFun.ofPeriodic`: periodic lift
  to `d → ℝ` and canonical descent of smooth `Tℤ^d`-periodic functions.
* Algebraic operations and constructors: `AddCommGroup`, `Module ℝ`, `Module ℂ`, `CommRing`,
  `Algebra ℂ`, `SmoothTorusFun.const`, `SmoothTorusFun.exp`, `SmoothTorusFun.fourierMode`.
* `SmoothTorusFun.toUnitTorusEquiv`, `SmoothTorusFun.toTauCetiEquiv`: scaling `ℂ`-algebra
  equivalence to `SmoothTorusFun d 1` and linear identification with
  `TauCeti.UnitAddTorus.smoothFunctions d`.
* `SmoothTorusFun.bddAbove_range_norm_iteratedFDeriv_lift`, `SmoothTorusFun.derivSeminorm`,
  `SmoothTorusFun.seminorm`: boundedness of iterated derivatives on `d → ℝ` and the `C^k`
  seminorm family.
* `SmoothTorusFun.withSeminorms_seminorm`, `SmoothTorusFun.withSeminorms_seminorm_real`,
  `SmoothTorusFun.withSeminorms_derivSeminorm`, `SmoothTorusFun.instCompleteSpace`,
  `SmoothTorusFun.instIsFrechetSpace`, `SmoothTorusFun.instIsFrechetSpaceReal`,
  `SmoothTorusFun.instBaireSpace`: locally convex, Hausdorff, complete, Fréchet, and Baire space
  structures.
* `SmoothTorusFun.continuous_of_seminorm_bound`,
  `SmoothTorusFun.continuous_linearMap_of_seminorm_bound`, `SmoothTorusFun.toUnitTorusCLE`:
  seminorm-bound continuity criteria and topological scaling isomorphism.
* `SmoothTorusFun.const_one_ne_zero`, `SmoothTorusFun.instNontrivial`,
  `SmoothTorusFun.exists_nonconst_fourier_two_pi`: non-vacuity and non-constant Fourier witnesses on
  `(Fin 2 → AddCircle (2 * Real.pi))`.

## References

* Maria V. Bartmeyer, Paulo L. Dattori da Silva, Rafael B. Gonzalez, *Global hypoellipticity for
  perturbations of complex vector fields on the torus*, arXiv:2602.21159 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter Function Set TopologicalSpace UniformSpace
open scoped BoundedContinuousFunction ContDiff NNReal Real Topology Uniformity

noncomputable section

namespace PaperLib

/-- The space `C^∞((ℝ / Tℤ)^d, ℂ)` of infinitely differentiable complex-valued functions on the
`d`-dimensional torus of period `T`. -/
structure SmoothTorusFun (d : Type*) [Fintype d] (T : ℝ) : Type _ where
  /-- The underlying function on `d → AddCircle T`. Use coercion instead. -/
  protected toFun : (d → AddCircle T) → ℂ
  /-- Smoothness of the lift `x ↦ toFun (fun i ↦ (x i : AddCircle T))` to `d → ℝ`. -/
  protected contDiff_lift' :
    ContDiff ℝ ∞ (fun x : d → ℝ ↦ toFun (fun i ↦ (x i : AddCircle T)))

namespace SmoothTorusFun

section Basic

variable {d : Type*} [Fintype d] {T : ℝ}

/-- `FunLike` instance viewing a `SmoothTorusFun d T` as a function `(d → AddCircle T) → ℂ`. -/
instance instFunLike : FunLike (SmoothTorusFun d T) (d → AddCircle T) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two smooth torus functions are equal if they agree pointwise on `(d → AddCircle T)`. -/
@[ext]
theorem ext {f g : SmoothTorusFun d T} (h : ∀ z, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- The periodic lift `x ↦ f (fun i ↦ (x i : AddCircle T))` of a smooth torus function `f` to
`d → ℝ`. -/
@[expose] def lift (f : SmoothTorusFun d T) (x : d → ℝ) : ℂ :=
  f (fun i ↦ (x i : AddCircle T))

/-- Definitional unfolding of `SmoothTorusFun.lift`. -/
theorem lift_def (f : SmoothTorusFun d T) :
    f.lift = fun x : d → ℝ ↦ f (fun i ↦ (x i : AddCircle T)) := by
  rfl

@[simp, grind =]
theorem lift_apply (f : SmoothTorusFun d T) (x : d → ℝ) :
    f.lift x = f (fun i ↦ (x i : AddCircle T)) := by
  rfl

/-- The lift of a smooth torus function to `d → ℝ` is infinitely differentiable. -/
@[fun_prop]
theorem lift_contDiff (f : SmoothTorusFun d T) : ContDiff ℝ ∞ f.lift :=
  f.contDiff_lift'

/-- The lift of a smooth torus function to `d → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem lift_continuous (f : SmoothTorusFun d T) : Continuous f.lift :=
  f.lift_contDiff.continuous

/-- The lift of a smooth torus function is periodic under shifts in `(Tℤ)^d`. -/
theorem lift_periodic (f : SmoothTorusFun d T) (x : d → ℝ) (m : d → ℤ) :
    f.lift (x + fun i ↦ (m i : ℝ) * T) = f.lift x := by
  refine congrArg (f : (d → AddCircle T) → ℂ) (funext fun i ↦ ?_)
  simp only [Pi.add_apply, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

/-- Every smooth torus function is continuous on `d → AddCircle T`. -/
@[continuity, fun_prop]
protected theorem continuous (f : SmoothTorusFun d T) : Continuous f := by
  have hq : IsOpenQuotientMap (fun x : d → ℝ ↦ fun i : d ↦ (x i : AddCircle T)) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  exact hq.isQuotientMap.continuous_iff.2 f.lift_continuous

/-- `ContinuousMapClass` instance for `SmoothTorusFun d T`. -/
instance instContinuousMapClass : ContinuousMapClass (SmoothTorusFun d T) (d → AddCircle T) ℂ where
  map_continuous := SmoothTorusFun.continuous

omit [Fintype d] in
private theorem lift_out_eq {h : (d → ℝ) → ℂ}
    (hper : ∀ (x : d → ℝ) (m : d → ℤ), h (x + fun i ↦ (m i : ℝ) * T) = h x) (x : d → ℝ) :
    h (fun i ↦ ((x i : AddCircle T)).out) = h x := by
  choose m hm using fun i ↦ AddSubgroup.mem_zmultiples_iff.1
    (QuotientAddGroup.eq_iff_sub_mem.1
      (by simp : ((x i : AddCircle T).out : AddCircle T) = x i))
  have hvec : (fun i ↦ ((x i : AddCircle T)).out) = x + fun i ↦ (m i : ℝ) * T := by
    ext i
    simp only [Pi.add_apply]
    have hi := hm i
    rw [zsmul_eq_mul] at hi
    linarith
  rw [hvec]
  exact hper x m

/-- Descend a smooth `(Tℤ)^d`-periodic function `h : (d → ℝ) → ℂ` to a `SmoothTorusFun d T`. -/
def ofPeriodic (h : (d → ℝ) → ℂ) (hh : ContDiff ℝ ∞ h)
    (hper : ∀ (x : d → ℝ) (m : d → ℤ), h (x + fun i ↦ (m i : ℝ) * T) = h x) :
    SmoothTorusFun d T where
  toFun z := h (fun i ↦ (z i).out)
  contDiff_lift' := by
    have hcongr : (fun x : d → ℝ ↦ h (fun i ↦ ((x i : AddCircle T)).out)) = h :=
      funext (lift_out_eq hper)
    simpa only [hcongr] using hh

/-- The lift of `ofPeriodic h hh hper` recovers `h` everywhere on `d → ℝ`. -/
@[simp, grind =]
theorem lift_ofPeriodic (h : (d → ℝ) → ℂ) (hh : ContDiff ℝ ∞ h)
    (hper : ∀ (x : d → ℝ) (m : d → ℤ), h (x + fun i ↦ (m i : ℝ) * T) = h x) :
    (ofPeriodic h hh hper).lift = h :=
  funext (lift_out_eq hper)

/-- The constant smooth function on `d → AddCircle T` with value `c : ℂ`. -/
@[expose] def const (c : ℂ) : SmoothTorusFun d T where
  toFun := fun _ ↦ c
  contDiff_lift' := contDiff_const

/-- Underlying-function form of `SmoothTorusFun.const`. -/
theorem coe_const (c : ℂ) :
    ((const c : SmoothTorusFun d T) : (d → AddCircle T) → ℂ) = fun _ ↦ c := by
  rfl

@[simp, grind =]
theorem const_apply (c : ℂ) (z : d → AddCircle T) : (const c : SmoothTorusFun d T) z = c := by
  rfl

/-- Complex exponential `z ↦ cexp (f z)` of a smooth torus function. -/
def exp (f : SmoothTorusFun d T) : SmoothTorusFun d T where
  toFun := cexp ∘ f
  contDiff_lift' := Complex.contDiff_exp.comp f.lift_contDiff

/-- Underlying-function form of `SmoothTorusFun.exp`. -/
theorem coe_exp (f : SmoothTorusFun d T) :
    ((f.exp : SmoothTorusFun d T) : (d → AddCircle T) → ℂ) = cexp ∘ f := by
  rfl

@[simp, grind =]
theorem exp_apply (f : SmoothTorusFun d T) (z : d → AddCircle T) : f.exp z = cexp (f z) := by
  rfl

end Basic

/-! ### Algebraic structure -/

section Algebra

variable {d : Type*} [Fintype d] {T : ℝ}

/-- The identically zero smooth torus function. -/
instance instZero : Zero (SmoothTorusFun d T) := ⟨const 0⟩

/-- `SmoothTorusFun d T` is inhabited by `0`. -/
instance instInhabited : Inhabited (SmoothTorusFun d T) := ⟨0⟩

/-- Pointwise evaluation of `0 : SmoothTorusFun d T`. -/
instance instIsZeroApply : IsZeroApply (SmoothTorusFun d T) where

/-- Pointwise addition of smooth torus functions. -/
instance instAdd : Add (SmoothTorusFun d T) where
  add f g := ⟨f + g, f.lift_contDiff.add g.lift_contDiff⟩

/-- Pointwise evaluation of `f + g`. -/
instance instIsAddApply : IsAddApply (SmoothTorusFun d T) where

/-- Pointwise negation of a smooth torus function. -/
instance instNeg : Neg (SmoothTorusFun d T) where
  neg f := ⟨-f, f.lift_contDiff.neg⟩

/-- Pointwise evaluation of `-f`. -/
instance instIsNegApply : IsNegApply (SmoothTorusFun d T) where

/-- Pointwise subtraction of smooth torus functions. -/
instance instSub : Sub (SmoothTorusFun d T) where
  sub f g := ⟨f - g, f.lift_contDiff.sub g.lift_contDiff⟩

/-- Pointwise evaluation of `f - g`. -/
instance instIsSubApply : IsSubApply (SmoothTorusFun d T) where

/-- Pointwise `ℕ`-scalar multiplication on `SmoothTorusFun d T`. -/
instance instNSMul : SMul ℕ (SmoothTorusFun d T) where
  smul n f := ⟨n • (f : (d → AddCircle T) → ℂ), f.lift_contDiff.const_smul n⟩

/-- Pointwise evaluation of `n • f` for `n : ℕ`. -/
instance instIsNSMulApply : IsSMulApply ℕ (SmoothTorusFun d T) where

/-- Pointwise `ℤ`-scalar multiplication on `SmoothTorusFun d T`. -/
instance instZSMul : SMul ℤ (SmoothTorusFun d T) where
  smul n f := ⟨n • (f : (d → AddCircle T) → ℂ), f.lift_contDiff.const_smul n⟩

/-- Pointwise evaluation of `n • f` for `n : ℤ`. -/
instance instIsZSMulApply : IsSMulApply ℤ (SmoothTorusFun d T) where

/-- Additive commutative group structure on `SmoothTorusFun d T`. -/
instance instAddCommGroup : AddCommGroup (SmoothTorusFun d T) :=
  fast_instance% FunLike.addCommGroup

/-- Pointwise scalar multiplication by a normed field `𝕜` acting compatibly on `ℂ`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    SMul 𝕜 (SmoothTorusFun d T) where
  smul c f := ⟨c • (f : (d → AddCircle T) → ℂ), f.lift_contDiff.const_smul c⟩

/-- Pointwise evaluation of `c • f` for a compatible normed field `𝕜`. -/
instance instIsSMulApply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    IsSMulApply 𝕜 (SmoothTorusFun d T) where

/-- `𝕜`-module structure on `SmoothTorusFun d T` for a compatible normed field `𝕜` (in particular
`ℝ` and `ℂ`). -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 (SmoothTorusFun d T) :=
  fast_instance% FunLike.module

/-- Compatibility of scalar towers on `SmoothTorusFun d T` (in particular `IsScalarTower ℝ ℂ`). -/
instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ] [SMul 𝕜 𝕜']
    [IsScalarTower 𝕜 𝕜' ℂ] :
    IsScalarTower 𝕜 𝕜' (SmoothTorusFun d T) :=
  FunLike.isScalarTower

/-- Commutativity of compatible scalar actions on `SmoothTorusFun d T`. -/
instance instSMulCommClass {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ] [SMulCommClass 𝕜 𝕜' ℂ] :
    SMulCommClass 𝕜 𝕜' (SmoothTorusFun d T) :=
  FunLike.smulCommClass

/-- The constant smooth torus function `1`. -/
instance instOne : One (SmoothTorusFun d T) := ⟨const 1⟩

/-- Pointwise evaluation of `1 : SmoothTorusFun d T`. -/
instance instIsOneApply : IsOneApply (SmoothTorusFun d T) where

/-- Pointwise multiplication of smooth torus functions. -/
instance instMul : Mul (SmoothTorusFun d T) where
  mul f g := ⟨f * g, f.lift_contDiff.mul g.lift_contDiff⟩

/-- Pointwise evaluation of `f * g`. -/
instance instIsMulApply : IsMulApply (SmoothTorusFun d T) where

/-- Pointwise natural powers of smooth torus functions. -/
instance instNPow : Pow (SmoothTorusFun d T) ℕ where
  pow f n := ⟨fun z ↦ f z ^ n, f.lift_contDiff.pow n⟩

/-- Pointwise evaluation of `f ^ n`. -/
instance instIsPowApply : IsPowApply ℕ (SmoothTorusFun d T) where

/-- Natural number cast into `SmoothTorusFun d T` via constant functions. -/
instance instNatCast : NatCast (SmoothTorusFun d T) := ⟨fun n ↦ const (n : ℂ)⟩

/-- Pointwise evaluation of `(n : SmoothTorusFun d T)`. -/
instance instIsNatCastApply : IsNatCastApply (SmoothTorusFun d T) where

/-- Integer cast into `SmoothTorusFun d T` via constant functions. -/
instance instIntCast : IntCast (SmoothTorusFun d T) := ⟨fun n ↦ const (n : ℂ)⟩

/-- Pointwise evaluation of `(n : SmoothTorusFun d T)` for integers. -/
instance instIsIntCastApply : IsIntCastApply (SmoothTorusFun d T) where

/-- Commutative ring structure on `SmoothTorusFun d T`. -/
instance instCommRing : CommRing (SmoothTorusFun d T) :=
  fast_instance% FunLike.commRing

/-- `ℂ`-algebra structure on `SmoothTorusFun d T` via constant functions. -/
instance instAlgebra : Algebra ℂ (SmoothTorusFun d T) where
  algebraMap :=
    { toFun := const
      map_one' := rfl
      map_mul' _ _ := ext fun _ ↦ rfl
      map_zero' := rfl
      map_add' _ _ := ext fun _ ↦ rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := ext fun _ ↦ rfl

@[simp] theorem const_zero : (const 0 : SmoothTorusFun d T) = 0  := by rfl

@[simp] theorem const_one : (const 1 : SmoothTorusFun d T) = 1  := by rfl

@[simp, grind =] theorem algebraMap_apply (c : ℂ) (z : d → AddCircle T) :
    (algebraMap ℂ (SmoothTorusFun d T) c) z = c  := by rfl

@[simp] theorem lift_zero : (0 : SmoothTorusFun d T).lift = 0  := by rfl

@[simp] theorem lift_add (f g : SmoothTorusFun d T) : (f + g).lift = f.lift + g.lift  := by rfl

@[simp] theorem lift_neg (f : SmoothTorusFun d T) : (-f).lift = -f.lift  := by rfl

@[simp] theorem lift_sub (f g : SmoothTorusFun d T) : (f - g).lift = f.lift - g.lift  := by rfl

@[simp] theorem lift_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (c : 𝕜) (f : SmoothTorusFun d T) : (c • f).lift = c • f.lift  := by rfl

@[simp] theorem lift_one : (1 : SmoothTorusFun d T).lift = 1  := by rfl

@[simp] theorem lift_mul (f g : SmoothTorusFun d T) : (f * g).lift = f.lift * g.lift  := by rfl

@[simp] theorem lift_const (c : ℂ) : (const c : SmoothTorusFun d T).lift = fun _ ↦ c  := by rfl

@[simp] theorem lift_exp (f : SmoothTorusFun d T) : f.exp.lift = cexp ∘ f.lift  := by rfl

@[simp] theorem exp_zero : (0 : SmoothTorusFun d T).exp = 1 := by ext z; simp

/-- Exponential turns sums into products in `SmoothTorusFun d T`. -/
theorem exp_add (f g : SmoothTorusFun d T) : (f + g).exp = f.exp * g.exp := by
  ext z; simp [Complex.exp_add]

/-- Fourier exponential monomial `z ↦ ∏ i, fourier (n i) (z i)` as a smooth torus function on
`d → AddCircle T`. -/
def fourierMode (n : d → ℤ) : SmoothTorusFun d T where
  toFun z := ∏ i : d, AddCircle.fourier (n i) (z i)
  contDiff_lift' := by
    have hlift : (fun x : d → ℝ ↦ ∏ i : d, AddCircle.fourier (n i) (x i : AddCircle T)) =
        fun x : d → ℝ ↦ cexp (∑ i : d, 2 * π * I * (n i : ℂ) * (x i : ℂ) / (T : ℂ)) := by
      funext x
      simp only [AddCircle.fourier_coe_apply, ← Complex.exp_sum]
    rw [hlift]
    refine Complex.contDiff_exp.comp (ContDiff.sum fun i _ ↦ ?_)
    have hx : ContDiff ℝ ∞ (fun x : d → ℝ ↦ ((x i : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ ℝ) i).contDiff
    exact (contDiff_const.mul hx).div_const (T : ℂ)

@[simp, grind =]
theorem fourierMode_apply (n : d → ℤ) (z : d → AddCircle T) :
    (fourierMode n : SmoothTorusFun d T) z = ∏ i : d, AddCircle.fourier (n i) (z i) := by
  rfl

end Algebra

/-! ### Scaling equivalences to the unit torus -/

section Scaling

variable {d : Type*} [Fintype d] {T : ℝ} [hT : Fact (0 < T)]

private theorem norm_scaleMap_le (r : ℝ) :
    ‖r • ContinuousLinearMap.id ℝ (d → ℝ)‖ ≤ |r| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg r) ContinuousLinearMap.norm_id_le

/-- Scaling `ℂ`-algebra equivalence `SmoothTorusFun d T ≃ₐ[ℂ] SmoothTorusFun d 1` induced by
`AddCircle.equivAddCircle T 1`. -/
def toUnitTorusEquiv : SmoothTorusFun d T ≃ₐ[ℂ] SmoothTorusFun d 1 where
  toFun f :=
    { toFun := fun z ↦
        f (fun i ↦ (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).symm (z i))
      contDiff_lift' := by
        have hlift : (fun x : d → ℝ ↦
            f (fun i ↦ (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).symm
              (x i : AddCircle (1 : ℝ)))) =
            f.lift ∘ (T • ContinuousLinearMap.id ℝ (d → ℝ)) := by
          funext x
          simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply, lift_apply,
            AddCircle.equivAddCircle_symm_apply_mk, inv_one, mul_one, Pi.smul_apply, smul_eq_mul,
            mul_comm]
        rw [hlift]
        exact f.lift_contDiff.comp (T • ContinuousLinearMap.id ℝ (d → ℝ)).contDiff }
  invFun g :=
    { toFun := fun w ↦
        g (fun i ↦ AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero (w i))
      contDiff_lift' := by
        have hlift : (fun x : d → ℝ ↦
            g (fun i ↦ AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero
              (x i : AddCircle T))) =
            g.lift ∘ (T⁻¹ • ContinuousLinearMap.id ℝ (d → ℝ)) := by
          funext x
          simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply, lift_apply,
            AddCircle.equivAddCircle_apply_mk, mul_one, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hlift]
        exact g.lift_contDiff.comp (T⁻¹ • ContinuousLinearMap.id ℝ (d → ℝ)).contDiff }
  left_inv f := ext fun w ↦ congrArg (f : (d → AddCircle T) → ℂ) <| funext fun i ↦
    (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).left_inv (w i)
  right_inv g := ext fun z ↦ congrArg (g : (d → AddCircle (1 : ℝ)) → ℂ) <| funext fun i ↦
    (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).right_inv (z i)
  map_mul' _ _ := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp, grind =]
theorem toUnitTorusEquiv_apply (f : SmoothTorusFun d T) (z : d → AddCircle 1) :
    toUnitTorusEquiv f z =
      f (fun i ↦ (AddCircle.equivAddCircle T 1 hT.out.ne' one_ne_zero).symm (z i)) := by
  rfl

@[simp, grind =]
theorem toUnitTorusEquiv_symm_apply (g : SmoothTorusFun d 1) (w : d → AddCircle T) :
    (toUnitTorusEquiv (d := d) (T := T)).symm g w =
      g (fun i ↦ AddCircle.equivAddCircle T 1 hT.out.ne' one_ne_zero (w i)) := by
  rfl

/-- Lift of `toUnitTorusEquiv f` is the `T`-rescaled lift `x ↦ f.lift (T • x)`. -/
theorem lift_toUnitTorusEquiv (f : SmoothTorusFun d T) (x : d → ℝ) :
    (toUnitTorusEquiv f).lift x = f.lift (T • x) := by
  simp only [lift_apply, toUnitTorusEquiv_apply, AddCircle.equivAddCircle_symm_apply_mk,
    inv_one, mul_one, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Lift of `toUnitTorusEquiv.symm g` is the `T⁻¹`-rescaled lift `x ↦ g.lift (T⁻¹ • x)`. -/
theorem lift_toUnitTorusEquiv_symm (g : SmoothTorusFun d 1) (x : d → ℝ) :
    ((toUnitTorusEquiv (d := d) (T := T)).symm g).lift x = g.lift (T⁻¹ • x) := by
  simp only [lift_apply, toUnitTorusEquiv_symm_apply, AddCircle.equivAddCircle_apply_mk,
    mul_one, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Canonical `ℂ`-linear identification between `SmoothTorusFun d 1` and
`TauCeti.UnitAddTorus.smoothFunctions d`. -/
def toTauCetiEquiv : SmoothTorusFun d 1 ≃ₗ[ℂ] TauCeti.UnitAddTorus.smoothFunctions d where
  toFun f := ⟨f, TauCeti.UnitAddTorus.mem_smoothFunctions.2 f.lift_contDiff⟩
  invFun g := ⟨g, TauCeti.UnitAddTorus.mem_smoothFunctions.1 g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toTauCetiEquiv_apply (f : SmoothTorusFun d 1) :
    (toTauCetiEquiv f : UnitAddTorus d → ℂ) = f := by
  rfl

@[simp, grind =]
theorem toTauCetiEquiv_symm_apply (g : TauCeti.UnitAddTorus.smoothFunctions d)
    (z : d → AddCircle 1) :
    toTauCetiEquiv.symm g z = (g : UnitAddTorus d → ℂ) z := by
  rfl

/-- `toTauCetiEquiv` sends the unit-torus Fourier mode `fourierMode n` to `mFourierSmooth n`. -/
theorem toTauCetiEquiv_fourierMode (n : d → ℤ) :
    toTauCetiEquiv (fourierMode n : SmoothTorusFun d 1) =
      TauCeti.UnitAddTorus.mFourierSmooth n := by
  ext z
  rw [TauCeti.UnitAddTorus.coe_mFourierSmooth]
  rfl

end Scaling

/-! ### Derivative seminorms and Fréchet topology -/

section Seminorms

variable {d : Type*} [Fintype d] {T : ℝ} [hT : Fact (0 < T)]

private theorem norm_iteratedFDeriv_lift_toUnitTorusEquiv_le (f : SmoothTorusFun d T) (j : ℕ)
    (x : d → ℝ) :
    ‖iteratedFDeriv ℝ j (toUnitTorusEquiv f).lift x‖ ≤
      T ^ j * ‖iteratedFDeriv ℝ j f.lift (T • x)‖ := by
  have hT0 : 0 < T := hT.out
  have hcomp : (toUnitTorusEquiv f).lift = f.lift ∘ (T • ContinuousLinearMap.id ℝ (d → ℝ)) :=
    funext (lift_toUnitTorusEquiv f)
  rw [hcomp, (T • ContinuousLinearMap.id ℝ (d → ℝ)).iteratedFDeriv_comp_right
    (f.lift_contDiff.of_le (mod_cast le_top)) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ j) (norm_nonneg _)
  exact (norm_scaleMap_le (d := d) T).trans_eq (abs_of_pos hT0)

private theorem norm_iteratedFDeriv_lift_le_toUnitTorusEquiv (f : SmoothTorusFun d T) (j : ℕ)
    (x : d → ℝ) :
    ‖iteratedFDeriv ℝ j f.lift x‖ ≤
      (T⁻¹) ^ j * ‖iteratedFDeriv ℝ j (toUnitTorusEquiv f).lift (T⁻¹ • x)‖ := by
  have hT0 : 0 < T := hT.out
  have hcomp : f.lift =
      (toUnitTorusEquiv f).lift ∘ (T⁻¹ • ContinuousLinearMap.id ℝ (d → ℝ)) := by
    funext y
    simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      lift_toUnitTorusEquiv, smul_inv_smul₀ hT0.ne']
  rw [hcomp, (T⁻¹ • ContinuousLinearMap.id ℝ (d → ℝ)).iteratedFDeriv_comp_right
    ((toUnitTorusEquiv f).lift_contDiff.of_le (mod_cast le_top)) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ j) (norm_nonneg _)
  exact (norm_scaleMap_le (d := d) T⁻¹).trans_eq (abs_of_pos (inv_pos.2 hT0))

/-- Every iterated derivative of the periodic lift of a smooth torus function is bounded over
`d → ℝ`. -/
theorem bddAbove_range_norm_iteratedFDeriv_lift (f : SmoothTorusFun d T) (j : ℕ) :
    BddAbove (Set.range fun x : d → ℝ ↦ ‖iteratedFDeriv ℝ j f.lift x‖) := by
  have hT0 : 0 < T := hT.out
  let g := toUnitTorusEquiv f
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_forall_norm_iteratedFDeriv_le
    (g : UnitAddTorus d → ℂ) (g.lift_contDiff.continuous_iteratedFDeriv (mod_cast le_top))
  refine ⟨(T⁻¹) ^ j * M, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine (norm_iteratedFDeriv_lift_le_toUnitTorusEquiv f j x).trans ?_
  exact mul_le_mul_of_nonneg_left (hM (T⁻¹ • x)) (by positivity)

/-- The `j`-th derivative supremum seminorm `sup_x ‖D^j f.lift(x)‖` on `SmoothTorusFun d T`. -/
def derivSeminorm (j : ℕ) : Seminorm ℂ (SmoothTorusFun d T) :=
  Seminorm.ofSMulLE (fun f ↦ sSup (Set.range fun x : d → ℝ ↦ ‖iteratedFDeriv ℝ j f.lift x‖))
    (by simp [lift_zero])
    (fun f g ↦ by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [lift_add, iteratedFDeriv_add_apply (f.lift_contDiff.contDiffAt.of_le (mod_cast le_top))
        (g.lift_contDiff.contDiffAt.of_le (mod_cast le_top))]
      exact (norm_add_le _ _).trans (add_le_add
        (le_csSup (bddAbove_range_norm_iteratedFDeriv_lift f j) ⟨x, rfl⟩)
        (le_csSup (bddAbove_range_norm_iteratedFDeriv_lift g j) ⟨x, rfl⟩)))
    (fun c f ↦ by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [lift_smul,
        iteratedFDeriv_const_smul_apply (f.lift_contDiff.contDiffAt.of_le (mod_cast le_top)),
        norm_smul]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_range_norm_iteratedFDeriv_lift f j) ⟨x, rfl⟩) (norm_nonneg c))

/-- Definitional evaluation of `SmoothTorusFun.derivSeminorm`. -/
theorem derivSeminorm_apply (j : ℕ) (f : SmoothTorusFun d T) :
    derivSeminorm j f = sSup (Set.range fun x : d → ℝ ↦ ‖iteratedFDeriv ℝ j f.lift x‖) := by
  rfl

/-- Every iterated derivative of `f.lift` is bounded by `derivSeminorm j f`. -/
theorem norm_iteratedFDeriv_lift_le_derivSeminorm (j : ℕ) (f : SmoothTorusFun d T) (x : d → ℝ) :
    ‖iteratedFDeriv ℝ j f.lift x‖ ≤ derivSeminorm j f :=
  le_csSup (bddAbove_range_norm_iteratedFDeriv_lift f j) ⟨x, rfl⟩

/-- If `M` bounds `‖D^j f.lift(x)‖` for all `x : d → ℝ`, then `derivSeminorm j f ≤ M`. -/
theorem derivSeminorm_le_bound (j : ℕ) (f : SmoothTorusFun d T) {M : ℝ}
    (hM : ∀ x : d → ℝ, ‖iteratedFDeriv ℝ j f.lift x‖ ≤ M) :
    derivSeminorm j f ≤ M :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 hM)

/-- Scaling identity for `derivSeminorm` under `toUnitTorusEquiv`:
`derivSeminorm j (toUnitTorusEquiv f) = T ^ j * derivSeminorm j f`. -/
theorem derivSeminorm_toUnitTorusEquiv (j : ℕ) (f : SmoothTorusFun d T) :
    derivSeminorm j (toUnitTorusEquiv f) = T ^ j * derivSeminorm j f := by
  have hT0 : 0 < T := hT.out
  refine le_antisymm ?_ ?_
  · refine derivSeminorm_le_bound j (toUnitTorusEquiv f) fun x ↦ ?_
    exact (norm_iteratedFDeriv_lift_toUnitTorusEquiv_le f j x).trans
      (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_lift_le_derivSeminorm j f _) (by positivity))
  · have hle : derivSeminorm j f ≤ (T⁻¹) ^ j * derivSeminorm j (toUnitTorusEquiv f) := by
      refine derivSeminorm_le_bound j f fun x ↦ ?_
      exact (norm_iteratedFDeriv_lift_le_toUnitTorusEquiv f j x).trans
        (mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_lift_le_derivSeminorm j (toUnitTorusEquiv f) _) (by positivity))
    calc T ^ j * derivSeminorm j f
        ≤ T ^ j * ((T⁻¹) ^ j * derivSeminorm j (toUnitTorusEquiv f)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (T * T⁻¹) ^ j * derivSeminorm j (toUnitTorusEquiv f) := by
          rw [← mul_assoc, ← mul_pow]
      _ = derivSeminorm j (toUnitTorusEquiv f) := by
          rw [mul_inv_cancel₀ hT0.ne', one_pow, one_mul]

/-- The `C^k` seminorm `(Finset.Iic k).sup derivSeminorm` on `SmoothTorusFun d T`. -/
def seminorm (k : ℕ) : Seminorm ℂ (SmoothTorusFun d T) :=
  (Finset.Iic k).sup derivSeminorm

/-- Definitional unfolding of `SmoothTorusFun.seminorm`. -/
theorem seminorm_def (k : ℕ) :
    (seminorm (d := d) (T := T) k) = (Finset.Iic k).sup derivSeminorm := by
  rfl

/-- Monotonicity of `SmoothTorusFun.seminorm` in the derivative order `k`. -/
theorem seminorm_mono {k m : ℕ} (hkm : k ≤ m) :
    (seminorm (d := d) (T := T) k) ≤ seminorm m :=
  Finset.sup_mono (Finset.Iic_subset_Iic.2 hkm)

/-- Every derivative seminorm of order `j ≤ k` is bounded by `seminorm k`. -/
theorem derivSeminorm_le_seminorm {j k : ℕ} (hjk : j ≤ k) :
    (derivSeminorm (d := d) (T := T) j) ≤ seminorm k :=
  Finset.le_sup (Finset.mem_Iic.2 hjk)

/-- Every iterated derivative of `f.lift` of order `j ≤ k` is bounded by `seminorm k f`. -/
theorem norm_iteratedFDeriv_lift_le_seminorm {j k : ℕ} (hjk : j ≤ k) (f : SmoothTorusFun d T)
    (x : d → ℝ) : ‖iteratedFDeriv ℝ j f.lift x‖ ≤ seminorm k f :=
  (norm_iteratedFDeriv_lift_le_derivSeminorm j f x).trans (derivSeminorm_le_seminorm hjk f)

/-- Every pointwise value `‖f z‖` is bounded by `seminorm k f`. -/
theorem norm_apply_le_seminorm (f : SmoothTorusFun d T) (k : ℕ) (z : d → AddCircle T) :
    ‖f z‖ ≤ seminorm k f := by
  have hq : Function.Surjective (fun x : d → ℝ ↦ fun i : d ↦ (x i : AddCircle T)) := fun w ↦
    ⟨fun i ↦ (w i).out, funext fun i ↦ by simp⟩
  obtain ⟨x, rfl⟩ := hq z
  have h0 := norm_iteratedFDeriv_lift_le_seminorm (Nat.zero_le k) f x
  simpa [norm_iteratedFDeriv_zero, lift_apply] using h0

/-- If `M` bounds `‖D^j f.lift(x)‖` for all `j ≤ k` and `x : d → ℝ`, then `seminorm k f ≤ M`. -/
theorem seminorm_le_bound (k : ℕ) (f : SmoothTorusFun d T) {M : ℝ}
    (hM : ∀ j ≤ k, ∀ x : d → ℝ, ‖iteratedFDeriv ℝ j f.lift x‖ ≤ M) :
    seminorm k f ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le k) 0)
  refine Seminorm.finset_sup_apply_le hM0 fun j hj ↦ ?_
  exact derivSeminorm_le_bound j f (hM j (Finset.mem_Iic.1 hj))

end Seminorms

/-! ### Locally convex, Fréchet, and Baire structures -/

section Topology

variable {d : Type*} [Fintype d] {T : ℝ} [Fact (0 < T)]

/-- The Fréchet locally convex topology on `SmoothTorusFun d T`, generated by the `C^k` seminorms
`SmoothTorusFun.seminorm`. -/
instance instTopologicalSpace : TopologicalSpace (SmoothTorusFun d T) :=
  (SeminormFamily.moduleFilterBasis (SmoothTorusFun.seminorm (d := d) (T := T))).topology'

/-- The topology on `SmoothTorusFun d T` is generated by `SmoothTorusFun.seminorm` over `ℂ`. -/
theorem withSeminorms_seminorm :
    WithSeminorms (SmoothTorusFun.seminorm (d := d) (T := T)) :=
  ⟨rfl⟩

/-- The topology on `SmoothTorusFun d T` is also generated by the `ℝ`-restricted seminorms. -/
theorem withSeminorms_seminorm_real :
    WithSeminorms (fun k ↦ (SmoothTorusFun.seminorm (d := d) (T := T) k).restrictScalars ℝ) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  exact (SeminormFamily.withSeminorms_iff_nhds_eq_iInf
    (SmoothTorusFun.seminorm (d := d) (T := T))).mp withSeminorms_seminorm

/-- The topology on `SmoothTorusFun d T` is equivalently generated by `derivSeminorm` over `ℂ`. -/
theorem withSeminorms_derivSeminorm :
    WithSeminorms (SmoothTorusFun.derivSeminorm (d := d) (T := T)) := by
  refine withSeminorms_seminorm.congr (fun j ↦ ⟨{j}, 1, fun f ↦ ?_⟩)
    (fun k ↦ ⟨Finset.Iic k, 1, fun f ↦ ?_⟩)
  · simpa only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply] using
      derivSeminorm_le_seminorm le_rfl f
  · simp only [Seminorm.comp_apply, LinearMap.id_apply, one_smul]; exact le_rfl

/-- The topology on `SmoothTorusFun d T` is generated by the `ℝ`-restricted `derivSeminorm`s. -/
theorem withSeminorms_derivSeminorm_real :
    WithSeminorms
      (fun j ↦ (SmoothTorusFun.derivSeminorm (d := d) (T := T) j).restrictScalars ℝ) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  exact (SeminormFamily.withSeminorms_iff_nhds_eq_iInf
    (SmoothTorusFun.derivSeminorm (d := d) (T := T))).mp withSeminorms_derivSeminorm

/-- `SmoothTorusFun d T` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SmoothTorusFun d T) :=
  (SeminormFamily.addGroupFilterBasis
    (SmoothTorusFun.seminorm (d := d) (T := T))).isTopologicalAddGroup

/-- Canonical uniform structure on `SmoothTorusFun d T` induced by its `C^k` seminorms. -/
instance instUniformSpace : UniformSpace (SmoothTorusFun d T) :=
  fast_instance% (SeminormFamily.addGroupFilterBasis
    (SmoothTorusFun.seminorm (d := d) (T := T))).uniformSpace

/-- `SmoothTorusFun d T` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (SmoothTorusFun d T) :=
  (SeminormFamily.addGroupFilterBasis
    (SmoothTorusFun.seminorm (d := d) (T := T))).isUniformAddGroup

/-- Continuity of `ℂ`-scalar multiplication on `SmoothTorusFun d T`. -/
instance instContinuousSMul : ContinuousSMul ℂ (SmoothTorusFun d T) :=
  (SeminormFamily.moduleFilterBasis
    (SmoothTorusFun.seminorm (d := d) (T := T))).continuousSMul

/-- Continuity of `ℝ`-scalar multiplication on `SmoothTorusFun d T`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (SmoothTorusFun d T) := by
  rw [withSeminorms_seminorm_real.withSeminorms_eq]
  exact (SeminormFamily.moduleFilterBasis _).continuousSMul

/-- `SmoothTorusFun d T` is a real locally convex topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SmoothTorusFun d T) :=
  withSeminorms_seminorm_real.toLocallyConvexSpace

/-- `SmoothTorusFun d T` is a `T₁` space since point-evaluation bounds separate points. -/
instance instT1Space : T1Space (SmoothTorusFun d T) := by
  refine withSeminorms_seminorm.T1_of_separating fun f hf ↦ ?_
  have hex : ∃ z : d → AddCircle T, f z ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (SmoothTorusFun.ext h)
  obtain ⟨z, hz⟩ := hex
  exact ⟨0, ne_of_gt (lt_of_lt_of_le (norm_pos_iff.mpr hz) (f.norm_apply_le_seminorm 0 z))⟩

/-- `SmoothTorusFun d T` is a Hausdorff (`T₂`) space. -/
instance instT2Space : T2Space (SmoothTorusFun d T) :=
  inferInstance

/-- `SmoothTorusFun d T` is first-countable since its topology is generated by countably many
seminorms. -/
instance instFirstCountableTopology : FirstCountableTopology (SmoothTorusFun d T) :=
  withSeminorms_seminorm.firstCountableTopology

private def derivBCF (j : ℕ) (f : SmoothTorusFun d T) :
    (d → ℝ) →ᵇ ((d → ℝ) [×j]→L[ℝ] ℂ) :=
  BoundedContinuousFunction.mkOfBound
    ⟨iteratedFDeriv ℝ j f.lift, f.lift_contDiff.continuous_iteratedFDeriv (mod_cast le_top)⟩
    (2 * derivSeminorm j f) fun x y ↦ by
      rw [dist_eq_norm]
      have hpt : ∀ z : d → ℝ, ‖iteratedFDeriv ℝ j f.lift z‖ ≤ derivSeminorm j f :=
        norm_iteratedFDeriv_lift_le_derivSeminorm j f
      exact (norm_sub_le _ _).trans (by dsimp only [ContinuousMap.coe_mk]; linarith [hpt x, hpt y])

private def derivPiLM :
    SmoothTorusFun d T →ₗ[ℝ] ∀ j : ℕ, (d → ℝ) →ᵇ ((d → ℝ) [×j]→L[ℝ] ℂ) where
  toFun f j := derivBCF j f
  map_add' f g := funext fun j ↦ by
    ext x v
    have hadd := iteratedFDeriv_add_apply (f.lift_contDiff.contDiffAt.of_le (mod_cast le_top))
      (g.lift_contDiff.contDiffAt.of_le (mod_cast le_top)) (x := x) (i := j)
    change iteratedFDeriv ℝ j (f + g).lift x v = _
    rw [lift_add, hadd, add_apply]
    rfl
  map_smul' c f := funext fun j ↦ by
    ext x v
    have hsmul := iteratedFDeriv_const_smul_apply
      (f.lift_contDiff.contDiffAt.of_le (mod_cast le_top)) (a := c) (x := x) (i := j)
    change iteratedFDeriv ℝ j (c • f).lift x v = _
    rw [lift_smul, hsmul, smul_apply]
    rfl

private theorem isUniformInducing_derivPiLM :
    IsUniformInducing (derivPiLM (d := d) (T := T)) := by
  rw [isUniformInducing_iff_uniformSpace]
  apply UniformSpace.ext
  change Filter.comap (Prod.map derivPiLM derivPiLM) (𝓤 _) = 𝓤 (SmoothTorusFun d T)
  rw [Pi.uniformity, uniformity_eq_comap_nhds_zero,
    (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 withSeminorms_derivSeminorm_real,
    Filter.comap_iInf, Filter.comap_iInf]
  refine iInf_congr fun j ↦ ?_
  have hu_ej : 𝓤 ((d → ℝ) →ᵇ ((d → ℝ) [×j]→L[ℝ] ℂ)) =
      Filter.comap (fun p ↦ dist p.1 p.2) (𝓝 (0 : ℝ)) := by
    refine Metric.uniformity_basis_dist.ext (Metric.nhds_basis_ball.comap _) ?_ ?_
    · intro ε hε
      refine ⟨ε, hε, fun ⟨x, y⟩ hxy ↦ ?_⟩
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg dist_nonneg] using hxy
    · intro ε hε
      refine ⟨ε, hε, fun ⟨x, y⟩ hxy ↦ ?_⟩
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg dist_nonneg] using hxy
  rw [hu_ej]
  simp only [Filter.comap_comap]
  congr 1
  funext ⟨f, g⟩
  change dist (derivBCF j f) (derivBCF j g) = derivSeminorm j (g - f)
  have hsub : derivBCF j (g - f) = derivBCF j g - derivBCF j f :=
    congrFun (map_sub (derivPiLM (d := d) (T := T)) g f) j
  have hpt : ∀ x : d → ℝ, dist (derivBCF j f x) (derivBCF j g x) =
      ‖iteratedFDeriv ℝ j (g - f).lift x‖ := fun x ↦ by
    rw [dist_eq_norm, norm_sub_rev]
    have hpt' := congrArg (fun h : (d → ℝ) →ᵇ ((d → ℝ) [×j]→L[ℝ] ℂ) ↦ h x) hsub
    simpa [derivBCF] using congrArg norm hpt'.symm
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.dist_le (apply_nonneg _ _)]
    intro x
    rw [hpt x]
    exact norm_iteratedFDeriv_lift_le_derivSeminorm j (g - f) x
  · refine derivSeminorm_le_bound j (g - f) fun x ↦ ?_
    rw [← hpt x]
    exact BoundedContinuousFunction.dist_coe_le_dist x

/-- `SmoothTorusFun d T` is complete for the uniform structure induced by its `C^k` seminorms. -/
instance instCompleteSpace : CompleteSpace (SmoothTorusFun d T) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_derivPiLM (d := d) (T := T)
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (j : ℕ) :
      TendstoUniformly (fun f : SmoothTorusFun d T ↦ ⇑(derivBCF j f)) (g j) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg j)
  let h : (d → ℝ) → ℂ := fun x ↦ (g 0 x).curry0
  have hlim (x : d → ℝ) : Tendsto (fun f : SmoothTorusFun d T ↦ f.lift x) l (𝓝 (h x)) := by
    have h0 : Tendsto (fun f : SmoothTorusFun d T ↦ (derivBCF 0 f x).curry0) l (𝓝 (h x)) :=
      ((continuousMultilinearCurryFin0 ℝ (d → ℝ) ℂ).continuous.tendsto _).comp
        ((hunif 0).tendsto_at x)
    refine h0.congr fun f ↦ ?_
    change (iteratedFDeriv ℝ 0 f.lift x) ![] = f.lift x
    simp [iteratedFDeriv_zero_apply]
  have hp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) h fun x j ↦ g j x :=
    .of_tendstoLocallyUniformly (fun f ↦ f.lift_contDiff.ftaylorSeries)
      (fun m _ ↦ (hunif m).tendstoLocallyUniformly) hlim
  have hper (x : d → ℝ) (m : d → ℤ) : h (x + fun i ↦ (m i : ℝ) * T) = h x :=
    tendsto_nhds_unique (hlim (x + fun i ↦ (m i : ℝ) * T))
      ((hlim x).congr fun f ↦ (f.lift_periodic x m).symm)
  let f₀ : SmoothTorusFun d T := ofPeriodic h hp.contDiff hper
  have hf₀ : derivPiLM f₀ = g := funext fun j ↦ by
    ext x : 1
    change iteratedFDeriv ℝ j f₀.lift x = g j x
    rw [lift_ofPeriodic]
    exact (hp.eq_iteratedFDeriv (mod_cast le_top) x).symm
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 (hf₀ ▸ hg)⟩

/-- `SmoothTorusFun d T` is a complex Fréchet space. -/
instance instIsFrechetSpace : IsFrechetSpace ℂ (SmoothTorusFun d T) :=
  IsFrechetSpace.of_withSeminorms withSeminorms_seminorm

/-- `SmoothTorusFun d T` is a real Fréchet space. -/
instance instIsFrechetSpaceReal : IsFrechetSpace ℝ (SmoothTorusFun d T) :=
  IsFrechetSpace.of_withSeminorms withSeminorms_seminorm_real

/-- `SmoothTorusFun d T` is a Baire space (as a completely metrizable Fréchet space). -/
instance instBaireSpace : BaireSpace (SmoothTorusFun d T) :=
  IsFrechetSpace.baireSpace (𝕜 := ℂ)

/-- Continuity criterion for a `ℂ`-linear map from a locally convex space with seminorms `p` into
`SmoothTorusFun d T`: it suffices to bound each iterated derivative norm `‖D^k (L g).lift x‖` by
a nonnegative multiple of a finite supremum of seminorms from `p`. -/
theorem continuous_of_seminorm_bound {ι G : Type*} [AddCommGroup G] [Module ℂ G]
    [TopologicalSpace G] {p : SeminormFamily ℂ G ι} (hp : WithSeminorms p)
    (L : G →ₗ[ℂ] SmoothTorusFun d T)
    (hbound : ∀ k : ℕ, ∃ (s : Finset ι) (C : ℝ), 0 ≤ C ∧
      ∀ (g : G) (x : d → ℝ), ‖iteratedFDeriv ℝ k (L g).lift x‖ ≤ C * (s.sup p) g) :
    Continuous L := by
  refine WithSeminorms.continuous_of_isBounded hp withSeminorms_derivSeminorm L fun k ↦ ?_
  obtain ⟨s, C, hC, hk⟩ := hbound k
  exact ⟨s, ⟨C, hC⟩, fun g ↦ derivSeminorm_le_bound k (L g) (hk g)⟩

end Topology

section ContinuityAndScaling

/-- Continuity criterion for a `ℂ`-linear map between spaces of smooth torus functions. -/
theorem continuous_linearMap_of_seminorm_bound
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] {T₁ T₂ : ℝ} [Fact (0 < T₁)] [Fact (0 < T₂)]
    (L : SmoothTorusFun d₁ T₁ →ₗ[ℂ] SmoothTorusFun d₂ T₂)
    (hbound : ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (f : SmoothTorusFun d₁ T₁) (x : d₂ → ℝ),
        ‖iteratedFDeriv ℝ k (L f).lift x‖ ≤ C * SmoothTorusFun.seminorm m f) :
    Continuous L := by
  refine continuous_of_seminorm_bound withSeminorms_seminorm L fun k ↦ ?_
  obtain ⟨m, C, hC, hk⟩ := hbound k
  refine ⟨{m}, C, hC, fun f x ↦ ?_⟩
  simpa only [Finset.sup_singleton] using hk f x

variable {d : Type*} [Fintype d] {T : ℝ} [hT : Fact (0 < T)]

/-- Topological `ℂ`-linear scaling equivalence `SmoothTorusFun d T ≃L[ℂ] SmoothTorusFun d 1`
induced by `SmoothTorusFun.toUnitTorusEquiv`. -/
def toUnitTorusCLE : SmoothTorusFun d T ≃L[ℂ] SmoothTorusFun d 1 where
  toLinearEquiv := toUnitTorusEquiv.toLinearEquiv
  continuous_toFun := by
    have hT0 : 0 < T := hT.out
    refine continuous_linearMap_of_seminorm_bound
      toUnitTorusEquiv.toLinearEquiv.toLinearMap fun k ↦ ?_
    refine ⟨k, T ^ k, by positivity, fun f x ↦ ?_⟩
    exact (norm_iteratedFDeriv_lift_toUnitTorusEquiv_le f k x).trans
      (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_lift_le_seminorm le_rfl f _) (by positivity))
  continuous_invFun := by
    have hT0 : 0 < T := hT.out
    refine continuous_linearMap_of_seminorm_bound
      toUnitTorusEquiv.symm.toLinearEquiv.toLinearMap fun k ↦ ?_
    refine ⟨k, (T⁻¹) ^ k, by positivity, fun g x ↦ ?_⟩
    have hcomp : ((toUnitTorusEquiv (d := d) (T := T)).symm g).lift =
        g.lift ∘ (T⁻¹ • ContinuousLinearMap.id ℝ (d → ℝ)) := by
      funext y
      simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        lift_toUnitTorusEquiv_symm]
    have hle : ‖iteratedFDeriv ℝ k ((toUnitTorusEquiv (d := d) (T := T)).symm g).lift x‖ ≤
        (T⁻¹) ^ k * ‖iteratedFDeriv ℝ k g.lift (T⁻¹ • x)‖ := by
      rw [hcomp, (T⁻¹ • ContinuousLinearMap.id ℝ (d → ℝ)).iteratedFDeriv_comp_right
        (g.lift_contDiff.of_le (mod_cast le_top)) x le_rfl]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ k) (norm_nonneg _)
      exact (norm_scaleMap_le (d := d) T⁻¹).trans_eq (abs_of_pos (inv_pos.2 hT0))
    exact hle.trans
      (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_lift_le_seminorm le_rfl g _) (by positivity))

@[simp, grind =]
theorem toUnitTorusCLE_apply (f : SmoothTorusFun d T) :
    toUnitTorusCLE f = toUnitTorusEquiv f := by
  rfl

@[simp, grind =]
theorem toUnitTorusCLE_symm_apply (g : SmoothTorusFun d 1) :
    (toUnitTorusCLE (d := d) (T := T)).symm g = toUnitTorusEquiv.symm g := by
  rfl

end ContinuityAndScaling

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

variable {d : Type*} [Fintype d] {T : ℝ}

/-- The constant function `1` on the torus is nonzero. -/
theorem const_one_ne_zero : (const (1 : ℂ) : SmoothTorusFun d T) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : SmoothTorusFun d T ↦ f 0) h
  simp only [const_apply, zero_apply, one_ne_zero] at h0

/-- `SmoothTorusFun d T` is nontrivial for every finite index type `d` and period `T`. -/
instance instNontrivial : Nontrivial (SmoothTorusFun d T) :=
  ⟨const 1, 0, const_one_ne_zero⟩

/-- Concrete positive Fréchet and non-constant Fourier-mode witness on
`SmoothTorusFun (Fin 2) (2 * Real.pi)`: `1 ≠ 0`, `IsFrechetSpace ℂ`, and the first-coordinate
Fourier mode `fourierMode ![1, 0]` is non-constant with strictly positive first-derivative seminorm
and zero second/higher derivative seminorms for constants. -/
theorem exists_nonconst_fourier_two_pi :
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    Nontrivial (SmoothTorusFun (Fin 2) (2 * Real.pi)) ∧
      (const (1 : ℂ) : SmoothTorusFun (Fin 2) (2 * Real.pi)) ≠ 0 ∧
      IsFrechetSpace ℂ (SmoothTorusFun (Fin 2) (2 * Real.pi)) ∧
      ∃ f : SmoothTorusFun (Fin 2) (2 * Real.pi),
        (∀ c : ℂ, f ≠ const c) ∧ 0 < derivSeminorm 1 f ∧
          ∀ c : ℂ, derivSeminorm 1 (const c : SmoothTorusFun (Fin 2) (2 * Real.pi)) = 0 := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let n : Fin 2 → ℤ := ![1, 0]
  let f : SmoothTorusFun (Fin 2) (2 * Real.pi) := fourierMode n
  refine ⟨inferInstance, const_one_ne_zero, inferInstance, f, ?_, ?_, ?_⟩
  · intro c hc
    have h0 : f 0 = c := by
      simpa using congrArg (fun u : SmoothTorusFun (Fin 2) (2 * Real.pi) ↦ u 0) hc
    let z₁ : Fin 2 → AddCircle (2 * Real.pi) := ![(Real.pi : AddCircle (2 * Real.pi)), 0]
    have h1 : f z₁ = c := by
      simpa using congrArg (fun u : SmoothTorusFun (Fin 2) (2 * Real.pi) ↦ u z₁) hc
    have hf0 : f 0 = 1 := by
      simp [f]
    have hfz1 : f z₁ = -1 := by
      simp only [f, z₁, n, fourierMode_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, AddCircle.fourier_eval_zero, mul_one, AddCircle.fourier_coe_apply,
            Int.cast_one]
      have harg : 2 * (π : ℂ) * I * (π : ℂ) / ((2 * Real.pi : ℝ) : ℂ) = π * I := by
        push_cast
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        field_simp [hpi]
      rw [harg, Complex.exp_pi_mul_I]
    have hneq : (1 : ℂ) = -1 := hf0.symm.trans ((h0.trans h1.symm).trans hfz1)
    norm_num at hneq
  · have hlift : f.lift = fun x : Fin 2 → ℝ ↦ cexp (I * (x 0 : ℂ)) := by
      funext x
      simp only [f, n, lift_apply, fourierMode_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, AddCircle.fourier_coe_apply, Int.cast_one, Int.cast_zero, mul_one]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have harg : 2 * (π : ℂ) * I * (x 0 : ℂ) / ((2 * Real.pi : ℝ) : ℂ) = I * (x 0 : ℂ) := by
        push_cast
        field_simp [hpi]
      have hzero : 2 * (π : ℂ) * I * 0 * (x 1 : ℂ) / ((2 * Real.pi : ℝ) : ℂ) = 0 := by
        simp
      rw [harg, hzero, Complex.exp_zero, mul_one]
    let L : (Fin 2 → ℝ) →L[ℝ] ℂ := I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0))
    have hL : ∀ x : Fin 2 → ℝ, HasFDerivAt f.lift (cexp (I * (x 0 : ℂ)) • L) x := fun x ↦ by
      rw [hlift]
      have hlin : HasFDerivAt (fun y : Fin 2 → ℝ ↦ I * (y 0 : ℂ)) L x := by
        refine L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        simp [L, smul_eq_mul]
      exact hlin.cexp
    have hfderiv : fderiv ℝ f.lift 0 = cexp 0 • L := by
      simpa using (hL 0).fderiv
    have hnorm1 : 1 ≤ ‖iteratedFDeriv ℝ 1 f.lift 0‖ := by
      rw [norm_iteratedFDeriv_one, hfderiv, Complex.exp_zero, one_smul]
      have hv : ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by simp [Pi.norm_single]
      have hval : ‖L (Pi.single 0 (1 : ℝ))‖ = 1 := by simp [L]
      calc (1 : ℝ) = ‖L (Pi.single 0 (1 : ℝ))‖ := hval.symm
        _ ≤ ‖L‖ * ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)‖ := L.le_opNorm _
        _ = ‖L‖ := by rw [hv, mul_one]
    exact lt_of_lt_of_le zero_lt_one
      (hnorm1.trans (norm_iteratedFDeriv_lift_le_derivSeminorm 1 f 0))
  · intro c
    refine le_antisymm (derivSeminorm_le_bound 1 (const c) fun x ↦ ?_) (apply_nonneg _ _)
    simp [lift_const]

end Witnesses

end SmoothTorusFun

end PaperLib
