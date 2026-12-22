module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# The Banach Space $C^1_0(\mathbb{R})$ and Density of Test Functions

This module defines the Banach space `C1VanishingMap` ($C^1_0(\mathbb{R})$) of continuously
differentiable functions `ℝ → ℝ` that vanish along `Filter.cocompact ℝ` together with their
derivative, equips it with the complete norm `‖f‖ = ‖f.toC0‖ + ‖f.derivC0‖` via the linear
isometry `C1VanishingMap.toPairLi` into `PiLp 1 (fun _ : Fin 2 ↦ C₀(ℝ, ℝ))`, embeds test
functions `𝓓(⊤, ℝ)` into `C1VanishingMap` with derivative supremum norm `derivNorm`, and proves
norm convergence of explicit mollification--cutoff approximants and density of test functions in
`C1VanishingMap`.

## Main declarations

* `C1VanishingMap`, `toC0`, `derivC0`, `toC0CLM`, `derivC0CLM`, `instNormedAddCommGroup`,
  `instNormedSpace`, `toPairLi`, `instCompleteSpace`, `tendsto_iff_tendstoUniformly`:
  Banach space $C^1_0(\mathbb{R})$, projections to $C_0(\mathbb{R})$, linear isometry into
  `PiLp 1`, completeness, and characterization of convergence.
* `ofTestFunction`, `derivNorm`, `compAffine`, `rescaleAffine`, `derivNorm_comp_affine`,
  `derivNorm_rescale_affine`: test-function inclusion `𝓓(⊤, ℝ) →ₗ[ℝ] C1VanishingMap` and
  derivative supremum norm calculus.
* `exists_mollifier_and_cutoff_testFunctions`, `mollifyCutoff`, `mollifyCutoffCLM`,
  `tendsto_ofTestFunction_mollifyCutoff`, `denseRange_ofTestFunction`, `continuousLinearMap_ext`:
  mollification--cutoff operators, convergence as `T → atTop`, density, and CLM extensionality.
* `bumpTestFunction`, `ofTestFunction_bumpTestFunction_ne_zero`, `instNontrivial`,
  `not_tendsto_const_one_cocompact`, `not_exists_c1VanishingMap_eq_one`,
  `oscillatoryCounterexample_mem_c0_not_deriv_zero_at_infty`: positive and negative witnesses.

## References

* José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, *On the
  Uniqueness of the Norton-Sullivan Quasiconformal extension*, arXiv:2409.19805 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Convolution Distributions Topology ZeroAtInfty

/-- The Banach space $C^1_0(\mathbb{R})$ of continuously differentiable functions `ℝ → ℝ`
vanishing along `Filter.cocompact ℝ` together with their derivative. -/
@[ext]
structure C1VanishingMap : Type where
  /-- The underlying real-valued function. -/
  toFun : ℝ → ℝ
  /-- Continuous differentiability of order `1`. -/
  contDiff' : ContDiff ℝ 1 toFun
  /-- Vanishing of the function along the cocompact filter. -/
  zero_at_infty' : Filter.Tendsto toFun (Filter.cocompact ℝ) (nhds 0)
  /-- Vanishing of the derivative along the cocompact filter. -/
  deriv_zero_at_infty' : Filter.Tendsto (deriv toFun) (Filter.cocompact ℝ) (nhds 0)

namespace C1VanishingMap

section Basic

/-- `FunLike` instance coercing `C1VanishingMap` to `ℝ → ℝ`. -/
instance instFunLike : FunLike C1VanishingMap ℝ ℝ where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨_, _, _, _⟩ := f; obtain ⟨_, _, _, _⟩ := g; congr

/-- Extensionality for `C1VanishingMap` via pointwise equality of coerced functions. -/
@[ext]
theorem ext_apply {f g : C1VanishingMap} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Coercion of a constructed `C1VanishingMap` returns the underlying function. -/
@[simp] theorem coe_mk (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hf0 : Tendsto f (cocompact ℝ) (𝓝 0))
    (hdf0 : Tendsto (deriv f) (cocompact ℝ) (𝓝 0)) :
    ⇑(⟨f, hf, hf0, hdf0⟩ : C1VanishingMap) = f := rfl

/-- Every `f : C1VanishingMap` is `C¹` on `ℝ`. -/
protected theorem contDiff (f : C1VanishingMap) : ContDiff ℝ 1 f := f.contDiff'

/-- Every `f : C1VanishingMap` is continuous on `ℝ`. -/
@[fun_prop]
protected theorem continuous (f : C1VanishingMap) : Continuous f := f.contDiff.continuous

/-- Every `f : C1VanishingMap` is differentiable everywhere on `ℝ`. -/
@[fun_prop] protected theorem differentiable (f : C1VanishingMap) : Differentiable ℝ f :=
  f.contDiff.differentiable one_ne_zero

/-- Every `f : C1VanishingMap` is differentiable at every point `x : ℝ`. -/
protected theorem differentiableAt (f : C1VanishingMap) (x : ℝ) : DifferentiableAt ℝ f x :=
  f.differentiable x

/-- Every `f : C1VanishingMap` has derivative `deriv f x` at `x`. -/
protected theorem hasDerivAt (f : C1VanishingMap) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (f.differentiableAt x).hasDerivAt

/-- The derivative of `f : C1VanishingMap` is continuous on `ℝ`. -/
@[fun_prop] protected theorem continuous_deriv (f : C1VanishingMap) : Continuous (deriv f) :=
  f.contDiff.continuous_deriv_one

/-- Every `f : C1VanishingMap` vanishes along `Filter.cocompact ℝ`. -/
protected theorem zero_at_infty (f : C1VanishingMap) : Tendsto f (cocompact ℝ) (𝓝 0) :=
  f.zero_at_infty'

/-- The derivative of every `f : C1VanishingMap` vanishes along `Filter.cocompact ℝ`. -/
protected theorem deriv_zero_at_infty (f : C1VanishingMap) :
    Tendsto (deriv f) (cocompact ℝ) (𝓝 0) := f.deriv_zero_at_infty'

/-- `ZeroAtInftyContinuousMapClass` instance for `C1VanishingMap`. -/
instance instZeroAtInftyContinuousMapClass : ZeroAtInftyContinuousMapClass C1VanishingMap ℝ ℝ where
  map_continuous f := f.continuous
  zero_at_infty f := f.zero_at_infty

/-- Zero element of `C1VanishingMap`. -/
instance instZero : Zero C1VanishingMap where
  zero :=
    { toFun := fun _ ↦ 0, contDiff' := contDiff_zero_fun, zero_at_infty' := tendsto_const_nhds
      deriv_zero_at_infty' := by
        simpa only [deriv_const'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (cocompact ℝ) (𝓝 0)) }

/-- `Inhabited` instance for `C1VanishingMap`. -/
instance instInhabited : Inhabited C1VanishingMap := ⟨0⟩

/-- Pointwise addition on `C1VanishingMap`. -/
instance instAdd : Add C1VanishingMap where
  add f g :=
    { toFun := fun x ↦ f x + g x, contDiff' := f.contDiff.add g.contDiff
      zero_at_infty' := by simpa only [add_zero] using f.zero_at_infty.add g.zero_at_infty
      deriv_zero_at_infty' := by
        rw [show deriv (fun x ↦ f x + g x) = fun x ↦ deriv f x + deriv g x from
          funext fun x ↦ deriv_add (f.differentiableAt x) (g.differentiableAt x)]
        simpa only [add_zero] using f.deriv_zero_at_infty.add g.deriv_zero_at_infty }

/-- Pointwise negation on `C1VanishingMap`. -/
instance instNeg : Neg C1VanishingMap where
  neg f :=
    { toFun := fun x ↦ -f x, contDiff' := f.contDiff.neg
      zero_at_infty' := by simpa only [neg_zero] using f.zero_at_infty.neg
      deriv_zero_at_infty' := by
        rw [show deriv (fun x ↦ -f x) = fun x ↦ -deriv f x from
          funext fun x ↦ (f.hasDerivAt x).neg.deriv]
        simpa only [neg_zero] using f.deriv_zero_at_infty.neg }

/-- Pointwise subtraction on `C1VanishingMap`. -/
instance instSub : Sub C1VanishingMap where
  sub f g :=
    { toFun := fun x ↦ f x - g x, contDiff' := f.contDiff.sub g.contDiff
      zero_at_infty' := by simpa only [sub_zero] using f.zero_at_infty.sub g.zero_at_infty
      deriv_zero_at_infty' := by
        rw [show deriv (fun x ↦ f x - g x) = fun x ↦ deriv f x - deriv g x from
          funext fun x ↦ deriv_sub (f.differentiableAt x) (g.differentiableAt x)]
        simpa only [sub_zero] using f.deriv_zero_at_infty.sub g.deriv_zero_at_infty }

/-- Pointwise real scalar multiplication on `C1VanishingMap`. -/
instance instSMul : SMul ℝ C1VanishingMap where
  smul c f :=
    { toFun := fun x ↦ c • f x, contDiff' := f.contDiff.const_smul c
      zero_at_infty' := by simpa only [smul_zero] using f.zero_at_infty.const_smul c
      deriv_zero_at_infty' := by
        rw [show deriv (fun x ↦ c • f x) = fun x ↦ c • deriv f x from
          funext fun x ↦ ((f.hasDerivAt x).const_smul c).deriv]
        simpa only [smul_zero] using f.deriv_zero_at_infty.const_smul c }

@[simp] theorem coe_zero : ⇑(0 : C1VanishingMap) = 0 := rfl

@[simp] theorem coe_add (f g : C1VanishingMap) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem coe_neg (f : C1VanishingMap) : ⇑(-f) = -⇑f := rfl

@[simp] theorem coe_sub (f g : C1VanishingMap) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem coe_smul (c : ℝ) (f : C1VanishingMap) : ⇑(c • f) = c • ⇑f := rfl

/-- Additive commutative group structure on `C1VanishingMap`. -/
instance instAddCommGroup : AddCommGroup C1VanishingMap where
  add_assoc f g h := by ext x; exact add_assoc (f x) (g x) (h x)
  zero_add f := by ext x; exact zero_add (f x)
  add_zero f := by ext x; exact add_zero (f x)
  add_comm f g := by ext x; exact add_comm (f x) (g x)
  neg_add_cancel f := by ext x; exact neg_add_cancel (f x)
  sub_eq_add_neg f g := by ext x; exact sub_eq_add_neg (f x) (g x)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `C1VanishingMap`. -/
instance instModule : Module ℝ C1VanishingMap where
  one_smul f := by ext x; exact one_smul ℝ (f x)
  mul_smul a b f := by ext x; exact mul_smul a b (f x)
  smul_zero a := by ext x; exact smul_zero a
  smul_add a f g := by ext x; exact smul_add a (f x) (g x)
  add_smul a b f := by ext x; exact add_smul a b (f x)
  zero_smul f := by ext x; exact zero_smul ℝ (f x)

/-- The underlying function of `f : C1VanishingMap` viewed in `C₀(ℝ, ℝ)`, as an `ℝ`-linear map. -/
def toC0 : C1VanishingMap →ₗ[ℝ] C₀(ℝ, ℝ) where
  toFun f := { toFun := f, continuous_toFun := f.continuous, zero_at_infty' := f.zero_at_infty }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional coercion identity for `toC0`. -/
theorem coe_toC0 (f : C1VanishingMap) : (f.toC0 : ℝ → ℝ) = f := rfl

@[simp, grind =] theorem toC0_apply (f : C1VanishingMap) (x : ℝ) : f.toC0 x = f x := rfl

/-- `C1VanishingMap.toC0` is injective. -/
theorem toC0_injective : Function.Injective toC0 := fun _ _ h ↦ by
  ext x; exact DFunLike.congr_fun h x

/-- The derivative of `f : C1VanishingMap` viewed in `C₀(ℝ, ℝ)`, as an `ℝ`-linear map. -/
def derivC0 : C1VanishingMap →ₗ[ℝ] C₀(ℝ, ℝ) where
  toFun f :=
    { toFun := deriv f, continuous_toFun := f.continuous_deriv,
      zero_at_infty' := f.deriv_zero_at_infty }
  map_add' f g := by ext x; exact deriv_add (f.differentiableAt x) (g.differentiableAt x)
  map_smul' c f := by ext x; exact ((f.hasDerivAt x).const_smul c).deriv

/-- Definitional coercion identity for `derivC0`. -/
theorem coe_derivC0 (f : C1VanishingMap) : (f.derivC0 : ℝ → ℝ) = deriv f := rfl

@[simp, grind =] theorem derivC0_apply (f : C1VanishingMap) (x : ℝ) : f.derivC0 x = deriv f x := rfl

end Basic

section NormedBanach

/-- Normed additive commutative group structure on `C1VanishingMap` with norm
`‖f‖ = ‖f.toC0‖ + ‖f.derivC0‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup C1VanishingMap :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ ‖f.toC0‖ + ‖f.derivC0‖
      map_zero' := by simp
      add_le' := fun f g ↦ by
        simp only [map_add]
        linarith [norm_add_le f.toC0 g.toC0, norm_add_le f.derivC0 g.derivC0]
      neg' := fun f ↦ by simp only [map_neg, norm_neg]
      eq_zero_of_map_eq_zero' := fun f h ↦ by
        have h0 : ‖f.toC0‖ = 0 :=
          le_antisymm (by linarith [norm_nonneg f.derivC0]) (norm_nonneg _)
        exact toC0_injective (by simpa only [map_zero] using norm_eq_zero.mp h0) }

/-- The norm on `C1VanishingMap` equals `‖f.toC0‖ + ‖f.derivC0‖`. -/
theorem norm_eq_add (f : C1VanishingMap) : ‖f‖ = ‖f.toC0‖ + ‖f.derivC0‖ := rfl

/-- Normed real vector space structure on `C1VanishingMap`. -/
instance instNormedSpace : NormedSpace ℝ C1VanishingMap where
  norm_smul_le c f := by simp only [norm_eq_add, map_smul, norm_smul, ← mul_add, le_rfl]

/-- The $C_0$-norm of `f.toC0` is bounded by the `C1VanishingMap` norm of `f`. -/
theorem norm_toC0_le_norm (f : C1VanishingMap) : ‖f.toC0‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- The $C_0$-norm of `f.derivC0` is bounded by the `C1VanishingMap` norm of `f`. -/
theorem norm_derivC0_le_norm (f : C1VanishingMap) : ‖f.derivC0‖ ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- Pointwise bound `|f x| ≤ ‖f‖` for `f : C1VanishingMap`. -/
theorem abs_apply_le_norm (f : C1VanishingMap) (x : ℝ) : |f x| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs, toC0_apply] using
    (ZeroAtInftyContinuousMap.norm_coe_le_norm f.toC0 x).trans f.norm_toC0_le_norm

/-- Pointwise bound `|deriv f x| ≤ ‖f‖` for `f : C1VanishingMap`. -/
theorem abs_deriv_le_norm (f : C1VanishingMap) (x : ℝ) : |deriv f x| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs, derivC0_apply] using
    (ZeroAtInftyContinuousMap.norm_coe_le_norm f.derivC0 x).trans f.norm_derivC0_le_norm

/-- The coordinate inclusion `toC0` as a contractive continuous linear map
`C1VanishingMap →L[ℝ] C₀(ℝ, ℝ)`. -/
def toC0CLM : C1VanishingMap →L[ℝ] C₀(ℝ, ℝ) :=
  LinearMap.mkContinuous toC0 1 fun f ↦ by simpa only [one_mul] using f.norm_toC0_le_norm

@[simp, grind =] theorem toC0CLM_apply (f : C1VanishingMap) : toC0CLM f = f.toC0 := rfl

/-- Operator norm bound `‖toC0CLM‖ ≤ 1`. -/
theorem norm_toC0CLM_le : ‖toC0CLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The derivative map `derivC0` as a contractive continuous linear map
`C1VanishingMap →L[ℝ] C₀(ℝ, ℝ)`. -/
def derivC0CLM : C1VanishingMap →L[ℝ] C₀(ℝ, ℝ) :=
  LinearMap.mkContinuous derivC0 1 fun f ↦ by simpa only [one_mul] using f.norm_derivC0_le_norm

@[simp, grind =] theorem derivC0CLM_apply (f : C1VanishingMap) : derivC0CLM f = f.derivC0 := rfl

/-- Operator norm bound `‖derivC0CLM‖ ≤ 1`. -/
theorem norm_derivC0CLM_le : ‖derivC0CLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Canonical linear isometry `f ↦ (f.toC0, f.derivC0)` from `C1VanishingMap` into
`PiLp 1 (fun _ : Fin 2 ↦ C₀(ℝ, ℝ))`. -/
def toPairLi : C1VanishingMap →ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ C₀(ℝ, ℝ)) where
  toFun f := WithLp.toLp 1 fun i : Fin 2 ↦ match i with | 0 => f.toC0 | 1 => f.derivC0
  map_add' _ _ := by ext i x; fin_cases i <;> simp
  map_smul' _ _ := by ext i x; fin_cases i <;> simp
  norm_map' f := by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [Fin.sum_univ_two, norm_eq_add]

@[simp] theorem toPairLi_apply_zero (f : C1VanishingMap) : toPairLi f 0 = f.toC0 := rfl

@[simp] theorem toPairLi_apply_one (f : C1VanishingMap) : toPairLi f 1 = f.derivC0 := rfl

/-- The image of `C1VanishingMap` under `toPairLi` is closed in
`PiLp 1 (fun _ : Fin 2 ↦ C₀(ℝ, ℝ))`. -/
theorem isClosed_range_toPairLi : IsClosed (Set.range toPairLi) := by
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  choose v hv using hu
  have hlim (i : Fin 2) : Tendsto (fun n ↦ toPairLi (v n) i) atTop (𝓝 (p i)) :=
    ((PiLp.continuous_apply (1 : ENNReal) (fun _ : Fin 2 ↦ C₀(ℝ, ℝ)) i).tendsto p |>.comp
      hp).congr fun n ↦ (congrArg (· i) (hv n)).symm
  have hunif0 : TendstoUniformly (fun n ↦ ((v n : C1VanishingMap) : ℝ → ℝ)) (p 0) atTop := by
    simpa only [toPairLi_apply_zero, coe_toC0] using
      ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp (hlim 0)
  have hunif1 : TendstoUniformly (fun n ↦ deriv (v n)) (p 1) atTop := by
    simpa only [toPairLi_apply_one, coe_derivC0] using
      ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp (hlim 1)
  have hderiv : ∀ x : ℝ, HasDerivAt (p 0 : ℝ → ℝ) (p 1 x) x := fun x ↦
    hasDerivAt_of_tendstoUniformly hunif1
      (Eventually.of_forall fun n y ↦ (v n).hasDerivAt y) (fun y ↦ hunif0.tendsto_at y) x
  have hderiv_eq : deriv (p 0 : ℝ → ℝ) = p 1 := funext fun x ↦ (hderiv x).deriv
  refine ⟨⟨p 0, contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hderiv x).differentiableAt,
    hderiv_eq ▸ (p 1).continuous⟩, zero_at_infty (p 0), hderiv_eq ▸ zero_at_infty (p 1)⟩, ?_⟩
  ext i x; fin_cases i <;> simp [hderiv_eq]

/-- `C1VanishingMap` is a complete normed space (Banach space). -/
instance instCompleteSpace : CompleteSpace C1VanishingMap :=
  (completeSpace_iff_isComplete_range toPairLi.isometry.isUniformInducing).mpr
    isClosed_range_toPairLi.isComplete

/-- Convergence in `C1VanishingMap` along any filter is equivalent to simultaneous uniform
convergence of functions and derivatives on `ℝ`. -/
theorem tendsto_iff_tendstoUniformly {ι : Type*} {u : ι → C1VanishingMap} {f : C1VanishingMap}
    {l : Filter ι} : Tendsto u l (𝓝 f) ↔ TendstoUniformly (fun i ↦ (u i : ℝ → ℝ)) f l ∧
      TendstoUniformly (fun i ↦ deriv (u i)) (deriv f) l := by
  have hpair := toPairLi.isometry.tendsto_nhds_iff (g := u) (a := l) (b := f)
  rw [hpair,
    (PiLp.homeomorph (1 : ENNReal) (fun _ : Fin 2 ↦ C₀(ℝ, ℝ))).isEmbedding.tendsto_nhds_iff,
    tendsto_pi_nhds, Fin.forall_fin_two]
  simp only [Function.comp_def, PiLp.homeomorph, Homeomorph.homeomorph_mk_coe,
    WithLp.equiv_apply, toPairLi_apply_zero, toPairLi_apply_one,
    ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly, coe_toC0, coe_derivC0]

end NormedBanach

section TestFunctionInclusion

/-- Inclusion of smooth compactly supported test functions `𝓓(⊤, ℝ)` into `C1VanishingMap`. -/
def ofTestFunction : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] C1VanishingMap where
  toFun φ :=
    { toFun := φ, contDiff' := φ.contDiff.of_le (by simp),
      zero_at_infty' := φ.hasCompactSupport.is_zero_at_infty,
      deriv_zero_at_infty' := φ.hasCompactSupport.deriv.is_zero_at_infty }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional coercion identity for `ofTestFunction`. -/
theorem coe_ofTestFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : (ofTestFunction φ : ℝ → ℝ) = φ := rfl

@[simp, grind =] theorem ofTestFunction_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    ofTestFunction φ x = φ x := rfl

/-- `ofTestFunction` is injective. -/
theorem ofTestFunction_injective : Function.Injective ofTestFunction := fun _ _ h ↦ by
  ext x; exact DFunLike.congr_fun h x

/-- The $C^0$-supremum norm of the first derivative of a test function `φ : 𝓓(⊤, ℝ)`. -/
def derivNorm (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ := ‖(ofTestFunction φ).derivC0‖

/-- Definitional formula for `derivNorm`. -/
theorem derivNorm_def (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    derivNorm φ = ‖(ofTestFunction φ).derivC0‖ := rfl

/-- `derivNorm φ` is always nonnegative. -/
theorem derivNorm_nonneg (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : 0 ≤ derivNorm φ := norm_nonneg _

/-- Pointwise derivative bound `|deriv φ x| ≤ derivNorm φ`. -/
theorem abs_deriv_le_derivNorm (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) : |deriv φ x| ≤ derivNorm φ := by
  simpa only [derivNorm, Real.norm_eq_abs, derivC0_apply, coe_ofTestFunction] using
    ZeroAtInftyContinuousMap.norm_coe_le_norm (ofTestFunction φ).derivC0 x

/-- `derivNorm φ ≤ C` iff `|deriv φ x| ≤ C` for all `x` (when `0 ≤ C`). -/
theorem derivNorm_le_iff {φ : 𝓓((⊤ : Opens ℝ), ℝ)} {C : ℝ} (hC : 0 ≤ C) :
    derivNorm φ ≤ C ↔ ∀ x, |deriv φ x| ≤ C := by
  simpa only [derivNorm, Real.norm_eq_abs, derivC0_apply, coe_ofTestFunction] using
    (ZeroAtInftyContinuousMap.norm_le (f := (ofTestFunction φ).derivC0) hC)

/-- For `0 < ε`, `derivNorm φ < ε` iff `|deriv φ x| < ε` for all `x`. -/
theorem derivNorm_lt_iff_forall_abs_deriv_lt {φ : 𝓓((⊤ : Opens ℝ), ℝ)} {ε : ℝ} (hε : 0 < ε) :
    derivNorm φ < ε ↔ ∀ x, |deriv φ x| < ε := by
  refine ⟨fun h x ↦ (abs_deriv_le_derivNorm φ x).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨K, hK_cpt, hK_mem⟩ := mem_cocompact.mp
    ((ofTestFunction φ).deriv_zero_at_infty.eventually (closedBall_mem_nhds 0 (half_pos hε)))
  have hK_out : ∀ x ∉ K, |deriv φ x| ≤ ε / 2 := fun x hx ↦ by
    simpa [mem_closedBall, Real.dist_eq, coe_ofTestFunction] using hK_mem hx
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ((derivNorm_le_iff (half_pos hε).le).mpr fun x ↦ hK_out x (notMem_empty x)).trans_lt
      (half_lt_self hε)
  · have hcont : Continuous fun x ↦ |deriv φ x| := by
      simpa only [coe_ofTestFunction] using (ofTestFunction φ).continuous_deriv.abs
    obtain ⟨x₀, -, hx₀⟩ := hK_cpt.exists_isMaxOn hK_ne hcont.continuousOn
    refine ((derivNorm_le_iff (le_trans (half_pos hε).le (le_max_right _ _))).mpr fun x ↦ ?_)
      |>.trans_lt (max_lt (h x₀) (half_lt_self hε))
    by_cases hx : x ∈ K
    · exact (hx₀ hx).trans (le_max_left _ _)
    · exact (hK_out x hx).trans (le_max_right _ _)

/-- Homogeneity of `derivNorm` under real scalar multiplication. -/
theorem derivNorm_smul (c : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    derivNorm (c • φ) = |c| * derivNorm φ := by
  simp only [derivNorm, map_smul, norm_smul, Real.norm_eq_abs]

/-- Subadditivity of `derivNorm`. -/
theorem derivNorm_add_le (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    derivNorm (φ + ψ) ≤ derivNorm φ + derivNorm ψ := by
  simp only [derivNorm, map_add]; exact norm_add_le _ _

/-- Affine change of variables `t ↦ φ (a * t + b)` on `𝓓(⊤, ℝ)` (`0` when `a = 0`). -/
def compAffine (a b : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  if ha : a ≠ 0 then
    { toFun := fun t ↦ φ (a * t + b)
      contDiff' := φ.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
      hasCompactSupport' := by
        have hc : (fun t ↦ φ (a * t + b)) =
            (φ : ℝ → ℝ) ∘ ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)) := rfl
        rw [hc]; exact φ.hasCompactSupport.comp_homeomorph _
      tsupport_subset' := by simp }
  else 0

@[simp] theorem compAffine_zero_left (b : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    compAffine 0 b φ = 0 := by simp [compAffine]

theorem compAffine_apply {a : ℝ} (ha : a ≠ 0) (b : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    compAffine a b φ t = φ (a * t + b) := by simp [compAffine, ha]

theorem deriv_compAffine {a : ℝ} (ha : a ≠ 0) (b : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    deriv (compAffine a b φ) t = a * deriv φ (a * t + b) := by
  have hinner : HasDerivAt (fun s ↦ a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have houter : HasDerivAt (φ : ℝ → ℝ) (deriv φ (a * t + b)) (a * t + b) :=
    ((φ.contDiff.differentiable (by simp)) _).hasDerivAt
  have hc : HasDerivAt (fun s ↦ φ (a * s + b)) (deriv φ (a * t + b) * a) t := by
    simpa only [Function.comp_def] using houter.comp t hinner
  rw [funext (compAffine_apply ha b φ), hc.deriv, mul_comm]

/-- Scaling behavior of `derivNorm` under affine reparametrization. -/
theorem derivNorm_comp_affine (a b : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    derivNorm (compAffine a b φ) = |a| * derivNorm φ := by
  by_cases ha : a = 0
  · subst ha; simp [derivNorm]
  · refine le_antisymm ?_ ?_
    · refine (derivNorm_le_iff (mul_nonneg (abs_nonneg a) (derivNorm_nonneg φ))).mpr fun t ↦ ?_
      rw [deriv_compAffine ha b φ t, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_deriv_le_derivNorm φ _) (abs_nonneg a)
    · have ha_pos : 0 < |a| := abs_pos.mpr ha
      refine (le_div_iff₀' ha_pos).mp ((derivNorm_le_iff
        (div_nonneg (derivNorm_nonneg _) ha_pos.le)).mpr fun s ↦ (le_div_iff₀' ha_pos).mpr ?_)
      have hs : a * (a⁻¹ * (s - b)) + b = s := by field_simp; ring
      have hd := deriv_compAffine ha b φ (a⁻¹ * (s - b))
      rw [hs] at hd; rw [← abs_mul, ← hd]; exact abs_deriv_le_derivNorm (compAffine a b φ) _

/-- Affine rescaling `t ↦ y⁻¹ * φ (x + y * t)` as a test function in `𝓓(⊤, ℝ)` (`0` at `0`). -/
def rescaleAffine (x y : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  y⁻¹ • compAffine y x φ

theorem rescaleAffine_apply (x y : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    rescaleAffine x y φ t = y⁻¹ * φ (x + y * t) := by
  by_cases hy : y = 0
  · subst hy; simp [rescaleAffine]
  · simp [rescaleAffine, compAffine_apply hy, add_comm]

theorem deriv_rescaleAffine {y : ℝ} (hy : y ≠ 0) (x : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    deriv (rescaleAffine x y φ) t = deriv φ (x + y * t) := by
  have hd : DifferentiableAt ℝ (compAffine y x φ : ℝ → ℝ) t :=
    ((compAffine y x φ).contDiff.differentiable (by simp)) t
  change deriv (y⁻¹ • (compAffine y x φ : ℝ → ℝ)) t = deriv φ (x + y * t)
  rw [deriv_const_smul y⁻¹ hd, deriv_compAffine hy x φ t, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hy, one_mul, add_comm]

/-- Rescaling `t ↦ y⁻¹ * φ (x + y * t)` for `y ≠ 0` preserves `derivNorm`. -/
theorem derivNorm_rescale_affine {y : ℝ} (hy : y ≠ 0) (x : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    derivNorm (rescaleAffine x y φ) = derivNorm φ := by
  rw [rescaleAffine, derivNorm_smul, derivNorm_comp_affine, ← mul_assoc, ← abs_mul,
    inv_mul_cancel₀ hy, abs_one, one_mul]

end TestFunctionInclusion

end C1VanishingMap

end

end

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Convolution Distributions Topology ZeroAtInfty

namespace C1VanishingMap

section MollifyCutoff

/-- Existence of a nonnegative unit-integral mollifier `η ∈ 𝓓(⊤, ℝ)` and a smooth cutoff
`χ ∈ 𝓓(⊤, ℝ)` equal to `1` on `[-1/4, 1/4]`, both supported in `[-1, 1]`. -/
theorem exists_mollifier_and_cutoff_testFunctions :
    ∃ (η χ : 𝓓((⊤ : Opens ℝ), ℝ)),
      (∀ t, 0 ≤ η t) ∧ (∫ t, η t = 1) ∧ tsupport η ⊆ Icc (-1) 1 ∧
      (∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), χ t = 1) ∧ tsupport χ ⊆ Icc (-1) 1 := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  refine ⟨⟨b₁.normed volume, b₁.contDiff_normed, b₁.hasCompactSupport_normed, by simp⟩,
    ⟨b₂, b₂.contDiff, b₂.hasCompactSupport, by simp⟩,
    b₁.nonneg_normed, b₁.integral_normed, ?_, fun t ht ↦ ?_, ?_⟩
  · change tsupport (b₁.normed volume) ⊆ Icc (-1) 1
    rw [b₁.tsupport_normed_eq, Real.closedBall_eq_Icc]; simp [b₁]
  · refine b₂.one_of_mem_closedBall ?_
    rw [Real.closedBall_eq_Icc]; dsimp [b₂]; constructor <;> linarith [ht.1, ht.2]
  · change tsupport (b₂ : ℝ → ℝ) ⊆ Icc (-1) 1
    rw [b₂.tsupport_eq, Real.closedBall_eq_Icc]; simp [b₂]

private def rescaledKernel (η : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) : ℝ → ℝ := fun y ↦ T * η (T * y)

private lemma rescaledKernel_eq (η : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) :
    rescaledKernel η T = fun y ↦ T * η (T * y) := rfl

private lemma contDiff_rescaledKernel (η : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) :
    ContDiff ℝ ∞ (rescaledKernel η T) :=
  contDiff_const.mul (η.contDiff.comp (contDiff_const.mul contDiff_id))

private lemma hasCompactSupport_rescaledKernel (η : 𝓓((⊤ : Opens ℝ), ℝ)) {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (rescaledKernel η T) := by
  have hcomp : (fun y ↦ η (T * y)) = (η : ℝ → ℝ) ∘ Homeomorph.mulLeft₀ T hT.ne' := rfl
  have hc : HasCompactSupport (fun y ↦ η (T * y)) := by
    rw [hcomp]; exact η.hasCompactSupport.comp_homeomorph _
  exact hc.comp_left (mul_zero T)

private lemma tsupport_rescaledKernel_subset {η : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hη_supp : tsupport η ⊆ Icc (-1) 1) {T : ℝ} (hT : 0 < T) :
    tsupport (rescaledKernel η T) ⊆ Icc (-T⁻¹) T⁻¹ := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_Icc
  by_contra hy_not; apply hy
  have hTy : T * y ∉ Icc (-1 : ℝ) 1 := fun hmem ↦ hy_not <| by
    rw [mem_Icc] at hmem ⊢
    have hTT : T * T⁻¹ = 1 := mul_inv_cancel₀ hT.ne'
    constructor <;> [nlinarith [hmem.1, hTT]; nlinarith [hmem.2, hTT]]
  simp [rescaledKernel, image_eq_zero_of_notMem_tsupport fun hm ↦ hTy (hη_supp hm)]

private lemma integral_rescaledKernel {η : 𝓓((⊤ : Opens ℝ), ℝ)} (hη : ∫ t, η t = 1)
    {T : ℝ} (hT : 0 < T) : ∫ y, rescaledKernel η T y = 1 := by
  change ∫ y, T * η (T * y) = 1
  rw [integral_const_mul, Measure.integral_comp_mul_left (η : ℝ → ℝ) T, smul_eq_mul,
    _root_.abs_inv, abs_of_pos hT, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul, hη]

/-- Smooth compactly supported mollification--cutoff operator `M_{η, χ, T}` sending
`φ : C1VanishingMap` to `((φ ⋆ η_T) * χ(· / T))` for `T > 0` (where `η_T(y) = T * η (T * y)`)
and to `0` for `T ≤ 0`. -/
def mollifyCutoff (η χ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) (φ : C1VanishingMap) :
    𝓓((⊤ : Opens ℝ), ℝ) :=
  if hT : 0 < T then
    { toFun := fun x ↦ ((φ : ℝ → ℝ) ⋆ rescaledKernel η T) x * χ (x / T)
      contDiff' :=
        ((hasCompactSupport_rescaledKernel η hT).contDiff_convolution_right
          (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous.locallyIntegrable
          (contDiff_rescaledKernel η T)).mul (χ.contDiff.comp (contDiff_id.div_const T))
      hasCompactSupport' := by
        have hcomp : (fun x : ℝ ↦ χ (x / T)) =
            (χ : ℝ → ℝ) ∘ Homeomorph.mulRight₀ T⁻¹ (inv_ne_zero hT.ne') := by
          ext x; simp [div_eq_mul_inv]
        have hcut : HasCompactSupport (fun x : ℝ ↦ χ (x / T)) := by
          rw [hcomp]; exact χ.hasCompactSupport.comp_homeomorph _
        exact hcut.mul_left
      tsupport_subset' := by simp }
  else 0

theorem mollifyCutoff_apply {η χ : 𝓓((⊤ : Opens ℝ), ℝ)} {T : ℝ} (hT : 0 < T)
    (φ : C1VanishingMap) (x : ℝ) :
    mollifyCutoff η χ T φ x = ((φ : ℝ → ℝ) ⋆ fun y ↦ T * η (T * y)) x * χ (x / T) := by
  simp [mollifyCutoff, hT, rescaledKernel_eq]

theorem mollifyCutoff_zero_of_nonpos (η χ : 𝓓((⊤ : Opens ℝ), ℝ)) {T : ℝ} (hT : T ≤ 0)
    (φ : C1VanishingMap) : mollifyCutoff η χ T φ = 0 := by simp [mollifyCutoff, not_lt.mpr hT]

@[simp] theorem mollifyCutoff_zero (η χ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) :
    mollifyCutoff η χ T 0 = 0 := by
  by_cases hT : 0 < T
  · ext x; simp [mollifyCutoff_apply hT]
  · exact mollifyCutoff_zero_of_nonpos η χ (not_lt.mp hT) 0

theorem mollifyCutoff_add (η χ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) (φ ψ : C1VanishingMap) :
    mollifyCutoff η χ T (φ + ψ) = mollifyCutoff η χ T φ + mollifyCutoff η χ T ψ := by
  by_cases hT : 0 < T
  · ext x
    have hc (f : C1VanishingMap) := (hasCompactSupport_rescaledKernel η hT).convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (f.continuous.locallyIntegrable (μ := volume))
      (contDiff_rescaledKernel η T).continuous x
    simp only [mollifyCutoff_apply hT, coe_add, FunLike.coe_add, Pi.add_apply]
    change (((⇑φ + ⇑ψ) ⋆ rescaledKernel η T) x) * χ (x / T) = _
    rw [(hc φ).add_distrib (hc ψ), rescaledKernel_eq]; ring
  · simp [mollifyCutoff_zero_of_nonpos η χ (not_lt.mp hT)]

theorem mollifyCutoff_smul (η χ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) (c : ℝ) (φ : C1VanishingMap) :
    mollifyCutoff η χ T (c • φ) = c • mollifyCutoff η χ T φ := by
  by_cases hT : 0 < T
  · ext x
    simp only [mollifyCutoff_apply hT, FunLike.coe_smul, smul_eq_mul, Pi.smul_apply]
    change ((c • (φ : ℝ → ℝ)) ⋆ rescaledKernel η T) x * χ (x / T) = _
    rw [smul_convolution, Pi.smul_apply, smul_eq_mul, mul_assoc, rescaledKernel_eq]
  · simp [mollifyCutoff_zero_of_nonpos η χ (not_lt.mp hT)]

/-- Support localization: when `tsupport χ ⊆ [-1, 1]` and `0 < T`,
`tsupport (mollifyCutoff η χ T φ) ⊆ [-T, T]`. -/
theorem tsupport_mollifyCutoff_subset {η χ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ_supp : tsupport χ ⊆ Icc (-1) 1) {T : ℝ} (hT : 0 < T) (φ : C1VanishingMap) :
    tsupport (mollifyCutoff η χ T φ) ⊆ Icc (-T) T := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra hx_not; apply hx
  have hxT : x / T ∉ Icc (-1 : ℝ) 1 := fun hmem ↦ hx_not <| by
    rw [mem_Icc] at hmem ⊢
    exact ⟨by linarith [(le_div_iff₀ hT).mp hmem.1], by linarith [(div_le_iff₀ hT).mp hmem.2]⟩
  simp [mollifyCutoff_apply hT, image_eq_zero_of_notMem_tsupport fun hm ↦ hxT (hχ_supp hm)]

private lemma hasDerivAt_comp_div (χ : 𝓓((⊤ : Opens ℝ), ℝ)) (T x : ℝ) :
    HasDerivAt (fun s ↦ χ (s / T)) (T⁻¹ * deriv χ (x / T)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / T) T⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const T⁻¹
  have h2 : HasDerivAt (fun s ↦ χ (s / T)) (deriv χ (x / T) * T⁻¹) x := by
    simpa only [Function.comp_def] using
      (((χ.contDiff.differentiable (by simp)) _).hasDerivAt).comp x h1
  simpa [mul_comm] using h2

private lemma abs_convolution_le_of_abs_le {f k : ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hk : Continuous k) (hk_supp : HasCompactSupport k) (x : ℝ)
    (hbound : ∀ t ∈ tsupport k, |f (x - t)| ≤ C) : |(f ⋆ k) x| ≤ C * ∫ t, |k t| := by
  have hconv := hk_supp.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (hf.locallyIntegrable (μ := volume)) hk x
  have hswap : (f ⋆ k) x = ∫ t, k t * f (x - t) := by
    rw [convolution_eq_swap]; simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
  have hint1 : Integrable (fun t ↦ k t * f (x - t)) volume := by
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm] using hconv.integrable_swap
  rw [hswap]
  calc |∫ t, k t * f (x - t)|
      ≤ ∫ t, |k t * f (x - t)| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fun t ↦ k t * f (x - t)
    _ ≤ ∫ t, |k t| * C := integral_mono hint1.norm
        ((hk.integrable_of_hasCompactSupport hk_supp).norm.mul_const C) fun t ↦ by
        by_cases ht : t ∈ tsupport k
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound t ht) (abs_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport ht]
    _ = C * ∫ t, |k t| := by rw [integral_mul_const, mul_comm]

private def mollifyCutoffBound (η χ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) : ℝ :=
  if 0 < T then
    let k := rescaledKernel η T
    (∫ t, |k t|) * ‖(ofTestFunction χ).toC0‖ +
      ((∫ t, |deriv k t|) * ‖(ofTestFunction χ).toC0‖ + (∫ t, |k t|) * (T⁻¹ * derivNorm χ))
  else 0

private lemma mollifyCutoff_norm_le (η χ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) (φ : C1VanishingMap) :
    ‖ofTestFunction (mollifyCutoff η χ T φ)‖ ≤ mollifyCutoffBound η χ T * ‖φ‖ := by
  by_cases hT : 0 < T
  · simp only [mollifyCutoffBound, hT, ↓reduceIte]
    set k := rescaledKernel η T; set Cχ := ‖(ofTestFunction χ).toC0‖; set Dχ := derivNorm χ
    set A₀ := ∫ t, |k t|; set A₁ := ∫ t, |deriv k t|
    have hk_cont : Continuous k := (contDiff_rescaledKernel η T).continuous
    have hk_c1 : ContDiff ℝ 1 k := (contDiff_rescaledKernel η T).of_le (by simp)
    have hk_supp : HasCompactSupport k := hasCompactSupport_rescaledKernel η hT
    have hA₀ : 0 ≤ A₀ := integral_nonneg fun _ ↦ abs_nonneg _
    have hA₁ : 0 ≤ A₁ := integral_nonneg fun _ ↦ abs_nonneg _
    have hχ_bound : ∀ t, |χ t| ≤ Cχ := fun t ↦ by
      simpa only [Real.norm_eq_abs, toC0_apply, coe_ofTestFunction] using
        ZeroAtInftyContinuousMap.norm_coe_le_norm (ofTestFunction χ).toC0 t
    set u := ofTestFunction (mollifyCutoff η χ T φ)
    have hu_eq : (u : ℝ → ℝ) = ((φ : ℝ → ℝ) ⋆ k) * fun s ↦ χ (s / T) :=
      funext fun x ↦ mollifyCutoff_apply hT φ x
    have hC0 : ‖u.toC0‖ ≤ (A₀ * Cχ) * ‖φ‖ := (ZeroAtInftyContinuousMap.norm_le
      (mul_nonneg (mul_nonneg hA₀ (norm_nonneg _)) (norm_nonneg _))).mpr fun x ↦ by
        rw [Real.norm_eq_abs, toC0_apply, congrFun hu_eq x, Pi.mul_apply, abs_mul]
        have h1 := abs_convolution_le_of_abs_le φ.continuous hk_cont hk_supp x
          fun _ _ ↦ φ.abs_apply_le_norm _
        calc |((φ : ℝ → ℝ) ⋆ k) x| * |χ (x / T)| ≤ (‖φ‖ * A₀) * Cχ :=
              mul_le_mul h1 (hχ_bound _) (abs_nonneg _) (by positivity)
          _ = (A₀ * Cχ) * ‖φ‖ := by ring
    have hC1 : ‖u.derivC0‖ ≤ (A₁ * Cχ + A₀ * (T⁻¹ * Dχ)) * ‖φ‖ :=
      (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (add_nonneg (mul_nonneg hA₁ (norm_nonneg _))
        (mul_nonneg hA₀ (mul_nonneg (inv_nonneg.mpr hT.le) (derivNorm_nonneg _))))
        (norm_nonneg _))).mpr fun x ↦ by
        have hprod := (hk_supp.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
          (φ.continuous.locallyIntegrable (μ := volume)) hk_c1 x).mul
          (hasDerivAt_comp_div χ T x)
        rw [Real.norm_eq_abs, derivC0_apply, hu_eq, hprod.deriv]
        have h1 := abs_convolution_le_of_abs_le φ.continuous hk_cont hk_supp x
          fun _ _ ↦ φ.abs_apply_le_norm _
        have h2 := abs_convolution_le_of_abs_le φ.continuous hk_c1.continuous_deriv_one
          hk_supp.deriv x fun _ _ ↦ φ.abs_apply_le_norm _
        calc |((φ : ℝ → ℝ) ⋆ deriv k) x * χ (x / T) +
              ((φ : ℝ → ℝ) ⋆ k) x * (T⁻¹ * deriv χ (x / T))|
            ≤ |((φ : ℝ → ℝ) ⋆ deriv k) x| * |χ (x / T)| +
                |((φ : ℝ → ℝ) ⋆ k) x| * |T⁻¹ * deriv χ (x / T)| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ (‖φ‖ * A₁) * Cχ + (‖φ‖ * A₀) * (T⁻¹ * Dχ) := by
              gcongr
              · exact hχ_bound _
              · rw [abs_mul, abs_of_pos (inv_pos.mpr hT)]
                exact mul_le_mul_of_nonneg_left (abs_deriv_le_derivNorm χ _) (inv_nonneg.mpr hT.le)
          _ = (A₁ * Cχ + A₀ * (T⁻¹ * Dχ)) * ‖φ‖ := by ring
    calc ‖u‖ = ‖u.toC0‖ + ‖u.derivC0‖ := norm_eq_add u
      _ ≤ (A₀ * Cχ) * ‖φ‖ + (A₁ * Cχ + A₀ * (T⁻¹ * Dχ)) * ‖φ‖ := add_le_add hC0 hC1
      _ = (A₀ * Cχ + (A₁ * Cχ + A₀ * (T⁻¹ * Dχ))) * ‖φ‖ := by ring
  · simp [mollifyCutoff_zero_of_nonpos η χ (not_lt.mp hT), mollifyCutoffBound, hT]

/-- For fixed `η, χ : 𝓓(⊤, ℝ)` and `T : ℝ`, `ofTestFunction ∘ mollifyCutoff η χ T` as a
continuous linear map `C1VanishingMap →L[ℝ] C1VanishingMap`. -/
def mollifyCutoffCLM (η χ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) :
    C1VanishingMap →L[ℝ] C1VanishingMap :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ofTestFunction (mollifyCutoff η χ T φ)
      map_add' := fun φ ψ ↦ by simp [mollifyCutoff_add]
      map_smul' := fun c φ ↦ by simp [mollifyCutoff_smul] }
    (mollifyCutoffBound η χ T) (mollifyCutoff_norm_le η χ T)

@[simp, grind =]
theorem mollifyCutoffCLM_apply (η χ : 𝓓((⊤ : Opens ℝ), ℝ)) (T : ℝ) (φ : C1VanishingMap) :
    mollifyCutoffCLM η χ T φ = ofTestFunction (mollifyCutoff η χ T φ) := by
  rw [mollifyCutoffCLM]; rfl

private lemma hasDerivAt_convolution_c1 (φ : C1VanishingMap) {k : ℝ → ℝ} (hk : Continuous k)
    (hk_supp : HasCompactSupport k) (x₀ : ℝ) :
    HasDerivAt ((φ : ℝ → ℝ) ⋆ k) ((deriv φ ⋆ k) x₀) x₀ := by
  have hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ k t * φ (x - t)) volume := fun x ↦
    (hk.mul (φ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hint0 : Integrable (fun t ↦ k t * φ (x₀ - t)) volume := (hk.mul (φ.continuous.comp
    (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hk_supp.mul_right
  have hmeas' : AEStronglyMeasurable (fun t ↦ k t * deriv φ (x₀ - t)) volume :=
    (hk.mul (φ.continuous_deriv.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume, ∀ x ∈ (univ : Set ℝ), ‖k t * deriv φ (x - t)‖ ≤ |k t| * ‖φ‖ :=
    Eventually.of_forall fun t x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (φ.abs_deriv_le_norm _) (abs_nonneg _)
  have hdiff : ∀ᵐ t ∂volume, ∀ x ∈ (univ : Set ℝ),
      HasDerivAt (fun x ↦ k t * φ (x - t)) (k t * deriv φ (x - t)) x :=
    Eventually.of_forall fun t x _ ↦ by
      have hi : HasDerivAt (fun x ↦ x - t) 1 x := (hasDerivAt_id x).sub_const t
      have hc : HasDerivAt (fun x ↦ φ (x - t)) (deriv φ (x - t)) x := by
        simpa only [Function.comp_def, mul_one] using (φ.hasDerivAt (x - t)).comp x hi
      exact hc.const_mul (k t)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall hmeas) hint0 hmeas' hbound
    ((hk.integrable_of_hasCompactSupport hk_supp).norm.mul_const _) hdiff).2
  have hflip (f : ℝ → ℝ) : (f ⋆ k) = fun x ↦ ∫ t, k t * f (x - t) := by
    ext x; rw [convolution_eq_swap]; simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
  rw [hflip φ, hflip (deriv φ)]; exact hres

private lemma abs_convolution_sub_le_of_unif {f k : ℝ → ℝ} {T δ ε : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hf : Continuous f) (hk_nonneg : ∀ t, 0 ≤ k t)
    (hk_int : ∫ t, k t = 1) (hk_supp : tsupport k ⊆ Icc (-T⁻¹) T⁻¹) (h2T : 2 / δ ≤ T)
    (hosc : ∀ ⦃a b : ℝ⦄, dist a b < δ → dist (f a) (f b) < ε) (x : ℝ) :
    |(f ⋆ k) x - f x| ≤ ε := by
  have hsub : Function.support k ⊆ ball (0 : ℝ) (2 * T⁻¹) := fun t ht ↦ by
    have hmem := hk_supp (subset_tsupport k ht)
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; rw [mem_Icc] at hmem
    have hinv : 0 < T⁻¹ := inv_pos.mpr hT
    constructor <;> linarith [hmem.1, hmem.2]
  have hflip : (f ⋆ k) x = (k ⋆ f) x := by
    rw [convolution_eq_swap]
    simp [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
  have h2T_le : 2 * T⁻¹ ≤ δ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hT]; nlinarith [(div_le_iff₀ hδ).mp h2T]
  rw [hflip]
  refine (MeasureTheory.dist_convolution_le hε hsub hk_nonneg hk_int hf.aestronglyMeasurable
    fun y hy ↦ ?_).trans_eq' (Real.dist_eq _ _)
  rw [mem_ball, Real.dist_eq, abs_sub_comm] at hy
  exact (hosc (by rw [Real.dist_eq, abs_sub_comm]; exact hy.trans_le h2T_le)).le

/-- Convergence of the mollification--cutoff approximation in `C1VanishingMap` as `T → atTop`. -/
theorem tendsto_ofTestFunction_mollifyCutoff {η χ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hη_nonneg : ∀ t, 0 ≤ η t) (hη_int : ∫ t, η t = 1) (hη_supp : tsupport η ⊆ Icc (-1) 1)
    (hχ_one : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), χ t = 1) (φ : C1VanishingMap) :
    Tendsto (fun T ↦ ofTestFunction (mollifyCutoff η χ T φ)) atTop (𝓝 φ) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set Cχ := ‖(ofTestFunction χ).toC0‖; set Dχ := derivNorm χ; set α := ε / (4 * (Cχ + Dχ + 1))
  have hdenom_pos : 0 < Cχ + Dχ + 1 := by
    linarith [norm_nonneg (ofTestFunction χ).toC0, derivNorm_nonneg χ]
  have hα_pos : 0 < α := div_pos hε (by positivity)
  have huc0 : UniformContinuous (φ : ℝ → ℝ) := by
    simpa only [funext (toC0_apply φ)] using ZeroAtInftyContinuousMap.uniformContinuous φ.toC0
  have huc1 : UniformContinuous (deriv φ) := by
    simpa only [funext (derivC0_apply φ)] using ZeroAtInftyContinuousMap.uniformContinuous φ.derivC0
  obtain ⟨δ₀, hδ₀, hosc₀⟩ := Metric.uniformContinuous_iff.mp huc0 (ε / 4) (by positivity)
  obtain ⟨δ₁, hδ₁, hosc₁⟩ := Metric.uniformContinuous_iff.mp huc1 (ε / 4) (by positivity)
  obtain ⟨K, hK_cpt, hK_mem⟩ := mem_cocompact.mp
    ((by simpa only [Real.dist_eq, sub_zero] using
        φ.zero_at_infty.eventually (ball_mem_nhds 0 hα_pos) : ∀ᶠ z in cocompact ℝ, |φ z| < α).and
      (by simpa only [Real.dist_eq, sub_zero] using
        φ.deriv_zero_at_infty.eventually (ball_mem_nhds 0 hα_pos)))
  obtain ⟨R, hR_sub⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℝ)
  set R₁ := max R 0 + 1
  have hfar : ∀ z : ℝ, R₁ ≤ |z| → |φ z| ≤ α ∧ |deriv φ z| ≤ α := fun z hz ↦ by
    by_cases hzK : z ∈ K
    · exfalso; have h1 : |z| ≤ R := by simpa [Real.norm_eq_abs] using hR_sub hzK
      have : R < R₁ := by dsimp only [R₁]; linarith [le_max_left R 0]
      linarith
    · exact ⟨(hK_mem hzK).1.le, (hK_mem hzK).2.le⟩
  refine ⟨max (max 1 (4 * R₁ + 4)) (max (2 / δ₀) (2 / δ₁)), fun T hT ↦ ?_⟩
  have hT_one : 1 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_one
  have hT_R : 4 * R₁ + 4 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT_d0 : 2 / δ₀ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hT_d1 : 2 / δ₁ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  set k := rescaledKernel η T
  have hk_cont : Continuous k := (contDiff_rescaledKernel η T).continuous
  have hk_supp : HasCompactSupport k := hasCompactSupport_rescaledKernel η hT_pos
  have hk_tsupp : tsupport k ⊆ Icc (-T⁻¹) T⁻¹ := tsupport_rescaledKernel_subset hη_supp hT_pos
  have hk_nonneg : ∀ t, 0 ≤ k t := fun y ↦ mul_nonneg hT_pos.le (hη_nonneg (T * y))
  have hk_int : ∫ t, k t = 1 := integral_rescaledKernel hη_int hT_pos
  have hk_abs_int : ∫ t, |k t| = 1 := by
    simpa only [integral_congr_ae (Eventually.of_forall fun t ↦ abs_of_nonneg (hk_nonneg t))]
      using hk_int
  have hχ_bound : ∀ t, |χ t| ≤ Cχ := fun t ↦ by
    simpa only [Real.norm_eq_abs, toC0_apply, coe_ofTestFunction] using
      ZeroAtInftyContinuousMap.norm_coe_le_norm (ofTestFunction χ).toC0 t
  set u := ofTestFunction (mollifyCutoff η χ T φ)
  have hu_eq : (u : ℝ → ℝ) = ((φ : ℝ → ℝ) ⋆ k) * fun s ↦ χ (s / T) :=
    funext fun x ↦ mollifyCutoff_apply hT_pos φ x
  have hfar_shift : ∀ x, T / 4 ≤ |x| → ∀ t ∈ tsupport k, R₁ ≤ |x - t| := fun x hx t ht ↦ by
    have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT_one
    have ht_abs : |t| ≤ T⁻¹ := abs_le.mpr (mem_Icc.mp (hk_tsupp ht))
    linarith [abs_sub_abs_le_abs_sub x t]
  have hbound_val : ∀ x, |u x - φ x| ≤ ε / 4 := fun x ↦ by
    rw [congrFun hu_eq x, Pi.mul_apply]
    by_cases hx : |x| < T / 4
    · have hx_mem : x / T ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
        rw [mem_Icc, abs_lt] at *
        exact ⟨(le_div_iff₀ hT_pos).mpr (by linarith [hx.1]),
          (div_le_iff₀ hT_pos).mpr (by linarith [hx.2])⟩
      rw [hχ_one (x / T) hx_mem, mul_one]
      exact abs_convolution_sub_le_of_unif hT_pos hδ₀ (by positivity) φ.continuous hk_nonneg
        hk_int hk_tsupp hT_d0 hosc₀ x
    · have hx_ge : T / 4 ≤ |x| := not_lt.mp hx
      have hconv_le : |((φ : ℝ → ℝ) ⋆ k) x| ≤ α := by
        simpa only [hk_abs_int, mul_one] using abs_convolution_le_of_abs_le φ.continuous
          hk_cont hk_supp x fun t ht ↦ (hfar (x - t) (hfar_shift x hx_ge t ht)).1
      calc |((φ : ℝ → ℝ) ⋆ k) x * χ (x / T) - φ x|
          ≤ |((φ : ℝ → ℝ) ⋆ k) x| * |χ (x / T)| + |φ x| := (abs_sub _ _).trans_eq (by rw [abs_mul])
        _ ≤ α * Cχ + α := by
            gcongr
            · exact hχ_bound _
            · exact (hfar x (by linarith)).1
        _ ≤ α * (Cχ + Dχ + 1) := by linarith [mul_nonneg hα_pos.le (derivNorm_nonneg χ)]
        _ = ε / 4 := by simp only [α]; field_simp
  have hbound_deriv : ∀ x, |deriv u x - deriv φ x| ≤ ε / 4 := fun x ↦ by
    have hprod := (hasDerivAt_convolution_c1 φ hk_cont hk_supp x).mul (hasDerivAt_comp_div χ T x)
    rw [hu_eq, hprod.deriv]
    by_cases hx : |x| < T / 4
    · have hIoo : x / T ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
        rw [mem_Ioo, abs_lt] at *
        exact ⟨(lt_div_iff₀ hT_pos).mpr (by linarith [hx.1]),
          (div_lt_iff₀ hT_pos).mpr (by linarith [hx.2])⟩
      have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 (x / T)] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hIoo) fun s hs ↦
          hχ_one s (Ioo_subset_Icc_self hs)
      rw [hχ_one (x / T) (Ioo_subset_Icc_self hIoo), hev.deriv_eq, deriv_const,
        mul_one, mul_zero, mul_zero, add_zero]
      exact abs_convolution_sub_le_of_unif hT_pos hδ₁ (by positivity) φ.continuous_deriv
        hk_nonneg hk_int hk_tsupp hT_d1 hosc₁ x
    · have hx_ge : T / 4 ≤ |x| := not_lt.mp hx
      have hconv0_le : |((φ : ℝ → ℝ) ⋆ k) x| ≤ α := by
        simpa only [hk_abs_int, mul_one] using abs_convolution_le_of_abs_le φ.continuous
          hk_cont hk_supp x fun t ht ↦ (hfar (x - t) (hfar_shift x hx_ge t ht)).1
      have hconv1_le : |(deriv φ ⋆ k) x| ≤ α := by
        simpa only [hk_abs_int, mul_one] using abs_convolution_le_of_abs_le φ.continuous_deriv
          hk_cont hk_supp x fun t ht ↦ (hfar (x - t) (hfar_shift x hx_ge t ht)).2
      calc |(deriv φ ⋆ k) x * χ (x / T) +
            ((φ : ℝ → ℝ) ⋆ k) x * (T⁻¹ * deriv χ (x / T)) - deriv φ x|
          ≤ |(deriv φ ⋆ k) x| * |χ (x / T)| +
              |((φ : ℝ → ℝ) ⋆ k) x| * |T⁻¹ * deriv χ (x / T)| + |deriv φ x| := by
            grw [abs_sub, abs_add_le, abs_mul, abs_mul]
        _ ≤ α * Cχ + α * (1 * Dχ) + α := by
            gcongr
            · exact hχ_bound _
            · rw [abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
              exact mul_le_mul (inv_le_one_of_one_le₀ hT_one)
                (abs_deriv_le_derivNorm χ _) (abs_nonneg _) zero_le_one
            · exact (hfar x (by linarith)).2
        _ = α * (Cχ + Dχ + 1) := by ring
        _ = ε / 4 := by simp only [α]; field_simp
  rw [dist_eq_norm, norm_eq_add]
  have hC0 : ‖(u - φ).toC0‖ ≤ ε / 4 := (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr
    fun x ↦ by rw [Real.norm_eq_abs, toC0_apply, coe_sub, Pi.sub_apply]; exact hbound_val x
  have hC1 : ‖(u - φ).derivC0‖ ≤ ε / 4 := (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr
    fun x ↦ by
      rw [Real.norm_eq_abs, derivC0_apply, coe_sub,
        show deriv (⇑u - ⇑φ) x = deriv u x - deriv φ x from
          deriv_sub (u.differentiableAt x) (φ.differentiableAt x)]
      exact hbound_deriv x
  linarith

/-- Test functions `𝓓(⊤, ℝ)` are dense in `C1VanishingMap`. -/
theorem denseRange_ofTestFunction :
    DenseRange (ofTestFunction : 𝓓((⊤ : Opens ℝ), ℝ) → C1VanishingMap) := by
  obtain ⟨η, χ, hη_nonneg, hη_int, hη_supp, hχ_one, _⟩ :=
    exists_mollifier_and_cutoff_testFunctions
  refine Metric.denseRange_iff.mpr fun φ ε hε ↦ ?_
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp
    (tendsto_ofTestFunction_mollifyCutoff hη_nonneg hη_int hη_supp hχ_one φ) ε hε
  exact ⟨mollifyCutoff η χ T φ, by simpa [dist_comm] using hT T le_rfl⟩

/-- Two continuous `ℝ`-linear maps from `C1VanishingMap` into a Hausdorff real topological vector
space that agree on all test functions `ofTestFunction φ` coincide everywhere. -/
theorem continuousLinearMap_ext {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [T2Space V] {Λ₁ Λ₂ : C1VanishingMap →L[ℝ] V}
    (h : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), Λ₁ (ofTestFunction φ) = Λ₂ (ofTestFunction φ)) :
    Λ₁ = Λ₂ := by
  ext f
  exact congrFun (denseRange_ofTestFunction.equalizer Λ₁.continuous Λ₂.continuous (funext h)) f

end MollifyCutoff

section Witnesses

/-- Standard smooth bump function on `ℝ` equal to `1` on `[-1, 1]` and supported in `[-2, 2]`. -/
def bumpTestFunction : 𝓓((⊤ : Opens ℝ), ℝ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  ⟨b, b.contDiff, b.hasCompactSupport, by simp⟩

/-- `ofTestFunction bumpTestFunction` is a nonzero element of `C1VanishingMap`. -/
theorem ofTestFunction_bumpTestFunction_ne_zero : ofTestFunction bumpTestFunction ≠ 0 := by
  intro h
  have h0 : ofTestFunction bumpTestFunction 0 = (0 : C1VanishingMap) 0 := DFunLike.congr_fun h 0
  have hb0 : bumpTestFunction 0 = 1 := by
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    rw [show bumpTestFunction 0 = b 0 by simp [bumpTestFunction, b]]
    exact b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  simp [hb0] at h0

/-- `C1VanishingMap` is nontrivial. -/
instance instNontrivial : Nontrivial C1VanishingMap :=
  ⟨⟨ofTestFunction bumpTestFunction, 0, ofTestFunction_bumpTestFunction_ne_zero⟩⟩

/-- Negative witness: `1` does not vanish at infinity, so it is not in `C₀(ℝ, ℝ)`. -/
theorem not_tendsto_const_one_cocompact :
    ¬ Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (cocompact ℝ) (𝓝 0) := fun h ↦ by
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h; norm_num at h01

/-- Negative witness: no element of `C1VanishingMap` is identically `1`. -/
theorem not_exists_c1VanishingMap_eq_one : ¬ ∃ f : C1VanishingMap, ∀ x, f x = 1 := by
  rintro ⟨f, hf⟩; exact not_tendsto_const_one_cocompact (f.zero_at_infty.congr hf)

/-- Sharpness witness: `g(x) = sin (x ^ 2) / √(1 + x ^ 2)` is `C¹` and vanishes at infinity, yet
its derivative does not tend to `0` along `cocompact ℝ`. -/
theorem oscillatoryCounterexample_mem_c0_not_deriv_zero_at_infty :
    let g : ℝ → ℝ := fun x ↦ Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2)
    ContDiff ℝ 1 g ∧ Tendsto g (cocompact ℝ) (𝓝 0) ∧ ¬ Tendsto (deriv g) (cocompact ℝ) (𝓝 0) := by
  intro g
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hc1 : ContDiff ℝ 1 g := (Real.contDiff_sin.comp (contDiff_id.pow 2)).div
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ (hpos x).ne')
    fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne'
  have hz : Tendsto g (cocompact ℝ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ mem_cocompact.mpr
      ⟨closedBall (0 : ℝ) (ε⁻¹ + 1), isCompact_closedBall _ _, fun x hx ↦ ?_⟩
    have hx_gt : ε⁻¹ + 1 < |x| := by simpa [mem_closedBall, Real.dist_eq] using hx
    have hx_sq : ε⁻¹ < Real.sqrt (1 + x ^ 2) := by
      have h1 : ε⁻¹ + 1 < Real.sqrt (1 + x ^ 2) := calc ε⁻¹ + 1 < |x| := hx_gt
        _ = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
        _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hle : |g x| ≤ (Real.sqrt (1 + x ^ 2))⁻¹ := by
      rw [show g x = Real.sin (x ^ 2) / Real.sqrt (1 + x ^ 2) from rfl, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (hpos x)), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.abs_sin_le_one _)
    simpa [Real.dist_eq] using hle.trans_lt (inv_lt_of_inv_lt₀ hε hx_sq)
  have hnd : ¬ Tendsto (deriv g) (cocompact ℝ) (𝓝 0) := by
    intro hlim
    obtain ⟨K, hK_cpt, hK_mem⟩ := mem_cocompact.mp (hlim.eventually (ball_mem_nhds (0 : ℝ) one_pos))
    obtain ⟨R, hR_sub⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_gt (R ^ 2 + 1)
    set x := Real.sqrt (2 * ((n : ℝ) + 1) * Real.pi)
    have hx_sq : x ^ 2 = 2 * ((n : ℝ) + 1) * Real.pi := Real.sq_sqrt (by positivity)
    have hx_ge_one : 1 ≤ x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    have hx_not_mem : x ∉ K := fun hxK ↦ by
      have hxR : |x| ≤ R := by simpa [Real.norm_eq_abs] using hR_sub hxK
      nlinarith [abs_nonneg x, le_abs_self x, neg_le_abs x, Real.two_le_pi]
    have harg : 2 * ((n : ℝ) + 1) * Real.pi = 0 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    have hsin : Real.sin (x ^ 2) = 0 := by
      rw [hx_sq, harg, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    have hcos : Real.cos (x ^ 2) = 1 := by rw [hx_sq, harg, zero_add, Real.cos_nat_mul_two_pi]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t ^ 2)) (2 * x * Real.cos (x ^ 2)) x := by
      simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (x ^ 2)).comp x
        (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
      have ho : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
          (1 / (2 * Real.sqrt (1 + x ^ 2)) * (2 * x)) x := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sqrt (hpos x).ne').comp x
          (by simpa using (hasDerivAt_pow 2 x).const_add 1 :
            HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x)
      have hsq_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos x)).ne'
      convert ho using 1; field_simp
    have hdg : HasDerivAt g ((2 * x * Real.cos (x ^ 2) * Real.sqrt (1 + x ^ 2) -
        Real.sin (x ^ 2) * (x / Real.sqrt (1 + x ^ 2))) / (Real.sqrt (1 + x ^ 2)) ^ 2) x :=
      hd1.div hd2 (Real.sqrt_pos.mpr (hpos x)).ne'
    have hderiv_val : deriv g x = 2 * x / Real.sqrt (1 + x ^ 2) := by
      rw [hdg.deriv, hsin, hcos]
      have hsq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (hpos x)
      field_simp; ring
    have hge1 : 1 ≤ deriv g x := by
      rw [hderiv_val, le_div_iff₀ (Real.sqrt_pos.mpr (hpos x)), one_mul,
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * x)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [le_abs_self (deriv g x), show |deriv g x| < 1 from by
      simpa [Real.dist_eq] using hK_mem hx_not_mem]
  exact ⟨hc1, hz, hnd⟩

end Witnesses

end C1VanishingMap
