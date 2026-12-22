/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Hermitian Vector Bundles, the Chern Connection, and Subbundle Curvature

Connection and curvature theory of smooth Hermitian complex vector bundles over real manifolds
carrying smooth almost complex structures.

## Main declarations

- `IsContMDiffHermitianBundle`, `ContMDiff.inner_hermitian_bundle`,
  `TauCeti.SmoothAlmostComplexStructure.IsOneZeroForm`, `oneZeroPart`
- `CovariantDerivative.IsComplexConnection`, `IsHermitianCompatible`, `IsChernConnection`,
  `IsChernConnection.inner_oneZeroPart_eq`, `IsChernConnection.eq_of_isChernConnection`
- `CovariantDerivative.IsHermitianCompatible.curvatureOperator_skewHermitian`,
  `TauCeti.pure_one_one_of_skewHermitian_of_zero_two_eq_zero`,
  `CovariantDerivative.IsHermitianCompatible.curvatureOperator_pure_one_one`
- `CovariantDerivative.subbundleDeriv`, `subbundleCurvature`, `secondFundamentalForm`,
  `complementSecondForm`, `IsHermitianCompatible.inner_subbundleCurvature_eq`,
  `IsHermitianCompatible.re_inner_I_smul_subbundleCurvature_le`,
  `IsHermitianCompatible.re_inner_I_smul_subbundleCurvature_eq_iff`,
  `IsHermitianCompatible.subbundle_orthogonal_splitting`,
  `TauCeti.contMDiff_starProjection_span_singleton`
-/

public section
open Bundle ContinuousLinearMap ENat FiberBundle VectorField
open scoped ContDiff Manifold Topology
noncomputable section
section HermitianBundle
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {n n' : ℕ∞ω} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
variable (IB n F V) in
/-- `V → B` is a `C^n` Hermitian bundle if `inner ℂ` is given by a `C^n` hom-bundle section. -/
class IsContMDiffHermitianBundle : Prop where
  /-- Existence of a `C^n` real-bilinear hom-bundle section representing `inner ℂ`. -/
  exists_contMDiff : ∃ h : Π x : B, V x →L[ℝ] V x →L[ℝ] ℂ,
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℂ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℂ) b (h b)) ∧
    ∀ (x : B) (v w : V x), inner ℂ v w = h x v w

/-- Lowering regularity preserves `IsContMDiffHermitianBundle`. -/
theorem IsContMDiffHermitianBundle.of_le [h : IsContMDiffHermitianBundle IB n F V] (h' : n' ≤ n) :
    IsContMDiffHermitianBundle IB n' F V :=
  let ⟨g, hs, hg⟩ := h.exists_contMDiff; ⟨g, hs.of_le h', hg⟩

private def complexInnerCLM (F₁ : Type*) [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] :
    F₁ →L[ℝ] F₁ →L[ℝ] ℂ := LinearMap.mkContinuous₂
  (LinearMap.mk₂ ℝ (fun v w : F₁ ↦ inner ℂ v w) (fun u v w ↦ inner_add_left u v w)
    (fun c v w ↦ by rw [← algebraMap_smul ℂ c v, Complex.coe_algebraMap, inner_smul_left,
      Complex.conj_ofReal, Complex.real_smul]) (fun v u w ↦ inner_add_right v u w)
    (fun c v w ↦ by rw [← algebraMap_smul ℂ c w, Complex.coe_algebraMap, inner_smul_right,
      Complex.real_smul]))
  1 (fun v w ↦ by simpa only [LinearMap.mk₂_apply, one_mul] using norm_inner_le_norm v w)

namespace IsContMDiffHermitianBundle

/-- Every smooth (`C^∞`) Hermitian bundle is `C^a` Hermitian for all `a ≤ ∞`. -/
instance instOfLEInfty {a : ℕ∞ω} [IsContMDiffHermitianBundle IB ∞ F V] [h : LEInfty a] :
    IsContMDiffHermitianBundle IB a F V := .of_le h.out

/-- Every real-analytic (`C^ω`) Hermitian bundle is `C^a` Hermitian for any regularity `a`. -/
instance instOfAnalytic {a : ℕ∞ω} [IsContMDiffHermitianBundle IB ω F V] :
    IsContMDiffHermitianBundle IB a F V := .of_le le_top

/-- Every `C^1` Hermitian bundle is `C^0` Hermitian. -/
instance instZeroOfOne [IsContMDiffHermitianBundle IB 1 F V] :
    IsContMDiffHermitianBundle IB 0 F V := .of_le zero_le_one

/-- Every `C^2` Hermitian bundle is `C^1` Hermitian. -/
instance instOneOfTwo [IsContMDiffHermitianBundle IB 2 F V] :
    IsContMDiffHermitianBundle IB 1 F V := .of_le one_le_two

/-- Every `C^3` Hermitian bundle is `C^2` Hermitian. -/
instance instTwoOfThree [IsContMDiffHermitianBundle IB 3 F V] :
    IsContMDiffHermitianBundle IB 2 F V := .of_le (n := 3) (by norm_cast)

/-- The trivial vector bundle with fiber a complex inner product space `F₁` is `C^n` Hermitian. -/
instance instTrivial {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] :
    IsContMDiffHermitianBundle IB n F₁ (Bundle.Trivial B F₁) := by
  refine ⟨fun _ ↦ complexInnerCLM F₁, fun x ↦ ?_, fun _ _ _ ↦ rfl⟩
  simp only [contMDiffAt_section_iff]; convert! contMDiffAt_const (c := complexInnerCLM F₁)
  ext v w; simp [hom_trivializationAt_apply, inCoordinates]

end IsContMDiffHermitianBundle
section Regularity
variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {v w : ∀ x, V (b x)} {s : Set M} {x : M}
/-- Complex inner product of two `C^n` bundle maps within a set is `C^n` within that set. -/
theorem ContMDiffWithinAt.inner_hermitian_bundle [h : IsContMDiffHermitianBundle IB n F V]
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F V)) s x)
    (hw : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (w m : TotalSpace F V)) s x) :
    ContMDiffWithinAt IM 𝓘(ℝ, ℂ) n (fun m ↦ inner ℂ (v m) (w m)) s x := by
  rcases h.exists_contMDiff with ⟨g, hs, hg⟩; simp only [hg]
  have htot : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, ℂ)) n
      (fun m ↦ TotalSpace.mk' ℂ (E := Bundle.Trivial B ℂ) (b m) (g (b m) (v m) (w m))) s x :=
    ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (ContMDiffAt.comp_contMDiffWithinAt x hs.contMDiffAt
        (contMDiffWithinAt_totalSpace_iff.mp hv).1)
      hv hw
  exact (contMDiffWithinAt_totalSpace_iff.mp htot).2

/-- Complex inner product of two `C^n` bundle maps at a point is `C^n` at that point. -/
theorem ContMDiffAt.inner_hermitian_bundle [IsContMDiffHermitianBundle IB n F V]
    (hv : CMDiffAt n (fun m ↦ (v m : TotalSpace F V)) x)
    (hw : CMDiffAt n (fun m ↦ (w m : TotalSpace F V)) x) :
    ContMDiffAt IM 𝓘(ℝ, ℂ) n (fun m ↦ inner ℂ (v m) (w m)) x :=
  ContMDiffWithinAt.inner_hermitian_bundle hv hw

/-- Complex inner product of two `C^n` bundle maps on a set is `C^n` on that set. -/
theorem ContMDiffOn.inner_hermitian_bundle [IsContMDiffHermitianBundle IB n F V]
    (hv : CMDiff[s] n (fun m ↦ (v m : TotalSpace F V)))
    (hw : CMDiff[s] n (fun m ↦ (w m : TotalSpace F V))) :
    ContMDiffOn IM 𝓘(ℝ, ℂ) n (fun m ↦ inner ℂ (v m) (w m)) s :=
  fun x hx ↦ (hv x hx).inner_hermitian_bundle (hw x hx)

/-- Complex inner product of two `C^n` bundle maps is `C^n`. -/
theorem ContMDiff.inner_hermitian_bundle [IsContMDiffHermitianBundle IB n F V]
    (hv : CMDiff n (fun m ↦ (v m : TotalSpace F V)))
    (hw : CMDiff n (fun m ↦ (w m : TotalSpace F V))) :
    ContMDiff IM 𝓘(ℝ, ℂ) n (fun m ↦ inner ℂ (v m) (w m)) :=
  fun x ↦ (hv x).inner_hermitian_bundle (hw x)

/-- Complex inner product of two bundle maps differentiable within a set is differentiable. -/
theorem MDifferentiableWithinAt.inner_hermitian_bundle [h : IsContMDiffHermitianBundle IB 1 F V]
    (hv : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F V)) s x)
    (hw : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (w m : TotalSpace F V)) s x) :
    MDifferentiableWithinAt IM 𝓘(ℝ, ℂ) (fun m ↦ inner ℂ (v m) (w m)) s x := by
  rcases h.exists_contMDiff with ⟨g, hs, hg⟩; simp only [hg]
  have hb := ((mdifferentiableWithinAt_totalSpace_iff ..).mp hv).1
  have htot : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, ℂ))
      (fun m ↦ TotalSpace.mk' ℂ (E := Bundle.Trivial B ℂ) (b m) (g (b m) (v m) (w m))) s x :=
    MDifferentiableWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (MDifferentiableAt.comp_mdifferentiableWithinAt x (hs.mdifferentiableAt one_ne_zero) hb)
      hv hw
  exact ((mdifferentiableWithinAt_totalSpace_iff ..).mp htot).2

/-- Complex inner product of two bundle maps differentiable at `x` is differentiable at `x`. -/
theorem MDifferentiableAt.inner_hermitian_bundle [IsContMDiffHermitianBundle IB 1 F V]
    (hv : MDifferentiableAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F V)) x)
    (hw : MDifferentiableAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (w m : TotalSpace F V)) x) :
    MDifferentiableAt IM 𝓘(ℝ, ℂ) (fun m ↦ inner ℂ (v m) (w m)) x :=
  MDifferentiableWithinAt.inner_hermitian_bundle hv hw

/-- Complex inner product of two bundle maps differentiable on `s` is differentiable on `s`. -/
theorem MDifferentiableOn.inner_hermitian_bundle [IsContMDiffHermitianBundle IB 1 F V]
    (hv : MDifferentiableOn IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F V)) s)
    (hw : MDifferentiableOn IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (w m : TotalSpace F V)) s) :
    MDifferentiableOn IM 𝓘(ℝ, ℂ) (fun m ↦ inner ℂ (v m) (w m)) s :=
  fun x hx ↦ (hv x hx).inner_hermitian_bundle (hw x hx)

/-- Complex inner product of two differentiable bundle maps is differentiable. -/
theorem MDifferentiable.inner_hermitian_bundle [IsContMDiffHermitianBundle IB 1 F V]
    (hv : MDifferentiable IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F V)))
    (hw : MDifferentiable IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (w m : TotalSpace F V))) :
    MDifferentiable IM 𝓘(ℝ, ℂ) (fun m ↦ inner ℂ (v m) (w m)) :=
  fun x ↦ (hv x).inner_hermitian_bundle (hw x)
end Regularity
end HermitianBundle

namespace TauCeti.SmoothAlmostComplexStructure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (j : SmoothAlmostComplexStructure I M) {V : M → Type*} [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] {x : M}
/-- A continuous real-linear map `η : T_x M → V x` is a `(1,0)`-form if `η (j x v) = i • η v`. -/
def IsOneZeroForm (η : TangentSpace I x →L[ℝ] V x) : Prop := ∀ v, η (j x v) = Complex.I • η v
variable {j}
/-- Unfolding characterization of `SmoothAlmostComplexStructure.IsOneZeroForm`. -/
@[simp, grind =] theorem isOneZeroForm_iff {η : TangentSpace I x →L[ℝ] V x} :
    j.IsOneZeroForm η ↔ ∀ v, η (j x v) = Complex.I • η v := Iff.rfl
variable [∀ y, IsScalarTower ℝ ℂ (V y)]
/-- A `(1,0)`-form is complex linear for `j` and multiplication by `i`. -/
theorem isOneZeroForm_iff_isComplexLinear (η : TangentSpace I x →L[ℝ] V x) :
    j.IsOneZeroForm η ↔ IsComplexLinear (j.toEndomorphism x).toLinearMap
      (DistribSMul.toLinearMap ℝ (V x) Complex.I) η.toLinearMap :=
  ⟨fun h ↦ isComplexLinear_of_apply h, fun h v ↦ h.apply v⟩

private theorem toEndomorphism_comp_self (x : M) :
    (j.toEndomorphism x).toLinearMap ∘ₗ (j.toEndomorphism x).toLinearMap = -LinearMap.id :=
  LinearMap.ext fun v ↦ by simp
variable [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℂ (V y)]
variable (j) in
/-- The `(1,0)`-part `η^{1,0} v = ½ (η v - i • η (j x v))` of a `V`-valued one-form `η`. -/
def oneZeroPart (η : TangentSpace I x →L[ℝ] V x) : TangentSpace I x →L[ℝ] V x :=
  (2⁻¹ : ℝ) • (η - Complex.I • η.comp (j.toEndomorphism x))

/-- Definitional formula for `SmoothAlmostComplexStructure.oneZeroPart`. -/
theorem oneZeroPart_def (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart η = (2⁻¹ : ℝ) • (η - Complex.I • η.comp (j.toEndomorphism x)) := (rfl)

/-- Pointwise evaluation of `SmoothAlmostComplexStructure.oneZeroPart`. -/
@[simp, grind =] theorem oneZeroPart_apply (η : TangentSpace I x →L[ℝ] V x)
    (v : TangentSpace I x) : j.oneZeroPart η v = (2⁻¹ : ℝ) • (η v - Complex.I • η (j x v)) := (rfl)

/-- `oneZeroPart` agrees with `TauCeti.complexLinearPart` for `j` and `i`. -/
theorem toLinearMap_oneZeroPart (η : TangentSpace I x →L[ℝ] V x) :
    (j.oneZeroPart η).toLinearMap = complexLinearPart (j.toEndomorphism x).toLinearMap
      (DistribSMul.toLinearMap ℝ (V x) Complex.I) η.toLinearMap := by
  ext v; simp [oneZeroPart_apply, complexLinearPart_apply]

/-- Canonical bidegree decomposition `η^{1,0} + η^{0,1} = η`. -/
theorem oneZeroPart_add_zeroOnePart (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart η + j.zeroOnePart η = η := ContinuousLinearMap.coe_injective <| by
  push_cast; rw [toLinearMap_oneZeroPart, toLinearMap_zeroOnePart]
  exact complexLinearPart_add_complexAntilinearPart _ _ _

/-- The `(1,0)`-part of any one-form is a `(1,0)`-form. -/
theorem isOneZeroForm_oneZeroPart (η : TangentSpace I x →L[ℝ] V x) :
    j.IsOneZeroForm (j.oneZeroPart η) := by
  rw [isOneZeroForm_iff_isComplexLinear, toLinearMap_oneZeroPart]
  exact isComplexLinear_complexLinearPart (toEndomorphism_comp_self x)
    Complex.toLinearMap_I_comp_toLinearMap_I _

/-- A one-form is fixed by `oneZeroPart` if and only if it is a `(1,0)`-form. -/
theorem oneZeroPart_eq_self_iff {η : TangentSpace I x →L[ℝ] V x} :
    j.oneZeroPart η = η ↔ j.IsOneZeroForm η :=
  ⟨fun h ↦ h ▸ isOneZeroForm_oneZeroPart η, fun h ↦ ContinuousLinearMap.coe_injective <| by
    rw [toLinearMap_oneZeroPart]
    exact ((isOneZeroForm_iff_isComplexLinear η).1 h).complexLinearPart_eq
      Complex.toLinearMap_I_comp_toLinearMap_I⟩

/-- A `(1,0)`-form equals its own `(1,0)`-part. -/
theorem IsOneZeroForm.oneZeroPart_eq {η : TangentSpace I x →L[ℝ] V x}
    (h : j.IsOneZeroForm η) : j.oneZeroPart η = η := oneZeroPart_eq_self_iff.2 h

/-- Idempotence of the `(1,0)`-projection `oneZeroPart`. -/
@[simp] theorem oneZeroPart_oneZeroPart (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (j.oneZeroPart η) = j.oneZeroPart η :=
  (isOneZeroForm_oneZeroPart η).oneZeroPart_eq

/-- Orthogonality of `(1,0)`- and `(0,1)`-projections: `(η^{0,1})^{1,0} = 0`. -/
@[simp] theorem oneZeroPart_zeroOnePart (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (j.zeroOnePart η) = 0 := ContinuousLinearMap.coe_injective <| by
  rw [toLinearMap_oneZeroPart, toLinearMap_zeroOnePart]
  exact (isComplexAntilinear_complexAntilinearPart (toEndomorphism_comp_self x)
    Complex.toLinearMap_I_comp_toLinearMap_I η.toLinearMap).complexLinearPart_eq_zero
      Complex.toLinearMap_I_comp_toLinearMap_I

/-- Orthogonality of `(0,1)`- and `(1,0)`-projections: `(η^{1,0})^{0,1} = 0`. -/
@[simp] theorem zeroOnePart_oneZeroPart (η : TangentSpace I x →L[ℝ] V x) :
    j.zeroOnePart (j.oneZeroPart η) = 0 := ContinuousLinearMap.coe_injective <| by
  rw [toLinearMap_zeroOnePart, toLinearMap_oneZeroPart]
  exact (isComplexLinear_complexLinearPart (toEndomorphism_comp_self x)
    Complex.toLinearMap_I_comp_toLinearMap_I η.toLinearMap).complexAntilinearPart_eq_zero
      Complex.toLinearMap_I_comp_toLinearMap_I

/-- A one-form is a `(1,0)`-form if and only if its `(0,1)`-part vanishes. -/
theorem isOneZeroForm_iff_zeroOnePart_eq_zero {η : TangentSpace I x →L[ℝ] V x} :
    j.IsOneZeroForm η ↔ j.zeroOnePart η = 0 := by
  rw [isOneZeroForm_iff_isComplexLinear,
    isComplexLinear_iff_complexAntilinearPart_eq_zero Complex.toLinearMap_I_comp_toLinearMap_I,
    ← toLinearMap_zeroOnePart]
  exact ⟨fun h ↦ ContinuousLinearMap.coe_injective h, fun h ↦ congrArg toLinearMap h⟩

/-- The `(1,0)`-projection is additive. -/
theorem oneZeroPart_add (η η' : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (η + η') = j.oneZeroPart η + j.oneZeroPart η' := by
  ext v; simp only [oneZeroPart_apply, add_apply, smul_add, smul_sub]; abel

/-- The `(1,0)`-projection commutes with real scalar multiplication. -/
theorem oneZeroPart_smul (c : ℝ) (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (c • η) = c • j.oneZeroPart η := by
  ext v; simp [oneZeroPart_apply, smul_sub, smul_comm Complex.I c, smul_comm (2⁻¹ : ℝ) c]

/-- The `(1,0)`-projection commutes with complex scalar multiplication. -/
theorem oneZeroPart_complex_smul (c : ℂ) (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (c • η) = c • j.oneZeroPart η := by
  ext v; simp [oneZeroPart_apply, smul_sub, smul_comm Complex.I c, smul_comm (2⁻¹ : ℝ) c]
end TauCeti.SmoothAlmostComplexStructure

namespace CovariantDerivative
open TauCeti TauCeti.SmoothAlmostComplexStructure
section Definitions
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
section ComplexConnection
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
/-- `cov` is a *complex connection* if it commutes with `Complex.I` on differentiable sections. -/
def IsComplexConnection (cov : CovariantDerivative I F V) : Prop :=
  ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → cov (Complex.I • σ) x = Complex.I • cov σ x

/-- Definitional equality for `CovariantDerivative.IsComplexConnection`. -/
theorem isComplexConnection_def (cov : CovariantDerivative I F V) :
    cov.IsComplexConnection = ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      cov (Complex.I • σ) x = Complex.I • cov σ x := (rfl)

/-- Unfolding characterization of `CovariantDerivative.IsComplexConnection`. -/
@[simp, grind =] theorem isComplexConnection_iff {cov : CovariantDerivative I F V} :
    cov.IsComplexConnection ↔ ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      cov (Complex.I • σ) x = Complex.I • cov σ x := Iff.rfl

/-- A complex connection commutes with `Complex.I` on sections differentiable at `x`. -/
theorem IsComplexConnection.complex_I_smul {cov : CovariantDerivative I F V}
    (hcov : cov.IsComplexConnection) {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    cov (Complex.I • σ) x = Complex.I • cov σ x := hcov hσ

/-- A complex connection commutes with every constant complex scalar. -/
theorem IsComplexConnection.complex_smul [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℝ F V] [VectorBundle ℂ F V] {cov : CovariantDerivative I F V}
    (hcov : cov.IsComplexConnection) (c : ℂ) {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    cov (c • σ) x = c • cov σ x := by
  have hre_im {y : M} (w : V y) : (c.re : ℝ) • w + (c.im : ℝ) • (Complex.I • w) = c • w := by
    rw [← algebraMap_smul ℂ c.re, ← algebraMap_smul ℂ c.im, Complex.coe_algebraMap, smul_smul,
      ← add_smul, Complex.re_add_im]
  have hIσ : MDiffAt (T% (Complex.I • σ)) x := hσ.const_smul_section Complex.I
  have hconst (r : ℝ) {τ : Π y : M, V y} (hτ : MDiffAt (T% τ) x) : cov (r • τ) x = r • cov τ x := by
    simpa [show (fun _ : M ↦ r) • τ = r • τ from rfl, mvfderiv_const] using
      cov.isCovariantDerivativeOnUniv.leibniz (g := fun _ ↦ r) hτ mdifferentiableAt_const
  rw [show c • σ = (c.re : ℝ) • σ + (c.im : ℝ) • (Complex.I • σ) from
      funext fun y ↦ (hre_im (σ y)).symm,
    cov.isCovariantDerivativeOnUniv.add (hσ.const_smul_section c.re) (hIσ.const_smul_section c.im),
    hconst c.re hσ, hconst c.im hIσ, hcov hσ]; ext v; exact hre_im (cov σ x v)

/-- The `(0,1)`-part of a complex connection is a complex-linear real Cauchy–Riemann operator. -/
theorem IsComplexConnection.isComplexLinearOperator_zeroOnePart [IsManifold I ∞ M]
    (j : SmoothAlmostComplexStructure I M) {cov : CovariantDerivative I F V}
    (hcov : cov.IsComplexConnection) :
    IsComplexLinearOperator F fun σ x ↦ j.zeroOnePart (cov σ x) :=
  cov.isCovariantDerivativeOnUniv.isComplexLinearOperator_zeroOnePart j hcov
end ComplexConnection
section HermitianCompatible
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V]
/-- `cov` is *Hermitian-compatible* if `inner ℂ` satisfies the Leibniz rule along `cov`. -/
def IsHermitianCompatible (cov : CovariantDerivative I F V) : Prop :=
  ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
    ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x v =
      inner ℂ (cov σ x v) (τ x) + inner ℂ (σ x) (cov τ x v)

/-- Definitional equality for `CovariantDerivative.IsHermitianCompatible`. -/
theorem isHermitianCompatible_def (cov : CovariantDerivative I F V) :
    cov.IsHermitianCompatible = ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x →
      MDiffAt (T% τ) x → ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x v =
        inner ℂ (cov σ x v) (τ x) + inner ℂ (σ x) (cov τ x v) := (rfl)

/-- Unfolding characterization of `CovariantDerivative.IsHermitianCompatible`. -/
@[simp, grind =] theorem isHermitianCompatible_iff {cov : CovariantDerivative I F V} :
    cov.IsHermitianCompatible ↔ ∀ ⦃x : M⦄ ⦃σ τ : Π x : M, V x⦄, MDiffAt (T% σ) x →
      MDiffAt (T% τ) x → ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x v =
        inner ℂ (cov σ x v) (τ x) + inner ℂ (σ x) (cov τ x v) := Iff.rfl

/-- Directional derivative of `inner ℂ (σ ·) (τ ·)` along a Hermitian-compatible connection. -/
theorem IsHermitianCompatible.mvfderiv_inner_eq {cov : CovariantDerivative I F V}
    (hcov : cov.IsHermitianCompatible) {x : M} {σ τ : Π y : M, V y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x v =
      inner ℂ (cov σ x v) (τ x) + inner ℂ (σ x) (cov τ x v) := hcov hσ hτ v
section ChernDef
variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}
  {dbar : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x} {cov : CovariantDerivative I F V}
/-- `cov` is a *Chern connection* for `(V, inner ℂ, dbar)` if it is a Hermitian-compatible complex
connection whose `(0,1)`-part agrees with `dbar` on differentiable sections. -/
def IsChernConnection (j : SmoothAlmostComplexStructure I M)
    (dbar : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x)
    (cov : CovariantDerivative I F V) : Prop :=
  cov.IsComplexConnection ∧ cov.IsHermitianCompatible ∧
    ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → j.zeroOnePart (cov σ x) = dbar σ x

/-- Definitional equality for `CovariantDerivative.IsChernConnection`. -/
theorem isChernConnection_def (j : SmoothAlmostComplexStructure I M)
    (dbar : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x)
    (cov : CovariantDerivative I F V) :
    cov.IsChernConnection j dbar = (cov.IsComplexConnection ∧ cov.IsHermitianCompatible ∧
      ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → j.zeroOnePart (cov σ x) = dbar σ x) := (rfl)

/-- Unfolding characterization of `CovariantDerivative.IsChernConnection`. -/
@[simp, grind =] theorem isChernConnection_iff :
    cov.IsChernConnection j dbar ↔ cov.IsComplexConnection ∧ cov.IsHermitianCompatible ∧
      ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → j.zeroOnePart (cov σ x) = dbar σ x :=
  Iff.rfl

/-- A Chern connection is a complex connection. -/
theorem IsChernConnection.isComplexConnection (h : cov.IsChernConnection j dbar) :
    cov.IsComplexConnection := h.1

/-- A Chern connection is Hermitian-compatible. -/
theorem IsChernConnection.isHermitianCompatible (h : cov.IsChernConnection j dbar) :
    cov.IsHermitianCompatible := h.2.1

/-- The `(0,1)`-part of a Chern connection agrees with `dbar` on differentiable sections. -/
theorem IsChernConnection.zeroOnePart_eq (h : cov.IsChernConnection j dbar)
    {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    j.zeroOnePart (cov σ x) = dbar σ x := h.2.2 hσ
end ChernDef
end HermitianCompatible
end Definitions
/-- Every fiber vector `u ∈ V x` is the value at `x` of a section differentiable at `x`. -/
theorem _root_.FiberBundle.exists_mdifferentiableAt_section_apply_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
    [∀ y, TopologicalSpace (V y)] [FiberBundle F V] (x : M) (u : V x) :
    ∃ σ : Π y : M, V y, MDiffAt (T% σ) x ∧ σ x = u :=
  ⟨extend F u, mdifferentiableAt_extend I F u, FiberBundle.extend_apply_self (F := F) u⟩
section Uniqueness
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V]
variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}
  {dbar : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
/-- Wirtinger metric identity expressing `(cov τ x)^{1,0} v` via `inner ℂ` and `dbar`. -/
theorem IsChernConnection.inner_oneZeroPart_eq {cov : CovariantDerivative I F V}
    (h : cov.IsChernConnection j dbar) {x : M} {σ τ : Π y : M, V y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (v : TangentSpace I x) :
    inner ℂ (σ x) (j.oneZeroPart (cov τ x) v) =
      (2 : ℂ)⁻¹ * (mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x v -
        Complex.I * mvfderiv I (fun y ↦ inner ℂ (σ y) (τ y)) x (j x v)) -
      inner ℂ (dbar σ x v) (τ x) := by
  have hdecomp (η : TangentSpace I x →L[ℝ] V x) (w : TangentSpace I x) :
      η w = j.oneZeroPart η w + j.zeroOnePart η w := by
    simpa [add_apply] using (congrArg (fun L ↦ L w) (j.oneZeroPart_add_zeroOnePart η)).symm
  have h10 (η : TangentSpace I x →L[ℝ] V x) := j.isOneZeroForm_oneZeroPart η v
  have h01 (η : TangentSpace I x →L[ℝ] V x) :=
    (SmoothAlmostComplexStructure.isZeroOneForm_iff.mp (j.isZeroOneForm_zeroOnePart η)) v
  have hv := h.isHermitianCompatible hσ hτ v; have hjv := h.isHermitianCompatible hσ hτ (j x v)
  rw [hdecomp (cov σ x) v, hdecomp (cov τ x) v] at hv
  rw [hdecomp (cov σ x) (j x v), hdecomp (cov τ x) (j x v), h10, h01, h10, h01] at hjv
  rw [hv, hjv, ← h.zeroOnePart_eq hσ]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left,
    inner_smul_right, Complex.conj_I]
  linear_combination ((2 : ℂ)⁻¹ * (-inner ℂ (j.oneZeroPart (cov σ x) v) (τ x) +
    inner ℂ (j.zeroOnePart (cov σ x) v) (τ x) + inner ℂ (σ x) (j.oneZeroPart (cov τ x) v) -
    inner ℂ (σ x) (j.zeroOnePart (cov τ x) v))) * Complex.I_mul_I

/-- Uniqueness of the Chern connection under an explicit point-extension hypothesis at `x`. -/
theorem IsChernConnection.eq_of_isChernConnection_of_forall_exists
    {cov₁ cov₂ : CovariantDerivative I F V} (h₁ : cov₁.IsChernConnection j dbar)
    (h₂ : cov₂.IsChernConnection j dbar) {x : M}
    (hext : ∀ u : V x, ∃ σ : Π y : M, V y, MDiffAt (T% σ) x ∧ σ x = u)
    {τ : Π y : M, V y} (hτ : MDiffAt (T% τ) x) : cov₁ τ x = cov₂ τ x := by
  have h10 : j.oneZeroPart (cov₁ τ x) = j.oneZeroPart (cov₂ τ x) := by
    ext v; obtain ⟨σ, hσ, hσx⟩ := hext (j.oneZeroPart (cov₁ τ x) v - j.oneZeroPart (cov₂ τ x) v)
    have hdiff : inner ℂ (σ x) (j.oneZeroPart (cov₁ τ x) v - j.oneZeroPart (cov₂ τ x) v) = 0 := by
      rw [inner_sub_right, h₁.inner_oneZeroPart_eq hσ hτ v, h₂.inner_oneZeroPart_eq hσ hτ v,
        sub_self]
    rw [hσx, inner_self_eq_zero (𝕜 := ℂ)] at hdiff; exact sub_eq_zero.mp hdiff
  rw [← j.oneZeroPart_add_zeroOnePart (cov₁ τ x), ← j.oneZeroPart_add_zeroOnePart (cov₂ τ x), h10,
    h₁.zeroOnePart_eq hτ, h₂.zeroOnePart_eq hτ]

/-- Uniqueness of the Chern connection on any smooth manifold `(M, j)`. -/
theorem IsChernConnection.eq_of_isChernConnection {cov₁ cov₂ : CovariantDerivative I F V}
    (h₁ : cov₁.IsChernConnection j dbar) (h₂ : cov₂.IsChernConnection j dbar) {x : M}
    {τ : Π y : M, V y} (hτ : MDiffAt (T% τ) x) : cov₁ τ x = cov₂ τ x :=
  h₁.eq_of_isChernConnection_of_forall_exists h₂
    (FiberBundle.exists_mdifferentiableAt_section_apply_eq I F x) hτ
end Uniqueness
section Curvature
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {cov : CovariantDerivative I F V}
/-- Twice-differentiated Hermitian product rule for a `C^n` Hermitian-compatible connection. -/
theorem IsHermitianCompatible.mvfderiv_mvfderiv_inner [IsManifold I 1 M]
    [IsContMDiffHermitianBundle I 1 F V] {n : ℕ∞ω} [ContMDiffCovariantDerivative cov n]
    (hcov : cov.IsHermitianCompatible) {X Y : Π x : M, TangentSpace I x} {σ τ : Π x : M, V x}
    (hn : 1 ≤ n) (hY : CMDiff n (T% Y)) (hσ : CMDiff (n + 1) (T% σ)) (hτ : CMDiff (n + 1) (T% τ))
    (x : M) : mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ inner ℂ (σ z) (τ z)) y (Y y)) x (X x) =
      inner ℂ (cov (fun y ↦ cov σ y (Y y)) x (X x)) (τ x) +
      inner ℂ (cov σ x (Y x)) (cov τ x (X x)) + (inner ℂ (cov σ x (X x)) (cov τ x (Y x)) +
      inner ℂ (σ x) (cov (fun y ↦ cov τ y (Y y)) x (X x))) := by
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
  have hYσ := cov.contMDiff_apply hY hσ; have hYτ := cov.contMDiff_apply hY hτ
  have hmetric : (fun y ↦ mvfderiv I (fun z ↦ inner ℂ (σ z) (τ z)) y (Y y)) =
      (fun y ↦ inner ℂ (cov σ y (Y y)) (τ y)) + fun y ↦ inner ℂ (σ y) (cov τ y (Y y)) :=
    funext fun y ↦ hcov (hσ.mdifferentiable (by simp) y) (hτ.mdifferentiable (by simp) y) (Y y)
  rw [hmetric, mvfderiv_add
    (((hYσ.mdifferentiable hn0).inner_hermitian_bundle (hτ.mdifferentiable (by simp))) x)
    (((hσ.mdifferentiable (by simp)).inner_hermitian_bundle (hYτ.mdifferentiable hn0)) x),
    add_apply, hcov (hYσ.mdifferentiable hn0 x) (hτ.mdifferentiable (by simp) x) (X x),
    hcov (hσ.mdifferentiable (by simp) x) (hYτ.mdifferentiable hn0 x) (X x)]
variable [CompleteSpace E] [IsManifold I ∞ M] [IsContMDiffHermitianBundle I 2 F V]
  [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsHermitianCompatible)
  {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
include hcov hX hY
/-- Skew-Hermitianness of the curvature operator of a smooth Hermitian-compatible connection. -/
theorem IsHermitianCompatible.curvatureOperator_skewHermitian {σ τ : Π x : M, V x}
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    inner ℂ (cov.curvatureOperator X Y σ x) (τ x) +
      inner ℂ (σ x) (cov.curvatureOperator X Y τ x) = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ, ℂ) 2 (fun y ↦ inner ℂ (σ y) (τ y)) x :=
    ((hσ.of_le (m := 2) (by simp)).inner_hermitian_bundle
      (hτ.of_le (m := 2) (by simp))).contMDiffAt
  have hcomm := mvfderiv_mlieBracket (𝕜 := ℝ) (I := I) (F := ℂ) (n := 2) hf2
    (by rw [minSmoothness_of_isRCLikeNormedField])
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  rw [hcov (hσ.mdifferentiable (by simp) x) (hτ.mdifferentiable (by simp) x) (mlieBracket I X Y x),
    hcov.mvfderiv_mvfderiv_inner (n := ∞) (by simp) hY hσ hτ x,
    hcov.mvfderiv_mvfderiv_inner (n := ∞) (by simp) hX hσ hτ x] at hcomm
  simp only [curvatureOperator_apply, inner_sub_left, inner_sub_right]; linear_combination -hcomm

/-- Skew-adjointness in equality form for the curvature operator of a Hermitian connection. -/
theorem IsHermitianCompatible.inner_curvatureOperator_eq_neg {σ τ : Π x : M, V x}
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    inner ℂ (cov.curvatureOperator X Y σ x) (τ x) =
      -inner ℂ (σ x) (cov.curvatureOperator X Y τ x) :=
  eq_neg_of_add_eq_zero_left (hcov.curvatureOperator_skewHermitian hX hY hσ hτ x)

/-- `inner ℂ (i • R(X, Y) σ x) (σ x)` has zero imaginary part for Hermitian-compatible `cov`. -/
theorem IsHermitianCompatible.im_inner_I_smul_curvatureOperator_self {σ : Π x : M, V x}
    (hσ : CMDiff ∞ (T% σ)) (x : M) :
    (inner ℂ (Complex.I • cov.curvatureOperator X Y σ x) (σ x)).im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    rw [inner_smul_left, Complex.conj_I, map_mul, map_neg, Complex.conj_I, inner_conj_symm (σ x),
      hcov.inner_curvatureOperator_eq_neg hX hY hσ hσ x]; ring
end Curvature
end CovariantDerivative

namespace TauCeti
private theorem eq_zero_of_add_I_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {a b : V}
    (hplus : a + Complex.I • b = 0) (hminus : a - Complex.I • b = 0) : a = 0 ∧ b = 0 := by
  have ha : (2 : ℂ) • a = 0 := by rw [show (2 : ℂ) • a = (a + Complex.I • b) + (a - Complex.I • b)
    by module, hplus, hminus, add_zero]
  have hb : (2 * Complex.I) • b = 0 := by rw [show (2 * Complex.I) • b =
    (a + Complex.I • b) - (a - Complex.I • b) by rw [mul_smul]; module, hplus, hminus, sub_self]
  exact ⟨(smul_eq_zero.mp ha).resolve_left two_ne_zero,
    (smul_eq_zero.mp hb).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)⟩

private theorem eq_zero_of_skewHermitian_pair {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {a b : W → W} (ha : ∀ ξ η, inner ℂ (a ξ) η = -inner ℂ ξ (a η))
    (hb : ∀ ξ η, inner ℂ (b ξ) η = -inner ℂ ξ (b η)) (hplus : ∀ η, a η + Complex.I • b η = 0)
    (ξ : W) : a ξ = 0 ∧ b ξ = 0 := by
  refine eq_zero_of_add_I_smul_eq_zero (hplus ξ) ((inner_self_eq_zero (𝕜 := ℂ)).mp ?_)
  set η := a ξ - Complex.I • b ξ
  have h0 : inner ℂ (a η + Complex.I • b η) ξ = 0 := by rw [hplus η, inner_zero_left]
  rw [inner_add_left, inner_smul_left, Complex.conj_I, ha η ξ, hb η ξ] at h0
  change inner ℂ η (a ξ - Complex.I • b ξ) = 0
  rw [inner_sub_right, inner_smul_right]; linear_combination -h0

/-- Pure `(1,1)`-type of a skew-Hermitian endomorphism-valued bilinear form on `(T, J₀)` whose
`(0,2)`-component vanishes (`J₀` satisfying `∀ u, J₀ (J₀ u) = -u`). -/
theorem pure_one_one_of_skewHermitian_of_zero_two_eq_zero
    {T W : Type*} [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (J₀ : T →ₗ[ℝ] T) (hJ₀ : ∀ u, J₀ (J₀ u) = -u) (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W))
    (hskew : ∀ u v (ξ η : W), inner ℂ (Ω u v ξ) η + inner ℂ ξ (Ω u v η) = 0)
    (h02 : ∀ u v, (Ω u v - Ω (J₀ u) (J₀ v)) + Complex.I • (Ω (J₀ u) v + Ω u (J₀ v)) = 0)
    (u v : T) : Ω (J₀ u) (J₀ v) = Ω u v ∧ Ω (J₀ u) v + Ω u (J₀ v) = 0 := by
  have hB : Ω (J₀ u) v + Ω u (J₀ v) = Ω (J₀ u) v - Ω (J₀ (J₀ u)) (J₀ v) := by
    rw [hJ₀ u, map_neg, LinearMap.neg_apply, sub_neg_eq_add]
  have hsub (x y : T) (ξ η : W) :
      inner ℂ ((Ω x y - Ω (J₀ x) (J₀ y)) ξ) η = -inner ℂ ξ ((Ω x y - Ω (J₀ x) (J₀ y)) η) := by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right]
    linear_combination hskew x y ξ η - hskew (J₀ x) (J₀ y) ξ η
  have hAB (ξ : W) := eq_zero_of_skewHermitian_pair (hsub u v) (hsub (J₀ u) v)
    (fun η ↦ by simpa [← hB] using LinearMap.congr_fun (h02 u v) η) ξ
  exact ⟨(sub_eq_zero.mp (LinearMap.ext fun ξ ↦ (hAB ξ).1)).symm,
    hB.trans (LinearMap.ext fun ξ ↦ (hAB ξ).2)⟩
end TauCeti

namespace CovariantDerivative
open TauCeti
section PureOneOneCurvature
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℂ (V y)] [FiberBundle F V]
  [VectorBundle ℝ F V] [IsContMDiffHermitianBundle I 2 F V]
  (j : SmoothAlmostComplexStructure I M) {cov : CovariantDerivative I F V}
  [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsHermitianCompatible) {x : M}
  {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
  (h02 : ∀ τ : Π y : M, V y, CMDiff ∞ (T% τ) → (cov.curvatureOperator X Y τ x -
    cov.curvatureOperator (fun y ↦ j y (X y)) (fun y ↦ j y (Y y)) τ x) +
    Complex.I • (cov.curvatureOperator (fun y ↦ j y (X y)) Y τ x +
      cov.curvatureOperator X (fun y ↦ j y (Y y)) τ x) = 0)
include hcov hX hY h02
/-- Fiberwise pure `(1,1)`-type of curvature under a smooth point-extension hypothesis at `x`. -/
theorem IsHermitianCompatible.curvatureOperator_pure_one_one_of_forall_exists [CompleteSpace E]
    (hext : ∀ u : V x, ∃ η : Π y : M, V y, CMDiff ∞ (T% η) ∧ η x = u)
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) :
    cov.curvatureOperator (fun y ↦ j y (X y)) (fun y ↦ j y (Y y)) σ x =
      cov.curvatureOperator X Y σ x ∧ cov.curvatureOperator (fun y ↦ j y (X y)) Y σ x +
        cov.curvatureOperator X (fun y ↦ j y (Y y)) σ x = 0 := by
  have hjX : CMDiff ∞ (T% (fun y ↦ j y (X y))) := j.contMDiff_apply (b := id) hX
  have hjY : CMDiff ∞ (T% (fun y ↦ j y (Y y))) := j.contMDiff_apply (b := id) hY
  set a := cov.curvatureOperator X Y σ x -
    cov.curvatureOperator (fun y ↦ j y (X y)) (fun y ↦ j y (Y y)) σ x
  set b := cov.curvatureOperator (fun y ↦ j y (X y)) Y σ x +
    cov.curvatureOperator X (fun y ↦ j y (Y y)) σ x
  obtain ⟨η, hη, hηx⟩ := hext (a - Complex.I • b)
  have hneg {U W : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) :=
    hcov.inner_curvatureOperator_eq_neg hU hW hη hσ x
  have h0 : inner ℂ ((cov.curvatureOperator X Y η x -
      cov.curvatureOperator (fun y ↦ j y (X y)) (fun y ↦ j y (Y y)) η x) +
      Complex.I • (cov.curvatureOperator (fun y ↦ j y (X y)) Y η x +
        cov.curvatureOperator X (fun y ↦ j y (Y y)) η x)) (σ x) = 0 := by
    rw [h02 η hη, inner_zero_left]
  rw [inner_add_left, inner_sub_left, inner_smul_left, inner_add_left, Complex.conj_I,
    hneg hX hY, hneg hjX hjY, hneg hjX hY, hneg hX hjY] at h0
  have hself : inner ℂ (η x) (a - Complex.I • b) = 0 := by
    simp only [a, b, inner_sub_right, inner_smul_right, inner_add_right]; linear_combination -h0
  rw [hηx, inner_self_eq_zero (𝕜 := ℂ)] at hself
  obtain ⟨ha, hb⟩ := eq_zero_of_add_I_smul_eq_zero (h02 σ hσ) hself
  exact ⟨(sub_eq_zero.mp ha).symm, hb⟩

/-- Fiberwise pure `(1,1)`-type of curvature on Hausdorff finite-dimensional bases. -/
theorem IsHermitianCompatible.curvatureOperator_pure_one_one [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) :
    cov.curvatureOperator (fun y ↦ j y (X y)) (fun y ↦ j y (Y y)) σ x =
      cov.curvatureOperator X Y σ x ∧ cov.curvatureOperator (fun y ↦ j y (X y)) Y σ x +
        cov.curvatureOperator X (fun y ↦ j y (Y y)) σ x = 0 :=
  hcov.curvatureOperator_pure_one_one_of_forall_exists j hX hY h02
    (fun u ↦ FiberBundle.exists_contMDiff_section_eq I F ∞ u) hσ
end PureOneOneCurvature
section GriffithsDefs
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  (P : Π x : M, V x →L[ℂ] V x) (cov : CovariantDerivative I F V)
/-- Projected subbundle covariant derivative `∇^S_X σ = P (∇_X (P σ))`. -/
def subbundleDeriv (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) : V x :=
  P x (cov (fun y ↦ P y (σ y)) x (X x))

/-- Definitional formula for `CovariantDerivative.subbundleDeriv`. -/
theorem subbundleDeriv_def (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    subbundleDeriv P cov X σ = fun x ↦ P x (cov (fun y ↦ P y (σ y)) x (X x)) := (rfl)

/-- Pointwise evaluation of `CovariantDerivative.subbundleDeriv`. -/
@[simp, grind =] theorem subbundleDeriv_apply (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x)
    (x : M) : subbundleDeriv P cov X σ x = P x (cov (fun y ↦ P y (σ y)) x (X x)) := (rfl)

/-- Curvature `R_{∇^S}(X, Y) σ = ∇^S_X (∇^S_Y σ) - ∇^S_Y (∇^S_X σ) - ∇^S_{[X, Y]} σ`. -/
def subbundleCurvature (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) : V x :=
  subbundleDeriv P cov X (subbundleDeriv P cov Y σ) x -
    subbundleDeriv P cov Y (subbundleDeriv P cov X σ) x -
    subbundleDeriv P cov (mlieBracket I X Y) σ x

/-- Definitional formula for `CovariantDerivative.subbundleCurvature`. -/
theorem subbundleCurvature_def (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    subbundleCurvature P cov X Y σ = fun x ↦ subbundleDeriv P cov X (subbundleDeriv P cov Y σ) x -
      subbundleDeriv P cov Y (subbundleDeriv P cov X σ) x -
      subbundleDeriv P cov (mlieBracket I X Y) σ x := (rfl)

/-- Pointwise evaluation of `CovariantDerivative.subbundleCurvature`. -/
@[simp, grind =] theorem subbundleCurvature_apply (X Y : Π x : M, TangentSpace I x)
    (σ : Π x : M, V x) (x : M) : subbundleCurvature P cov X Y σ x =
      subbundleDeriv P cov X (subbundleDeriv P cov Y σ) x -
        subbundleDeriv P cov Y (subbundleDeriv P cov X σ) x -
        subbundleDeriv P cov (mlieBracket I X Y) σ x := (rfl)

/-- Griffiths second fundamental form `β_X(σ) = (Id - P) (∇_X (P σ))`. -/
def secondFundamentalForm (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) : V x :=
  (ContinuousLinearMap.id ℂ (V x) - P x) (cov (fun y ↦ P y (σ y)) x (X x))

/-- Definitional formula for `CovariantDerivative.secondFundamentalForm`. -/
theorem secondFundamentalForm_def (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    secondFundamentalForm P cov X σ =
      fun x ↦ (ContinuousLinearMap.id ℂ (V x) - P x) (cov (fun y ↦ P y (σ y)) x (X x)) := (rfl)

/-- Pointwise evaluation of `CovariantDerivative.secondFundamentalForm`. -/
@[simp, grind =] theorem secondFundamentalForm_apply (X : Π x : M, TangentSpace I x)
    (σ : Π x : M, V x) (x : M) : secondFundamentalForm P cov X σ x =
      (ContinuousLinearMap.id ℂ (V x) - P x) (cov (fun y ↦ P y (σ y)) x (X x)) := (rfl)

/-- Complementary off-diagonal coupling `γ_X(σ) = P (∇_X ((Id - P) σ))`. -/
def complementSecondForm (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) : V x :=
  P x (cov (fun y ↦ (ContinuousLinearMap.id ℂ (V y) - P y) (σ y)) x (X x))

/-- Definitional formula for `CovariantDerivative.complementSecondForm`. -/
theorem complementSecondForm_def (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    complementSecondForm P cov X σ =
      fun x ↦ P x (cov (fun y ↦ (ContinuousLinearMap.id ℂ (V y) - P y) (σ y)) x (X x)) := (rfl)

/-- Pointwise evaluation of `CovariantDerivative.complementSecondForm`. -/
@[simp, grind =] theorem complementSecondForm_apply (X : Π x : M, TangentSpace I x)
    (σ : Π x : M, V x) (x : M) : complementSecondForm P cov X σ x =
      P x (cov (fun y ↦ (ContinuousLinearMap.id ℂ (V y) - P y) (σ y)) x (X x)) := (rfl)
end GriffithsDefs
section GriffithsTheorems
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {cov : CovariantDerivative I F V}
  (hcov : cov.IsHermitianCompatible) {P : Π x : M, V x →L[ℂ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y ((P y).restrictScalars ℝ)))
  (hidem : ∀ x u, P x (P x u) = P x u)
  (hsymm : ∀ x (u w : V x), inner ℂ (P x u) w = inner ℂ u (P x w))
include hP in
private theorem contMDiff_proj_apply {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) :
    CMDiff ∞ (T% (fun y ↦ P y (σ y))) :=
  ContMDiff.clm_bundle_apply (F₁ := F) (F₂ := F) (E₂ := V) hP hσ

include hP in
private theorem contMDiff_compl_apply {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) :
    CMDiff ∞ (T% (fun y ↦ (ContinuousLinearMap.id ℂ (V y) - P y) (σ y))) := by
  simpa [sub_apply] using hσ.sub_section (contMDiff_proj_apply hP hσ)
include hcov hP hidem hsymm
/-- Skew-adjoint off-diagonal coupling of `secondFundamentalForm` and `complementSecondForm`. -/
theorem IsHermitianCompatible.inner_secondFundamentalForm_add_complementSecondForm
    {X : Π x : M, TangentSpace I x} {σ τ : Π x : M, V x}
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) (x : M) :
    inner ℂ (secondFundamentalForm P cov X σ x) ((ContinuousLinearMap.id ℂ (V x) - P x) (τ x)) +
      inner ℂ (P x (σ x)) (complementSecondForm P cov X τ x) = 0 := by
  have hd := hcov ((contMDiff_proj_apply hP hσ).mdifferentiable (by simp) x)
    ((contMDiff_compl_apply hP hτ).mdifferentiable (by simp) x) (X x)
  rw [show (fun y ↦ inner ℂ (P y (σ y)) ((ContinuousLinearMap.id ℂ (V y) - P y) (τ y))) =
      fun _ ↦ (0 : ℂ) from funext fun y ↦ by
        rw [sub_apply, id_apply, inner_sub_right, ← hsymm y (P y (σ y)) (τ y), hidem, sub_self],
    mvfderiv_const, zero_apply] at hd
  have hQidem (w : V x) : (ContinuousLinearMap.id ℂ (V x) - P x)
      ((ContinuousLinearMap.id ℂ (V x) - P x) w) = (ContinuousLinearMap.id ℂ (V x) - P x) w := by
    simp [sub_apply, hidem]
  have hQsymm (u w : V x) : inner ℂ ((ContinuousLinearMap.id ℂ (V x) - P x) u) w =
      inner ℂ u ((ContinuousLinearMap.id ℂ (V x) - P x) w) := by
    simp only [sub_apply, id_apply, inner_sub_left, inner_sub_right, hsymm]
  rw [secondFundamentalForm_apply, complementSecondForm_apply, hQsymm, hQidem,
    ← hsymm x (P x (σ x)), hidem]; exact hd.symm
variable [IsManifold I ∞ M]
section CurvatureDecreasing
variable [ContMDiffCovariantDerivative cov ∞]
/-- Griffiths subbundle curvature identity for a smooth section `σ` lying in `im(P)`. -/
theorem IsHermitianCompatible.inner_subbundleCurvature_eq
    {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hσ : CMDiff ∞ (T% σ))
    (hPσ : ∀ y, P y (σ y) = σ y) (x : M) :
    inner ℂ (subbundleCurvature P cov X Y σ x) (σ x) =
      inner ℂ (cov.curvatureOperator X Y σ x) (σ x) +
      inner ℂ (secondFundamentalForm P cov Y σ x) (secondFundamentalForm P cov X σ x) -
      inner ℂ (secondFundamentalForm P cov X σ x) (secondFundamentalForm P cov Y σ x) := by
  have hstep (U W : Π y : M, TangentSpace I y) (hW : CMDiff ∞ (T% W)) :
      inner ℂ (cov (fun y ↦ cov σ y (W y)) x (U x)) (σ x) =
        inner ℂ (subbundleDeriv P cov U (subbundleDeriv P cov W σ) x) (σ x) -
        inner ℂ (secondFundamentalForm P cov W σ x) (secondFundamentalForm P cov U σ x) := by
    have hWσ := cov.contMDiff_apply hW hσ
    have hSW : CMDiff ∞ (T% (subbundleDeriv P cov W σ)) := by
      rw [show subbundleDeriv P cov W σ = fun y ↦ P y (cov σ y (W y)) from
        funext fun y ↦ by simp [subbundleDeriv_apply, hPσ]]; exact contMDiff_proj_apply hP hWσ
    have hβW : CMDiff ∞ (T% (secondFundamentalForm P cov W σ)) := by
      rw [show secondFundamentalForm P cov W σ =
          fun y ↦ (ContinuousLinearMap.id ℂ (V y) - P y) (cov σ y (W y)) from
        funext fun y ↦ by simp [secondFundamentalForm_apply, hPσ]]
      exact contMDiff_compl_apply hP hWσ
    have hPS : (fun y ↦ P y (subbundleDeriv P cov W σ y)) = subbundleDeriv P cov W σ :=
      funext fun y ↦ hidem y _
    have hQβ : (fun y ↦ (ContinuousLinearMap.id ℂ (V y) - P y) (secondFundamentalForm P cov W σ y))
        = secondFundamentalForm P cov W σ :=
      funext fun y ↦ by simp [secondFundamentalForm_apply, sub_apply, hidem]
    have h1 := hcov.inner_secondFundamentalForm_add_complementSecondForm hP hidem hsymm
      (X := U) hσ hβW x
    rw [congrFun hQβ x, hPσ x] at h1
    have hγ : inner ℂ (complementSecondForm P cov U (secondFundamentalForm P cov W σ) x) (σ x) =
        -inner ℂ (secondFundamentalForm P cov W σ x) (secondFundamentalForm P cov U σ x) :=
      (starRingEnd ℂ).injective <| by
        rw [inner_conj_symm, map_neg, inner_conj_symm]; exact eq_neg_of_add_eq_zero_right h1
    rw [show (fun y ↦ cov σ y (W y)) = subbundleDeriv P cov W σ + secondFundamentalForm P cov W σ
        from funext fun y ↦ by
          simp [Pi.add_apply, subbundleDeriv_apply, secondFundamentalForm_apply, hPσ],
      cov.isCovariantDerivativeOnUniv.add (hSW.mdifferentiable (by simp) x)
        (hβW.mdifferentiable (by simp) x), add_apply, inner_add_left,
      show inner ℂ (cov (subbundleDeriv P cov W σ) x (U x)) (σ x) =
        inner ℂ (subbundleDeriv P cov U (subbundleDeriv P cov W σ) x) (σ x) by
          rw [subbundleDeriv_apply, hPS, hsymm, hPσ x],
      show inner ℂ (cov (secondFundamentalForm P cov W σ) x (U x)) (σ x) =
        inner ℂ (complementSecondForm P cov U (secondFundamentalForm P cov W σ) x) (σ x) by
          rw [complementSecondForm_apply, hQβ, hsymm, hPσ x], hγ, sub_eq_add_neg]
  rw [subbundleCurvature_apply, curvatureOperator_apply]; simp only [inner_sub_left]
  rw [hstep X Y hY, hstep Y X hX, subbundleDeriv_apply P cov (mlieBracket I X Y) σ x,
    show (fun y ↦ P y (σ y)) = σ from funext hPσ, hsymm, hPσ x]; ring
variable (j : SmoothAlmostComplexStructure I M) {X : Π x : M, TangentSpace I x}
  {σ : Π x : M, V x} (hX : CMDiff ∞ (T% X)) (hσ : CMDiff ∞ (T% σ)) (hPσ : ∀ y, P y (σ y) = σ y)
  {x : M} (hhol : secondFundamentalForm P cov (fun y ↦ j y (X y)) σ x =
    Complex.I • secondFundamentalForm P cov X σ x)
include hX hσ hPσ hhol
/-- Griffiths curvature-decreasing identity along `(X, j X)` when `im(P)` is `∇^{0,1}`-invariant. -/
theorem IsHermitianCompatible.inner_I_smul_subbundleCurvature_eq :
    inner ℂ (Complex.I • subbundleCurvature P cov X (fun y ↦ j y (X y)) σ x) (σ x) =
      inner ℂ (Complex.I • cov.curvatureOperator X (fun y ↦ j y (X y)) σ x) (σ x) -
      (2 : ℂ) * (‖secondFundamentalForm P cov X σ x‖ : ℂ) ^ 2 := by
  have hjX : CMDiff ∞ (T% (fun y ↦ j y (X y))) := j.contMDiff_apply (b := id) hX
  have hcurv := hcov.inner_subbundleCurvature_eq hP hidem hsymm hX hjX hσ hPσ x
  rw [inner_smul_left, inner_smul_left, Complex.conj_I, hcurv, hhol, inner_smul_left,
    inner_smul_right, Complex.conj_I, inner_self_eq_norm_sq_to_K]
  linear_combination (2 * (‖secondFundamentalForm P cov X σ x‖ : ℂ) ^ 2) * Complex.I_mul_I

private theorem re_subbundleCurvature_sub_eq :
    (inner ℂ (Complex.I • subbundleCurvature P cov X (fun y ↦ j y (X y)) σ x) (σ x)).re =
      (inner ℂ (Complex.I • cov.curvatureOperator X (fun y ↦ j y (X y)) σ x) (σ x)).re -
      2 * ‖secondFundamentalForm P cov X σ x‖ ^ 2 := by
  have heq := congrArg Complex.re
    (hcov.inner_I_smul_subbundleCurvature_eq hP hidem hsymm j hX hσ hPσ hhol)
  have hre : ((2 : ℂ) * (‖secondFundamentalForm P cov X σ x‖ : ℂ) ^ 2).re =
      2 * ‖secondFundamentalForm P cov X σ x‖ ^ 2 := by norm_cast
  rwa [Complex.sub_re, hre] at heq

/-- Real-part curvature-decreasing inequality for `∇^{0,1}`-invariant subbundles. -/
theorem IsHermitianCompatible.re_inner_I_smul_subbundleCurvature_le :
    (inner ℂ (Complex.I • subbundleCurvature P cov X (fun y ↦ j y (X y)) σ x) (σ x)).re ≤
      (inner ℂ (Complex.I • cov.curvatureOperator X (fun y ↦ j y (X y)) σ x) (σ x)).re := by
  have heq := re_subbundleCurvature_sub_eq hcov hP hidem hsymm j hX hσ hPσ hhol
  linarith [sq_nonneg ‖secondFundamentalForm P cov X σ x‖]

/-- Equality in curvature decreasing holds at `(X, σ, x)` iff `secondFundamentalForm P cov X σ x`
vanishes. -/
theorem IsHermitianCompatible.re_inner_I_smul_subbundleCurvature_eq_iff :
    (inner ℂ (Complex.I • subbundleCurvature P cov X (fun y ↦ j y (X y)) σ x) (σ x)).re =
      (inner ℂ (Complex.I • cov.curvatureOperator X (fun y ↦ j y (X y)) σ x) (σ x)).re ↔
      secondFundamentalForm P cov X σ x = 0 := by
  have heq := re_subbundleCurvature_sub_eq hcov hP hidem hsymm j hX hσ hPσ hhol
  refine ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun h ↦ ?_⟩
  rw [heq, h, norm_zero]; ring
end CurvatureDecreasing
section OrthogonalSplitting
variable (j : SmoothAlmostComplexStructure I M) {X : Π x : M, TangentSpace I x} {x : M}
  (hβhol : ∀ τ : Π y : M, V y, CMDiff ∞ (T% τ) →
    secondFundamentalForm P cov (fun y ↦ j y (X y)) τ x =
      Complex.I • secondFundamentalForm P cov X τ x)
  (hγhol : ∀ τ : Π y : M, V y, CMDiff ∞ (T% τ) →
    complementSecondForm P cov (fun y ↦ j y (X y)) τ x =
      Complex.I • complementSecondForm P cov X τ x)
include hβhol hγhol
/-- Holomorphic orthogonal splitting of `cov` when both `im(P)` and `im(Id - P)` are
`∇^{0,1}`-invariant and smooth sections realize all fiber vectors at `x`. -/
theorem IsHermitianCompatible.subbundle_orthogonal_splitting_of_forall_exists
    (hext : ∀ u : V x, ∃ η : Π y : M, V y, CMDiff ∞ (T% η) ∧ η x = u)
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) :
    secondFundamentalForm P cov X σ x = 0 ∧ complementSecondForm P cov X σ x = 0 ∧
      cov σ x (X x) = subbundleDeriv P cov X σ x + (ContinuousLinearMap.id ℂ (V x) - P x)
        (cov (fun y ↦ (ContinuousLinearMap.id ℂ (V y) - P y) (σ y)) x (X x)) := by
  have hpair (s t : Π y : M, V y) (hs : CMDiff ∞ (T% s)) (ht : CMDiff ∞ (T% t)) :
      inner ℂ (secondFundamentalForm P cov X s x)
          ((ContinuousLinearMap.id ℂ (V x) - P x) (t x)) = 0 ∧
        inner ℂ (P x (s x)) (complementSecondForm P cov X t x) = 0 := by
    have h1 := hcov.inner_secondFundamentalForm_add_complementSecondForm hP hidem hsymm
      (X := X) hs ht x
    have h2 := hcov.inner_secondFundamentalForm_add_complementSecondForm hP hidem hsymm
      (X := fun y ↦ j y (X y)) hs ht x
    rw [hβhol s hs, hγhol t ht, inner_smul_left, inner_smul_right, Complex.conj_I] at h2
    set u := inner ℂ (secondFundamentalForm P cov X s x)
      ((ContinuousLinearMap.id ℂ (V x) - P x) (t x))
    set w := inner ℂ (P x (s x)) (complementSecondForm P cov X t x)
    have hu : (2 : ℂ) * u = 0 := by
      linear_combination h1 + Complex.I * h2 + (u - w) * Complex.I_mul_I
    have hw : (2 : ℂ) * w = 0 := by
      linear_combination h1 - Complex.I * h2 + (w - u) * Complex.I_mul_I
    exact ⟨(mul_eq_zero.mp hu).resolve_left two_ne_zero,
      (mul_eq_zero.mp hw).resolve_left two_ne_zero⟩
  obtain ⟨τ, hτ, hτx⟩ := hext (secondFundamentalForm P cov X σ x)
  have hβ0 : secondFundamentalForm P cov X σ x = 0 := by
    have h0 := (hpair σ τ hσ hτ).1
    rwa [hτx, show (ContinuousLinearMap.id ℂ (V x) - P x) (secondFundamentalForm P cov X σ x) =
      secondFundamentalForm P cov X σ x by simp [secondFundamentalForm_apply, sub_apply, hidem],
      inner_self_eq_zero (𝕜 := ℂ)] at h0
  obtain ⟨ρ, hρ, hρx⟩ := hext (complementSecondForm P cov X σ x)
  have hγ0 : complementSecondForm P cov X σ x = 0 := by
    have h0 := (hpair ρ σ hρ hσ).2
    rwa [hρx, show P x (complementSecondForm P cov X σ x) = complementSecondForm P cov X σ x by
      simp [complementSecondForm_apply, hidem], inner_self_eq_zero (𝕜 := ℂ)] at h0
  refine ⟨hβ0, hγ0, ?_⟩
  let σP : Π y : M, V y := fun y ↦ P y (σ y)
  let σQ : Π y : M, V y := fun y ↦ (ContinuousLinearMap.id ℂ (V y) - P y) (σ y)
  conv_lhs => rw [show σ = σP + σQ from funext fun y ↦ by simp [σP, σQ, Pi.add_apply, sub_apply]]
  rw [cov.isCovariantDerivativeOnUniv.add
    ((contMDiff_proj_apply hP hσ).mdifferentiable (by simp) x)
    ((contMDiff_compl_apply hP hσ).mdifferentiable (by simp) x), add_apply,
    show cov σP x (X x) = subbundleDeriv P cov X σ x by
      simpa only [σP, secondFundamentalForm_apply, subbundleDeriv_apply, sub_apply, id_apply,
        sub_eq_zero] using hβ0,
    ← show cov σQ x (X x) = (ContinuousLinearMap.id ℂ (V x) - P x) (cov σQ x (X x)) by
      rw [sub_apply, id_apply, show P x (cov σQ x (X x)) = complementSecondForm P cov X σ x from
        rfl, hγ0, sub_zero]]

/-- Holomorphic orthogonal splitting of `cov` on Hausdorff finite-dimensional bases. -/
theorem IsHermitianCompatible.subbundle_orthogonal_splitting [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) :
    secondFundamentalForm P cov X σ x = 0 ∧ complementSecondForm P cov X σ x = 0 ∧
      cov σ x (X x) = subbundleDeriv P cov X σ x + (ContinuousLinearMap.id ℂ (V x) - P x)
        (cov (fun y ↦ (ContinuousLinearMap.id ℂ (V y) - P y) (σ y)) x (X x)) :=
  hcov.subbundle_orthogonal_splitting_of_forall_exists hP hidem hsymm j hβhol hγhol
    (fun u ↦ FiberBundle.exists_contMDiff_section_eq I F ∞ u) hσ
end OrthogonalSplitting
end GriffithsTheorems
end CovariantDerivative

namespace TauCeti
open CovariantDerivative SmoothAlmostComplexStructure
open scoped InnerProductSpace TauCeti.ComplexManifold
private abbrev E₂ := EuclideanSpace ℂ (Fin 2)

private abbrev trivCov₂ := CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) E₂

/-- The canonical flat connection on `Bundle.Trivial ℂ (EuclideanSpace ℂ (Fin 2))` is a Chern
connection for the standard Hermitian inner product and its own `(0,1)`-part. -/
theorem isChernConnection_trivial_euclideanTwo :
    (CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ)
        (EuclideanSpace ℂ (Fin 2))).IsChernConnection (ofComplexManifold ℂ ℂ)
      (fun σ z ↦ (ofComplexManifold ℂ ℂ).zeroOnePart
        (CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) (EuclideanSpace ℂ (Fin 2)) σ z)) := by
  have htriv {σ : Π _ : ℂ, Bundle.Trivial ℂ E₂ 0} {z : ℂ}
      (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E₂))
        (fun w ↦ TotalSpace.mk' E₂ (E := Bundle.Trivial ℂ E₂) w (σ w)) z) :
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E₂) σ z := by
    simpa only [mdifferentiableAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hσ
  refine ⟨fun σ z hσ ↦ ?_, fun z σ τ hσ hτ v ↦ ?_, fun _ _ _ ↦ rfl⟩
  · rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply]
    exact TauCeti.mvfderiv_const_smul (htriv hσ) Complex.I
  · rw [CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply,
      TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply]
    exact (fderiv_inner_apply (𝕜 := ℂ) (htriv hσ).differentiableAt
      (htriv hτ).differentiableAt (v : ℂ)).trans (add_comm _ _)

/-- For a smooth nowhere-vanishing map $s : E \to F$ from a real normed space $E$ into a
finite-dimensional complex inner product space $F$, the rank-one orthogonal projection
$x \mapsto \mathrm{proj}_{\mathbb{C} s(x)}$ defines a smooth section of the real endomorphism
bundle of `Bundle.Trivial E F`. -/
theorem contMDiff_starProjection_span_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {s : E → F} (hs : ContDiff ℝ ∞ s) (hne : ∀ x, s x ≠ 0) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F)
        (E := fun w : E ↦ Bundle.Trivial E F w →L[ℝ] Bundle.Trivial E F w)
        x (((ℂ ∙ s x).starProjection).restrictScalars ℝ)) := by
  let _ : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hne' : ∀ x, ‖s x‖ ^ 2 ≠ 0 := fun x ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne x))
  have hL : ContDiff ℝ ∞ fun x ↦ ((ℂ ∙ s x).starProjection).restrictScalars ℝ :=
    contDiff_clm_apply_iff.mpr fun u ↦ by
      have hc : ContDiff ℝ ∞ (fun x : E ↦ inner ℂ (s x) u / ((‖s x‖ ^ 2 : ℝ) : ℂ)) := by
        rw [show (fun x : E ↦ inner ℂ (s x) u / ((‖s x‖ ^ 2 : ℝ) : ℂ)) =
          fun x ↦ inner ℂ (s x) u * (((‖s x‖ ^ 2)⁻¹ : ℝ) : ℂ) from
            funext fun x ↦ by rw [Complex.ofReal_inv, div_eq_mul_inv]]
        exact (hs.inner ℂ contDiff_const).mul
          (Complex.ofRealCLM.contDiff.comp ((hs.norm_sq ℂ).inv hne'))
      rw [show (fun x : E ↦ ((ℂ ∙ s x).starProjection).restrictScalars ℝ u) =
        fun x ↦ (inner ℂ (s x) u / ((‖s x‖ ^ 2 : ℝ) : ℂ)) • s x from
          funext fun x ↦ Submodule.starProjection_singleton ℂ (v := s x) u]
      exact hc.smul hs
  exact fun x ↦ (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id,
    hL.contMDiff.contMDiffAt.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun w ↦ by
      simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization]
      exact (((ℂ ∙ s w).starProjection).restrictScalars ℝ).id_comp.trans
        (((ℂ ∙ s w).starProjection).restrictScalars ℝ).comp_id⟩

private theorem starProj_props {s : ℂ → E₂} (hs : ContDiff ℝ ∞ s) (hne : ∀ z, s z ≠ 0) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E₂ →L[ℝ] E₂)) ∞
      (fun z ↦ TotalSpace.mk' (E₂ →L[ℝ] E₂)
        (E := fun w : ℂ ↦ Bundle.Trivial ℂ E₂ w →L[ℝ] Bundle.Trivial ℂ E₂ w)
        z (((ℂ ∙ s z).starProjection).restrictScalars ℝ)) ∧
    (∀ z u, (ℂ ∙ s z).starProjection ((ℂ ∙ s z).starProjection u) = (ℂ ∙ s z).starProjection u) ∧
    ∀ z (u w : E₂), inner ℂ ((ℂ ∙ s z).starProjection u) w =
      inner ℂ u ((ℂ ∙ s z).starProjection w) :=
  ⟨contMDiff_starProjection_span_singleton hs hne,
    fun z u ↦ DFunLike.congr_fun (ℂ ∙ s z).isIdempotentElem_starProjection.eq u,
    fun z u w ↦ Submodule.inner_starProjection_left_eq_right (ℂ ∙ s z) u w⟩

/-- Non-vacuity and sharpness witnesses on `Bundle.Trivial ℂ (EuclideanSpace ℂ (Fin 2))`. -/
theorem exists_nontrivial_chernConnection_and_secondFundamentalForm_witnesses :
    let F₂ := EuclideanSpace ℂ (Fin 2)
    let c₀ := CovariantDerivative.trivial (I := 𝓘(ℝ, ℂ)) (M := ℂ) F₂
    Nontrivial ℂ ∧ (∃ P₀ : Π _ : ℂ, F₂ →L[ℂ] F₂,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F₂ →L[ℝ] F₂)) ∞
      (fun z ↦ TotalSpace.mk' (F₂ →L[ℝ] F₂) (E := fun w ↦ Bundle.Trivial ℂ F₂ w →L[ℝ]
        Bundle.Trivial ℂ F₂ w) z ((P₀ z).restrictScalars ℝ)) ∧ (∀ z u, P₀ z (P₀ z u) = P₀ z u) ∧
      (∀ z (u w : F₂), inner ℂ (P₀ z u) w = inner ℂ u (P₀ z w)) ∧
      ∀ X σ z, secondFundamentalForm P₀ c₀ X σ z = 0) ∧
    (∃ (P₁ : Π _ : ℂ, F₂ →L[ℂ] F₂) (X : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z) (σ : ℂ → F₂),
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F₂ →L[ℝ] F₂)) ∞ (fun z ↦ TotalSpace.mk' (F₂ →L[ℝ] F₂)
        (E := fun w ↦ Bundle.Trivial ℂ F₂ w →L[ℝ] Bundle.Trivial ℂ F₂ w) z
        ((P₁ z).restrictScalars ℝ)) ∧ (∀ z u, P₁ z (P₁ z u) = P₁ z u) ∧
      (∀ z (u w : F₂), inner ℂ (P₁ z u) w = inner ℂ u (P₁ z w)) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (T% X) ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F₂)) ∞
        (fun z ↦ TotalSpace.mk' F₂ (E := Bundle.Trivial ℂ F₂) z (σ z)) ∧ (∀ z, P₁ z (σ z) = σ z) ∧
      secondFundamentalForm P₁ c₀ X σ 0 ≠ 0) ∧
    ∃ cov' : CovariantDerivative 𝓘(ℝ, ℂ) F₂ (Bundle.Trivial ℂ F₂), ¬ cov'.IsHermitianCompatible ∧
      ∀ dbar, ¬ cov'.IsChernConnection (ofComplexManifold ℂ ℂ) dbar := by
  let e₀ : E₂ := EuclideanSpace.single 0 1; let e₁ : E₂ := EuclideanSpace.single 1 1
  have h10 : inner ℂ e₀ e₀ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have he₀ : e₀ ≠ 0 := fun h ↦ by simp [h] at h10
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · let p₀ : E₂ →L[ℂ] E₂ := (ℂ ∙ e₀).starProjection
    rcases starProj_props contDiff_const (fun _ ↦ he₀) with ⟨hp₀, hid₀, hsym₀⟩
    refine ⟨fun _ ↦ p₀, hp₀, hid₀, hsym₀, fun X σ z ↦ ?_⟩
    by_cases hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E₂) (p₀ ∘ σ) z
    · have hcomp := (p₀.restrictScalars ℝ).mvfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) hσ (X z)
      change mvfderiv 𝓘(ℝ, ℂ) (p₀ ∘ (p₀ ∘ σ)) z (X z) =
        p₀ (mvfderiv 𝓘(ℝ, ℂ) (p₀ ∘ σ) z (X z)) at hcomp
      rw [show p₀ ∘ (p₀ ∘ σ) = p₀ ∘ σ from funext fun w ↦ hid₀ w (σ w)] at hcomp
      simp only [secondFundamentalForm_apply, CovariantDerivative.trivial_apply, sub_apply,
        id_apply, Function.comp_def] at hcomp ⊢; exact sub_eq_zero.mpr hcomp
    · have h0 : mvfderiv 𝓘(ℝ, ℂ) (fun w ↦ p₀ (σ w)) z = 0 :=
        mvfderiv_zero_of_not_mdifferentiableAt hσ
      rw [secondFundamentalForm_apply, CovariantDerivative.trivial_apply, h0]; simp
  · let s : ℂ → E₂ := fun z ↦ e₀ + z • e₁
    let P₁ : Π _ : ℂ, E₂ →L[ℂ] E₂ := fun z ↦ (ℂ ∙ s z).starProjection
    have hs_smooth : ContDiff ℝ ∞ s := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hs_ne : ∀ z, s z ≠ 0 := fun z h ↦ by
      have h0 : (s z).ofLp 0 = 1 := by
        change (e₀ + z • e₁).ofLp 0 = 1; rw [PiLp.add_apply, PiLp.smul_apply]; simp [e₀, e₁]
      simp [h] at h0
    let X₁ : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z := fun _ ↦ (1 : ℂ)
    rcases starProj_props hs_smooth hs_ne with ⟨hp₁, hid₁, hsym₁⟩
    have hs_eq : ∀ z, P₁ z (s z) = s z := fun z ↦
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self (s z))
    refine ⟨P₁, X₁, s, hp₁, hid₁, hsym₁, fun z ↦ by
      rw [contMDiffAt_section_iff]; simp only [trivializationAt_model_space_apply]
      exact contMDiffAt_const,
      fun z ↦ by simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply] using hs_smooth.contMDiff.contMDiffAt, hs_eq, ?_⟩
    have hd : HasFDerivAt s ((ContinuousLinearMap.id ℝ ℂ).smulRight e₁) 0 := by
      simpa [s] using (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).smul_const e₁
    have hm : mvfderiv 𝓘(ℝ, ℂ) s 0 (X₁ 0) = e₁ := by
      rw [TauCeti.mvfderiv_eq_fderiv_apply, hd.fderiv]; simp [X₁]
    have hp0 : P₁ 0 e₁ = 0 := by
      have horth : inner ℂ e₀ e₁ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
      simp [P₁, s, Submodule.starProjection_singleton, horth]
    rw [secondFundamentalForm_apply, funext hs_eq, CovariantDerivative.trivial_apply, hm, sub_apply,
      id_apply, hp0, sub_zero]
    intro he₁; have h1 : inner ℂ e₁ e₁ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
    simp [he₁] at h1
  · let A : Π z : ℂ, Bundle.Trivial ℂ E₂ z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
        Bundle.Trivial ℂ E₂ z := fun _ ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ E₂ Complex.reCLM
    let cov' := trivCov₂.addOneForm A
    have hnot : ¬ cov'.IsHermitianCompatible := fun hcompat ↦ by
      have hconst : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E₂))
          (fun z : ℂ ↦ TotalSpace.mk' E₂ (E := Bundle.Trivial ℂ E₂) z e₀) 0 := by
        simpa only [mdifferentiableAt_section_iff, Trivial.fiberBundle_trivializationAt',
          Trivial.trivialization_apply] using mdifferentiableAt_const
      let v₀ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (1 : ℂ)
      have h0 := hcompat hconst hconst v₀
      have hrhs : cov' (fun _ : ℂ ↦ e₀) 0 v₀ = e₀ := by
        rw [CovariantDerivative.addOneForm_apply, add_apply, CovariantDerivative.trivial_apply,
          mvfderiv_const, zero_apply, zero_add]; change Complex.reCLM.smulRight e₀ 1 = e₀; simp
      rw [show mvfderiv 𝓘(ℝ, ℂ) (fun _ : ℂ ↦ inner ℂ e₀ e₀) 0 v₀ = 0 by simp [mvfderiv_const],
        hrhs, h10] at h0; norm_num at h0
    exact ⟨cov', hnot, fun _ hchern ↦ hnot hchern.isHermitianCompatible⟩
end TauCeti
