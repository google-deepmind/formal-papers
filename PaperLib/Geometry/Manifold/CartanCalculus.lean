module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.VectorField.Derivation

import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Smooth Cartan Calculus and `C^∞(M, ℝ)`-Module Structure on Differential Forms

On a `C^∞` real manifold `M` modeled on a real normed space `E`, smooth differential forms
`SmoothForm I M F k` carry a `C^∞⟮I, M; ℝ⟯`-module structure, a Kähler-to-de Rham comparison map on
one-forms, and bundled interior-product and Lie-derivative operators obeying Cartan's calculus:

1. **`C^∞(M, ℝ)`-module structure and degree-one evaluation**: pointwise scalar multiplication
   `SmoothForm.instModuleContMDiffMap`, the `C^∞⟮I, M; ℝ⟯`-linear identification
   `SmoothForm.degreeOneContMDiffLinearEquiv`, the linear embedding
   `SmoothForm.ofFunctionLinearMap`, and smooth pairing `SmoothForm.evalVectorField` of one-forms
   with vector fields.
2. **Kähler–de Rham comparison**: `SmoothForm.extDerivDerivation` and the universal
   `C^∞⟮I, M; ℝ⟯`-linear comparison map `SmoothForm.kaehlerToSmoothOneForm`.
3. **Bundled interior product and Lie derivative**: `SmoothForm.interior`, `SmoothForm.lieDeriv`,
   Cartan's magic formula `SmoothForm.lieDeriv_eq_interior_mextDeriv_add`, commutativity with `d`
   (`SmoothForm.mextDerivₗ_lieDeriv`), derivation law `[L_X, ι_Y] = ι_{[X, Y]}`
   (`SmoothForm.lieDeriv_interior`), commutator identity `[L_X, L_Y] = L_{[X, Y]}`
   (`SmoothForm.lieDeriv_lieDeriv_sub`), function Leibniz rule
   (`SmoothForm.lieDeriv_smul_contMDiffMap`), and locality
   `TauCeti.mlieDerivForm_congr_of_eventuallyEq`.

## Main declarations

- `TauCeti.SmoothForm.instSMulContMDiffMap`, `TauCeti.SmoothForm.instModuleContMDiffMap`,
  `TauCeti.SmoothForm.degreeOneContMDiffLinearEquiv`, `TauCeti.SmoothForm.ofFunctionLinearMap`,
  `TauCeti.SmoothForm.evalVectorField`.
- `TauCeti.SmoothForm.extDerivDerivation`, `TauCeti.SmoothForm.kaehlerToSmoothOneForm`,
  `TauCeti.SmoothForm.degreeOneEquiv_mextDeriv_ofFunction`.
- `TauCeti.SmoothForm.interior`, `TauCeti.SmoothForm.interior_self`,
  `TauCeti.SmoothForm.interior_swap`.
- `TauCeti.SmoothForm.lieDeriv`, `TauCeti.SmoothForm.lieDeriv_eq_interior_mextDeriv_add`,
  `TauCeti.SmoothForm.lieDeriv_zero_eq_interior_mextDeriv`,
  `TauCeti.SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed`,
  `TauCeti.SmoothForm.mextDerivₗ_lieDeriv`, `TauCeti.SmoothForm.lieDeriv_apply_one`,
  `TauCeti.SmoothForm.lieDeriv_interior`, `TauCeti.SmoothForm.lieDeriv_lieDeriv_sub`,
  `TauCeti.SmoothForm.lieDeriv_smul_contMDiffMap`.
- `TauCeti.mlieDerivForm_congr_of_eventuallyEq`.
-/

public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### `C^∞(M, ℝ)`-module structure, degree-one evaluation, and Kähler comparison -/

namespace TauCeti.SmoothForm

section ModuleStructure
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Pointwise scalar multiplication of smooth differential forms by smooth real functions. -/
noncomputable instance instSMulContMDiffMap : SMul C^∞⟮I, M; ℝ⟯ (SmoothForm I M F k) :=
  ⟨fun f φ ↦ funSMulₗ f φ⟩

/-- Underlying rough form of scalar multiplication by a smooth real function. -/
@[simp, grind =] theorem coe_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M F k) :
    ((f • φ : SmoothForm I M F k) : RoughForm I M F k) = fun x ↦ f x • φ.val x := coe_funSMulₗ f φ

/-- Pointwise evaluation of scalar multiplication of a smooth form by a smooth function. -/
@[grind =] theorem smul_contMDiffMap_apply (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M F k) (x : M)
    (v : Fin k → TangentSpace I x) : (f • φ).val x v = f x • φ.val x v := by
  rw [coe_smul_contMDiffMap, smul_apply]

/-- Smooth fixed-coefficient `k`-forms form a module over `C^∞⟮I, M; ℝ⟯`. -/
noncomputable instance instModuleContMDiffMap : Module C^∞⟮I, M; ℝ⟯ (SmoothForm I M F k) where
  one_smul φ := Subtype.ext <| (coe_funSMulₗ 1 φ).trans <| funext fun x ↦ one_smul ℝ (φ.val x)
  mul_smul f g φ := Subtype.ext <| by
    rw [coe_smul_contMDiffMap, coe_smul_contMDiffMap, coe_smul_contMDiffMap]
    exact funext fun x ↦ mul_smul (f x) (g x) (φ.val x)
  smul_zero f := (funSMulₗ f).map_zero
  smul_add f φ ψ := (funSMulₗ f).map_add φ ψ
  add_smul f g φ := Subtype.ext <| by
    rw [coe_smul_contMDiffMap, add_toRoughForm, coe_smul_contMDiffMap, coe_smul_contMDiffMap]
    exact funext fun x ↦ add_smul (f x) (g x) (φ.val x)
  zero_smul φ := Subtype.ext <| (coe_funSMulₗ 0 φ).trans <| funext fun x ↦ zero_smul ℝ (φ.val x)

/-- Real and `C^∞⟮I, M; ℝ⟯` scalar multiplications on `SmoothForm I M F k` form a tower. -/
instance instIsScalarTowerContMDiffMap : IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ (SmoothForm I M F k) where
  smul_assoc r f φ := Subtype.ext <| by
    rw [coe_smul_contMDiffMap, smul_toRoughForm, coe_smul_contMDiffMap]
    exact funext fun x ↦ mul_smul r (f x) (φ.val x)

/-- Real scalar multiplication commutes with `C^∞⟮I, M; ℝ⟯`-multiplication on smooth forms. -/
instance instSMulCommClassContMDiffMap : SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ (SmoothForm I M F k) where
  smul_comm r f φ := Subtype.ext <| by
    rw [smul_toRoughForm, coe_smul_contMDiffMap, coe_smul_contMDiffMap, smul_toRoughForm]
    exact funext fun x ↦ smul_comm r (f x) (φ.val x)

/-- `degreeOneEquiv` preserves `C^∞⟮I, M; ℝ⟯`-scalar multiplication. -/
@[simp, grind =] theorem degreeOneEquiv_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M F 1) : degreeOneEquiv (f • α) = f • degreeOneEquiv α := by
  ext x v
  rw [degreeOneEquiv_apply_apply_vec, smul_contMDiffMap_apply, ContMDiffSection.smul_apply,
    smul_apply, degreeOneEquiv_apply_apply_vec]

/-- `degreeOneEquiv.symm` preserves `C^∞⟮I, M; ℝ⟯`-scalar multiplication. -/
@[simp, grind =] theorem degreeOneEquiv_symm_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I (E →L[ℝ] F) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] F)) :
    degreeOneEquiv.symm (f • s) = f • degreeOneEquiv.symm s :=
  degreeOneEquiv.injective <| by
    rw [degreeOneEquiv.apply_symm_apply, degreeOneEquiv_smul_contMDiffMap,
      degreeOneEquiv.apply_symm_apply]

/-- `C^∞⟮I, M; ℝ⟯`-linear equivalence identifying smooth `F`-valued one-forms with smooth
sections of `Hom(TM, F)`. -/
noncomputable def degreeOneContMDiffLinearEquiv :
    SmoothForm I M F 1 ≃ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] F⟯ where
  toFun := degreeOneEquiv
  invFun := degreeOneEquiv.symm
  map_add' := degreeOneEquiv.map_add
  map_smul' := degreeOneEquiv_smul_contMDiffMap
  left_inv := degreeOneEquiv.left_inv
  right_inv := degreeOneEquiv.right_inv

/-- Forward evaluation of `degreeOneContMDiffLinearEquiv` agrees with `degreeOneEquiv`. -/
@[simp, grind =] theorem degreeOneContMDiffLinearEquiv_apply (α : SmoothForm I M F 1) :
    degreeOneContMDiffLinearEquiv α = degreeOneEquiv α := by rfl

/-- Inverse evaluation of `degreeOneContMDiffLinearEquiv` agrees with `degreeOneEquiv.symm`. -/
@[simp, grind =] theorem degreeOneContMDiffLinearEquiv_symm_apply
    (s : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] F⟯) :
    degreeOneContMDiffLinearEquiv.symm s = degreeOneEquiv.symm s := by rfl

end ModuleStructure

section RealOneFormEval
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Embedding of smooth real functions as smooth `0`-forms, bundled as an `ℝ`-linear map. -/
noncomputable def ofFunctionLinearMap : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] SmoothForm I M ℝ 0 where
  toFun := SmoothForm.ofFunction
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by
    ext _; simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by
    ext _; simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]

/-- Evaluation of `ofFunctionLinearMap` agrees with `SmoothForm.ofFunction`. -/
@[simp, grind =] theorem ofFunctionLinearMap_apply (f : C^∞⟮I, M; ℝ⟯) :
    ofFunctionLinearMap f = SmoothForm.ofFunction f := by rfl

/-- Smooth pointwise pairing `x ↦ α_x(Y(x))` of a smooth real one-form `α` with a smooth vector
field `Y`. -/
noncomputable def evalVectorField (α : SmoothForm I M ℝ 1)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ degreeOneEquiv α x (Y x), fun z ↦ by
    have hz := ((degreeOneEquiv α).contMDiff z).clm_bundle_apply
      (E₂ := Bundle.Trivial M ℝ) (Y.contMDiff z)
    rw [contMDiffAt_section_iff] at hz
    simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply] using hz⟩

/-- Pointwise evaluation formula `evalVectorField α Y x = degreeOneEquiv α x (Y x)`. -/
@[simp, grind =] theorem evalVectorField_apply (α : SmoothForm I M ℝ 1)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    evalVectorField α Y x = degreeOneEquiv α x (Y x) := by rfl

/-- Pairing the zero one-form with any vector field vanishes. -/
@[simp, grind =] theorem evalVectorField_zero_left
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField (0 : SmoothForm I M ℝ 1) Y = 0 :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
      zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- Pairing any one-form with the zero vector field vanishes. -/
@[simp, grind =] theorem evalVectorField_zero_right (α : SmoothForm I M ℝ 1) :
    evalVectorField α 0 = 0 :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero,
      ContMDiffMap.coe_zero, Pi.zero_apply]

/-- Left additivity of `evalVectorField` in the one-form slot. -/
@[simp, grind =] theorem evalVectorField_add_left (α β : SmoothForm I M ℝ 1)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField (α + β) Y = evalVectorField α Y + evalVectorField β Y :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, map_add, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, ContMDiffMap.coe_add, Pi.add_apply, evalVectorField_apply,
      evalVectorField_apply]

/-- Right additivity of `evalVectorField` in the vector-field slot. -/
@[simp, grind =] theorem evalVectorField_add_right (α : SmoothForm I M ℝ 1)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField α (X + Y) = evalVectorField α X + evalVectorField α Y :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, ContMDiffSection.coe_add, Pi.add_apply, map_add,
      ContMDiffMap.coe_add, Pi.add_apply, evalVectorField_apply, evalVectorField_apply]

/-- Left negation law for `evalVectorField`. -/
@[simp, grind =] theorem evalVectorField_neg_left (α : SmoothForm I M ℝ 1)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField (-α) Y = -evalVectorField α Y :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, map_neg, ContMDiffSection.coe_neg, Pi.neg_apply,
      neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply, evalVectorField_apply]

/-- Right negation law for `evalVectorField`. -/
@[simp, grind =] theorem evalVectorField_neg_right (α : SmoothForm I M ℝ 1)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField α (-Y) = -evalVectorField α Y :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, ContMDiffSection.coe_neg, Pi.neg_apply, map_neg,
      ContMDiffMap.coe_neg, Pi.neg_apply, evalVectorField_apply]

/-- Left subtraction law for `evalVectorField`. -/
@[simp, grind =] theorem evalVectorField_sub_left (α β : SmoothForm I M ℝ 1)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField (α - β) Y = evalVectorField α Y - evalVectorField β Y := by
  rw [sub_eq_add_neg, evalVectorField_add_left, evalVectorField_neg_left, sub_eq_add_neg]

/-- Right subtraction law for `evalVectorField`. -/
@[simp, grind =] theorem evalVectorField_sub_right (α : SmoothForm I M ℝ 1)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField α (X - Y) = evalVectorField α X - evalVectorField α Y := by
  rw [sub_eq_add_neg, evalVectorField_add_right, evalVectorField_neg_right, sub_eq_add_neg]

/-- Left `ℝ`-scalar homogeneity of `evalVectorField`. -/
@[simp, grind =] theorem evalVectorField_smul_left (c : ℝ) (α : SmoothForm I M ℝ 1)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField (c • α) Y = c • evalVectorField α Y :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, evalVectorField_apply]

/-- Right `ℝ`-scalar homogeneity of `evalVectorField`. -/
@[simp, grind =] theorem evalVectorField_smul_right (c : ℝ) (α : SmoothForm I M ℝ 1)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField α (c • Y) = c • evalVectorField α Y :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul,
      ContMDiffMap.coe_smul, Pi.smul_apply, evalVectorField_apply]

/-- Left `C^∞⟮I, M; ℝ⟯`-linearity of `evalVectorField`. -/
@[simp, grind =] theorem evalVectorField_smul_contMDiffMap_left (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField (f • α) Y = f * evalVectorField α Y :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
      smul_apply, ContMDiffMap.coe_mul, Pi.mul_apply, evalVectorField_apply, smul_eq_mul]

/-- Right `C^∞⟮I, M; ℝ⟯`-linearity of `evalVectorField`. -/
@[simp, grind =] theorem evalVectorField_smul_contMDiffMap_right (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField α (f • Y) = f * evalVectorField α Y :=
  ContMDiffMap.ext fun x ↦ by
    rw [evalVectorField_apply, ContMDiffSection.smul_apply, map_smul, ContMDiffMap.coe_mul,
      Pi.mul_apply, evalVectorField_apply, smul_eq_mul]

end RealOneFormEval

section KaehlerUniversal
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exterior differentiation `f ↦ d f` bundled as an `ℝ`-derivation into `SmoothForm I M ℝ 1`. -/
noncomputable def extDerivDerivation : Derivation ℝ C^∞⟮I, M; ℝ⟯ (SmoothForm I M ℝ 1) where
  toLinearMap := (mextDerivₗ I 0).comp ofFunctionLinearMap
  map_one_eq_zero' := Subtype.ext <| by
    rw [LinearMap.comp_apply, mextDerivₗ_apply, ofFunctionLinearMap_apply,
      SmoothForm.coe_ofFunction, Submodule.coe_zero]
    funext x; ext v; have hvec : v = ![v 0] := funext fun j ↦ by fin_cases j; rfl
    have h1 : ⇑(1 : C^∞⟮I, M; ℝ⟯) = fun _ ↦ (1 : ℝ) := rfl
    rw [hvec, mextDeriv_ofFunction_apply, h1, mfderiv_const]; rfl
  leibniz' f g := Subtype.ext <| by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, add_toRoughForm,
      coe_smul_contMDiffMap, coe_smul_contMDiffMap, mextDerivₗ_apply, mextDerivₗ_apply,
      mextDerivₗ_apply, ofFunctionLinearMap_apply, ofFunctionLinearMap_apply,
      ofFunctionLinearMap_apply, SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction,
      SmoothForm.coe_ofFunction, ContMDiffMap.coe_mul]
    exact funext fun x ↦ mextDeriv_ofFunction_mul (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp))

/-- Evaluation formula `extDerivDerivation f = d (SmoothForm.ofFunction f)`. -/
@[simp, grind =] theorem extDerivDerivation_apply (f : C^∞⟮I, M; ℝ⟯) :
    extDerivDerivation f = mextDerivₗ I 0 (SmoothForm.ofFunction f) := by rfl

/-- Universal `C^∞⟮I, M; ℝ⟯`-linear comparison map sending `D ℝ C^∞⟮I, M; ℝ⟯ f` to `d f`. -/
noncomputable def kaehlerToSmoothOneForm : Ω[C^∞⟮I, M; ℝ⟯⁄ℝ] →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
  extDerivDerivation.liftKaehlerDifferential

/-- `kaehlerToSmoothOneForm` sends the Kähler differential `D f` to the smooth exterior derivative
`d f`. -/
@[simp, grind =] theorem kaehlerToSmoothOneForm_D (f : C^∞⟮I, M; ℝ⟯) :
    kaehlerToSmoothOneForm (KaehlerDifferential.D ℝ C^∞⟮I, M; ℝ⟯ f) =
      mextDerivₗ I 0 (SmoothForm.ofFunction f) :=
  Derivation.liftKaehlerDifferential_comp_D extDerivDerivation f

/-- Under `degreeOneEquiv`, the smooth exterior derivative of `f` agrees pointwise with
`mvfderiv I f x`. -/
theorem degreeOneEquiv_mextDeriv_ofFunction (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f)) x = mvfderiv I f x := by
  ext v; rw [degreeOneEquiv_apply_apply_vec, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
    mextDeriv_ofFunction_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]

end KaehlerUniversal

/-! ### Bundled interior product and Lie derivative on `SmoothForm` -/

section Interior
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Interior product of a smooth `(k + 1)`-form with a smooth vector field `X`, inserting `X` into
the first slot of `φ` and bundled as a smooth `k`-form. -/
noncomputable def interior (φ : SmoothForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : SmoothForm I M F k :=
  ⟨RoughForm.interior (F := F) (k := k) X φ.val,
    (φ.isSmoothForm.interior X.contMDiff).mem_smoothBundleForms⟩

/-- Underlying rough form of `φ.interior X`. -/
@[simp, grind =] theorem coe_interior (φ : SmoothForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (φ.interior X : RoughForm I M F k) =
      RoughForm.interior (F := F) (k := k) X (φ : RoughForm I M F (k + 1)) := by rfl

/-- Pointwise evaluation formula `(φ.interior X) x v = φ x (X x, v)`. -/
@[grind =] theorem interior_apply (φ : SmoothForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : Fin k → TangentSpace I x) :
    (φ.interior X).val x v = φ.val x (Matrix.vecCons (X x) v) := by
  rw [coe_interior, RoughForm.interior_apply]

/-- Contracting a smooth form with the zero vector field vanishes. -/
@[simp, grind =] theorem interior_zero_field (φ : SmoothForm I M F (k + 1)) : φ.interior 0 = 0 :=
  Subtype.ext <| by
    rw [coe_interior, Submodule.coe_zero]; exact RoughForm.interior_zero_field (F := F) φ.val

/-- Contracting the zero smooth form with any vector field vanishes. -/
@[simp, grind =] theorem interior_zero (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (0 : SmoothForm I M F (k + 1)).interior X = 0 :=
  Subtype.ext <| by rw [coe_interior, Submodule.coe_zero]; exact RoughForm.interior_zero (F := F) X

/-- Additivity of `SmoothForm.interior` in the vector-field argument. -/
@[simp, grind =] theorem interior_add_field (φ : SmoothForm I M F (k + 1))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    φ.interior (X + Y) = φ.interior X + φ.interior Y :=
  Subtype.ext <| by
    rw [coe_interior, add_toRoughForm, coe_interior, coe_interior, ContMDiffSection.coe_add]
    exact RoughForm.interior_add_field (F := F) X Y φ.val

/-- `ℝ`-scalar homogeneity of `SmoothForm.interior` in the vector-field argument. -/
@[simp, grind =] theorem interior_smul_field (c : ℝ) (φ : SmoothForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : φ.interior (c • X) = c • φ.interior X :=
  Subtype.ext <| by
    rw [coe_interior, smul_toRoughForm, coe_interior, ContMDiffSection.coe_smul]
    exact RoughForm.interior_smul_field (F := F) (fun _ ↦ c) X φ.val

/-- Negation law for `SmoothForm.interior` in the vector-field argument. -/
@[simp, grind =] theorem interior_neg_field (φ : SmoothForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : φ.interior (-X) = -φ.interior X := by
  rw [← neg_one_smul ℝ X, interior_smul_field, neg_one_smul ℝ]

/-- Subtraction law for `SmoothForm.interior` in the vector-field argument. -/
@[simp, grind =] theorem interior_sub_field (φ : SmoothForm I M F (k + 1))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    φ.interior (X - Y) = φ.interior X - φ.interior Y := by
  rw [sub_eq_add_neg, interior_add_field, interior_neg_field, sub_eq_add_neg]

/-- `C^∞⟮I, M; ℝ⟯`-linearity of `SmoothForm.interior` in the vector-field argument. -/
@[simp, grind =] theorem interior_smul_contMDiffMap_field (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M F (k + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    φ.interior (f • X) = f • φ.interior X :=
  Subtype.ext <| by
    rw [coe_interior, coe_smul_contMDiffMap, coe_interior,
      show ⇑(f • X) = fun x ↦ f x • X x from funext fun x ↦ ContMDiffSection.smul_apply f X x]
    exact RoughForm.interior_smul_field (F := F) f X φ.val

/-- Additivity of `SmoothForm.interior` in the form argument. -/
@[simp, grind =] theorem interior_add (φ ψ : SmoothForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (φ + ψ).interior X = φ.interior X + ψ.interior X :=
  Subtype.ext <| by
    rw [coe_interior, add_toRoughForm, add_toRoughForm, coe_interior, coe_interior]
    exact RoughForm.interior_add (F := F) X φ.val ψ.val

/-- Negation law for `SmoothForm.interior` in the form argument. -/
@[simp, grind =] theorem interior_neg (φ : SmoothForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : (-φ).interior X = -φ.interior X := by
  ext x v; simp

/-- Subtraction law for `SmoothForm.interior` in the form argument. -/
@[simp, grind =] theorem interior_sub (φ ψ : SmoothForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (φ - ψ).interior X = φ.interior X - ψ.interior X := by
  rw [sub_eq_add_neg, interior_add, interior_neg, sub_eq_add_neg]

/-- `ℝ`-scalar homogeneity of `SmoothForm.interior` in the form argument. -/
@[simp, grind =] theorem interior_smul (c : ℝ) (φ : SmoothForm I M F (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (c • φ).interior X = c • φ.interior X :=
  Subtype.ext <| by
    rw [coe_interior, smul_toRoughForm, smul_toRoughForm, coe_interior]
    exact RoughForm.interior_smul (F := F) c X φ.val

/-- `C^∞⟮I, M; ℝ⟯`-linearity of `SmoothForm.interior` in the form argument. -/
@[simp, grind =] theorem interior_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M F (k + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (f • φ).interior X = f • φ.interior X :=
  Subtype.ext <| by
    rw [coe_interior, coe_smul_contMDiffMap, coe_smul_contMDiffMap, coe_interior]
    exact RoughForm.interior_smul_pointwise (F := F) f X φ.val

/-- Repeated interior product by the same vector field vanishes: `ι_X (ι_X φ) = 0`. -/
@[simp, grind =] theorem interior_self (φ : SmoothForm I M F (k + 2))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : (φ.interior X).interior X = 0 :=
  Subtype.ext <| by
    rw [coe_interior, coe_interior, Submodule.coe_zero]
    exact RoughForm.interior_self (F := F) X φ.val

/-- Interior products by two smooth vector fields anticommute. -/
theorem interior_swap (φ : SmoothForm I M F (k + 2))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (φ.interior Y).interior X = -(φ.interior X).interior Y :=
  Subtype.ext <| by
    rw [coe_interior, coe_interior, neg_toRoughForm, coe_interior, coe_interior]
    exact RoughForm.interior_swap (F := F) X Y φ.val

end Interior

section LieDeriv
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lie derivative of smooth differential forms along a smooth vector field `X`, bundled as an
`ℝ`-linear endomorphism of `SmoothForm I M F k`. -/
noncomputable def lieDeriv {k : ℕ} (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F k where
  toFun φ := ⟨mlieDerivForm X (φ : RoughForm I M F k),
    SmoothForm.mlieDerivForm_mem_smoothBundleForms φ X.contMDiff⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦ mlieDerivForm_add
    (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt φ.val
      (φ.mdifferentiableAt x))
    (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt ψ.val
      (ψ.mdifferentiableAt x))
  map_smul' c φ := Subtype.ext <| mlieDerivForm_smul c φ.val

/-- Underlying rough form of `lieDeriv X φ`. -/
@[simp, grind =] theorem coe_lieDeriv {k : ℕ} (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M F k) :
    (lieDeriv X φ : RoughForm I M F k) = mlieDerivForm X (φ : RoughForm I M F k) := by rfl

/-- Cartan's magic formula `L_X φ = ι_X(dφ) + d(ι_X φ)` on positive-degree smooth forms. -/
theorem lieDeriv_eq_interior_mextDeriv_add {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M F (k + 1)) :
    lieDeriv X φ = (mextDerivₗ I (k + 1) φ).interior X + mextDerivₗ I k (φ.interior X) := by
  have hX : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)) :=
    X.contMDiff.mdifferentiable (by simp)
  apply Subtype.ext
  change mlieDerivForm X (φ : RoughForm I M F (k + 1)) =
    ((mextDerivₗ I (k + 1) φ).interior X : RoughForm I M F (k + 1)) +
      (mextDerivₗ I k (φ.interior X) : RoughForm I M F (k + 1))
  rw [SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add hX, coe_interior, mextDerivₗ_apply,
    mextDerivₗ_apply, coe_interior]

/-- Cartan's magic formula in degree zero: `L_X φ = ι_X(dφ)`. -/
theorem lieDeriv_zero_eq_interior_mextDeriv
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M F 0) :
    lieDeriv X φ = (mextDerivₗ I 0 φ).interior X := by
  apply Subtype.ext
  change mlieDerivForm X (φ : RoughForm I M F 0) =
    ((mextDerivₗ I 0 φ).interior X : RoughForm I M F 0)
  rw [mlieDerivForm_eq_interior_mextDeriv, coe_interior, mextDerivₗ_apply]

/-- On a closed smooth `(k + 1)`-form, `L_X φ = d(ι_X φ)`. -/
theorem lieDeriv_eq_mextDeriv_interior_of_isClosed {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {φ : SmoothForm I M F (k + 1)}
    (hφ : φ.IsClosed) : lieDeriv X φ = mextDerivₗ I k (φ.interior X) := by
  rw [lieDeriv_eq_interior_mextDeriv_add, (isClosed_iff_mextDerivₗ_eq_zero φ).mp hφ,
    interior_zero, zero_add]

/-- The Lie derivative along the zero vector field vanishes. -/
@[simp, grind =] theorem lieDeriv_zero_field {k : ℕ} (φ : SmoothForm I M F k) :
    lieDeriv 0 φ = 0 := by
  cases k with
  | zero => rw [lieDeriv_zero_eq_interior_mextDeriv, interior_zero_field]
  | succ k => rw [lieDeriv_eq_interior_mextDeriv_add, interior_zero_field, interior_zero_field,
      map_zero, add_zero]

/-- Additivity of `SmoothForm.lieDeriv` in the vector-field argument. -/
@[simp, grind =] theorem lieDeriv_add_field {k : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M F k) :
    lieDeriv (X + Y) φ = lieDeriv X φ + lieDeriv Y φ := by
  cases k with
  | zero => rw [lieDeriv_zero_eq_interior_mextDeriv, lieDeriv_zero_eq_interior_mextDeriv,
      lieDeriv_zero_eq_interior_mextDeriv, interior_add_field]
  | succ k => rw [lieDeriv_eq_interior_mextDeriv_add, lieDeriv_eq_interior_mextDeriv_add,
      lieDeriv_eq_interior_mextDeriv_add, interior_add_field, interior_add_field, map_add]; abel

/-- `ℝ`-scalar homogeneity of `SmoothForm.lieDeriv` in the vector-field argument. -/
@[simp, grind =] theorem lieDeriv_smul_field {k : ℕ} (c : ℝ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M F k) :
    lieDeriv (c • X) φ = c • lieDeriv X φ := by
  cases k with
  | zero => rw [lieDeriv_zero_eq_interior_mextDeriv, lieDeriv_zero_eq_interior_mextDeriv,
      interior_smul_field]
  | succ k => rw [lieDeriv_eq_interior_mextDeriv_add, lieDeriv_eq_interior_mextDeriv_add,
      interior_smul_field, interior_smul_field, map_smul, smul_add]

/-- Negation law for `SmoothForm.lieDeriv` in the vector-field argument. -/
@[simp, grind =] theorem lieDeriv_neg_field {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M F k) :
    lieDeriv (-X) φ = -lieDeriv X φ := by
  rw [← neg_one_smul ℝ X, lieDeriv_smul_field, neg_one_smul ℝ (lieDeriv X φ)]

/-- Subtraction law for `SmoothForm.lieDeriv` in the vector-field argument. -/
@[simp, grind =] theorem lieDeriv_sub_field {k : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M F k) :
    lieDeriv (X - Y) φ = lieDeriv X φ - lieDeriv Y φ := by
  rw [sub_eq_add_neg, lieDeriv_add_field, lieDeriv_neg_field, sub_eq_add_neg]

/-- Exterior differentiation commutes with the Lie derivative: `d(L_X φ) = L_X(dφ)`. -/
theorem mextDerivₗ_lieDeriv {k : ℕ} (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M F k) : mextDerivₗ I k (lieDeriv X φ) = lieDeriv X (mextDerivₗ I k φ) := by
  have hd2 : ∀ (m : ℕ) (ψ : SmoothForm I M F m), mextDerivₗ I (m + 1) (mextDerivₗ I m ψ) = 0 :=
    fun m ψ ↦ LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I m) ψ
  cases k with
  | zero =>
    rw [lieDeriv_zero_eq_interior_mextDeriv,
      lieDeriv_eq_interior_mextDeriv_add X (mextDerivₗ I 0 φ),
      show (mextDerivₗ I 1 (mextDerivₗ I 0 φ)).interior X = 0 by rw [hd2 0 φ, interior_zero]]
    exact (zero_add _).symm
  | succ k =>
    rw [lieDeriv_eq_interior_mextDeriv_add X φ, map_add, hd2 k (φ.interior X), add_zero,
      lieDeriv_eq_interior_mextDeriv_add X (mextDerivₗ I (k + 1) φ),
      show (mextDerivₗ I (k + 2) (mextDerivₗ I (k + 1) φ)).interior X = 0 by
        rw [hd2 (k + 1) φ, interior_zero]]
    exact (zero_add _).symm

/-- Pointwise bracket evaluation formula for `SmoothForm.lieDeriv` on degree-one forms. -/
theorem lieDeriv_apply_one (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M F 1) (x : M) :
    (lieDeriv X φ).val x ![Y x] =
      mvfderiv I (fun y ↦ φ.val y ![Y y]) x (X x) - φ.val x ![mlieBracket I X Y x] :=
  mlieDerivForm_apply_one (φ := (φ : RoughForm I M F 1)) (W := Y)
    (φ.mdifferentiableAt x) (Y.contMDiff.mdifferentiableAt (by simp))

/-- Derivation rule `[L_X, ι_Y] = ι_{[X, Y]}` on smooth `(k + 1)`-forms, i.e.
`L_X(ι_Y φ) = ι_{[X, Y]} φ + ι_Y(L_X φ)`. -/
theorem lieDeriv_interior [FiniteDimensional ℝ E] {k : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M F (k + 1)) :
    lieDeriv X (φ.interior Y) =
      φ.interior ((LieAlgebroid.tangent I M).bracket X Y) + (lieDeriv X φ).interior Y := by
  ext x v
  let W : Fin k → (y : M) → TangentSpace I y := fun i y ↦ FiberBundle.extend E (v i) y
  have hWx : (fun i ↦ W i x) = v := funext fun i ↦ FiberBundle.extend_apply_self E (v i)
  have hWd : ∀ i, MDifferentiableAt I I.tangent (fun y ↦ (W i y : TangentBundle I M)) x :=
    fun i ↦ FiberBundle.mdifferentiableAt_extend I E (v i)
  let Z : Fin (k + 1) → (y : M) → TangentSpace I y := Fin.cases (fun y ↦ Y y) (fun i y ↦ W i y)
  have hZd : ∀ j : Fin (k + 1), MDifferentiableAt I I.tangent
      (fun y ↦ (Z j y : TangentBundle I M)) x := fun j ↦ by
    cases j using Fin.cases with
    | zero => exact Y.contMDiff.mdifferentiableAt (by simp)
    | succ i => exact hWd i
  have hZ_eq : ∀ y, (fun j ↦ Z j y) = Matrix.vecCons (Y y) (fun i ↦ W i y) := fun y ↦ by
    funext j; cases j using Fin.cases <;> rfl
  have hLHS : (lieDeriv X (φ.interior Y)).val x v =
      mvfderiv I (fun y ↦ φ.val y (Matrix.vecCons (Y y) (fun i ↦ W i y))) x (X x) -
        ∑ i : Fin k, φ.val x (Matrix.vecCons (Y x)
          (Function.update v i (mlieBracket I X (W i) x))) := by
    rw [← hWx]
    have h1 := mlieDerivForm_apply_vectorField (V := X) (φ := (φ.interior Y : RoughForm I M F k))
      (X := W) ((φ.interior Y).mdifferentiableAt x) hWd
    change (lieDeriv X (φ.interior Y)).val x (fun i ↦ W i x) = _
    rw [show (lieDeriv X (φ.interior Y)).val = mlieDerivForm X (φ.interior Y : RoughForm I M F k)
      from rfl, h1]
    have hfun : (fun y ↦ (φ.interior Y : RoughForm I M F k) y (fun i ↦ W i y)) =
        fun y ↦ φ.val y (Matrix.vecCons (Y y) (fun i ↦ W i y)) :=
      funext fun y ↦ RoughForm.interior_apply (F := F) Y φ.val y _
    rw [hfun, hWx]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ RoughForm.interior_apply (F := F) Y φ.val x _
  have hRHS2 : ((lieDeriv X φ).interior Y).val x v =
      mvfderiv I (fun y ↦ φ.val y (Matrix.vecCons (Y y) (fun i ↦ W i y))) x (X x) -
        (φ.val x (Matrix.vecCons (mlieBracket I X Y x) v) +
          ∑ i : Fin k, φ.val x (Matrix.vecCons (Y x)
            (Function.update v i (mlieBracket I X (W i) x)))) := by
    rw [interior_apply, ← hWx, ← hZ_eq x]
    have h2 := mlieDerivForm_apply_vectorField (V := X) (φ := (φ : RoughForm I M F (k + 1)))
      (X := Z) (φ.mdifferentiableAt x) hZd
    change mlieDerivForm X (φ : RoughForm I M F (k + 1)) x (fun j ↦ Z j x) = _
    rw [h2, show (fun y ↦ (φ : RoughForm I M F (k + 1)) y (fun j ↦ Z j y)) =
      fun y ↦ φ.val y (Matrix.vecCons (Y y) (fun i ↦ W i y)) from
      funext fun y ↦ congrArg (φ.val y) (hZ_eq y)]
    congr 1; rw [Fin.sum_univ_succ]; congr 1
    · have hu0 : Function.update (fun j ↦ Z j x) 0 (mlieBracket I X (Z 0) x) =
          Matrix.vecCons (mlieBracket I X Y x) v := by
        rw [show Z 0 = Y from rfl, hZ_eq x, hWx]; exact Fin.update_cons_zero _ _ _
      rw [hu0, hWx]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hus : Function.update (fun j ↦ Z j x) i.succ (mlieBracket I X (Z i.succ) x) =
          Matrix.vecCons (Y x) (Function.update v i (mlieBracket I X (W i) x)) := by
        rw [show Z i.succ = W i from rfl, hZ_eq x, hWx]
        ext j; cases j using Fin.cases with
        | zero =>
          rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, Matrix.cons_val_zero,
            Matrix.cons_val_zero]
        | succ l =>
          rcases eq_or_ne l i with rfl | hli
          · rw [Function.update_self, Matrix.cons_val_succ, Function.update_self]
          · rw [Function.update_of_ne ((Fin.succ_injective _).ne hli), Matrix.cons_val_succ,
              Matrix.cons_val_succ, Function.update_of_ne hli]
      rw [hus, hWx]
  rw [add_toRoughForm, Pi.add_apply, add_apply, interior_apply,
    LieAlgebroid.tangent_bracket_apply, hLHS, hRHS2]; abel

/-- Commutator identity `[L_X, L_Y] φ = L_{[X, Y]} φ` on smooth `k`-forms. -/
theorem lieDeriv_lieDeriv_sub [FiniteDimensional ℝ E] {k : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M F k) :
    lieDeriv X (lieDeriv Y φ) - lieDeriv Y (lieDeriv X φ) =
      lieDeriv ((LieAlgebroid.tangent I M).bracket X Y) φ := by
  cases k with
  | zero =>
    rw [lieDeriv_zero_eq_interior_mextDeriv Y φ, lieDeriv_interior, ← mextDerivₗ_lieDeriv X φ,
      ← lieDeriv_zero_eq_interior_mextDeriv Y (lieDeriv X φ),
      ← lieDeriv_zero_eq_interior_mextDeriv _ φ, add_sub_cancel_right]
  | succ k =>
    rw [lieDeriv_eq_interior_mextDeriv_add Y φ, map_add,
      lieDeriv_interior X Y (mextDerivₗ I (k + 1) φ), ← mextDerivₗ_lieDeriv X φ,
      ← mextDerivₗ_lieDeriv X (φ.interior Y), lieDeriv_interior X Y φ, map_add,
      lieDeriv_eq_interior_mextDeriv_add Y (lieDeriv X φ),
      lieDeriv_eq_interior_mextDeriv_add ((LieAlgebroid.tangent I M).bracket X Y) φ]; abel

/-- Leibniz rule `L_X (f • φ) = f • L_X φ + (X f) • φ` for real smooth `k`-forms. -/
theorem lieDeriv_smul_contMDiffMap {k : ℕ} (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k) :
    lieDeriv X (f • φ) = f • lieDeriv X φ + (vectorFieldDerivation X f) • φ := by
  ext x v
  let U : Fin k → (y : M) → TangentSpace I y := fun i y ↦ FiberBundle.extend E (v i) y
  have hUx : (fun i ↦ U i x) = v := funext fun i ↦ FiberBundle.extend_apply_self E (v i)
  have hUd : ∀ i, MDifferentiableAt I I.tangent (fun y ↦ (U i y : TangentBundle I M)) x :=
    fun i ↦ FiberBundle.mdifferentiableAt_extend I E (v i)
  let fφ : SmoothForm I M ℝ k := f • φ
  have h1 := mlieDerivForm_apply_vectorField (V := X) (φ := (fφ : RoughForm I M ℝ k))
    (X := U) (fφ.mdifferentiableAt x) hUd
  have h2 := mlieDerivForm_apply_vectorField (V := X) (φ := (φ : RoughForm I M ℝ k))
    (X := U) (φ.mdifferentiableAt x) hUd
  have hfun : (fun y ↦ (fφ : RoughForm I M ℝ k) y (fun i ↦ U i y)) =
      fun y ↦ f y * φ.val y (fun i ↦ U i y) :=
    funext fun y ↦ by rw [show fφ = f • φ from rfl, smul_contMDiffMap_apply, smul_eq_mul]
  have hprod : mvfderiv I (fun y ↦ f y * φ.val y (fun i ↦ U i y)) x (X x) =
      f x * mvfderiv I (fun y ↦ φ.val y (fun i ↦ U i y)) x (X x) +
        φ.val x v * mvfderiv I f x (X x) := by
    have hm := congrArg (· (X x)) (mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
      (φ.mdifferentiableAt_apply_vectorField hUd))
    change mvfderiv I (⇑f * fun y ↦ φ.val y (fun i ↦ U i y)) x (X x) = _
    rw [hm, add_apply, smul_apply, smul_apply, hUx, smul_eq_mul, smul_eq_mul]
  rw [add_toRoughForm, Pi.add_apply, add_apply, smul_contMDiffMap_apply,
    smul_contMDiffMap_apply, ContMDiffSection.vectorFieldDerivation_apply_apply, ← hUx]
  change mlieDerivForm X (fφ : RoughForm I M ℝ k) x (fun i ↦ U i x) =
    f x • mlieDerivForm X (φ : RoughForm I M ℝ k) x (fun i ↦ U i x) +
      mvfderiv I f x (X x) • φ.val x (fun i ↦ U i x)
  rw [h1, h2, hfun, hUx, hprod, show ∑ i : Fin k, (fφ : RoughForm I M ℝ k) x
      (Function.update v i (mlieBracket I X (U i) x)) =
      f x * ∑ i : Fin k, φ.val x (Function.update v i (mlieBracket I X (U i) x)) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show fφ = f • φ from rfl, smul_contMDiffMap_apply, smul_eq_mul]]
  simp only [smul_eq_mul]; ring

end LieDeriv

end TauCeti.SmoothForm

/-! ### Locality of the Lie derivative on rough forms -/

namespace TauCeti

section LieDerivLocality
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Locality of `mlieDerivForm`: if vector fields `V, W` and positive-degree rough forms `φ, η`
are differentiable at `x₀` and agree on a neighborhood of `x₀`, then their Lie derivatives agree
at `x₀`. -/
theorem mlieDerivForm_congr_of_eventuallyEq {k : ℕ}
    {V W : (x : M) → TangentSpace I x} {φ η : RoughForm I M F (k + 1)} {x₀ : M}
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x₀)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x₀)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (φ y)) x₀)
    (hη : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (η y)) x₀)
    (hVW : ∀ᶠ y in 𝓝 x₀, V y = W y) (hφη : ∀ᶠ y in 𝓝 x₀, φ y = η y) :
    mlieDerivForm V φ x₀ = mlieDerivForm W η x₀ := by
  rw [mlieDerivForm_eq_interior_mextDeriv_add_apply hφ hV,
    mlieDerivForm_eq_interior_mextDeriv_add_apply hη hW]
  have hd : mextDeriv φ x₀ = mextDeriv η x₀ := mextDeriv_congr_of_eventuallyEq hφη
  have h1 : (mextDeriv φ).interior V x₀ = (mextDeriv η).interior W x₀ := by
    ext u; simp only [RoughForm.interior_apply, hd, hVW.self_of_nhds]
  have h2 : mextDeriv (φ.interior V) x₀ = mextDeriv (η.interior W) x₀ := by
    refine mextDeriv_congr_of_eventuallyEq ?_
    filter_upwards [hVW, hφη] with y hyV hyφ; ext u; simp only [RoughForm.interior_apply, hyV, hyφ]
  rw [h1, h2]

end LieDerivLocality

end TauCeti
