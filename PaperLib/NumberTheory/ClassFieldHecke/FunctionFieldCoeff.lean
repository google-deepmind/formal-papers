module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldAction
public import TauCeti.Algebra.Colimit.DirectLimit
public import TauCeti.Algebra.GroupAction.QuotientAddGroup
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.FieldTheory.Galois.GaloisClosure
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.CoefficientMap
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic

import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv

/-!
# Global Function-Field Idele and Idele-Class Formations

For a global function field `K` over a finite field `Fq` with separable closure `Kˢ` and absolute
Galois group `G_K = Gal(Kˢ/K)`, this file constructs:

1. The discrete `G_K`-modules `FFIdeleCoeff Fq K = colim_E I_E` and
   `FFIdeleClassCoeff hK = I_{Kˢ} / (Kˢ)ˣ`, together with Galois descent for ideles of arbitrary
   finite subextensions `E` of `Kˢ/K` (`mem_range_ffIdeleCoeffOfIntermediateField_iff`).
2. The formations `ffIdeleFormation Fq K` and `ffGlobalFormation hK`, with identification of
   levels `(I_{Kˢ})^U ≃ I_E` (`ffIdeleLevelEquiv`).
3. The short exact sequence `0 → Lˣ → I_L → C_L → 0` on every finite normal layer
   (`ffIdeleShortComplex_shortExact`) and the lifting obstruction in `H³(Gal(L/F), Lˣ)`,
   including surjectivity of `H²(Gal(L/F), I_L) → H²(Gal(L/F), C_L)` for cyclic layers
   (`surjective_ffIdeleToClassH2_of_isCyclic`).
-/

public section

noncomputable section

open CategoryTheory TauCeti.ClassFieldTheory TauCeti.ContCohomology

namespace TauCeti.FunctionField

section Coefficients

variable {Fq K : Type} [Field Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

local notation "Ω" => FiniteGaloisIntermediateField K (SeparableClosure K)

/-! ### Transition maps of adeles and ideles -/

section Extension

private theorem completionExtension_apply_eq {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [Algebra Fq F₁] [Algebra Fq F₂] [Algebra F₁ F₂] [IsScalarTower Fq F₁ F₂]
    [IsScalarTower Fq Fq F₂] [FiniteDimensional F₁ F₂]
    {P₁ P₂ : Place Fq F₁} (hP : P₁ = P₂) (R' : Place Fq F₂)
    (h₁ : R'.restrict Fq F₁ = P₁) (h₂ : R'.restrict Fq F₁ = P₂)
    (a : FunctionFieldAdeleRing Fq F₁) :
    P₁.completionExtension R' h₁ (a P₁) = P₂.completionExtension R' h₂ (a P₂) := by
  subst hP
  rfl

private theorem ffAdeleExtension_eq_of_algebra_eq {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [Algebra Fq F₁] [Algebra Fq F₂] {i₁ i₂ : Algebra F₁ F₂} (hi : i₁ = i₂)
    {t₁ : @IsScalarTower Fq F₁ F₂ _ i₁.toSMul _} {t₂ : @IsScalarTower Fq F₁ F₂ _ i₂.toSMul _}
    {f₁ : @FiniteDimensional F₁ F₂ _ _ i₁.toModule}
    {f₂ : @FiniteDimensional F₁ F₂ _ _ i₂.toModule}
    (a : FunctionFieldAdeleRing Fq F₁) :
    @ffAdeleExtension Fq F₁ F₂ _ _ _ _ _ i₁ t₁ f₁ a =
      @ffAdeleExtension Fq F₁ F₂ _ _ _ _ _ i₂ t₂ f₂ a := by
  subst hi
  rfl

private theorem ffAdeleExtension_ffAdeleExtension {F₁ F₂ F₃ : Type*} [Field F₁] [Field F₂]
    [Field F₃] [Algebra Fq F₁] [Algebra Fq F₂] [Algebra Fq F₃]
    [Algebra F₁ F₂] [Algebra F₂ F₃] [Algebra F₁ F₃]
    [IsScalarTower Fq F₁ F₂] [IsScalarTower Fq F₂ F₃] [IsScalarTower Fq F₁ F₃]
    [IsScalarTower F₁ F₂ F₃] [FiniteDimensional F₁ F₂] [FiniteDimensional F₂ F₃]
    [FiniteDimensional F₁ F₃] (a : FunctionFieldAdeleRing Fq F₁) :
    ffAdeleExtension Fq F₂ F₃ (ffAdeleExtension Fq F₁ F₂ a) = ffAdeleExtension Fq F₁ F₃ a := by
  have h := RingHom.congr_fun (ffAdeleExtension_comp Fq F₁ F₂ F₃) a
  rw [RingHom.comp_apply] at h
  exact h

private theorem ffIdeleExtension_ffIdeleExtension {F₁ F₂ F₃ : Type*} [Field F₁] [Field F₂]
    [Field F₃] [Algebra Fq F₁] [Algebra Fq F₂] [Algebra Fq F₃]
    [Algebra F₁ F₂] [Algebra F₂ F₃] [Algebra F₁ F₃]
    [IsScalarTower Fq F₁ F₂] [IsScalarTower Fq F₂ F₃] [IsScalarTower Fq F₁ F₃]
    [IsScalarTower F₁ F₂ F₃] [FiniteDimensional F₁ F₂] [FiniteDimensional F₂ F₃]
    [FiniteDimensional F₁ F₃] (a : FunctionFieldIdeleGroup Fq F₁) :
    ffIdeleExtension Fq F₂ F₃ (ffIdeleExtension Fq F₁ F₂ a) = ffIdeleExtension Fq F₁ F₃ a :=
  Units.ext <| by
    rw [coe_ffIdeleExtension, coe_ffIdeleExtension, coe_ffIdeleExtension]
    exact ffAdeleExtension_ffAdeleExtension (a : FunctionFieldAdeleRing Fq F₁)

private theorem ffAdeleEquiv_ffAdeleExtension_of_commutes {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [Algebra Fq F₁] [Algebra Fq F₂] [Algebra F₁ F₂] [IsScalarTower Fq F₁ F₂]
    [FiniteDimensional F₁ F₂] (e₁ : F₁ ≃ₐ[Fq] F₁) (e₂ : F₂ ≃ₐ[Fq] F₂)
    (hcomm : ∀ x : F₁, e₂ (algebraMap F₁ F₂ x) = algebraMap F₁ F₂ (e₁ x))
    (a : FunctionFieldAdeleRing Fq F₁) :
    ffAdeleEquiv Fq e₂ (ffAdeleExtension Fq F₁ F₂ a) =
      ffAdeleExtension Fq F₁ F₂ (ffAdeleEquiv Fq e₁ a) := by
  have _ : IsScalarTower Fq Fq F₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  ext R
  simp only [ffAdeleEquiv_apply, ffAdeleExtension_apply]
  set R' : Place Fq F₂ := R.map e₂.symm
  set P : Place Fq F₁ := R.restrict Fq F₁
  set P' : Place Fq F₁ := P.map e₁.symm
  have hres : R'.restrict Fq F₁ = P' := by
    refine Place.restrict_map e₂.symm e₁.symm (fun x ↦ e₂.injective ?_) R
    rw [AlgEquiv.apply_symm_apply, hcomm, AlgEquiv.apply_symm_apply]
  have hval₂ : ∀ z : F₂, R.valuation (e₂ z) = R'.valuation z := fun z ↦ by simp [R']
  have hval₁ : ∀ z : F₁, P.valuation (e₁ z) = P'.valuation z := fun z ↦ by simp [P']
  rw [completionExtension_apply_eq hres R' rfl hres a]
  let f₁ : P'.Completion → R.Completion := fun z ↦
    Place.completionCongr R' R e₂ hval₂ (P'.completionExtension R' hres z)
  let f₂ : P'.Completion → R.Completion := fun z ↦
    P.completionExtension R rfl (Place.completionCongr P' P e₁ hval₁ z)
  have hf₁ : Continuous f₁ :=
    (Place.continuous_completionCongr hval₂).comp (P'.continuous_completionExtension R' hres)
  have hf₂ : Continuous f₂ :=
    (P.continuous_completionExtension R rfl).comp (Place.continuous_completionCongr hval₁)
  have heq : f₁ = f₂ := P'.denseRange_completionEmbedding.equalizer hf₁ hf₂ <| funext fun x ↦ by
    change Place.completionCongr R' R e₂ hval₂
        (P'.completionExtension R' hres (P'.completionEmbedding x)) =
      P.completionExtension R rfl
        (Place.completionCongr P' P e₁ hval₁ (P'.completionEmbedding x))
    rw [P'.completionExtension_completionEmbedding R' hres,
      Place.completionCongr_completionEmbedding hval₂,
      Place.completionCongr_completionEmbedding hval₁,
      P.completionExtension_completionEmbedding R rfl, hcomm x]
  exact congrFun heq (a P')

variable {E : IntermediateField K (SeparableClosure K)}

/-- `Algebra` instance along an inclusion `E₁ ≤ E₂` of intermediate fields of `SeparableClosure K`
that uses `IntermediateField.toField` rather than `SubsemiringClass.toCommSemiring`. -/
@[expose, instance_reducible]
def ffInclAlg {E₁ E₂ : IntermediateField K (SeparableClosure K)} (h : E₁ ≤ E₂) :
    @Algebra E₁ E₂ (IntermediateField.toField E₁).toSemifield.toCommSemiring
      (IntermediateField.toField E₂).toSemifield.toSemiring where
  smul x y := ⟨(x : SeparableClosure K) * y, mul_mem (h x.property) y.property⟩
  algebraMap :=
    { toFun := fun x ↦ ⟨x, h x.property⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  commutes' x y := Subtype.ext (mul_comm (x : SeparableClosure K) y)
  smul_def' _ _ := rfl

/-- Finite dimensionality along an inclusion `E₁ ≤ M` for `M : Ω` under `ffInclAlg`. -/
theorem ffInclAlg_finiteDimensional {E₁ : IntermediateField K (SeparableClosure K)}
    (M : Ω) (h : E₁ ≤ M) :
    let _ := ffInclAlg h
    FiniteDimensional E₁ M := by
  let _ := ffInclAlg h
  have _ : IsScalarTower K E₁ M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  exact Module.Finite.of_restrictScalars_finite K E₁ M

variable (Fq) in
private def ffAdeleExtensionOfLE (M : Ω) (h : E ≤ M) :
    FunctionFieldAdeleRing Fq E →+* FunctionFieldAdeleRing Fq M :=
  let _ := ffInclAlg h
  have _ : IsScalarTower Fq E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : FiniteDimensional E M := ffInclAlg_finiteDimensional M h
  ffAdeleExtension Fq E M

private theorem continuous_ffAdeleExtensionOfLE (M : Ω) (h : E ≤ M) :
    Continuous (ffAdeleExtensionOfLE Fq M h) := by
  let _ := ffInclAlg h
  have _ : IsScalarTower Fq E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : FiniteDimensional E M := ffInclAlg_finiteDimensional M h
  exact continuous_ffAdeleExtension Fq E M

private theorem ffAdeleExtensionOfLE_functionFieldAdeleRingHom [FiniteDimensional K E]
    (hK : IsFunctionField Fq K) (M : Ω) (h : E ≤ M) (x : E) :
    ffAdeleExtensionOfLE Fq M h (functionFieldAdeleRingHom (hK.finite_extension (E := E)) x) =
      functionFieldAdeleRingHom (hK.finite_extension (E := M))
        (IntermediateField.inclusion h x) := by
  let _ := ffInclAlg h
  have _ : IsScalarTower Fq E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : FiniteDimensional E M := ffInclAlg_finiteDimensional M h
  exact ffAdeleExtension_functionFieldAdeleRingHom Fq E M (hK.finite_extension (E := E)) x

private theorem ffAdeleExtensionOfLE_ffAdeleExtensionOfLE {M M' : Ω} (h : E ≤ M) (hM : M ≤ M')
    (a : FunctionFieldAdeleRing Fq E) :
    ffAdeleExtensionOfLE Fq (E := (M : IntermediateField K (SeparableClosure K))) M' hM
        (ffAdeleExtensionOfLE Fq M h a) =
      ffAdeleExtensionOfLE Fq M' (h.trans hM) a := by
  dsimp only [ffAdeleExtensionOfLE]
  let _ := ffInclAlg h
  have _ : IsScalarTower Fq E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : FiniteDimensional E M := ffInclAlg_finiteDimensional M h
  let _ := ffInclAlg (E₁ := (M : IntermediateField K (SeparableClosure K))) hM
  have _ : IsScalarTower Fq M M' := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : FiniteDimensional M M' := ffInclAlg_finiteDimensional M' hM
  let _ := ffInclAlg (h.trans hM)
  have _ : IsScalarTower Fq E M' := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower E M M' := ⟨fun _ _ _ ↦ Subtype.ext (mul_assoc _ _ _)⟩
  have _ : FiniteDimensional E M' := ffInclAlg_finiteDimensional M' (h.trans hM)
  exact ffAdeleExtension_ffAdeleExtension a

private theorem ffAdeleGaloisAction_ffAdeleExtensionOfLE {M : Ω} (h : E ≤ M)
    (g : AbsoluteGaloisGroup K) (e : E ≃ₐ[Fq] E)
    (he : ∀ x : E, ((e x : E) : SeparableClosure K) = g x)
    (a : FunctionFieldAdeleRing Fq E) :
    ffAdeleGaloisAction Fq K M (g.restrictNormal M) (ffAdeleExtensionOfLE Fq M h a) =
      ffAdeleExtensionOfLE Fq M h (ffAdeleEquiv Fq e a) := by
  let _ := ffInclAlg h
  have _ : IsScalarTower Fq E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : FiniteDimensional E M := ffInclAlg_finiteDimensional M h
  rw [ffAdeleGaloisAction_apply]
  refine ffAdeleEquiv_ffAdeleExtension_of_commutes e ((g.restrictNormal M).restrictScalars Fq)
    (fun x ↦ Subtype.ext ?_) a
  rw [AlgEquiv.restrictScalars_apply]
  exact (AlgEquiv.restrictNormal_commutes g M (algebraMap E M x)).trans (he x).symm

end Extension

variable (Fq) in
/-- Extension map of adele rings `𝔸_E → 𝔸_{E'}` along `E ≤ E'` in `Ω`. -/
def ffAdeleTransition {E E' : Ω} (h : E ≤ E') :
    FunctionFieldAdeleRing Fq E →+* FunctionFieldAdeleRing Fq E' :=
  ffAdeleExtensionOfLE Fq (E := (E : IntermediateField K (SeparableClosure K))) E' h

theorem ffAdeleTransition_apply {E E' : Ω} [i : Algebra E E'] [IsScalarTower Fq E E']
    [IsScalarTower E E' (SeparableClosure K)] [FiniteDimensional E E']
    (h : E ≤ E') (a : FunctionFieldAdeleRing Fq E) :
    ffAdeleTransition Fq h a = ffAdeleExtension Fq E E' a := by
  dsimp only [ffAdeleTransition, ffAdeleExtensionOfLE]
  refine ffAdeleExtension_eq_of_algebra_eq
    (i₁ := ffInclAlg (E₁ := (E : IntermediateField K (SeparableClosure K))) h) (i₂ := i)
    (Algebra.algebra_ext _ _ fun x ↦ ?_) a
  exact Subtype.ext (IsScalarTower.algebraMap_apply E E' (SeparableClosure K) x)

theorem continuous_ffAdeleTransition {E E' : Ω} (h : E ≤ E') :
    Continuous (ffAdeleTransition Fq h) :=
  continuous_ffAdeleExtensionOfLE (E := (E : IntermediateField K (SeparableClosure K))) E' h

@[simp]
theorem ffAdeleTransition_functionFieldAdeleRingHom (hK : IsFunctionField Fq K)
    {E E' : Ω} (h : E ≤ E') (x : E) :
    ffAdeleTransition Fq h (functionFieldAdeleRingHom (hK.finite_extension (E := E)) x) =
      functionFieldAdeleRingHom (hK.finite_extension (E := E'))
        (IntermediateField.inclusion h x) :=
  ffAdeleExtensionOfLE_functionFieldAdeleRingHom hK
    (E := (E : IntermediateField K (SeparableClosure K))) E' h x

@[simp]
theorem ffAdeleTransition_self (E : Ω) :
    ffAdeleTransition Fq (le_refl E) = RingHom.id _ := by
  ext a R
  have h1 : ffAdeleTransition Fq (le_refl E) a = ffAdeleExtension Fq E E a := rfl
  rw [h1, ffAdeleExtension_self]

@[simp]
theorem ffAdeleTransition_comp {E E' E'' : Ω} (h : E ≤ E') (h' : E' ≤ E'') :
    (ffAdeleTransition Fq h').comp (ffAdeleTransition Fq h) = ffAdeleTransition Fq (h.trans h') :=
  RingHom.ext <|
    ffAdeleExtensionOfLE_ffAdeleExtensionOfLE
      (E := (E : IntermediateField K (SeparableClosure K))) h h'

theorem ffAdeleTransition_ffAdeleGaloisAction {E E' : Ω} (h : E ≤ E')
    (g : AbsoluteGaloisGroup K) (a : FunctionFieldAdeleRing Fq E) :
    ffAdeleTransition Fq h (ffAdeleGaloisAction Fq K E (g.restrictNormal E) a) =
      ffAdeleGaloisAction Fq K E' (g.restrictNormal E') (ffAdeleTransition Fq h a) := by
  rw [ffAdeleGaloisAction_apply]
  exact (ffAdeleGaloisAction_ffAdeleExtensionOfLE
    (E := (E : IntermediateField K (SeparableClosure K))) h g
    ((g.restrictNormal E).restrictScalars Fq)
    (fun x ↦ AlgEquiv.restrictNormal_commutes g E x) a).symm

variable (Fq K) in
/-- Action of `G_K` on `I_E` for `E : Ω` via restriction `G_K → Gal(E/K)`. -/
abbrev ffIdeleGroupMulDistribMulAction (E : Ω) :
    MulDistribMulAction (AbsoluteGaloisGroup K) (FunctionFieldIdeleGroup Fq E) :=
  let _ : MulSemiringAction (AbsoluteGaloisGroup K) (FunctionFieldAdeleRing Fq E) :=
    MulSemiringAction.compHom _
      ((ffAdeleGaloisAction Fq K E).comp (AlgEquiv.restrictNormalHom E))
  Units.mulDistribMulActionRight

attribute [local instance high] ffIdeleGroupMulDistribMulAction

theorem coe_ffIdeleGroupMulDistribMulAction_smul (E : Ω) (g : AbsoluteGaloisGroup K)
    (a : FunctionFieldIdeleGroup Fq E) :
    ((g • a : FunctionFieldIdeleGroup Fq E) : FunctionFieldAdeleRing Fq E) =
      ffAdeleGaloisAction Fq K E (g.restrictNormal E) a := by
  rfl

variable (Fq K) in
/-- `G_K`-equivariant transition map `I_E → I_{E'}` along `E ≤ E'` in `Ω`. -/
def ffIdeleTransition (E E' : Ω) (h : E ≤ E') :
    FunctionFieldIdeleGroup Fq E →*[AbsoluteGaloisGroup K] FunctionFieldIdeleGroup Fq E' where
  toMonoidHom := Units.map (ffAdeleTransition Fq h).toMonoidHom
  map_smul' g a := Units.ext <| by
    change ffAdeleTransition Fq h (ffAdeleGaloisAction Fq K E (g.restrictNormal E) a) =
      ffAdeleGaloisAction Fq K E' (g.restrictNormal E') (ffAdeleTransition Fq h a)
    exact ffAdeleTransition_ffAdeleGaloisAction h g (a : FunctionFieldAdeleRing Fq E)

@[simp]
theorem coe_ffIdeleTransition {E E' : Ω} (h : E ≤ E') (a : FunctionFieldIdeleGroup Fq E) :
    (ffIdeleTransition Fq K E E' h a : FunctionFieldAdeleRing Fq E') =
      ffAdeleTransition Fq h a := by
  rfl

theorem ffIdeleTransition_principal (hK : IsFunctionField Fq K) {E E' : Ω} (h : E ≤ E') (u : Eˣ) :
    ffIdeleTransition Fq K E E' h
        (functionFieldPrincipalIdeleHom (hK.finite_extension (E := E)) u) =
      functionFieldPrincipalIdeleHom (hK.finite_extension (E := E'))
        (Units.map (IntermediateField.inclusion h) u) := by
  apply Units.ext
  rw [coe_ffIdeleTransition]
  simpa [functionFieldPrincipalIdeleHom_def] using
    ffAdeleTransition_functionFieldAdeleRingHom hK h (u : E)

instance : DirectedSystem (fun E : Ω ↦ FunctionFieldIdeleGroup Fq E)
    (ffIdeleTransition Fq K · · ·) where
  map_self _ a := Units.ext <| by rw [coe_ffIdeleTransition, ffAdeleTransition_self]; rfl
  map_map _ _ _ h h' a := Units.ext <| by
    rw [coe_ffIdeleTransition, coe_ffIdeleTransition, coe_ffIdeleTransition,
      ← ffAdeleTransition_comp h h', RingHom.comp_apply]

/-! ### The ideles of the separable closure -/

variable (Fq K) in
/-- Wrapper around `FunctionFieldIdeleGroup Fq E` so `DirectLimit` typeclass search does
not unfold `FunctionFieldAdeleRing` into `RestrictedProduct`. -/
@[ext]
structure FFIdeleObj (E : Ω) : Type where
  /-- The underlying idele of `E`. -/
  toIdele : FunctionFieldIdeleGroup Fq E

instance (E : Ω) : CommGroup (FFIdeleObj Fq K E) where
  mul x y := ⟨x.toIdele * y.toIdele⟩
  mul_assoc _ _ _ := FFIdeleObj.ext (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul _ := FFIdeleObj.ext (one_mul _)
  mul_one _ := FFIdeleObj.ext (mul_one _)
  inv x := ⟨x.toIdele⁻¹⟩
  div x y := ⟨x.toIdele / y.toIdele⟩
  div_eq_mul_inv _ _ := FFIdeleObj.ext (div_eq_mul_inv _ _)
  inv_mul_cancel _ := FFIdeleObj.ext (inv_mul_cancel _)
  mul_comm _ _ := FFIdeleObj.ext (mul_comm _ _)

instance (E : Ω) : MulDistribMulAction (AbsoluteGaloisGroup K) (FFIdeleObj Fq K E) where
  smul g x := ⟨g • x.toIdele⟩
  one_smul _ := FFIdeleObj.ext (one_smul _ _)
  mul_smul g h x := FFIdeleObj.ext (mul_smul g h x.toIdele)
  smul_one g := FFIdeleObj.ext (smul_one g)
  smul_mul g x y := FFIdeleObj.ext (smul_mul' g x.toIdele y.toIdele)

/-- Multiplicative equivalence between `FFIdeleObj Fq K E` and `FunctionFieldIdeleGroup Fq E`. -/
def ffIdeleObjEquiv (E : Ω) : FFIdeleObj Fq K E ≃* FunctionFieldIdeleGroup Fq E where
  toFun := FFIdeleObj.toIdele
  invFun := FFIdeleObj.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (Fq K) in
/-- `G_K`-equivariant transition map on `FFIdeleObj`. -/
def ffIdeleObjTransition (E E' : Ω) (h : E ≤ E') :
    FFIdeleObj Fq K E →*[AbsoluteGaloisGroup K] FFIdeleObj Fq K E' where
  toFun x := ⟨ffIdeleTransition Fq K E E' h x.toIdele⟩
  map_one' := FFIdeleObj.ext (map_one _)
  map_mul' _ _ := FFIdeleObj.ext (map_mul _ _ _)
  map_smul' g x := FFIdeleObj.ext (map_smul (ffIdeleTransition Fq K E E' h) g x.toIdele)

instance : DirectedSystem (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K · · ·) where
  map_self E x := FFIdeleObj.ext <| Units.ext <| by
    change ffAdeleTransition Fq (le_refl E) x.toIdele = x.toIdele
    rw [ffAdeleTransition_self]
    rfl
  map_map _ _ _ h h' x := FFIdeleObj.ext <| Units.ext <| by
    change ffAdeleTransition Fq h' (ffAdeleTransition Fq h x.toIdele) =
      ffAdeleTransition Fq (h.trans h') x.toIdele
    rw [← RingHom.comp_apply, ffAdeleTransition_comp]

variable (Fq K) in
/-- The ideles of `Kˢ`, written additively: `colim_E I_E` over finite Galois subextensions. -/
@[expose]
def FFIdeleCoeff : Type :=
  Additive (DirectLimit (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K))

instance : AddCommGroup (FFIdeleCoeff Fq K) :=
  inferInstanceAs (AddCommGroup (Additive (DirectLimit _ (ffIdeleObjTransition Fq K))))

instance : DistribMulAction (AbsoluteGaloisGroup K) (FFIdeleCoeff Fq K) :=
  let _ : MulDistribMulAction (AbsoluteGaloisGroup K)
      (DirectLimit (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K)) :=
    DirectLimit.instMulDistribMulActionOfMulActionHomClass
  inferInstanceAs (DistribMulAction (AbsoluteGaloisGroup K)
    (Additive (DirectLimit (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K))))

instance : TopologicalSpace (FFIdeleCoeff Fq K) := ⊥

instance : DiscreteTopology (FFIdeleCoeff Fq K) := ⟨rfl⟩

variable (Fq K) in
/-- Canonical map `I_E → I_{Kˢ}` from a finite Galois subextension `E`. -/
def ffIdeleCoeffOf (E : Ω) : Additive (FunctionFieldIdeleGroup Fq E) →+ FFIdeleCoeff Fq K :=
  ((DirectLimit.Monoid.of (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K) E).comp
    (ffIdeleObjEquiv E).symm.toMonoidHom).toAdditive

private theorem ffIdeleCoeffOf_ofMul_eq_of (E : Ω) (a : FunctionFieldIdeleGroup Fq E) :
    ffIdeleCoeffOf Fq K E (.ofMul a) =
      .ofMul (DirectLimit.Monoid.of (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K) E
        ((ffIdeleObjEquiv E).symm a)) :=
  MonoidHom.toAdditive_apply_apply _ _

private theorem ffIdeleCoeffOf_ofMul (E : Ω) (a : FunctionFieldIdeleGroup Fq E) :
    ffIdeleCoeffOf Fq K E (.ofMul a) = .ofMul
      (⟦⟨E, (ffIdeleObjEquiv E).symm a⟩⟧ :
        DirectLimit (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K)) := by
  rw [ffIdeleCoeffOf_ofMul_eq_of, DirectLimit.Monoid.of_apply]

@[simp]
theorem ffIdeleCoeffOf_ffIdeleTransition {E E' : Ω} (h : E ≤ E')
    (a : FunctionFieldIdeleGroup Fq E) :
    ffIdeleCoeffOf Fq K E' (.ofMul (ffIdeleTransition Fq K E E' h a)) =
      ffIdeleCoeffOf Fq K E (.ofMul a) := by
  rw [ffIdeleCoeffOf_ofMul_eq_of, ffIdeleCoeffOf_ofMul_eq_of]
  exact congrArg Additive.ofMul
    (DirectLimit.Monoid.of_f (G := FFIdeleObj Fq K) (f := ffIdeleObjTransition Fq K) h
      ((ffIdeleObjEquiv E).symm a))

theorem exists_ffIdeleCoeffOf_eq (x : FFIdeleCoeff Fq K) :
    ∃ (E : Ω) (a : FunctionFieldIdeleGroup Fq E), ffIdeleCoeffOf Fq K E (.ofMul a) = x := by
  obtain ⟨E, a, ha⟩ := DirectLimit.exists_eq_mk (ffIdeleObjTransition Fq K) (Additive.toMul x)
  exact ⟨E, ffIdeleObjEquiv E a,
    (ffIdeleCoeffOf_ofMul E _).trans ((congrArg Additive.ofMul ha.symm).trans (ofMul_toMul x))⟩

theorem ffIdeleCoeffOf_eq_zero_iff {E : Ω} {a : FunctionFieldIdeleGroup Fq E} :
    ffIdeleCoeffOf Fq K E (.ofMul a) = 0 ↔
      ∃ (E' : Ω) (h : E ≤ E'), ffIdeleTransition Fq K E E' h a = 1 := by
  rw [ffIdeleCoeffOf_ofMul]
  change Additive.ofMul _ = Additive.ofMul 1 ↔ _
  rw [Additive.ofMul.injective.eq_iff]
  have h1 := DirectLimit.exists_eq_one (G := FFIdeleObj Fq K)
    (f := ffIdeleObjTransition Fq K) ⟨E, (ffIdeleObjEquiv E).symm a⟩
  exact h1.trans <| exists_congr fun E' ↦ exists_congr fun h ↦ by
    constructor <;> intro heq
    · exact congrArg FFIdeleObj.toIdele heq
    · exact FFIdeleObj.ext heq

@[ext]
theorem FFIdeleCoeff.hom_ext {M : Type*} [AddMonoid M] {φ ψ : FFIdeleCoeff Fq K →+ M}
    (h : ∀ E : Ω, φ.comp (ffIdeleCoeffOf Fq K E) = ψ.comp (ffIdeleCoeffOf Fq K E)) : φ = ψ := by
  ext x
  obtain ⟨E, a, rfl⟩ := exists_ffIdeleCoeffOf_eq x
  exact DFunLike.congr_fun (h E) (.ofMul a)

variable (Fq K) in
/-- Universal property of `FFIdeleCoeff Fq K`. -/
def FFIdeleCoeff.lift {M : Type*} [AddCommMonoid M]
    (φ : ∀ E : Ω, Additive (FunctionFieldIdeleGroup Fq E) →+ M)
    (hφ : ∀ (E E' : Ω) (h : E ≤ E') (a : FunctionFieldIdeleGroup Fq E),
      φ E' (.ofMul (ffIdeleTransition Fq K E E' h a)) = φ E (.ofMul a)) :
    FFIdeleCoeff Fq K →+ M :=
  MonoidHom.toAdditiveLeft <|
    DirectLimit.Monoid.lift (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K)
      (fun E ↦ (AddMonoidHom.toMultiplicativeRight (φ E)).comp (ffIdeleObjEquiv E).toMonoidHom)
      fun E E' h a ↦ congrArg Multiplicative.ofAdd (hφ E E' h (ffIdeleObjEquiv E a))

private theorem FFIdeleCoeff.lift_ofMul {M : Type*} [AddCommMonoid M]
    (φ : ∀ E : Ω, Additive (FunctionFieldIdeleGroup Fq E) →+ M) (hφ)
    (x : DirectLimit (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K)) :
    FFIdeleCoeff.lift Fq K φ hφ (.ofMul x : FFIdeleCoeff Fq K) =
      (DirectLimit.Monoid.lift (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K)
        (fun E ↦ (AddMonoidHom.toMultiplicativeRight (φ E)).comp (ffIdeleObjEquiv E).toMonoidHom)
        (fun E E' h a ↦ congrArg Multiplicative.ofAdd (hφ E E' h (ffIdeleObjEquiv E a)))
        x).toAdd :=
  MonoidHom.toAdditiveLeft_apply_apply _ _

@[simp]
theorem FFIdeleCoeff.lift_ffIdeleCoeffOf {M : Type*} [AddCommMonoid M]
    (φ : ∀ E : Ω, Additive (FunctionFieldIdeleGroup Fq E) →+ M) (hφ) (E : Ω)
    (a : Additive (FunctionFieldIdeleGroup Fq E)) :
    FFIdeleCoeff.lift Fq K φ hφ (ffIdeleCoeffOf Fq K E a) = φ E a := by
  rw [← ofMul_toMul a, ffIdeleCoeffOf_ofMul_eq_of, FFIdeleCoeff.lift_ofMul]
  exact congrArg Multiplicative.toAdd <| DirectLimit.Monoid.lift_of
    (G := FFIdeleObj Fq K) (f := ffIdeleObjTransition Fq K)
    (P := Multiplicative M) _ _ E ((ffIdeleObjEquiv E).symm a.toMul)

@[simp]
theorem smul_ffIdeleCoeffOf (g : AbsoluteGaloisGroup K) (E : Ω)
    (a : FunctionFieldIdeleGroup Fq E) :
    g • ffIdeleCoeffOf Fq K E (.ofMul a) =
      ffIdeleCoeffOf Fq K E (.ofMul (ffIdeleGaloisAction Fq K E (g.restrictNormal E) a)) := by
  rw [ffIdeleCoeffOf_ofMul, ffIdeleCoeffOf_ofMul]
  refine congrArg Additive.ofMul ?_
  change (⟦⟨E, g • (ffIdeleObjEquiv E).symm a⟩⟧ :
    DirectLimit (FFIdeleObj Fq K) (ffIdeleObjTransition Fq K)) = _
  congr 2
  refine FFIdeleObj.ext <| Units.ext ?_
  exact (coe_ffIdeleGroupMulDistribMulAction_smul E g a).trans
    (coe_ffIdeleGaloisAction (g.restrictNormal E) a).symm

theorem smul_ffIdeleCoeffOf_of_mem_fixingSubgroup {g : AbsoluteGaloisGroup K} {E : Ω}
    (hg : g ∈ (E : IntermediateField K (SeparableClosure K)).fixingSubgroup)
    (a : FunctionFieldIdeleGroup Fq E) :
    g • ffIdeleCoeffOf Fq K E (.ofMul a) = ffIdeleCoeffOf Fq K E (.ofMul a) := by
  have h1 : g.restrictNormal E = 1 :=
    (AlgEquiv.restrictNormal_eq_one_iff _ g).2 fun x hx ↦ hg ⟨x, hx⟩
  rw [smul_ffIdeleCoeffOf, h1, map_one]
  rfl

instance : ContinuousSMul (AbsoluteGaloisGroup K) (FFIdeleCoeff Fq K) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ ?_
  obtain ⟨E, a, rfl⟩ := exists_ffIdeleCoeffOf_eq x
  exact Subgroup.isOpen_mono (fun g hg ↦ smul_ffIdeleCoeffOf_of_mem_fixingSubgroup hg a)
    (E : IntermediateField K (SeparableClosure K)).fixingSubgroup_isOpen

theorem ffIdeleTransition_injective (hK : IsFunctionField Fq K) {E E' : Ω} (h : E ≤ E') :
    Function.Injective (ffIdeleTransition Fq K E E' h) := fun a b hab ↦ by
  let _ := ffInclAlg (E₁ := (E : IntermediateField K (SeparableClosure K))) h
  have _ : IsScalarTower Fq E E' := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower E E' (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : FiniteDimensional E E' := ffInclAlg_finiteDimensional E' h
  refine ffIdeleExtension_injective Fq E E' (hK.finite_extension (E := E)) (Units.ext ?_)
  rw [coe_ffIdeleExtension, coe_ffIdeleExtension, ← ffAdeleTransition_apply h,
    ← ffAdeleTransition_apply h, ← coe_ffIdeleTransition, ← coe_ffIdeleTransition, hab]

theorem ffIdeleCoeffOf_injective (hK : IsFunctionField Fq K) (E : Ω) :
    Function.Injective (ffIdeleCoeffOf Fq K E) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  obtain ⟨E', h, h1⟩ := ffIdeleCoeffOf_eq_zero_iff.1 ha
  exact Additive.toMul.injective (ffIdeleTransition_injective hK h (h1.trans (map_one _).symm))

/-! ### The ideles of an arbitrary finite subextension -/

section Subextension

variable {E : IntermediateField K (SeparableClosure K)}

private def ffIdeleCoeffOfLE (M : Ω) (h : E ≤ M) :
    Additive (FunctionFieldIdeleGroup Fq E) →+ FFIdeleCoeff Fq K :=
  (ffIdeleCoeffOf Fq K M).comp (Units.map (ffAdeleExtensionOfLE Fq M h).toMonoidHom).toAdditive

private theorem ffIdeleCoeffOfLE_eq_of_le {M M' : Ω} (h : E ≤ M) (hM : M ≤ M') :
    ffIdeleCoeffOfLE (Fq := Fq) M h = ffIdeleCoeffOfLE M' (h.trans hM) := by
  refine AddMonoidHom.ext fun a ↦ (ffIdeleCoeffOf_ffIdeleTransition hM _).symm.trans
    (congrArg (fun c ↦ ffIdeleCoeffOf Fq K M' (.ofMul c)) (Units.ext ?_))
  rw [coe_ffIdeleTransition]
  exact ffAdeleExtensionOfLE_ffAdeleExtensionOfLE h hM (a.toMul : FunctionFieldAdeleRing Fq E)

private theorem ffIdeleCoeffOfLE_eq {M M' : Ω} (h : E ≤ M) (h' : E ≤ M') :
    ffIdeleCoeffOfLE (Fq := Fq) M h = ffIdeleCoeffOfLE M' h' :=
  (ffIdeleCoeffOfLE_eq_of_le h (le_sup_left : M ≤ M ⊔ M')).trans
    (ffIdeleCoeffOfLE_eq_of_le h' (le_sup_right : M' ≤ M ⊔ M')).symm

variable [FiniteDimensional K E]

variable (Fq K E) in
/-- Canonical embedding `I_E → I_{Kˢ}` for any finite subextension `E` of `Kˢ/K`. -/
def ffIdeleCoeffOfIntermediateField :
    Additive (FunctionFieldIdeleGroup Fq E) →+ FFIdeleCoeff Fq K :=
  ffIdeleCoeffOfLE (FiniteGaloisIntermediateField.normalClosure K E)
    (FiniteGaloisIntermediateField.le_normalClosure K E)

private theorem ffIdeleCoeffOfIntermediateField_eq_ofLE (M : Ω) (h : E ≤ M) :
    ffIdeleCoeffOfIntermediateField Fq K E = ffIdeleCoeffOfLE M h :=
  ffIdeleCoeffOfLE_eq _ h

theorem ffIdeleCoeffOf_ffIdeleExtension (M : Ω) [i : Algebra E M] [IsScalarTower Fq E M]
    [IsScalarTower E M (SeparableClosure K)] [FiniteDimensional E M]
    (a : FunctionFieldIdeleGroup Fq E) :
    ffIdeleCoeffOf Fq K M (.ofMul (ffIdeleExtension Fq E M a)) =
      ffIdeleCoeffOfIntermediateField Fq K E (.ofMul a) := by
  have h : E ≤ M := IntermediateField.le_of_isScalarTower (E := E) (E' := M)
  refine (congrArg (fun c ↦ ffIdeleCoeffOf Fq K M (.ofMul c)) (Units.ext ?_)).trans
    (DFunLike.congr_fun (ffIdeleCoeffOfIntermediateField_eq_ofLE M h) (.ofMul a)).symm
  rw [coe_ffIdeleExtension]
  change ffAdeleExtension Fq E M (a : FunctionFieldAdeleRing Fq E) =
    ffAdeleExtensionOfLE Fq M h (a : FunctionFieldAdeleRing Fq E)
  dsimp only [ffAdeleExtensionOfLE]
  refine ffAdeleExtension_eq_of_algebra_eq
    (i₁ := i) (i₂ := ffInclAlg h)
    (Algebra.algebra_ext _ _ fun x ↦ ?_) _
  exact Subtype.ext (IsScalarTower.algebraMap_apply E M (SeparableClosure K) x).symm

theorem ffIdeleCoeffOfIntermediateField_ffIdeleExtension
    {F : IntermediateField K (SeparableClosure K)} [FiniteDimensional K F]
    [Algebra F E] [IsScalarTower F E (SeparableClosure K)]
    [IsScalarTower Fq F E] [FiniteDimensional F E]
    (b : FunctionFieldIdeleGroup Fq F) :
    ffIdeleCoeffOfIntermediateField Fq K E (.ofMul (ffIdeleExtension Fq F E b)) =
      ffIdeleCoeffOfIntermediateField Fq K F (.ofMul b) := by
  have hE := FiniteGaloisIntermediateField.le_normalClosure K E
  have hF := (IntermediateField.le_of_isScalarTower (E := F) (E' := E)).trans hE
  let M : Ω := FiniteGaloisIntermediateField.normalClosure K E
  let _ := ffInclAlg hE
  have _ : IsScalarTower Fq E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower E M (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : FiniteDimensional E M := ffInclAlg_finiteDimensional M hE
  let _ := ffInclAlg hF
  have _ : IsScalarTower Fq F M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower F M (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : IsScalarTower F E M :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      Subtype.ext (IsScalarTower.algebraMap_apply F E (SeparableClosure K) x)
  have _ : FiniteDimensional F M := ffInclAlg_finiteDimensional M hF
  rw [← ffIdeleCoeffOf_ffIdeleExtension M, ← ffIdeleCoeffOf_ffIdeleExtension M]
  exact congrArg (fun c ↦ ffIdeleCoeffOf Fq K M (.ofMul c))
    (ffIdeleExtension_ffIdeleExtension b)

@[simp]
theorem ffIdeleCoeffOfIntermediateField_coe (E : Ω) :
    ffIdeleCoeffOfIntermediateField Fq K E = ffIdeleCoeffOf Fq K E := by
  refine AddMonoidHom.ext fun a ↦ ?_
  rw [ffIdeleCoeffOfIntermediateField_eq_ofLE E le_rfl]
  refine congrArg (fun c ↦ ffIdeleCoeffOf Fq K E (.ofMul c)) (Units.ext ?_)
  change ffAdeleTransition Fq (le_refl E) a.toMul = a.toMul
  rw [ffAdeleTransition_self]
  rfl

theorem ffIdeleCoeffOfIntermediateField_injective (hK : IsFunctionField Fq K) :
    Function.Injective (ffIdeleCoeffOfIntermediateField Fq K E) := by
  let M : Ω := FiniteGaloisIntermediateField.normalClosure K E
  have h : E ≤ M := FiniteGaloisIntermediateField.le_normalClosure K E
  let _ := ffInclAlg h
  have _ : IsScalarTower Fq E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower E M (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : FiniteDimensional E M := ffInclAlg_finiteDimensional M h
  intro a b hab
  rw [← ofMul_toMul a, ← ofMul_toMul b, ← ffIdeleCoeffOf_ffIdeleExtension M,
    ← ffIdeleCoeffOf_ffIdeleExtension M] at hab
  exact Additive.toMul.injective (ffIdeleExtension_injective Fq E M
    (hK.finite_extension (E := E)) (Additive.ofMul.injective (ffIdeleCoeffOf_injective hK M hab)))

theorem smul_ffIdeleCoeffOfIntermediateField (g : AbsoluteGaloisGroup K) (e : E ≃ₐ[Fq] E)
    (he : ∀ x : E, ((e x : E) : SeparableClosure K) = g x)
    (a : FunctionFieldIdeleGroup Fq E) :
    g • ffIdeleCoeffOfIntermediateField Fq K E (.ofMul a) =
      ffIdeleCoeffOfIntermediateField Fq K E (.ofMul (ffIdeleEquiv Fq e a)) := by
  have h := FiniteGaloisIntermediateField.le_normalClosure K E
  rw [ffIdeleCoeffOfIntermediateField_eq_ofLE _ h]
  refine (smul_ffIdeleCoeffOf g _ _).trans
    (congrArg (fun c ↦ ffIdeleCoeffOf Fq K _ (.ofMul c)) (Units.ext ?_))
  rw [coe_ffIdeleGaloisAction]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, toMul_ofMul,
    coe_ffIdeleEquiv]
  exact ffAdeleGaloisAction_ffAdeleExtensionOfLE h g e he (a : FunctionFieldAdeleRing Fq E)

theorem smul_ffIdeleCoeffOfIntermediateField_of_normal [Normal K E]
    (g : AbsoluteGaloisGroup K) (a : FunctionFieldIdeleGroup Fq E) :
    g • ffIdeleCoeffOfIntermediateField Fq K E (.ofMul a) =
      ffIdeleCoeffOfIntermediateField Fq K E
        (.ofMul (ffIdeleGaloisAction Fq K E (g.restrictNormal E) a)) := by
  rw [smul_ffIdeleCoeffOfIntermediateField g ((g.restrictNormal E).restrictScalars Fq)
    (fun x ↦ AlgEquiv.restrictNormal_commutes g E x) a, ffIdeleGaloisAction_apply]

theorem smul_ffIdeleCoeffOfIntermediateField_of_mem_fixingSubgroup {g : AbsoluteGaloisGroup K}
    (hg : g ∈ E.fixingSubgroup) (a : FunctionFieldIdeleGroup Fq E) :
    g • ffIdeleCoeffOfIntermediateField Fq K E (.ofMul a) =
      ffIdeleCoeffOfIntermediateField Fq K E (.ofMul a) := by
  rw [smul_ffIdeleCoeffOfIntermediateField g (AlgEquiv.refl) (fun x ↦ (hg x).symm)]
  exact congrArg (fun c ↦ ffIdeleCoeffOfIntermediateField Fq K E (.ofMul c))
    (Units.ext (by rw [coe_ffIdeleEquiv, ffAdeleEquiv_refl]; rfl))

omit [FiniteDimensional K E] in
private theorem ffIdeleGaloisAction_eq_self (hK : IsFunctionField Fq K) {M : Ω} [Algebra E M]
    [IsScalarTower Fq E M] [IsScalarTower K E M] [IsScalarTower E M (SeparableClosure K)]
    {a : FunctionFieldIdeleGroup Fq M}
    (ha : ∀ g ∈ E.fixingSubgroup,
      g • ffIdeleCoeffOf Fq K M (.ofMul a) = ffIdeleCoeffOf Fq K M (.ofMul a))
    (σ : M ≃ₐ[E] M) : ffIdeleGaloisAction Fq E M σ a = a := by
  set g := (AlgEquiv.restrictScalars K σ).liftNormal (SeparableClosure K)
  have hg : g.restrictNormal M = σ.restrictScalars K := AlgEquiv.restrict_liftNormal _ _
  have hgE : g ∈ E.fixingSubgroup := by
    rintro ⟨y, hy⟩
    have hcomm := AlgEquiv.restrictNormal_commutes g M (algebraMap E M ⟨y, hy⟩)
    rw [hg, AlgEquiv.restrictScalars_apply, σ.commutes,
      ← IsScalarTower.algebraMap_apply E M (SeparableClosure K) ⟨y, hy⟩] at hcomm
    exact hcomm.symm
  have hfix := ha g hgE
  rw [smul_ffIdeleCoeffOf] at hfix
  have hfix' := Additive.ofMul.injective (ffIdeleCoeffOf_injective hK M hfix)
  rw [hg] at hfix'
  apply Units.ext
  rw [coe_ffIdeleGaloisAction, ffAdeleGaloisAction_apply]
  have hfix'' := congrArg Units.val hfix'
  rw [coe_ffIdeleGaloisAction, ffAdeleGaloisAction_apply] at hfix''
  exact hfix''

/-- Galois descent for ideles of `Kˢ`: `(I_{Kˢ})^{G_E} = I_E`. -/
theorem mem_range_ffIdeleCoeffOfIntermediateField_iff (hK : IsFunctionField Fq K)
    {x : FFIdeleCoeff Fq K} :
    x ∈ (ffIdeleCoeffOfIntermediateField Fq K E).range ↔ ∀ g ∈ E.fixingSubgroup, g • x = x := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨a, rfl⟩ g hg
    exact smul_ffIdeleCoeffOfIntermediateField_of_mem_fixingSubgroup hg a.toMul
  obtain ⟨E₀, a₀, rfl⟩ := exists_ffIdeleCoeffOf_eq x
  let M : Ω := FiniteGaloisIntermediateField.normalClosure K E ⊔ E₀
  have h : E ≤ M := (FiniteGaloisIntermediateField.le_normalClosure K E).trans le_sup_left
  rw [← ffIdeleCoeffOf_ffIdeleTransition (le_sup_right : E₀ ≤ M)] at hx ⊢
  let _ := ffInclAlg h
  have _ : IsScalarTower Fq E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower K E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower E M (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : FiniteDimensional E M := ffInclAlg_finiteDimensional M h
  have _ : IsGalois E M := IsGalois.tower_top_of_isGalois K E _
  obtain ⟨b, hb⟩ := (mem_range_ffIdeleExtension_iff Fq E M (hK.finite_extension (E := E)) _).2
    (ffIdeleGaloisAction_eq_self hK hx)
  refine ⟨.ofMul b, (ffIdeleCoeffOf_ffIdeleExtension M b).symm.trans ?_⟩
  exact congrArg (fun c ↦ ffIdeleCoeffOf Fq K M (.ofMul c)) hb

end Subextension

/-! ### Principal ideles and idele classes of `Kˢ` -/

theorem functionFieldAdeleRingHom_injective {E : Type*} [Field E] [Algebra Fq E]
    (hE : IsFunctionField Fq E) : Function.Injective (functionFieldAdeleRingHom hE) := by
  obtain ⟨P⟩ := Place.nonempty hE
  intro x y hxy
  exact P.completionEmbedding.injective (congrArg (fun a ↦ a P) hxy)

private theorem ffIdeleCoeffOf_principal_eq (hK : IsFunctionField Fq K) {E E' : Ω}
    {u : Eˣ} {u' : E'ˣ} (h : ((u : E) : SeparableClosure K) = (u' : E')) :
    ffIdeleCoeffOf Fq K E
        (.ofMul (functionFieldPrincipalIdeleHom (hK.finite_extension (E := E)) u)) =
      ffIdeleCoeffOf Fq K E'
        (.ofMul (functionFieldPrincipalIdeleHom (hK.finite_extension (E := E')) u')) := by
  rw [← ffIdeleCoeffOf_ffIdeleTransition (le_sup_left : E ≤ E ⊔ E'),
    ← ffIdeleCoeffOf_ffIdeleTransition (le_sup_right : E' ≤ E ⊔ E'),
    ffIdeleTransition_principal hK, ffIdeleTransition_principal hK]
  congr 3
  exact Units.ext (Subtype.ext h)

private def ffUnitOfMem (E : Ω) (x : UnitsCoeff K)
    (hx : (x.toMul : SeparableClosure K) ∈ (E : IntermediateField K (SeparableClosure K))) : Eˣ :=
  Units.mk0 ⟨x.toMul, hx⟩ fun h ↦ x.toMul.ne_zero (congrArg Subtype.val h)

private def ffPrincipalIdeleAt (hK : IsFunctionField Fq K) (E : Ω) (x : UnitsCoeff K)
    (hx : (x.toMul : SeparableClosure K) ∈ (E : IntermediateField K (SeparableClosure K))) :
    FFIdeleCoeff Fq K :=
  ffIdeleCoeffOf Fq K E
    (.ofMul (functionFieldPrincipalIdeleHom (hK.finite_extension (E := E)) (ffUnitOfMem E x hx)))

private theorem ffUnitOfMem_zero (E : Ω) : ffUnitOfMem E 0 (one_mem _) = 1 :=
  Units.ext (Subtype.ext rfl)

private theorem ffUnitOfMem_add (E : Ω) {x y : UnitsCoeff K} (hx hy) :
    ffUnitOfMem E (x + y) (mul_mem hx hy) = ffUnitOfMem E x hx * ffUnitOfMem E y hy :=
  Units.ext (Subtype.ext rfl)

private theorem ffPrincipalIdeleAt_zero (hK : IsFunctionField Fq K) (E : Ω) :
    ffPrincipalIdeleAt hK E 0 (one_mem _) = 0 := by
  rw [ffPrincipalIdeleAt, ffUnitOfMem_zero, map_one, ofMul_one, map_zero]

private theorem ffPrincipalIdeleAt_add (hK : IsFunctionField Fq K) (E : Ω)
    {x y : UnitsCoeff K} (hx hy) :
    ffPrincipalIdeleAt hK E (x + y) (mul_mem hx hy) =
      ffPrincipalIdeleAt hK E x hx + ffPrincipalIdeleAt hK E y hy := by
  rw [ffPrincipalIdeleAt, ffUnitOfMem_add, map_mul, ofMul_mul, map_add, ffPrincipalIdeleAt,
    ffPrincipalIdeleAt]

private theorem ffPrincipalIdeleAt_eq (hK : IsFunctionField Fq K) {E E' : Ω}
    (x : UnitsCoeff K) (hx hx') :
    ffPrincipalIdeleAt hK E x hx = ffPrincipalIdeleAt hK E' x hx' :=
  ffIdeleCoeffOf_principal_eq hK rfl

private theorem ffMemAdjoin (x : UnitsCoeff K) :
    (x.toMul : SeparableClosure K) ∈ ((FiniteGaloisIntermediateField.adjoin K
      {(x.toMul : SeparableClosure K)} : Ω) : IntermediateField K (SeparableClosure K)) :=
  FiniteGaloisIntermediateField.subset_adjoin K _ rfl

/-- `G_K`-equivariant principal idele embedding `(Kˢ)ˣ → I_{Kˢ}`. -/
def ffPrincipalIdele (hK : IsFunctionField Fq K) :
    UnitsCoeff K →+[AbsoluteGaloisGroup K] FFIdeleCoeff Fq K where
  toFun x := ffPrincipalIdeleAt hK _ x (ffMemAdjoin x)
  map_zero' :=
    (ffPrincipalIdeleAt_eq hK (E' := ⊥) 0 _ (one_mem _)).trans (ffPrincipalIdeleAt_zero hK ⊥)
  map_add' x y := by
    let E : Ω := FiniteGaloisIntermediateField.adjoin K {(x.toMul : SeparableClosure K)} ⊔
      FiniteGaloisIntermediateField.adjoin K {(y.toMul : SeparableClosure K)}
    have hx : (x.toMul : SeparableClosure K) ∈ (E : IntermediateField K (SeparableClosure K)) :=
      (le_sup_left : _ ≤ E) (ffMemAdjoin x)
    have hy : (y.toMul : SeparableClosure K) ∈ (E : IntermediateField K (SeparableClosure K)) :=
      (le_sup_right : _ ≤ E) (ffMemAdjoin y)
    rw [ffPrincipalIdeleAt_eq hK (E' := E) x _ hx, ffPrincipalIdeleAt_eq hK (E' := E) y _ hy,
      ffPrincipalIdeleAt_eq hK (E' := E) (x + y) _ (mul_mem hx hy), ffPrincipalIdeleAt_add]
  map_smul' g x := by
    let E : Ω := FiniteGaloisIntermediateField.adjoin K {(x.toMul : SeparableClosure K)}
    have hgx : ((g • x).toMul : SeparableClosure K) =
        (g.restrictNormal E ⟨x.toMul, ffMemAdjoin x⟩ : SeparableClosure K) := by
      rw [AlgEquiv.restrictNormal_apply, Additive.toMul_smul, AlgEquiv.smul_units_def,
        Units.coe_map, MonoidHom.coe_ofClass]
    have hgx' : ((g • x).toMul : SeparableClosure K) ∈
        (E : IntermediateField K (SeparableClosure K)) := hgx ▸ SetLike.coe_mem _
    rw [MonoidHom.id_apply, ffPrincipalIdeleAt_eq hK (E' := E) (g • x) _ hgx', ffPrincipalIdeleAt,
      ffPrincipalIdeleAt, smul_ffIdeleCoeffOf, ffIdeleGaloisAction_principal]
    congr 3
    exact Units.ext (Subtype.ext hgx)

private theorem ffPrincipalIdele_eq_ffIdeleCoeffOf (hK : IsFunctionField Fq K) (E : Ω)
    (x : UnitsCoeff K) (hx) :
    ffPrincipalIdele hK x = ffIdeleCoeffOf Fq K E
      (.ofMul (functionFieldPrincipalIdeleHom (hK.finite_extension (E := E))
        (ffUnitOfMem E x hx))) :=
  ffPrincipalIdeleAt_eq hK x _ hx

theorem ffPrincipalIdele_ofMul_map_algebraMap (hK : IsFunctionField Fq K)
    {E : IntermediateField K (SeparableClosure K)} [FiniteDimensional K E] (u : Eˣ) :
    ffPrincipalIdele hK (.ofMul (Units.map (algebraMap E (SeparableClosure K)).toMonoidHom u)) =
      ffIdeleCoeffOfIntermediateField Fq K E
        (.ofMul (functionFieldPrincipalIdeleHom (hK.finite_extension (E := E)) u)) := by
  let M : Ω := FiniteGaloisIntermediateField.normalClosure K E
  have h : E ≤ M := FiniteGaloisIntermediateField.le_normalClosure K E
  let _ := ffInclAlg h
  have _ : IsScalarTower Fq E M := ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower E M (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : FiniteDimensional E M := ffInclAlg_finiteDimensional M h
  rw [← ffIdeleCoeffOf_ffIdeleExtension M, ffIdeleExtension_principal,
    ffPrincipalIdele_eq_ffIdeleCoeffOf hK M
      (.ofMul (Units.map (algebraMap E (SeparableClosure K)).toMonoidHom u))
      (h (u : E).property)]
  congr 3
  exact Units.ext (Subtype.ext rfl)

theorem ffPrincipalIdele_injective (hK : IsFunctionField Fq K) :
    Function.Injective (ffPrincipalIdele hK) := by
  refine (injective_iff_map_eq_zero (ffPrincipalIdele hK)).2 fun x hx ↦ ?_
  let E : Ω := FiniteGaloisIntermediateField.adjoin K {(x.toMul : SeparableClosure K)}
  rw [ffPrincipalIdele_eq_ffIdeleCoeffOf hK E x (ffMemAdjoin x)] at hx
  obtain ⟨E', hEE', h1⟩ := ffIdeleCoeffOf_eq_zero_iff.1 hx
  rw [ffIdeleTransition_principal hK,
    ← map_one (functionFieldPrincipalIdeleHom (hK.finite_extension (E := E')))] at h1
  have h2 := congrArg
    (fun u : FunctionFieldIdeleGroup Fq E' ↦ (u : FunctionFieldAdeleRing Fq E')) h1
  simp only [functionFieldPrincipalIdeleHom_def, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass] at h2
  exact Additive.toMul.injective (Units.ext
    (congrArg Subtype.val
      (functionFieldAdeleRingHom_injective (hK.finite_extension (E := E')) h2)))

theorem smul_mem_range_ffPrincipalIdele (hK : IsFunctionField Fq K)
    (g : AbsoluteGaloisGroup K) (x : FFIdeleCoeff Fq K)
    (hx : x ∈ (ffPrincipalIdele hK).toAddMonoidHom.range) :
    g • x ∈ (ffPrincipalIdele hK).toAddMonoidHom.range := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨g • y, map_smul (ffPrincipalIdele hK) g y⟩

/-- The idele classes of `Kˢ`, written additively: `I_{Kˢ} / (Kˢ)ˣ`. -/
def FFIdeleClassCoeff (hK : IsFunctionField Fq K) : Type :=
  FFIdeleCoeff Fq K ⧸ (ffPrincipalIdele hK).toAddMonoidHom.range

instance (hK : IsFunctionField Fq K) : AddCommGroup (FFIdeleClassCoeff hK) :=
  inferInstanceAs (AddCommGroup (FFIdeleCoeff Fq K ⧸ (ffPrincipalIdele hK).toAddMonoidHom.range))

instance (hK : IsFunctionField Fq K) :
    DistribMulAction (AbsoluteGaloisGroup K) (FFIdeleClassCoeff hK) :=
  let _ := AddSubgroup.quotientDistribMulAction (ffPrincipalIdele hK).toAddMonoidHom.range
    (smul_mem_range_ffPrincipalIdele hK)
  inferInstanceAs (DistribMulAction (AbsoluteGaloisGroup K)
    (FFIdeleCoeff Fq K ⧸ (ffPrincipalIdele hK).toAddMonoidHom.range))

instance (hK : IsFunctionField Fq K) : TopologicalSpace (FFIdeleClassCoeff hK) := ⊥

instance (hK : IsFunctionField Fq K) : DiscreteTopology (FFIdeleClassCoeff hK) := ⟨rfl⟩

/-- `G_K`-equivariant quotient map `I_{Kˢ} → C_{Kˢ}`. -/
def ffIdeleClassMk (hK : IsFunctionField Fq K) :
    FFIdeleCoeff Fq K →+[AbsoluteGaloisGroup K] FFIdeleClassCoeff hK where
  __ := QuotientAddGroup.mk' (ffPrincipalIdele hK).toAddMonoidHom.range
  map_smul' g x :=
    (AddSubgroup.quotientDistribMulAction_smul_mk _
      (smul_mem_range_ffPrincipalIdele hK) g x).symm

theorem ffIdeleClassMk_surjective (hK : IsFunctionField Fq K) :
    Function.Surjective (ffIdeleClassMk hK) :=
  QuotientAddGroup.mk'_surjective (ffPrincipalIdele hK).toAddMonoidHom.range

theorem ffIdeleClassMk_eq_zero_iff (hK : IsFunctionField Fq K) {x : FFIdeleCoeff Fq K} :
    ffIdeleClassMk hK x = 0 ↔ ∃ y, ffPrincipalIdele hK y = x :=
  QuotientAddGroup.eq_zero_iff (N := (ffPrincipalIdele hK).toAddMonoidHom.range) x

@[simp]
theorem ffIdeleClassMk_ffPrincipalIdele (hK : IsFunctionField Fq K) (y : UnitsCoeff K) :
    ffIdeleClassMk hK (ffPrincipalIdele hK y) = 0 :=
  (ffIdeleClassMk_eq_zero_iff hK).2 ⟨y, rfl⟩

/-- Universal property of `FFIdeleClassCoeff hK`. -/
def FFIdeleClassCoeff.lift (hK : IsFunctionField Fq K) {M : Type*} [AddCommGroup M]
    (φ : FFIdeleCoeff Fq K →+ M) (hφ : ∀ y, φ (ffPrincipalIdele hK y) = 0) :
    FFIdeleClassCoeff hK →+ M :=
  QuotientAddGroup.lift _ φ fun _ ⟨y, hy⟩ ↦ hy ▸ hφ y

@[simp]
theorem FFIdeleClassCoeff.lift_ffIdeleClassMk (hK : IsFunctionField Fq K) {M : Type*}
    [AddCommGroup M] (φ : FFIdeleCoeff Fq K →+ M) (hφ) (x : FFIdeleCoeff Fq K) :
    FFIdeleClassCoeff.lift hK φ hφ (ffIdeleClassMk hK x) = φ x :=
  QuotientAddGroup.lift_mk' _ _ x

@[ext]
theorem FFIdeleClassCoeff.hom_ext (hK : IsFunctionField Fq K) {M : Type*} [AddMonoid M]
    {φ ψ : FFIdeleClassCoeff hK →+ M}
    (h : φ.comp (ffIdeleClassMk hK).toAddMonoidHom = ψ.comp (ffIdeleClassMk hK).toAddMonoidHom) :
    φ = ψ :=
  QuotientAddGroup.addMonoidHom_ext _ h

instance (hK : IsFunctionField Fq K) :
    ContinuousSMul (AbsoluteGaloisGroup K) (FFIdeleClassCoeff hK) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ ?_
  obtain ⟨x, rfl⟩ := ffIdeleClassMk_surjective hK x
  refine Subgroup.isOpen_mono (fun g (hg : g • x = x) ↦ ?_)
    (continuousSMul_iff_stabilizer_isOpen.1 inferInstance x)
  rw [MulAction.mem_stabilizer_iff, ← map_smul, hg]

end Coefficients

/-! ### The idele and idele-class formations -/

section Formations

variable {Fq K : Type} [Field Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

variable (Fq K) in
/-- The idele formation of a function field `K`. -/
def ffIdeleFormation : Formation (AbsoluteGaloisGroup K) :=
  ⟨ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (FFIdeleCoeff Fq K),
    ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K) (FFIdeleCoeff Fq K)⟩

variable (Fq K) in
/-- Equivariant dictionary `FFIdeleCoeff Fq K ≃+ (ffIdeleFormation Fq K).toRep.V`. -/
def ffIdeleCoeffEquiv : FFIdeleCoeff Fq K ≃+ (ffIdeleFormation Fq K).toRep.V :=
  AddEquiv.refl _

@[simp]
theorem ffIdeleCoeffEquiv_smul (g : AbsoluteGaloisGroup K) (x : FFIdeleCoeff Fq K) :
    ffIdeleCoeffEquiv Fq K (g • x) =
      (ffIdeleFormation Fq K).toRep.ρ g (ffIdeleCoeffEquiv Fq K x) := by
  rfl

/-- The idele-class formation of a function field `K`. -/
def ffGlobalFormation (hK : IsFunctionField Fq K) : Formation (AbsoluteGaloisGroup K) :=
  ⟨ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (FFIdeleClassCoeff hK),
    ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K) (FFIdeleClassCoeff hK)⟩

/-- Equivariant dictionary `FFIdeleClassCoeff hK ≃+ (ffGlobalFormation hK).toRep.V`. -/
def ffIdeleClassCoeffEquiv (hK : IsFunctionField Fq K) :
    FFIdeleClassCoeff hK ≃+ (ffGlobalFormation hK).toRep.V :=
  AddEquiv.refl _

@[simp]
theorem ffIdeleClassCoeffEquiv_smul (hK : IsFunctionField Fq K) (g : AbsoluteGaloisGroup K)
    (x : FFIdeleClassCoeff hK) :
    ffIdeleClassCoeffEquiv hK (g • x) =
      (ffGlobalFormation hK).toRep.ρ g (ffIdeleClassCoeffEquiv hK x) := by
  rfl

section IdeleLevel

open _root_.IntermediateField

variable (hK : IsFunctionField Fq K) {E : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K E] {U : OpenSubgroup (AbsoluteGaloisGroup K)}
  (hU : fixedField U.toSubgroup = E)

include hK hU in
theorem mem_level_ffIdeleFormation_iff {x : FFIdeleCoeff Fq K} :
    (dsimp% only (ffIdeleCoeffEquiv Fq K x ∈ (ffIdeleFormation Fq K).level U)) ↔
      x ∈ (ffIdeleCoeffOfIntermediateField Fq K E).range := by
  rw [Formation.mem_level, mem_range_ffIdeleCoeffOfIntermediateField_iff hK,
    ← toSubgroup_eq_fixingSubgroup_of_fixedField_eq hU]
  refine forall₂_congr fun u _ ↦ ?_
  rw [← ffIdeleCoeffEquiv_smul, (ffIdeleCoeffEquiv Fq K).injective.eq_iff]

private def ffIdeleLevelHom :
    Additive (FunctionFieldIdeleGroup Fq E) →+ (ffIdeleFormation Fq K).level U :=
  AddMonoidHom.codRestrict
    ((ffIdeleCoeffEquiv Fq K).toAddMonoidHom.comp (ffIdeleCoeffOfIntermediateField Fq K E)) _
    fun a ↦ (mem_level_ffIdeleFormation_iff hK hU).2 ⟨a, rfl⟩

private theorem bijective_ffIdeleLevelHom : Function.Bijective (ffIdeleLevelHom hK hU) := by
  refine ⟨fun a b hab ↦ ffIdeleCoeffOfIntermediateField_injective hK
    ((ffIdeleCoeffEquiv Fq K).injective (congrArg Subtype.val hab)), fun z ↦ ?_⟩
  obtain ⟨z, hz⟩ := z
  obtain ⟨x, rfl⟩ := (ffIdeleCoeffEquiv Fq K).surjective z
  obtain ⟨a, rfl⟩ := (mem_level_ffIdeleFormation_iff hK hU).1 hz
  exact ⟨a, rfl⟩

/-- Level identification `I_E ≃+ (I_{Kˢ})^U` for `ffIdeleFormation Fq K`. -/
def ffIdeleLevelEquiv :
    Additive (FunctionFieldIdeleGroup Fq E) ≃+ (ffIdeleFormation Fq K).level U :=
  AddEquiv.ofBijective (ffIdeleLevelHom hK hU) (bijective_ffIdeleLevelHom hK hU)

@[simp]
theorem ffIdeleLevelEquiv_apply_coe (a : Additive (FunctionFieldIdeleGroup Fq E)) :
    (dsimp% only
      ((ffIdeleLevelEquiv hK hU a : (ffIdeleFormation Fq K).level U) :
        (ffIdeleFormation Fq K).toRep.V)) =
      ffIdeleCoeffEquiv Fq K (ffIdeleCoeffOfIntermediateField Fq K E a) := by
  rfl

theorem ffIdeleLevelEquiv_ffIdeleEquiv (g : AbsoluteGaloisGroup K) (e : E ≃ₐ[Fq] E)
    (he : ∀ x : E, ((e x : E) : SeparableClosure K) = g x)
    (a : FunctionFieldIdeleGroup Fq E) :
    (dsimp% only ((ffIdeleLevelEquiv hK hU (.ofMul (ffIdeleEquiv Fq e a)) :
        (ffIdeleFormation Fq K).level U) : (ffIdeleFormation Fq K).toRep.V)) =
      (ffIdeleFormation Fq K).toRep.ρ g (ffIdeleLevelEquiv hK hU (.ofMul a)) := by
  rw [ffIdeleLevelEquiv_apply_coe, ffIdeleLevelEquiv_apply_coe,
    ← smul_ffIdeleCoeffOfIntermediateField g e he, ffIdeleCoeffEquiv_smul]

theorem ffIdeleLevelEquiv_smul [Normal K E] (g : AbsoluteGaloisGroup K)
    (a : FunctionFieldIdeleGroup Fq E) :
    (dsimp% only ((ffIdeleLevelEquiv hK hU
        (.ofMul (ffIdeleGaloisAction Fq K E (g.restrictNormal E) a)) :
        (ffIdeleFormation Fq K).level U) : (ffIdeleFormation Fq K).toRep.V)) =
      (ffIdeleFormation Fq K).toRep.ρ g (ffIdeleLevelEquiv hK hU (.ofMul a)) := by
  rw [ffIdeleLevelEquiv_apply_coe, ffIdeleLevelEquiv_apply_coe,
    ← smul_ffIdeleCoeffOfIntermediateField_of_normal, ffIdeleCoeffEquiv_smul]

end IdeleLevel

/-! ### Exact sequence and lifting obstruction -/

section LiftingObstruction

variable (hK : IsFunctionField Fq K)

/-- Exact sequence `0 → (Kˢ)ˣ → I_{Kˢ} → C_{Kˢ} → 0` of discrete `G_K`-modules. -/
def ffIdeleShortExact :
    DiscreteShortExact (AbsoluteGaloisGroup K) (UnitsCoeff K)
      (FFIdeleCoeff Fq K) (FFIdeleClassCoeff hK) where
  incl := ffPrincipalIdele hK
  proj := ffIdeleClassMk hK
  incl_equivariant := map_smul (ffPrincipalIdele hK)
  proj_equivariant := map_smul (ffIdeleClassMk hK)
  incl_injective := ffPrincipalIdele_injective hK
  proj_surjective := ffIdeleClassMk_surjective hK
  exact _ := ffIdeleClassMk_eq_zero_iff hK

@[simp]
theorem ffIdeleShortExact_incl : (ffIdeleShortExact hK).incl = ffPrincipalIdele hK := by rfl

@[simp]
theorem ffIdeleShortExact_proj : (ffIdeleShortExact hK).proj = ffIdeleClassMk hK := by rfl

/-- Idele classes fixed by a closed subgroup lift to fixed ideles (by Hilbert 90). -/
theorem exists_ffIdeleClassMk_eq_of_isClosed (V : Subgroup (AbsoluteGaloisGroup K))
    (hV : IsClosed (V : Set (AbsoluteGaloisGroup K))) {c : FFIdeleClassCoeff hK}
    (hc : ∀ v ∈ V, v • c = c) :
    ∃ x : FFIdeleCoeff Fq K, (∀ v ∈ V, v • x = x) ∧ ffIdeleClassMk hK x = c := by
  have _ := subsingleton_H1_unitsCoeff_of_isClosed K V hV
  let S := (ffIdeleShortExact hK).restrict V
  obtain ⟨x, hx⟩ := S.explicitCoeff0_surjective_of_subsingleton
    ⟨c, (FixedPoints.mem_addSubgroup _ _ _).2 fun v ↦ hc v v.property⟩
  refine ⟨x, fun v hv ↦ (FixedPoints.mem_addSubgroup _ _ _).1 x.property ⟨v, hv⟩, ?_⟩
  simpa [S] using congrArg Subtype.val hx

/-- Map of formations `(Kˢ)ˣ → I_{Kˢ}`. -/
def ffPrincipalIdeleHom : (unitsFormation K).toRep ⟶ (ffIdeleFormation Fq K).toRep :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((ffIdeleCoeffEquiv Fq K).toAddMonoidHom.comp <| (ffPrincipalIdele hK).toAddMonoidHom.comp
      (unitsCoeffEquivUnitsFormation K).symm.toAddMonoidHom).toIntLinearMap
    fun g x ↦ by
      obtain ⟨x, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective x
      rw [← unitsCoeffEquivUnitsFormation_smul]
      simpa using ffIdeleCoeffEquiv_smul g (ffPrincipalIdele hK x)

@[simp]
theorem ffPrincipalIdeleHom_hom_apply (x : UnitsCoeff K) :
    (ffPrincipalIdeleHom hK).hom (unitsCoeffEquivUnitsFormation K x) =
      ffIdeleCoeffEquiv Fq K (ffPrincipalIdele hK x) := by
  simp [ffPrincipalIdeleHom]

/-- Map of formations `I_{Kˢ} → C_{Kˢ}`. -/
def ffIdeleClassHom : (ffIdeleFormation Fq K).toRep ⟶ (ffGlobalFormation hK).toRep :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((ffIdeleClassCoeffEquiv hK).toAddMonoidHom.comp <| (ffIdeleClassMk hK).toAddMonoidHom.comp
      (ffIdeleCoeffEquiv Fq K).symm.toAddMonoidHom).toIntLinearMap
    fun g x ↦ by
      obtain ⟨x, rfl⟩ := (ffIdeleCoeffEquiv Fq K).surjective x
      rw [← ffIdeleCoeffEquiv_smul]
      simpa using ffIdeleClassCoeffEquiv_smul hK g (ffIdeleClassMk hK x)

@[simp]
theorem ffIdeleClassHom_hom_apply (x : FFIdeleCoeff Fq K) :
    (ffIdeleClassHom hK).hom (ffIdeleCoeffEquiv Fq K x) =
      ffIdeleClassCoeffEquiv hK (ffIdeleClassMk hK x) := by
  simp [ffIdeleClassHom]

theorem exact_ffPrincipalIdeleHom_ffIdeleClassHom :
    Function.Exact (ffPrincipalIdeleHom hK).hom (ffIdeleClassHom hK).hom := by
  intro x
  obtain ⟨x, rfl⟩ := (ffIdeleCoeffEquiv Fq K).surjective x
  rw [ffIdeleClassHom_hom_apply, AddEquiv.map_eq_zero_iff, ffIdeleClassMk_eq_zero_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨unitsCoeffEquivUnitsFormation K y, by
      rw [ffPrincipalIdeleHom_hom_apply, hy]⟩,
    fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective y
  rw [ffPrincipalIdeleHom_hom_apply] at hy
  exact ⟨y, (ffIdeleCoeffEquiv Fq K).injective hy⟩

variable (L : NormalLayer (AbsoluteGaloisGroup K))

/-- Short complex `Lˣ → I_L → C_L` of a finite normal layer. Exposed so `X₁`, `X₂`, `X₃` unfold
to the layer representations for connecting homomorphisms. -/
@[expose]
def ffIdeleShortComplex : ShortComplex (Rep ℤ L.Gal) :=
  ShortComplex.mk (L.repMap (ffPrincipalIdeleHom hK)) (L.repMap (ffIdeleClassHom hK))
    (L.repMap_comp_eq_zero (exact_ffPrincipalIdeleHom_ffIdeleClassHom hK))

theorem ffIdeleShortComplex_shortExact : (ffIdeleShortComplex hK L).ShortExact := by
  refine L.shortExact_repMap (fun x y h ↦ ?_) (exact_ffPrincipalIdeleHom_ffIdeleClassHom hK)
    fun y hy ↦ ?_
  · obtain ⟨x, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective x
    obtain ⟨y, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective y
    rw [ffPrincipalIdeleHom_hom_apply, ffPrincipalIdeleHom_hom_apply] at h
    rw [ffPrincipalIdele_injective hK ((ffIdeleCoeffEquiv Fq K).injective h)]
  · obtain ⟨c, rfl⟩ := (ffIdeleClassCoeffEquiv hK).surjective y
    obtain ⟨x, hx, rfl⟩ := exists_ffIdeleClassMk_eq_of_isClosed hK L.top.toSubgroup L.top.isClosed
      (c := c) fun v hv ↦ (ffIdeleClassCoeffEquiv hK).injective <| by
        rw [ffIdeleClassCoeffEquiv_smul]
        exact (ffGlobalFormation hK).mem_level.1 hy v hv
    refine ⟨ffIdeleCoeffEquiv Fq K x, (ffIdeleFormation Fq K).mem_level.2 fun v hv ↦ ?_,
      ffIdeleClassHom_hom_apply hK x⟩
    rw [← ffIdeleCoeffEquiv_smul, hx v hv]

/-- Map `H²(Gal(L/F), Lˣ) → H²(Gal(L/F), I_L)`. -/
def ffMultiplicativeToIdeleH2 : L.H (unitsFormation K) 2 →+ L.H (ffIdeleFormation Fq K) 2 :=
  ((groupCohomology.functor ℤ L.Gal 2).map (L.repMap (ffPrincipalIdeleHom hK))).hom.toAddMonoidHom

theorem ffMultiplicativeToIdeleH2_def :
    ffMultiplicativeToIdeleH2 hK L =
      ((groupCohomology.functor ℤ L.Gal 2).map
        (L.repMap (ffPrincipalIdeleHom hK))).hom.toAddMonoidHom := by
  rfl

theorem ffMultiplicativeToIdeleH2_apply (y : L.H (unitsFormation K) 2) :
    ffMultiplicativeToIdeleH2 hK L y =
      groupCohomology.map (MonoidHom.id L.Gal) (L.repMap (ffPrincipalIdeleHom hK)) 2 y := by
  rfl

/-- Map `H²(Gal(L/F), I_L) → H²(Gal(L/F), C_L)`. -/
def ffIdeleToClassH2 : L.H (ffIdeleFormation Fq K) 2 →+ L.H (ffGlobalFormation hK) 2 :=
  ((groupCohomology.functor ℤ L.Gal 2).map (L.repMap (ffIdeleClassHom hK))).hom.toAddMonoidHom

theorem ffIdeleToClassH2_def :
    ffIdeleToClassH2 hK L =
      ((groupCohomology.functor ℤ L.Gal 2).map
        (L.repMap (ffIdeleClassHom hK))).hom.toAddMonoidHom := by
  rfl

theorem ffIdeleToClassH2_apply (x : L.H (ffIdeleFormation Fq K) 2) :
    ffIdeleToClassH2 hK L x =
      groupCohomology.map (MonoidHom.id L.Gal) (L.repMap (ffIdeleClassHom hK)) 2 x := by
  rfl

/-- Connecting homomorphism `H²(Gal(L/F), C_L) → H³(Gal(L/F), Lˣ)`. -/
def ffClassToMultiplicativeH3 : L.H (ffGlobalFormation hK) 2 →+ L.H (unitsFormation K) 3 :=
  (groupCohomology.δ (ffIdeleShortComplex_shortExact hK L) 2 3 rfl).hom.toAddMonoidHom

theorem ffClassToMultiplicativeH3_def :
    ffClassToMultiplicativeH3 hK L =
      (groupCohomology.δ (ffIdeleShortComplex_shortExact hK L) 2 3 rfl).hom.toAddMonoidHom := by
  rfl

theorem ker_ffIdeleToClassH2 :
    (ffIdeleToClassH2 hK L).ker = (ffMultiplicativeToIdeleH2 hK L).range := by
  have h := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (groupCohomology.mapShortComplex₂_exact (ffIdeleShortComplex_shortExact hK L) 2)
  exact (congrArg Submodule.toAddSubgroup h).symm

theorem ffIdeleToClassH2_cohomologyInfl {old new : NormalLayer (AbsoluteGaloisGroup K)}
    (T : LayerRefinement old new) (x : old.H (ffIdeleFormation Fq K) 2) :
    ffIdeleToClassH2 hK new (T.cohomologyInfl (ffIdeleFormation Fq K) 2 x) =
      T.cohomologyInfl (ffGlobalFormation hK) 2 (ffIdeleToClassH2 hK old x) :=
  ConcreteCategory.congr_hom (T.cohomologyInfl_comp_map_repMap (ffIdeleClassHom hK) 2) x

theorem range_ffIdeleToClassH2 :
    (ffIdeleToClassH2 hK L).range = (ffClassToMultiplicativeH3 hK L).ker := by
  have h := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (groupCohomology.mapShortComplex₃_exact (ffIdeleShortComplex_shortExact hK L) (i := 2) rfl)
  exact congrArg Submodule.toAddSubgroup h

theorem surjective_ffIdeleToClassH2_of_isCyclic [IsCyclic L.Gal] :
    Function.Surjective (ffIdeleToClassH2 hK L) := by
  have _ : Subsingleton (L.H (unitsFormation K) 1) := subsingleton_h1_unitsFormation L
  have e : L.H (unitsFormation K) 3 ≅ L.H (unitsFormation K) 1 :=
    (L.tateHIsoH _ 3).symm ≪≫ Rep.FiniteCyclicGroup.periodicIso _ (3 : ℕ) (1 : ℕ) (by decide) ≪≫
      L.tateHIsoH _ 1
  have _ : Subsingleton (L.H (unitsFormation K) 3) := e.toLinearEquiv.toEquiv.subsingleton
  intro x
  have hx : x ∈ (ffClassToMultiplicativeH3 hK L).ker := Subsingleton.elim _ _
  rw [← range_ffIdeleToClassH2] at hx
  exact hx

end LiftingObstruction

end Formations

end TauCeti.FunctionField
